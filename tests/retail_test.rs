// SPDX-FileCopyrightText: 2023 Joshua Goins <josh@redstrate.com>
// SPDX-License-Identifier: GPL-3.0-or-later

use std::env;

use physis::{
    Language, Platform, ReadableFile,
    excel::Field,
    race::{Gender, Race, Tribe, build_skeleton_path},
    resource::{Resource, ResourceResolver, SqPackResource},
    skeleton::Skeleton,
};

/// Test to see if we can find the root EXL. It exists in every version, and is a pretty safe indicator whether our SqPack reading works.
#[test]
fn test_gamedata_extract() {
    let game_dir = env::var("FFXIV_GAME_DIR").unwrap();

    let mut game_data = SqPackResource::from_existing(format!("{}/game", game_dir).as_str());

    assert!(game_data.read("exd/root.exl").is_ok());
}

/// Test reading items, by finding the "Dated Canvas Beret", an item that existed since 2.x and should be on the first sheet page
#[test]
fn test_item_read() {
    let game_dir = env::var("FFXIV_GAME_DIR").unwrap();
    let is_benchmark = env::var("FFXIV_IS_BENCHMARK").unwrap_or_default();
    if is_benchmark == "1" {
        // Skip this test because this benchmarks don't have item names.
        return;
    }

    let mut resolver = ResourceResolver::new();

    resolver.add_source(SqPackResource::from_existing(
        format!("{}/game", game_dir).as_str(),
    ));

    let exh = resolver.read_excel_sheet_header("Item").unwrap();
    let exd = resolver
        .read_excel_sheet(&exh, "Item", Language::English)
        .unwrap();
    for (id, row) in exd.pages[0].into_iter().flatten_subrows() {
        match &row.columns[9] {
            Field::String(val) => {
                if val == "Dated Canvas Beret" {
                    return;
                }
            }
            _ => panic!("Expected a string column!"),
        }
    }

    panic!("Item not found!");
}

/// Test to see if we can parse Havok skeletons.
#[test]
fn test_parse_skeleton() {
    let game_dir = env::var("FFXIV_GAME_DIR").unwrap();

    let mut game_data = SqPackResource::from_existing(format!("{}/game", game_dir).as_str());

    let sklb_path = build_skeleton_path(Race::Hyur, Tribe::Midlander, Gender::Female);
    let sklb = game_data.read(&sklb_path).unwrap();
    let skeleton = Skeleton::from_existing(Platform::Win32, &sklb).unwrap();
    for bone in &skeleton.bones {
        if bone.name == "j_kosi" {
            return;
        }
    }

    panic!("Could not find bone!");
}

/// The label every action description puts in front of its potency. Note that the colon
/// is a full-width U+FF1A, not an ASCII one.
const POTENCY_LABEL: &str = "威力：";

/// The `Description` column of `ActionTransient` is a SeString: the literal text is
/// interleaved with macro chunks that must be stripped out, and its numbers are
/// sometimes integer expressions inside an `If` rather than literal text. These rows
/// were decoded independently (via EXDViewer's SeString decoder) and act as ground
/// truth.
///
/// Note that the space before `威力` is a full-width U+3000.
#[test]
fn test_action_transient_sestring() {
    let game_dir = env::var("FFXIV_GAME_DIR").unwrap();

    let mut resolver = ResourceResolver::new();
    resolver.add_source(SqPackResource::from_existing(
        format!("{}/game", game_dir).as_str(),
    ));

    let exh = resolver.read_excel_sheet_header("ActionTransient").unwrap();
    let exd = resolver
        .read_excel_sheet(&exh, "ActionTransient", Language::ChineseSimplified)
        .unwrap();

    let expected = [
        // Literal potency.
        (163u32, "对目标发动无属性魔法攻击　威力：240"),
        (
            36990u32,
            "对目标发动无属性魔法攻击　威力：500\n发动条件：以太超流",
        ),
        // Potency nested two `If`s deep: If(job == 27, If(level >= 94, 160, 150), 150).
        (
            25836u32,
            "对目标及其周围的敌人发动土属性范围魔法攻击　威力：160\n攻击复数敌人时，对目标之外的敌人威力降低60%\n发动条件：山崩预备状态中\n\n※该技能无法设置到热键栏\n　满足发动条件后，星极超流变为山崩",
        ),
    ];

    let mut found = 0;
    for page in &exd.pages {
        for (id, row) in page.into_iter().flatten_subrows() {
            let Some((_, want)) = expected.iter().find(|(want_id, _)| *want_id == id) else {
                continue;
            };

            let Field::String(description) = &row.columns[0] else {
                panic!("Expected ActionTransient.Description to be a string column!");
            };

            assert_eq!(description, want, "ActionTransient[{id}] mismatch");
            found += 1;
        }
    }

    assert_eq!(
        found,
        expected.len(),
        "Not all ground-truth rows were found"
    );
}

/// Sweeps every row of a few large sheets and asserts that SeString decoding never
/// desynchronises. A mis-decoded macro length would leave raw `0x02`/`0x03` markers or
/// other control bytes in the output, so their absence proves the length decoding
/// (including the multi-byte form) tracks the stream correctly.
#[test]
fn test_sestring_sweep() {
    let game_dir = env::var("FFXIV_GAME_DIR").unwrap();

    let mut resolver = ResourceResolver::new();
    resolver.add_source(SqPackResource::from_existing(
        format!("{}/game", game_dir).as_str(),
    ));

    for sheet in ["ActionTransient", "Action", "Item"] {
        let exh = resolver.read_excel_sheet_header(sheet).unwrap();
        let exd = resolver
            .read_excel_sheet(&exh, sheet, Language::ChineseSimplified)
            .unwrap();

        let mut total = 0usize;
        let mut strings = 0usize;
        let mut non_empty = 0usize;
        let mut potency_labels = 0usize;
        let mut potency_values = 0usize;

        for page in &exd.pages {
            for (id, row) in page.into_iter().flatten_subrows() {
                total += 1;

                for column in &row.columns {
                    let Field::String(value) = column else {
                        continue;
                    };
                    strings += 1;

                    if !value.is_empty() {
                        non_empty += 1;
                    }

                    assert!(
                        !value.contains('\u{FFFD}'),
                        "{sheet}[{id}] decoded to invalid UTF-8: {value:?}"
                    );
                    assert!(
                        !value
                            .bytes()
                            .any(|byte| byte.is_ascii_control() && byte != b'\n'),
                        "{sheet}[{id}] leaked control bytes, the decoder desynchronised: {value:?}"
                    );

                    // A potency label must always be followed by *something*. Its value is
                    // usually a number — either literal text or an integer expression
                    // inside an `If` — but a handful of actions describe their potency in
                    // words instead ("威力：防护罩残存量的150%"), so a digit cannot be
                    // required. What must never happen is an empty value: an expression
                    // that failed to evaluate renders as nothing, leaving the label butted
                    // straight up against the end of the line.
                    for (at, _) in value.match_indices(POTENCY_LABEL) {
                        potency_labels += 1;

                        let rest = &value[at + POTENCY_LABEL.len()..];
                        assert!(
                            !rest.is_empty() && !rest.starts_with('\n'),
                            "{sheet}[{id}] has an empty potency label, \
                             an expression did not evaluate: {value:?}"
                        );

                        if rest.starts_with(|c: char| c.is_ascii_digit()) {
                            potency_values += 1;
                        }
                    }
                }
            }
        }

        println!(
            "{sheet}: {total} rows, {non_empty}/{strings} non-empty strings, \
             {potency_values}/{potency_labels} potency labels with a numeric value"
        );
    }
}
