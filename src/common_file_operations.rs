// SPDX-FileCopyrightText: 2024 Joshua Goins <josh@redstrate.com>
// SPDX-License-Identifier: GPL-3.0-or-later

use binrw::{BinRead, BinReaderExt, BinResult, binread};
use half::f16;
use std::ffi::CString;
use std::fmt::Debug;
use std::io::{Read, Seek, SeekFrom};

pub(crate) fn read_bool_from<T: std::convert::From<u8> + std::cmp::PartialEq + Debug>(
    x: T,
) -> bool {
    #[cfg(debug_assertions)]
    if x != T::from(0) && x != T::from(1) {
        println!(
            "Expected boolean, found {x:#?} at {:?}",
            std::backtrace::Backtrace::force_capture()
        );
    }
    x == T::from(1u8)
}

pub(crate) fn write_bool_as<T: std::convert::From<u8>>(x: &bool) -> T {
    if *x { T::from(1u8) } else { T::from(0u8) }
}

/// Read a null-terminated UTF-8 string from a reader at its current position.
pub(crate) fn read_null_terminated_utf8<R: Read + Seek>(reader: &mut R) -> String {
    let mut bytes = Vec::new();
    while let Ok(byte) = u8::read_ne(reader)
        && byte != 0
    {
        bytes.push(byte);
    }
    String::from_utf8(bytes).unwrap_or_default()
}

/// Read a null-terminated UTF-8 string from a byte slice starting at `offset`.
/// Returns the decoded string and the offset immediately after the null terminator.
pub(crate) fn null_terminated_utf8(data: &[u8], offset: usize) -> (String, usize) {
    if offset > data.len() {
        return (String::default(), 0);
    }

    let end = data[offset..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| p + offset)
        .unwrap_or(data.len());
    let s = String::from_utf8(data[offset..end].to_vec()).unwrap_or_default();
    (s, end + 1)
}

/// Start-of-macro marker in a SeString byte stream.
const SESTRING_START: u8 = 0x02;
/// End-of-macro marker in a SeString byte stream.
const SESTRING_END: u8 = 0x03;
/// The `NewLine` macro, the only presentational macro that carries text of its own.
const SESTRING_MACRO_NEWLINE: u8 = 0x10;
/// The `If` macro: `<condition> <then> <else>`.
const SESTRING_MACRO_IF: u8 = 0x08;
/// The `Switch` macro: `<condition> <case 1> <case 2> ...`.
const SESTRING_MACRO_SWITCH: u8 = 0x09;

/// Decodes a SeString packed integer starting at `data[*pos]`, advancing `pos` past it.
///
/// Literal values are biased by one (a byte of `0x01` means zero) so that an encoded
/// integer never contains a `0x00` byte, which would terminate the string early.
/// `0xF0..=0xFE` introduce a multi-byte form: the low nibble plus one is a four-bit
/// mask selecting which of the big-endian bytes of a `u32` follow.
///
/// Returns [`None`] if the encoding is malformed or truncated.
fn read_sestring_packed_int(data: &[u8], pos: &mut usize) -> Option<u32> {
    let marker = *data.get(*pos)?;
    *pos += 1;

    match marker {
        0x01..=0xCF => Some(marker as u32 - 1),
        0xF0..=0xFE => {
            let mask = marker - 0xF0 + 1;
            let mut value = 0u32;
            for shift in [24u32, 16, 8, 0] {
                if mask & (1 << (shift / 8)) != 0 {
                    value |= (*data.get(*pos)? as u32) << shift;
                    *pos += 1;
                }
            }
            Some(value)
        }
        // 0x00 is reserved, and 0xD0..=0xEF are non-integer expressions which can
        // never appear where an integer is expected.
        _ => None,
    }
}

/// A single SeString expression, as found inside a macro body.
enum SeStringExpression {
    /// A literal integer.
    Integer(u32),
    /// A nested SeString, which may itself contain macros.
    Text(Vec<u8>),
    /// An expression whose value depends on runtime state we do not have (a player
    /// parameter, a comparison, the current time, ...).
    Unresolvable,
}

/// Decodes a single SeString expression starting at `data[*pos]`, advancing `pos` past it.
///
/// Returns [`None`] if the expression is malformed, truncated, or of a type we do not
/// know how to skip — never a silent best-effort guess, so that callers can reject the
/// whole string rather than emit garbage.
fn read_sestring_expression(data: &[u8], pos: &mut usize) -> Option<SeStringExpression> {
    let marker = *data.get(*pos)?;

    match marker {
        // Integer literals, in both the biased single-byte and the multi-byte form.
        0x01..=0xCF | 0xF0..=0xFE => {
            read_sestring_packed_int(data, pos).map(SeStringExpression::Integer)
        }
        // Nullary expressions (current time, and friends). No operands follow.
        0xD0..=0xDF => {
            *pos += 1;
            Some(SeStringExpression::Unresolvable)
        }
        // Binary comparisons: >=, >, <=, <, ==, !=. Two operands follow.
        0xE0..=0xE5 => {
            *pos += 1;
            read_sestring_expression(data, pos)?;
            read_sestring_expression(data, pos)?;
            Some(SeStringExpression::Unresolvable)
        }
        // Parameter lookups (integer / player / string / object). One operand follows.
        0xE8..=0xEB => {
            *pos += 1;
            read_sestring_expression(data, pos)?;
            Some(SeStringExpression::Unresolvable)
        }
        // A length-prefixed nested SeString.
        0xFF => {
            *pos += 1;
            let len = read_sestring_packed_int(data, pos)? as usize;
            let end = pos.checked_add(len)?;
            let nested = data.get(*pos..end)?.to_vec();
            *pos = end;
            Some(SeStringExpression::Text(nested))
        }
        _ => None,
    }
}

/// Renders an expression to its text bytes, under the always-true policy documented on
/// [`strip_sestring_macros`].
///
/// An [`SeStringExpression::Unresolvable`] value contributes nothing. It cannot be
/// guessed at, and emitting a placeholder would corrupt the surrounding text; leaving a
/// visible hole instead is what lets the test suite detect the case.
fn render_sestring_expression(expression: &SeStringExpression) -> Option<Vec<u8>> {
    match expression {
        SeStringExpression::Integer(value) => Some(value.to_string().into_bytes()),
        SeStringExpression::Text(nested) => strip_sestring_macros(nested),
        SeStringExpression::Unresolvable => Some(Vec::new()),
    }
}

/// Reads the expressions making up a macro body spanning `data[*pos..body_end]`.
fn read_sestring_body(
    data: &[u8],
    pos: &mut usize,
    body_end: usize,
) -> Option<Vec<SeStringExpression>> {
    let mut expressions = Vec::new();
    while *pos < body_end {
        expressions.push(read_sestring_expression(data, pos)?);
    }

    // An expression must not run past the end of the body it lives in.
    (*pos == body_end).then_some(expressions)
}

/// Reduces a SeString to its visible text.
///
/// A macro chunk is `0x02 <kind> <length> <length bytes of body> 0x03`, where `length`
/// is a packed integer (see [`read_sestring_packed_int`]) that excludes the trailing
/// `0x03`. Formatting macros (colours, emphasis, ...) are dropped, `NewLine` becomes a
/// `\n`, and the conditional macros are evaluated.
///
/// # Conditional policy
///
/// `If` and `Switch` bodies branch on runtime state — the player's job, level, gender,
/// and so on — which is not available offline. **Every condition is evaluated as true**,
/// so `If` yields its then-branch and `Switch` its first case.
///
/// This is a policy for offline data tooling, not a game-accurate evaluator. In practice
/// game data guards its highest-tier numbers behind these conditionals (`If(level >= 94,
/// 160, 150)`), so taking the true branch throughout is equivalent to viewing the sheet
/// as a **max-level character of the matching job** — which is the value such tooling
/// wants. Do not use it to render text for a specific character.
///
/// Returns [`None`] if `data` is not a well-formed SeString.
fn strip_sestring_macros(data: &[u8]) -> Option<Vec<u8>> {
    let mut text = Vec::with_capacity(data.len());
    let mut pos = 0usize;

    while pos < data.len() {
        let byte = data[pos];
        if byte != SESTRING_START {
            // A bare end marker outside of a macro means we lost track of the stream.
            if byte == SESTRING_END {
                return None;
            }

            text.push(byte);
            pos += 1;
            continue;
        }

        pos += 1;
        let kind = *data.get(pos)?;
        pos += 1;

        let body_len = read_sestring_packed_int(data, &mut pos)? as usize;
        let body_end = pos.checked_add(body_len)?;
        if *data.get(body_end)? != SESTRING_END {
            return None;
        }

        match kind {
            SESTRING_MACRO_NEWLINE => text.push(b'\n'),
            // The condition is expression 0; taking it as true selects expression 1,
            // which is the then-branch of an `If` and the first case of a `Switch`.
            SESTRING_MACRO_IF | SESTRING_MACRO_SWITCH => {
                let expressions = read_sestring_body(data, &mut pos, body_end)?;
                let taken = expressions.get(1)?;
                text.extend_from_slice(&render_sestring_expression(taken)?);
            }
            // Every other macro is presentational, and contributes no text.
            _ => {}
        }

        pos = body_end + 1;
    }

    Some(text)
}

/// Decodes a SeString into its literal text, discarding every macro chunk.
///
/// Returns an empty string if the byte stream is not a well-formed SeString, matching
/// how the rest of this module treats undecodable data.
pub(crate) fn sestring_to_text(data: &[u8]) -> String {
    strip_sestring_macros(data)
        .map(|text| String::from_utf8_lossy(&text).into_owned())
        .unwrap_or_default()
}

/// Reads a null-terminated SeString from a reader at its current position, returning
/// its literal text with all macro chunks stripped.
pub(crate) fn read_null_terminated_sestring<R: Read + Seek>(reader: &mut R) -> String {
    let mut bytes = Vec::new();
    while let Ok(byte) = u8::read_ne(reader)
        && byte != 0
    {
        bytes.push(byte);
    }
    sestring_to_text(&bytes)
}

pub(crate) fn read_string(byte_stream: Vec<u8>) -> String {
    let str = String::from_utf8(byte_stream).unwrap_or_default();
    str.trim_matches(char::from(0)).to_string() // trim \0 from the end of strings
}

pub(crate) fn write_string(str: &String) -> Vec<u8> {
    let c_string = CString::new(&**str).unwrap_or_default();
    c_string.as_bytes_with_nul().to_vec()
}

pub(crate) fn get_string_len(str: &String) -> usize {
    let c_string = CString::new(&**str).unwrap();
    c_string.count_bytes() + 1 // for the nul terminator
}

#[binrw::parser(reader)]
pub(crate) fn strings_parser(
    base_offset: u64,
    strings_offset: &Vec<u16>,
) -> BinResult<Vec<String>> {
    let mut strings: Vec<String> = vec![];

    for offset in strings_offset {
        reader.seek(SeekFrom::Start(base_offset + *offset as u64))?;
        strings.push(read_null_terminated_utf8(reader));
    }

    Ok(strings)
}

#[binrw::parser(reader)]
pub(crate) fn read_string_until_null() -> BinResult<String> {
    Ok(read_null_terminated_utf8(reader))
}

fn read_half1(data: [u16; 1]) -> Half1 {
    Half1 {
        value: f16::from_bits(data[0]),
    }
}

#[binread]
#[derive(Debug, Default, Clone, Copy)]
#[br(map = read_half1)]
pub(crate) struct Half1 {
    pub value: f16,
}

fn read_half2(data: [u16; 2]) -> Half2 {
    Half2 {
        x: f16::from_bits(data[0]),
        y: f16::from_bits(data[1]),
    }
}

#[binread]
#[derive(Debug, Default, Clone, Copy)]
#[br(map = read_half2)]
pub(crate) struct Half2 {
    pub x: f16,
    pub y: f16,
}

fn read_half3(data: [u16; 3]) -> Half3 {
    Half3 {
        r: f16::from_bits(data[0]),
        g: f16::from_bits(data[1]),
        b: f16::from_bits(data[2]),
    }
}

#[binread]
#[derive(Debug, Default, Clone, Copy)]
#[br(map = read_half3)]
pub(crate) struct Half3 {
    pub r: f16,
    pub g: f16,
    pub b: f16,
}

impl From<Half3> for [f32; 3] {
    fn from(val: Half3) -> Self {
        [
            val.r.to_f32_const(),
            val.g.to_f32_const(),
            val.b.to_f32_const(),
        ]
    }
}

/// Reads a 4 byte string.
#[binrw::parser(reader, endian)]
pub(crate) fn read_short_identifier() -> BinResult<String> {
    let bytes = reader.read_type_args::<[u8; 4]>(endian, ())?.to_vec();

    Ok(String::from_utf8(bytes)
        .map_err(|orig_err| binrw::Error::Custom {
            pos: 0,
            err: Box::new(orig_err),
        })?
        .trim_matches(char::from(0))
        .to_string())
}

/// Writes a 4 byte string.
#[binrw::writer(writer)]
pub fn write_short_identifier(identifier: &String) -> BinResult<()> {
    let mut bytes = identifier.as_bytes().to_vec();
    bytes.resize(4, 0); // Pad to 4 bytes
    writer.write_all(&bytes)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: [u8; 2] = [0u8, 1u8];

    // TODO: add tests for u16

    #[test]
    fn read_bool_u8() {
        assert!(!read_bool_from::<u8>(DATA[0]));
        assert!(read_bool_from::<u8>(DATA[1]));
    }

    #[test]
    fn write_bool_u8() {
        assert_eq!(write_bool_as::<u8>(&false), DATA[0]);
        assert_eq!(write_bool_as::<u8>(&true), DATA[1]);
    }

    // "FOO\0"
    const STRING_DATA: [u8; 4] = [0x46u8, 0x4Fu8, 0x4Fu8, 0x0u8];

    #[test]
    fn read_string() {
        // The nul terminator is supposed to be removed
        assert_eq!(
            crate::common_file_operations::read_string(STRING_DATA.to_vec()),
            "FOO".to_string()
        );
    }

    #[test]
    fn write_string() {
        // Supposed to include the nul terminator
        assert_eq!(
            crate::common_file_operations::write_string(&"FOO".to_string()),
            STRING_DATA.to_vec()
        );
    }

    #[test]
    fn get_string_len() {
        // Supposed to include the nul terminator
        assert_eq!(
            crate::common_file_operations::get_string_len(&"FOO".to_string()),
            4
        );
    }

    #[test]
    fn read_null_terminated_utf8_ascii() {
        let data = b"hello\0rest";
        let mut cursor = std::io::Cursor::new(&data[..]);
        assert_eq!(read_null_terminated_utf8(&mut cursor), "hello");
        // cursor should be positioned right after the null byte
        assert_eq!(cursor.position(), 6);
    }

    #[test]
    fn read_null_terminated_utf8_chinese() {
        // "你好" in UTF-8: [0xE4,0xBD,0xA0, 0xE5,0xA5,0xBD] + null
        let data = b"\xe4\xbd\xa0\xe5\xa5\xbd\0";
        let mut cursor = std::io::Cursor::new(&data[..]);
        assert_eq!(read_null_terminated_utf8(&mut cursor), "你好");
    }

    #[test]
    fn read_null_terminated_utf8_empty() {
        let data = b"\0trailing";
        let mut cursor = std::io::Cursor::new(&data[..]);
        assert_eq!(read_null_terminated_utf8(&mut cursor), "");
    }

    #[test]
    fn read_null_terminated_utf8_invalid_fallback() {
        // Invalid UTF-8 sequence: 0xFF is never valid in UTF-8
        let data: &[u8] = &[0xFF, 0xFE, 0x00];
        let mut cursor = std::io::Cursor::new(data);
        assert_eq!(read_null_terminated_utf8(&mut cursor), "");
    }

    #[test]
    fn null_terminated_utf8_ascii() {
        let data = b"foo\0bar\0";
        let (s, next) = null_terminated_utf8(data, 0);
        assert_eq!(s, "foo");
        assert_eq!(next, 4);
        let (s2, next2) = null_terminated_utf8(data, next);
        assert_eq!(s2, "bar");
        assert_eq!(next2, 8);
    }

    #[test]
    fn null_terminated_utf8_chinese() {
        // "装备" in UTF-8: [0xE8,0xA3,0x85, 0xE5,0xA4,0x87] + null
        let data = b"\xe8\xa3\x85\xe5\xa4\x87\0";
        let (s, _) = null_terminated_utf8(data, 0);
        assert_eq!(s, "装备");
    }

    #[test]
    fn null_terminated_utf8_at_offset() {
        let data = b"\0hello\0world\0";
        let (s, next) = null_terminated_utf8(data, 1);
        assert_eq!(s, "hello");
        assert_eq!(next, 7);
        let (s2, _) = null_terminated_utf8(data, next);
        assert_eq!(s2, "world");
    }

    #[test]
    fn null_terminated_utf8_empty_at_offset() {
        let data = b"a\0\0b\0";
        let (s, next) = null_terminated_utf8(data, 2);
        assert_eq!(s, "");
        assert_eq!(next, 3);
    }

    #[test]
    fn sestring_packed_int_literal() {
        // Literals are biased by one, so 0x01 is zero.
        let mut pos = 0;
        assert_eq!(read_sestring_packed_int(&[0x01], &mut pos), Some(0));
        assert_eq!(pos, 1);

        let mut pos = 0;
        assert_eq!(read_sestring_packed_int(&[0x04], &mut pos), Some(3));
        assert_eq!(pos, 1);

        let mut pos = 0;
        assert_eq!(read_sestring_packed_int(&[0xCF], &mut pos), Some(0xCE));
        assert_eq!(pos, 1);
    }

    #[test]
    fn sestring_packed_int_multi_byte() {
        // 0xF0: mask 0b0001, one byte at shift 0.
        let mut pos = 0;
        assert_eq!(
            read_sestring_packed_int(&[0xF0, 0xAB], &mut pos),
            Some(0xAB)
        );
        assert_eq!(pos, 2);

        // 0xF2: mask 0b0011, two bytes, big endian.
        let mut pos = 0;
        assert_eq!(
            read_sestring_packed_int(&[0xF2, 0x01, 0xF8], &mut pos),
            Some(0x01F8)
        );
        assert_eq!(pos, 3);

        // 0xF1: mask 0b0010, one byte at shift 8.
        let mut pos = 0;
        assert_eq!(
            read_sestring_packed_int(&[0xF1, 0x07], &mut pos),
            Some(0x0700)
        );
        assert_eq!(pos, 2);

        // 0xFE: mask 0b1111, all four bytes.
        let mut pos = 0;
        assert_eq!(
            read_sestring_packed_int(&[0xFE, 0xDE, 0xAD, 0xBE, 0xEF], &mut pos),
            Some(0xDEADBEEF)
        );
        assert_eq!(pos, 5);
    }

    #[test]
    fn sestring_packed_int_invalid() {
        // 0x00 is reserved and 0xD0..=0xEF are not integers.
        assert_eq!(read_sestring_packed_int(&[0x00], &mut 0), None);
        assert_eq!(read_sestring_packed_int(&[0xD0], &mut 0), None);
        assert_eq!(read_sestring_packed_int(&[0xEF], &mut 0), None);
        assert_eq!(read_sestring_packed_int(&[0xFF], &mut 0), None);
        // Truncated multi-byte form.
        assert_eq!(read_sestring_packed_int(&[0xF2, 0x01], &mut 0), None);
        assert_eq!(read_sestring_packed_int(&[], &mut 0), None);
    }

    #[test]
    fn sestring_plain_text_passthrough() {
        assert_eq!(sestring_to_text(b"hello"), "hello");
        assert_eq!(sestring_to_text("\u{4f60}\u{597d}".as_bytes()), "你好");
        assert_eq!(sestring_to_text(b""), "");
    }

    #[test]
    fn sestring_newline_macro() {
        // 0x02 0x10 0x01 0x03 is the NewLine macro (empty body).
        let data = b"a\x02\x10\x01\x03b";
        assert_eq!(sestring_to_text(data), "a\nb");
    }

    #[test]
    fn sestring_strips_macros() {
        // Real bytes from ActionTransient[163] (Ruin III, CHS): four parameter macros
        // interleaved with the literal text.
        let mut data = Vec::new();
        data.extend_from_slice("对目标发动无属性魔法攻击　".as_bytes());
        data.extend_from_slice(&[0x02, 0x48, 0x04, 0xF2, 0x01, 0xF8, 0x03]);
        data.extend_from_slice(&[0x02, 0x49, 0x04, 0xF2, 0x01, 0xF9, 0x03]);
        data.extend_from_slice("威力：".as_bytes());
        data.extend_from_slice(&[0x02, 0x49, 0x02, 0x01, 0x03]);
        data.extend_from_slice(&[0x02, 0x48, 0x02, 0x01, 0x03]);
        data.extend_from_slice("240".as_bytes());

        assert_eq!(
            sestring_to_text(&data),
            "对目标发动无属性魔法攻击　威力：240"
        );
    }

    #[test]
    fn sestring_macro_with_multi_byte_length() {
        // A macro whose body is 0x0100 bytes long, forcing the multi-byte length form.
        let body = vec![0x41u8; 0x0100];
        let mut data = Vec::new();
        data.extend_from_slice(b"before");
        data.extend_from_slice(&[0x02, 0x28, 0xF2, 0x01, 0x00]);
        data.extend_from_slice(&body);
        data.push(0x03);
        data.extend_from_slice(b"after");

        assert_eq!(sestring_to_text(&data), "beforeafter");
    }

    #[test]
    fn sestring_malformed_is_empty() {
        // Missing end marker.
        assert_eq!(sestring_to_text(&[0x02, 0x48, 0x04, 0xF2, 0x01, 0xF8]), "");
        // Body length runs past the end of the data.
        assert_eq!(sestring_to_text(&[0x02, 0x48, 0x40, 0x03]), "");
        // A stray end marker with no matching start.
        assert_eq!(sestring_to_text(b"foo\x03bar"), "");
    }

    #[test]
    fn read_null_terminated_sestring_stops_at_null() {
        let data = b"hi\x02\x10\x01\x03there\0rest";
        let mut cursor = std::io::Cursor::new(&data[..]);
        assert_eq!(read_null_terminated_sestring(&mut cursor), "hi\nthere");
        // Positioned right after the null byte: 2 + 4 + 5 text bytes, then the null.
        assert_eq!(cursor.position(), 12);
    }

    /// Decodes a hex string into bytes, for the fixtures below.
    fn hex(text: &str) -> Vec<u8> {
        (0..text.len())
            .step_by(2)
            .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
            .collect()
    }

    /// Raw `ActionTransient.Description` bytes lifted straight out of a CHS game
    /// install, paired with the text an independent SeString decoder (EXDViewer) renders
    /// them as. Every one of these rows hides at least one number inside an `If`, so they
    /// exercise the expression evaluator rather than plain macro stripping: nested `If`s,
    /// `0xFF` string expressions, several comparison operators, and rows carrying more
    /// than one potency.
    ///
    /// The bytes are inlined so this does not need a game install to run.
    const SESTRING_FIXTURES: &[(u32, &str, &str)] = &[
        (
            9,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083FE4E94514FF2202081EE0E9495FF0DCFF16020812E4E94514FF0B020807E0E94955C99703970303FF16020812E4E94514FF0B020807E0E94955C99703970303",
            "对目标发动物理攻击　威力：220",
        ),
        (
            15,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083EE4E94514FF2102081DE0E9495FABFF16020812E4E94514FF0B020807E0E949558D6503650303FF16020812E4E94514FF0B020807E0E949558D650365030302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A02490201030248020103E58588E9948BE58991E38080024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A0249020103024802010302084CE4E94514FF29020825E0E9495FF2014AFF1C020818E4E94514FF0F02080BE0E94955F2012CF2010403F201040303FF1C020818E4E94514FF0F02080BE0E94955F2012CF2010403F201040303020852E4E94514FF4A020846E0E9493BFF3E02100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E681A2E5A48DE887AAE8BAABE9AD94E58A9BFF0103FF0103",
            "对目标发动物理攻击　威力：170\n连击条件：先锋剑　连击中威力：330\n连击成功：恢复自身魔力",
        ),
        (
            31,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083FE4E94516FF2202081EE0E9495FF0F0FF16020812E4E94516FF0B020807E0E94955C99703970303FF16020812E4E94516FF0B020807E0E94955C99703970303",
            "对目标发动物理攻击　威力：240",
        ),
        (
            37,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083EE4E94516FF2102081DE0E9495FBFFF16020812E4E94516FF0B020807E0E94955976503650303FF16020812E4E94516FF0B020807E0E9495597650365030302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A02490201030248020103E9878DE58A88E38080024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A02490201030248020103020848E4E94516FF27020823E0E9495FF20154FF1A020816E4E94516FF0E02080AE0E94955F2012CF0FA03F0FA0303FF1A020816E4E94516FF0E02080AE0E94955F2012CF0FA03F0FA0303020881E0E9491FFF79020875E4E94516FF6D020869E4E94516FF6102085DE0E94924FF5502100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E88EB7E5BE973130E782B9024804F201F403024904F201F503E585BDE9AD8202490201030248020103FF0103FF0103FF0103FF0103",
            "对目标发动物理攻击　威力：190\n连击条件：重劈　连击中威力：340\n连击成功：获得10点兽魂",
        ),
        (
            42,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083FE4E94516FF2202081EE0E9495FF0DCFF16020812E4E94516FF0B020807E0E94955A16503650303FF16020812E4E94516FF0B020807E0E94955A1650365030302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A02490201030248020103E587B6E6AE8BE8A382E38080024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A0249020103024802010302084CE4E94516FF29020825E0E9495FF201F4FF1C020818E4E94516FF0F02080BE0E94955F201B8F2017C03F2017C0303FF1C020818E4E94516FF0F02080BE0E94955F201B8F2017C03F2017C030302100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E681A2E5A48DE887AAE8BAABE4BD93E58A9BE38080024804F201F803024904F201F903E681A2E5A48DE58A9BEFBC9A02490201030248020103323530020869E4E94516FF6102085DE0E94924FF5502100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E88EB7E5BE973230E782B9024804F201F403024904F201F503E585BDE9AD8202490201030248020103FF0103FF0103",
            "对目标发动物理攻击　威力：220\n连击条件：凶残裂　连击中威力：500\n连击成功：恢复自身体力　恢复力：250\n连击成功：获得20点兽魂",
        ),
        (
            45,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302083FE4E94516FF2202081EE0E9495FF0DCFF16020812E4E94516FF0B020807E0E94955A16503650303FF16020812E4E94516FF0B020807E0E94955A1650365030302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A02490201030248020103E587B6E6AE8BE8A382E38080024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A0249020103024802010302084CE4E94516FF29020825E0E9495FF201F4FF1C020818E4E94516FF0F02080BE0E94955F201B8F2017C03F2017C0303FF1C020818E4E94516FF0F02080BE0E94955F201B8F2017C03F2017C030302100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103024804F201F403024904F201F503E68898E59CBAE9A38EE69AB40249020103024802010302100103024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E68898E59CBAE9A38EE69AB4E69588E69E9CEFBC9A02490201030248020103E887AAE8BAABE58F91E58AA8E694BBE587BBE980A0E68890E79A84E4BCA4E5AEB3E68F90E9AB9831302502100103E88BA5E887AAE8BAABE5B7B2E7BB8FE99984E58AA0024804F201F403024904F201F503E68898E59CBAE9A38EE69AB402490201030248020103E78AB6E68081EFBC8CE58899E68C81E7BBADE697B6E997B4E5BBB6E995BF3330E7A79202100103E69C80E5A49AE58FAFE5BBB6E995BFE887B33630E7A792020869E4E94516FF6102085DE0E94924FF5502100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E88EB7E5BE973130E782B9024804F201F403024904F201F503E585BDE9AD8202490201030248020103FF0103FF0103",
            "对目标发动物理攻击　威力：220\n连击条件：凶残裂　连击中威力：500\n连击成功：战场风暴\n持续时间：30秒\n战场风暴效果：自身发动攻击造成的伤害提高10%\n若自身已经附加战场风暴状态，则持续时间延长30秒\n最多可延长至60秒\n连击成功：获得10点兽魂",
        ),
        (
            53,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020813E4E94515FF0C020808E0E94955F0DCB503B503021001030208CBE0E94933FFC30208BFE4E94503FF56024804F201F803024904F201F903E9AD94E78CBFE58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201A4F2017C03F2017C0302100103FF6202085EE4E94515FF56024804F201F803024904F201F903E9AD94E78CBFE58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201A4F2017C03F2017C0302100103FF010303FF0103024804F201F803024904F201F903E2809CE9AD94E78CBFE8BAABE5BDA2E2809DE4B8ADE8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103E694BBE587BBE5BF85E5AE9AE69AB4E587BB02100103E58F97E69AB4E587BBE58F91E58AA8E78E87E68F90E9AB98E69588E69E9CE5BDB1E5938DE697B6EFBC8CE694BBE587BBE980A0E68890E79A84E4BCA4E5AEB3E68F90E9AB9802100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E79B97E9BE99E8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A792",
            "对目标发动物理攻击　威力：220\n魔猿功力状态中威力：420\n“魔猿身形”中追加效果：攻击必定暴击\n受暴击发动率提高效果影响时，攻击造成的伤害提高\n追加效果：盗龙身形　持续时间：30秒",
        ),
        (
            54,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F2012CF2010403F2010403021001030208CBE0E94913FFC30208BFE4E94503FF56024804F201F803024904F201F903E79B97E9BE99E58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201F4F201CC03F201CC0302100103FF6202085EE4E94515FF56024804F201F803024904F201F903E79B97E9BE99E58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201F4F201CC03F201CC0302100103FF010303FF0103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E78C9BE8B1B9E8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E58F91E58AA8E69DA1E4BBB6EFBC9A02490201030248020103024804F201F403024904F201F503E79B97E9BE99E8BAABE5BDA202490201030248020103E78AB6E68081E4B8AD",
            "对目标发动物理攻击　威力：300\n盗龙功力状态中威力：500\n追加效果：猛豹身形　持续时间：30秒\n发动条件：盗龙身形状态中",
        ),
        (
            56,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020816E4E94515FF0E02080AE0E94955F2010EF0E603F0E603021001030208CBE0E9491FFFC30208BFE4E94503FF56024804F201F803024904F201F903E78C9BE8B1B9E58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201A4F2017C03F2017C0302100103FF6202085EE4E94515FF56024804F201F803024904F201F903E78C9BE8B1B9E58A9FE58A9BE78AB6E68081E4B8ADE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201A4F2017C03F2017C0302100103FF010303FF0103024804F201F803024904F201F903E4BEA7E99DA2E694BBE587BBE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F2014AF2012203F2012203021001030208F0E4E0E9491FFFF0DB0208F0D6E4E94503FF62024804F201F803024904F201F903E78C9BE8B1B9E58A9FE58A9BE78AB6E68081E4B8ADE4BEA7E99DA2E694BBE587BBE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201E0F201B803F201B80302100103FF6E02086AE4E94515FF62024804F201F803024904F201F903E78C9BE8B1B9E58A9FE58A9BE78AB6E68081E4B8ADE4BEA7E99DA2E694BBE587BBE5A881E58A9BEFBC9A02490201030248020103020818E4E94515FF0F02080BE0E94955F201E0F201B803F201B80302100103FF010303FF0103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E9AD94E78CBFE8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E58F91E58AA8E69DA1E4BBB6EFBC9A02490201030248020103024804F201F403024904F201F503E78C9BE8B1B9E8BAABE5BDA202490201030248020103E78AB6E68081E4B8AD",
            "对目标发动物理攻击　威力：270\n猛豹功力状态中威力：420\n侧面攻击威力：330\n猛豹功力状态中侧面攻击威力：480\n追加效果：魔猿身形　持续时间：30秒\n发动条件：猛豹身形状态中",
        ),
        (
            61,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302084CE4E94515FF29020825E0E9495FF201A4FF1C020818E4E94515FF0F02080BE0E94955F2017CF2015403F201540303FF1C020818E4E94515FF0F02080BE0E94955F2017CF2015403F20154030302100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E79B97E9BE99E58A9FE58A9B0249020103024802010302100103024804F201F803024904F201F903E79B97E9BE99E58A9FE58A9BE69588E69E9CEFBC9A0249020103024802010302082DE4E94515FF1F02081BE0E9495DFF0DE9BE99E9A29AE6ADA3E68BB3FF07E6ADA3E68BB303FF07E6ADA3E68BB303E79A84E5A881E58A9BE68F90E58D8732303002100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E78C9BE8B1B9E8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E58F91E58AA8E69DA1E4BBB6EFBC9A02490201030248020103024804F201F403024904F201F503E79B97E9BE99E8BAABE5BDA202490201030248020103E78AB6E68081E4B8AD",
            "对目标发动物理攻击　威力：420\n追加效果：盗龙功力\n盗龙功力效果：龙颚正拳的威力提升200\n追加效果：猛豹身形　持续时间：30秒\n发动条件：盗龙身形状态中",
        ),
        (
            66,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A0249020103024802010302084CE4E94515FF29020825E0E9495FF20168FF1C020818E4E94515FF0F02080BE0E94955F20140F2011803F201180303FF1C020818E4E94515FF0F02080BE0E94955F20140F2011803F20118030302100103024804F201F803024904F201F903E8838CE99DA2E694BBE587BBE5A881E58A9BEFBC9A0249020103024802010302084CE4E94515FF29020825E0E9495FF201A4FF1C020818E4E94515FF0F02080BE0E94955F2017CF2015403F201540303FF1C020818E4E94515FF0F02080BE0E94955F2017CF2015403F20154030302100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A0249020103024802010332E6A1A3024804F201F403024904F201F503E78C9BE8B1B9E58A9FE58A9B0249020103024802010302100103024804F201F803024904F201F903E78C9BE8B1B9E58A9FE58A9BE69588E69E9CEFBC9A0249020103024802010302082DE4E94515FF1F02081BE0E9495DFF0DE8B1B9E8A2ADE5B4A9E68BB3FF07E5B4A9E68BB303FF07E5B4A9E68BB303E79A84E5A881E58A9BE68F90E58D8731353002100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E9AD94E78CBFE8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E58F91E58AA8E69DA1E4BBB6EFBC9A02490201030248020103024804F201F403024904F201F503E78C9BE8B1B9E8BAABE5BDA202490201030248020103E78AB6E68081E4B8AD",
            "对目标发动物理攻击　威力：360\n背面攻击威力：420\n追加效果：2档猛豹功力\n猛豹功力效果：豹袭崩拳的威力提升150\n追加效果：魔猿身形　持续时间：30秒\n发动条件：猛豹身形状态中",
        ),
        (
            74,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020848E4E94515FF27020823E0E9495FF20140FF1A020816E4E94515FF0E02080AE0E94955F20118F0F003F0F00303FF1A020816E4E94515FF0E02080AE0E94955F20118F0F003F0F0030302100103024804F201F803024904F201F903E9AD94E78CBFE8BAABE5BDA2E78AB6E68081E4B8ADE8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E9AD94E78CBFE58A9FE58A9B0249020103024802010302100103024804F201F803024904F201F903E9AD94E78CBFE58A9FE58A9BE69588E69E9CEFBC9A0249020103024802010302082DE4E94515FF1F02081BE0E9495DFF0DE78CBFE8889EE8BF9EE587BBFF07E8BF9EE587BB03FF07E8BF9EE587BB03E79A84E5A881E58A9BE68F90E58D8732303002100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E79B97E9BE99E8BAABE5BDA202490201030248020103E38080024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A792",
            "对目标发动物理攻击　威力：320\n魔猿身形状态中追加效果：魔猿功力\n魔猿功力效果：猿舞连击的威力提升200\n追加效果：盗龙身形　持续时间：30秒",
        ),
        (
            75,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020813E4E94517FF0C020808E0E9494DF0E6AB03AB03",
            "对目标发动物理攻击　威力：230",
        ),
        (
            78,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020812E4E94517FF0B020807E0E9494D836503650302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A0249020103024802010302083FE4E94517FF2E02082AE0E9494DFF19E7B2BEE58786E588BAE68896E9BE99E79CBCE99BB7E794B5FF0AE7B2BEE58786E588BA03FF0AE7B2BEE58786E588BA0302100103024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A0249020103024802010302490201030248020103020816E4E94517FF0E02080AE0E9494DF20118F0FA03F0FA03",
            "对目标发动物理攻击　威力：130\n连击条件：精准刺或龙眼雷电\n连击中威力：280",
        ),
        (
            87,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020812E4E94517FF0B020807E0E9494D8D6503650302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A0249020103024802010302083FE4E94517FF2E02082AE0E9494DFF19E7B2BEE58786E588BAE68896E9BE99E79CBCE99BB7E794B5FF0AE7B2BEE58786E588BA03FF0AE7B2BEE58786E588BA0302100103024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A0249020103024802010302490201030248020103020815E4E94517FF0D020809E0E9494DF0FAF0D203F0D20302100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103024804F201F403024904F201F503E9BE99E69EAA0249020103024802010302100103024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033330E7A79202100103024804F201F803024904F201F903E9BE99E69EAAE69588E69E9CEFBC9A02490201030248020103E887AAE8BAABE58F91E58AA8E694BBE587BBE980A0E68890E79A84E4BCA4E5AEB3E68F90E9AB98313025",
            "对目标发动物理攻击　威力：140\n连击条件：精准刺或龙眼雷电\n连击中威力：250\n连击成功：龙枪\n持续时间：30秒\n龙枪效果：自身发动攻击造成的伤害提高10%",
        ),
        (
            90,
            "E5AFB9E79BAEE6A087E58F91E58AA8E8BF9CE7A88BE789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020812E4E94517FF0B020807E0E9494DC99703970302086BE4E94517FF6302085FE0E94924FF5702100103024804F201F803024904F201F903E8B4AFE7A9BFE5B096E69588E69E9CE68F90E9AB98E4B8ADE5A881E58A9BEFBC9A02490201030248020103020816E4E94517FF0E02080AE0E9494DF2015EF0FA03F0FA03FF0103FF0103",
            "对目标发动远程物理攻击　威力：200\n贯穿尖效果提高中威力：350",
        ),
        (
            92,
            "E8B7B3E8B5B7E68EA5E8BF91E79BAEE6A087E5B9B6E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020816E4E94517FF0E02080AE0E94937F20140F0FA03F0FA0302100103E694BBE587BBE4B98BE5908EE59B9EE588B0E58E9FE4BD8D020897E0E94945FF8F02088BE4E94517FF8302100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103024804F201F403024904F201F503E5B9BBE8B1A1E586B2E9A284E5A4870249020103024802010302100103024804F201F803024904F201F903E68C81E7BBADE697B6E997B4EFBC9A024902010302480201033135E7A792FF0103FF0103",
            "跳起接近目标并发动物理攻击　威力：320\n攻击之后回到原位\n追加效果：幻象冲预备\n持续时间：15秒",
        ),
        (
            95,
            "E8B7B3E8B5B7E68EA5E8BF91E79BAEE6A087E5B9B6E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020813E4E94517FF0C020808E0E94937F0FABF03BF0302100103020841E4E94517FF39020835E0E94955FF2D024804F201F803024904F201F903E7A7AFE89384E6ACA1E695B0EFBC9A024902010302480201033202100103FF0103FF0103E6ADA2E6ADA5E78AB6E68081E4B88BE697A0E6B395E58F91E58AA8",
            "跳起接近目标并发动物理攻击　威力：250\n积蓄次数：2\n止步状态下无法发动",
        ),
        (
            2240,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020842E4E9451FFF24020820E0E9495FF2012CFF17020813E4E9451FFF0C020808E0E94955F0DCB503B50303FF17020813E4E9451FFF0C020808E0E94955F0DCB503B50303020868E4E9451FFF6002085CE0E9493FFF5402100103024804F201F803024904F201F903E8BFBDE58AA0E69588E69E9CEFBC9A02490201030248020103E88EB7E5BE9735E782B9024804F201F403024904F201F503E5BF8DE6B09402490201030248020103FF0103FF0103",
            "对目标发动物理攻击　威力：300\n追加效果：获得5点忍气",
        ),
        (
            2242,
            "E5AFB9E79BAEE6A087E58F91E58AA8E789A9E79086E694BBE587BBE38080024804F201F803024904F201F903E5A881E58A9BEFBC9A02490201030248020103020897E4E9451FFF4E02084AE0E9495FF0F0FF4202083EE4E9451FFF2102081DE0E94955A1FF16020812E4E9451FFF0B020807E0E9494B796503650303FF16020812E4E9451FFF0B020807E0E9494B79650365030303FF4202083EE4E9451FFF2102081DE0E94955A1FF16020812E4E9451FFF0B020807E0E9494B796503650303FF16020812E4E9451FFF0B020807E0E9494B7965036503030302100103024804F201F803024904F201F903E8BF9EE587BBE69DA1E4BBB6EFBC9A02490201030248020103E58F8CE58883E6978BE38080024804F201F803024904F201F903E8BF9EE587BBE4B8ADE5A881E58A9BEFBC9A024902010302480201030208B4E4E9451FFF5D020859E0E9495FF20190FF5002084CE4E9451FFF29020825E0E94955F20140FF1C020818E4E9451FFF0F02080BE0E9494BF20118F2010403F201040303FF1C020818E4E9451FFF0F02080BE0E9494BF20118F2010403F20104030303FF5002084CE4E9451FFF29020825E0E94955F20140FF1C020818E4E9451FFF0F02080BE0E9494BF20118F2010403F201040303FF1C020818E4E9451FFF0F02080BE0E9494BF20118F2010403F20104030303020868E4E9451FFF6002085CE0E9493FFF5402100103024804F201F803024904F201F903E8BF9EE587BBE68890E58A9FEFBC9A02490201030248020103E88EB7E5BE9735E782B9024804F201F403024904F201F503E5BF8DE6B09402490201030248020103FF0103FF0103",
            "对目标发动物理攻击　威力：240\n连击条件：双刃旋　连击中威力：400\n连击成功：获得5点忍气",
        ),
    ];

    #[test]
    fn sestring_matches_reference_decoder() {
        for (id, bytes, expected) in SESTRING_FIXTURES {
            assert_eq!(
                &sestring_to_text(&hex(bytes)),
                expected,
                "ActionTransient[{id}] does not match the reference decoder"
            );
        }
    }

    #[test]
    fn sestring_fixtures_cover_the_evaluator() {
        // Guard against the fixtures silently degrading into plain-text cases: each one
        // must actually contain a conditional macro, and there must be enough of them.
        assert!(SESTRING_FIXTURES.len() >= 15);

        for (id, bytes, _) in SESTRING_FIXTURES {
            let raw = hex(bytes);
            assert!(
                raw.windows(2).any(|pair| pair[0] == SESTRING_START
                    && (pair[1] == SESTRING_MACRO_IF || pair[1] == SESTRING_MACRO_SWITCH)),
                "fixture {id} has no conditional macro, it does not test the evaluator"
            );
        }
    }
}
