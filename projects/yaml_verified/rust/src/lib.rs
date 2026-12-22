//! A YAML double-quoted string writer that never changes the text.
//!
//! Drop-in for PyYAML's `Emitter.write_double_quoted`, with one change: a line is never broken between the
//! backslash that protects a leading space and that space. PyYAML does this when the indentation is at least
//! as wide as the line; the two backslashes then read back as a real backslash.
//!
//! Text is a slice of Unicode code points. Zero `unsafe`, zero dependencies.

pub mod types;

const SPACE: u32 = 0x20;
const QUOTE: u32 = 0x22;
const BACKSLASH: u32 = 0x5C;
const NEWLINE: u32 = 0x0A;

/// Whether `ch` can be written as it is.
fn is_plain(ch: u32, allow_unicode: bool) -> bool {
    if ch < 0x7F {
        ch >= SPACE && ch != QUOTE && ch != BACKSLASH
    } else if allow_unicode {
        (ch >= 0xA0 && ch <= 0xD7FF && ch != 0x2028 && ch != 0x2029) || (ch >= 0xE000 && ch <= 0xFFFD && ch != 0xFEFF)
    } else {
        false
    }
}

/// The letter that stands for `ch` after a backslash, or 0 if `ch` needs a numeric code.
fn escape_letter(ch: u32) -> u32 {
    match ch {
        0x00 => 0x30,           // \0
        0x07 => 0x61,           // \a
        0x08 => 0x62,           // \b
        0x09 => 0x74,           // \t
        0x0A => 0x6E,           // \n
        0x0B => 0x76,           // \v
        0x0C => 0x66,           // \f
        0x0D => 0x72,           // \r
        0x1B => 0x65,           // \e
        QUOTE => QUOTE,         // \"
        BACKSLASH => BACKSLASH, // \\
        0x85 => 0x4E,           // \N
        0xA0 => 0x5F,           // \_
        0x2028 => 0x4C,         // \L
        0x2029 => 0x50,         // \P
        _ => 0,
    }
}

/// Append the lowest `digits` hexadecimal digits of `code`, in upper case.
fn push_hex(mut out: Vec<u32>, code: u32, digits: u32) -> Vec<u32> {
    let mut left: u32 = digits;
    while left > 0 {
        left -= 1;
        let digit: u32 = (code >> (4 * left)) % 16;
        out.push(if digit < 10 { 0x30 + digit } else { 0x37 + digit });
    }
    out
}

/// Append the escape sequence for `ch`.
fn push_escape(mut out: Vec<u32>, ch: u32) -> Vec<u32> {
    out.push(BACKSLASH);
    let letter: u32 = escape_letter(ch);
    if letter != 0 {
        out.push(letter);
        out
    } else if ch <= 0xFF {
        out.push(0x78); // \xNN
        push_hex(out, ch, 2)
    } else if ch <= 0xFFFF {
        out.push(0x75); // \uNNNN
        push_hex(out, ch, 4)
    } else {
        out.push(0x55); // \UNNNNNNNN
        push_hex(out, ch, 8)
    }
}

/// End the line with a backslash and indent the next one. If a space comes next, protect it with another
/// backslash; otherwise the reader would take it for indentation.
fn push_line_break(mut out: Vec<u32>, indent: usize, before_space: bool) -> Vec<u32> {
    out.push(BACKSLASH);
    out.push(NEWLINE);
    let start: usize = out.len();
    out.resize(start + indent, SPACE);
    if before_space {
        out.push(BACKSLASH);
    }
    out
}

/// Write `text` as a YAML double-quoted string whose opening quote goes at `column`.
///
/// Lines longer than `width` are broken where possible; each new line starts with `indent` spaces.
/// Precondition (`spec/spec.py`): code points up to 0x10FFFF, `indent >= 1`, fewer than 2^32 characters written.
pub fn write_quoted(text: &[u32], column: usize, indent: usize, width: usize, allow_unicode: bool) -> Vec<u32> {
    let n: usize = text.len();
    let mut out: Vec<u32> = Vec::with_capacity(n + 2);
    out.push(QUOTE);
    let mut col: usize = column + 1;
    let mut after_escape: bool = false;
    // The line has just been broken and the backslash that protects `text[i]`, a space, is already written.
    let mut protected: bool = false;
    let mut i: usize = 0;
    while i < n {
        let ch: u32 = text[i];
        let inner: bool = i > 0 && n - i > 1;
        if is_plain(ch, allow_unicode) {
            // `!protected` is the fix: PyYAML may break the line here and write a second backslash.
            if inner && !protected && (ch == SPACE || after_escape) && col > width {
                let space: bool = ch == SPACE;
                out = push_line_break(out, indent, space);
                col = if space { indent + 1 } else { indent };
            }
            out.push(ch);
            col += 1;
            after_escape = false;
            protected = false;
        } else {
            let before: usize = out.len();
            out = push_escape(out, ch);
            col += out.len() - before;
            after_escape = true;
            protected = false;
            // `col - 1`: PyYAML does not count the last character of an escape.
            if inner && col - 1 > width {
                protected = text[i + 1] == SPACE;
                out = push_line_break(out, indent, protected);
                col = if protected { indent + 1 } else { indent };
            }
        }
        i += 1;
    }
    out.push(QUOTE);
    out
}
