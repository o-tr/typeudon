//! The text a String heap initializer is held in while the heap is a list of Rust `String`s,
//! which cannot hold a lone surrogate.
//!
//! Text that does not start with NUL stands for itself. Text that does is prefixed, `r` for
//! ordinary text and `w` for the hex code units of a string with a lone surrogate, so no string a
//! program can write is read as code units. The compiler decodes it where the heap becomes the
//! artifact.

use std::fmt::Write as _;

const ESCAPE: char = '\0';

/// Ordinary text in initializer form.
pub fn escape_text(text: String) -> String {
    if text.starts_with(ESCAPE) {
        format!("{ESCAPE}r{text}")
    } else {
        text
    }
}

/// The code units of a string in initializer form, whether or not they are valid UTF-16.
pub fn from_units(units: &[u16]) -> String {
    let mut text = String::with_capacity(2 + 4 * units.len());
    text.push(ESCAPE);
    text.push('w');
    for unit in units {
        write!(text, "{unit:04x}").expect("writing to a string succeeds");
    }
    text
}

/// The initializer form of a string: its text, escaped when it starts with NUL, or its code units
/// when it holds a lone surrogate.
pub fn of_units(units: &[u16]) -> String {
    let mut text = String::with_capacity(len_of_units(units));
    push_units(&mut text, units);
    text
}

/// Appends [`of_units`] to `out`, which is how a caller that accounts for its allocations builds it.
pub fn push_units(out: &mut String, units: &[u16]) {
    if char::decode_utf16(units.iter().copied()).any(|ch| ch.is_err()) {
        out.push(ESCAPE);
        out.push('w');
        for unit in units {
            write!(out, "{unit:04x}").expect("writing to a string succeeds");
        }
        return;
    }
    if units.first() == Some(&0) {
        out.push(ESCAPE);
        out.push('r');
    }
    out.extend(char::decode_utf16(units.iter().copied()).map(|ch| ch.expect("checked UTF-16")));
}

/// The byte length of [`of_units`], without building it.
pub fn len_of_units(units: &[u16]) -> usize {
    let mut bytes = 0usize;
    for ch in char::decode_utf16(units.iter().copied()) {
        match ch {
            Ok(ch) => bytes = bytes.saturating_add(ch.len_utf8()),
            Err(_) => return 2usize.saturating_add(units.len().saturating_mul(4)),
        }
    }
    if units.first() == Some(&0) {
        bytes = bytes.saturating_add(2);
    }
    bytes
}

/// The text and, for a string with a lone surrogate, its code units.
pub fn decode(text: String) -> (String, Option<Vec<u16>>) {
    let Some(rest) = text.strip_prefix(ESCAPE) else {
        return (text, None);
    };
    if let Some(plain) = rest.strip_prefix('r') {
        return (plain.to_owned(), None);
    }
    let digits = rest
        .strip_prefix('w')
        .expect("an escaped string initializer");
    let units = digits
        .as_bytes()
        .chunks(4)
        .map(|chunk| u16::from_str_radix(std::str::from_utf8(chunk).unwrap(), 16).unwrap())
        .collect();
    (String::new(), Some(units))
}
