//! Compile-time values of the pure string methods and `String.fromCharCode`.
//!
//! The evaluator follows ECMAScript on UTF-16 code units so isolated surrogates stay exact.
//! A method that throws, needs a Unicode table the target does not share, or would build an
//! unreasonably large string is no constant: the ordinary lowering runs it instead.
use super::*;
use crate::StringTransform;

/// ECMAScript WhiteSpace + LineTerminator, not the CLR default whitespace set.
/// In particular FEFF is included and 0085/180E/200B are not.
pub const TRIM_UNITS: &[u16] = &[
    0x0009, 0x000a, 0x000b, 0x000c, 0x000d, 0x0020, 0x00a0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003,
    0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000,
    0xfeff,
];

/// The largest result a compile-time fold materializes. A larger one stays at run time.
pub const FOLDED_STRING_LIMIT: usize = 1 << 24;

/// A number argument in the primitive domain the IR admits for positions and counts: a Number,
/// `null` as 0, or `undefined` as NaN. Other primitive coercions are not admitted here.
fn number_operand(value: &Constant) -> Option<f64> {
    match value {
        Constant::Number(number) => Some(*number),
        Constant::Null => Some(0.0),
        Constant::Undefined => Some(f64::NAN),
        Constant::Boolean(_) | Constant::String(_) | Constant::BigInt(_) => None,
    }
}

/// ToIntegerOrInfinity of one optional argument, with `default` for an absent or `undefined` one.
fn optional_integer(
    arguments: &[Expr],
    index: usize,
    default: f64,
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<f64> {
    let Some(argument) = arguments.get(index) else {
        return Some(default);
    };
    match operand(argument)? {
        Constant::Undefined => Some(default),
        value => number_operand(&value).map(integer_or_infinity),
    }
}

fn receiver_units(
    receiver: Option<&Expr>,
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Vec<u16>> {
    match operand(receiver?)? {
        Constant::String(units) => Some(units),
        _ => None,
    }
}

/// ToString of an argument in the primitive domain. The caller checks the arity first.
fn text_argument(
    arguments: &[Expr],
    index: usize,
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Vec<u16>> {
    Some(operand(arguments.get(index)?)?.units())
}

fn find_units(haystack: &[u16], needle: &[u16], start: usize) -> Option<usize> {
    if needle.is_empty() {
        return Some(start);
    }
    let last = haystack.len().checked_sub(needle.len())?;
    (start..=last).find(|&at| haystack[at..at + needle.len()] == *needle)
}

fn rfind_units(haystack: &[u16], needle: &[u16], start: usize) -> Option<usize> {
    if needle.is_empty() {
        return Some(start.min(haystack.len()));
    }
    let last = haystack.len().checked_sub(needle.len())?;
    (0..=start.min(last))
        .rev()
        .find(|&at| haystack[at..at + needle.len()] == *needle)
}

fn trimmed(units: &[u16], start: bool, end: bool) -> Vec<u16> {
    let is_space = |unit: &u16| TRIM_UNITS.contains(unit);
    let mut from = 0;
    let mut to = units.len();
    if start {
        while from < to && is_space(&units[from]) {
            from += 1;
        }
    }
    if end {
        while to > from && is_space(&units[to - 1]) {
            to -= 1;
        }
    }
    units[from..to].to_vec()
}

fn to_uint16(number: f64) -> u16 {
    if !number.is_finite() {
        return 0;
    }
    number.trunc().rem_euclid(65536.0) as u16
}

pub fn string_from_char_code(
    arguments: &[Expr],
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    let mut units = Vec::with_capacity(arguments.len());
    for argument in arguments {
        let number = number_operand(&operand(argument)?)?;
        units.push(to_uint16(number));
    }
    Some(Constant::String(units))
}

pub fn string_transform(
    operation: StringTransform,
    receiver: Option<&Expr>,
    arguments: &[Expr],
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    if !arguments.is_empty() {
        return None;
    }
    let units = receiver_units(receiver, operand)?;
    let units = match operation {
        StringTransform::Trim => trimmed(&units, true, true),
        StringTransform::TrimStart => trimmed(&units, true, false),
        StringTransform::TrimEnd => trimmed(&units, false, true),
        // The run-time casing lowering accepts only proven-ASCII text (the host tables do not
        // reproduce ECMAScript's Unicode mapping), so a non-ASCII constant stays unlowered.
        StringTransform::Lowercase if units.iter().all(|unit| *unit < 0x80) => units
            .into_iter()
            .map(|unit| {
                if (b'A' as u16..=b'Z' as u16).contains(&unit) {
                    unit + 0x20
                } else {
                    unit
                }
            })
            .collect(),
        StringTransform::Uppercase if units.iter().all(|unit| *unit < 0x80) => units
            .into_iter()
            .map(|unit| {
                if (b'a' as u16..=b'z' as u16).contains(&unit) {
                    unit - 0x20
                } else {
                    unit
                }
            })
            .collect(),
        StringTransform::Lowercase | StringTransform::Uppercase => return None,
    };
    Some(Constant::String(units))
}

pub fn string_to_string(
    receiver: Option<&Expr>,
    arguments: &[Expr],
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    if !arguments.is_empty() {
        return None;
    }
    match operand(receiver?)? {
        value @ Constant::String(_) => Some(value),
        Constant::Undefined
        | Constant::Null
        | Constant::Boolean(_)
        | Constant::Number(_)
        | Constant::BigInt(_) => None,
    }
}

pub fn string_slice(
    receiver: Option<&Expr>,
    arguments: &[Expr],
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    if arguments.len() > 2 {
        return None;
    }
    let units = receiver_units(receiver, operand)?;
    let length = units.len();
    let start = optional_integer(arguments, 0, 0.0, operand)?;
    let end = optional_integer(arguments, 1, length as f64, operand)?;
    let start = relative_index(start, length);
    let end = relative_index(end, length).max(start);
    Some(Constant::String(units[start..end].to_vec()))
}

pub fn string_search(
    operation: StringSearch,
    receiver: Option<&Expr>,
    arguments: &[Expr],
    operand: &mut dyn FnMut(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    use StringSearch as S;
    if matches!(operation, S::CharAt | S::CharCodeAt | S::CodePointAt) {
        let units = receiver_units(receiver, operand)?;
        let position = match operand(arguments.first()?)? {
            Constant::Number(number) => number,
            Constant::Null | Constant::Undefined => 0.0,
            Constant::Boolean(_) | Constant::String(_) | Constant::BigInt(_) => return None,
        };
        let position = integer_or_infinity(position);
        let index = (position >= 0.0 && position < units.len() as f64).then_some(position as usize);
        return Some(match operation {
            S::CharAt => Constant::String(index.into_iter().map(|at| units[at]).collect()),
            S::CharCodeAt => Constant::Number(index.map_or(f64::NAN, |at| f64::from(units[at]))),
            S::CodePointAt => {
                let Some(at) = index else {
                    return Some(Constant::Undefined);
                };
                let code = char::decode_utf16(units[at..].iter().copied())
                    .next()
                    .expect("a position inside the string")
                    .map_or_else(|error| u32::from(error.unpaired_surrogate()), u32::from);
                Constant::Number(f64::from(code))
            }
            _ => unreachable!("only the positional operations are handled here"),
        });
    }

    if operation == S::Repeat {
        let count = number_operand(&operand(arguments.first()?)?)?;
        let count = integer_or_infinity(count);
        if count < 0.0 || count.is_infinite() {
            return None;
        }
        let units = receiver_units(receiver, operand)?;
        if count == 0.0 || units.is_empty() {
            return Some(Constant::String(Vec::new()));
        }
        let total = units.len() as f64 * count;
        if !total.is_finite() || total > FOLDED_STRING_LIMIT as f64 {
            return None;
        }
        let times = count as usize;
        let mut result = Vec::with_capacity(units.len() * times);
        for _ in 0..times {
            result.extend_from_slice(&units);
        }
        return Some(Constant::String(result));
    }

    let units = receiver_units(receiver, operand)?;
    let length = units.len();
    if operation == S::Concat {
        let mut result = units;
        for argument in arguments {
            result.extend_from_slice(&operand(argument)?.units());
            if result.len() > FOLDED_STRING_LIMIT {
                return None;
            }
        }
        return Some(Constant::String(result));
    }

    if operation == S::Substring {
        let start = optional_integer(arguments, 0, 0.0, operand)?;
        let end = optional_integer(arguments, 1, length as f64, operand)?;
        let start = clamp_index(start, length);
        let end = clamp_index(end, length);
        let (from, to) = if start <= end {
            (start, end)
        } else {
            (end, start)
        };
        return Some(Constant::String(units[from..to].to_vec()));
    }
    if operation == S::Substr {
        let start = optional_integer(arguments, 0, 0.0, operand)?;
        let start = relative_index(start, length);
        let wanted = optional_integer(arguments, 1, length as f64, operand)?;
        let take = clamp_index(wanted, length).min(length - start);
        return Some(Constant::String(units[start..start + take].to_vec()));
    }

    let needle = text_argument(arguments, 0, operand)?;
    if matches!(operation, S::IndexOf | S::Includes) {
        let position = optional_integer(arguments, 1, 0.0, operand)?;
        let start = clamp_index(position, length);
        let found = find_units(&units, &needle, start);
        return Some(match operation {
            S::IndexOf => Constant::Number(found.map_or(-1.0, |at| at as f64)),
            S::Includes => Constant::Boolean(found.is_some()),
            _ => unreachable!("the searched operations are handled here"),
        });
    }
    if operation == S::StartsWith {
        let position = optional_integer(arguments, 1, 0.0, operand)?;
        let start = clamp_index(position, length);
        return Some(Constant::Boolean(units[start..].starts_with(&needle)));
    }
    if operation == S::EndsWith {
        let end = optional_integer(arguments, 1, length as f64, operand)?;
        let end = clamp_index(end, length);
        let matches = end >= needle.len() && units[end - needle.len()..end] == needle[..];
        return Some(Constant::Boolean(matches));
    }
    if operation == S::LastIndexOf {
        let position = match arguments.get(1) {
            None => None,
            Some(argument) => match operand(argument)? {
                Constant::Undefined => None,
                value => Some(number_operand(&value)?),
            },
        };
        let position = match position {
            None => length as f64,
            Some(number) if number.is_nan() => length as f64,
            Some(number) => integer_or_infinity(number),
        };
        let start = clamp_index(position, length);
        let found = rfind_units(&units, &needle, start);
        return Some(Constant::Number(found.map_or(-1.0, |at| at as f64)));
    }
    None
}
