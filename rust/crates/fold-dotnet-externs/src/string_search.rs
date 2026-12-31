//! `String.IndexOf` with ordinal comparison, the `Trim` family and the invariant
//! case mappings. The caller supplies each signature; nothing here asserts a Unity
//! ABI. Failures surface as `Err`, which stops the program.
use crate::string_members::{int32, matches, put_string, receiver, register, string};
use typeudon_fold_core::{Error, UStr, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{RegistrationError, Registry};

/// `System.StringComparison.Ordinal`. Every other member selects culture-sensitive or
/// case-insensitive rules whose behaviour is not implemented, so it is refused.
const ORDINAL: i32 = 4;

/// `String.IndexOf(String, Int32, StringComparison)` with `Ordinal`: receiver, value,
/// start, comparison, output.
pub fn register_string_index_of_ordinal<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 5, index_of::<H>)
}

fn index_of<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let text = receiver(ctx, args[0])?;
    let value = string(ctx, args[1])?.ok_or("ArgumentNullException")?;
    let start = int32(ctx, args[2])?;
    let comparison = match ctx.heap.get_ref(args[3])? {
        slot if slot.declared_type.opaque
            || slot.declared_type.name.as_ref() != "System.StringComparison" =>
        {
            return Err("expected StringComparison".into());
        }
        slot => match slot.value {
            Value::I32(v) => v,
            _ => return Err("expected StringComparison".into()),
        },
    };
    if comparison != ORDINAL {
        return Err("only StringComparison.Ordinal is supported".into());
    }
    let start = usize::try_from(start)
        .ok()
        .filter(|start| *start <= text.len())
        .ok_or("ArgumentOutOfRangeException")?;
    ctx.heap.charge_work(text.len() - start + value.len())?;
    let found = if value.is_empty() {
        Some(start)
    } else {
        matches(&text.units()[start..], value.units())
            .next()
            .map(|at| at + start)
    };
    let result = found.map_or(-1, |at| at as i32);
    crate::write(ctx, args[4], Value::I32(result), "System.Int32")
}

/// `String.Trim`, `TrimStart` or `TrimEnd` with a `Char[]`: receiver, characters, output.
/// A null or empty array trims white space.
pub fn register_string_trim<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    start: bool,
    end: bool,
) -> Result<(), RegistrationError> {
    let handler = match (start, end) {
        (true, true) => trim::<H, true, true>,
        (true, false) => trim::<H, true, false>,
        _ => trim::<H, false, true>,
    };
    register(registry, signature, 3, handler)
}

/// `Char.IsWhiteSpace`: U+0009 to U+000D, U+0020, U+0085, U+00A0 and the Unicode
/// space, line and paragraph separators.
fn is_white_space(unit: u16) -> bool {
    matches!(unit, 0x09..=0x0d | 0x20 | 0x85 | 0xa0 | 0x1680 | 0x2000..=0x200a | 0x2028 | 0x2029 | 0x202f | 0x205f | 0x3000)
}

fn trim<H, const START: bool, const END: bool>(
    ctx: &mut Context<H>,
    args: &[u32],
) -> Result<(), Error> {
    let text = receiver(ctx, args[0])?;
    let set: Vec<u16> = match ctx.heap.get_value(args[1])? {
        Value::Null => Vec::new(),
        Value::Array(array) => array.char_values()?.ok_or("expected Char[]")?,
        _ => return Err("expected Char[]".into()),
    };
    ctx.heap
        .charge_work(text.len().saturating_mul(set.len().max(1)))?;
    let trimmed = |unit: &u16| {
        if set.is_empty() {
            is_white_space(*unit)
        } else {
            set.contains(unit)
        }
    };
    let units = text.units();
    let from = if START {
        units.iter().take_while(|u| trimmed(u)).count()
    } else {
        0
    };
    let to = if END {
        units.len()
            - units[from..]
                .iter()
                .rev()
                .take_while(|u| trimmed(u))
                .count()
    } else {
        units.len()
    };
    let result = if from == 0 && to == units.len() {
        text.clone()
    } else {
        UStr::from(&units[from..to])
    };
    put_string(ctx, args[2], result)
}

/// `String.ToLowerInvariant`: receiver, output. Only ASCII is mapped; a non-ASCII unit
/// is refused because the invariant mapping table of the target runtime is not implemented.
pub fn register_string_to_lower_invariant<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 2, ascii_case::<H, false>)
}

/// `String.ToUpperInvariant`: see [`register_string_to_lower_invariant`].
pub fn register_string_to_upper_invariant<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 2, ascii_case::<H, true>)
}

fn ascii_case<H, const UPPER: bool>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let text = receiver(ctx, args[0])?;
    ctx.heap.charge_work(text.len())?;
    if text.units().iter().any(|u| *u > 0x7f) {
        return Err("invariant case mapping of non-ASCII text is not implemented".into());
    }
    let units: Vec<u16> = text
        .units()
        .iter()
        .map(|&u| match (u, UPPER) {
            (0x61..=0x7a, true) => u - 32,
            (0x41..=0x5a, false) => u + 32,
            _ => u,
        })
        .collect();
    let result = if units == text.units() {
        text.clone()
    } else {
        UStr::from(units)
    };
    put_string(ctx, args[1], result)
}
