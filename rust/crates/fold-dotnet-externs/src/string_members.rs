//! String members that need no culture: `Substring`, `Replace`, `CompareOrdinal`
//! and `Char.ToString`. The caller supplies each signature; this registration does
//! not assert a Unity ABI or that the extern exists there. Failures
//! (`ArgumentOutOfRangeException`, `NullReferenceException`, ...) surface as
//! `Err`, which stops the program, instead of modelling a catchable exception.
use typeudon_fold_core::{Error, UStr, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, Handler, RegistrationError, Registry};

pub(crate) fn string<H>(ctx: &Context<H>, address: u32) -> Result<Option<UStr>, Error> {
    match ctx.heap.get_value(address)? {
        Value::String(s) => Ok(Some(s)),
        Value::Null => Ok(None),
        _ => Err("expected String".into()),
    }
}

pub(crate) fn receiver<H>(ctx: &Context<H>, address: u32) -> Result<UStr, Error> {
    string(ctx, address)?.ok_or_else(|| "NullReferenceException".into())
}

pub(crate) fn int32<H>(ctx: &Context<H>, address: u32) -> Result<i32, Error> {
    match ctx.heap.get_value(address)? {
        Value::I32(v) => Ok(v),
        _ => Err("expected Int32".into()),
    }
}

fn index(value: i32) -> Result<usize, Error> {
    usize::try_from(value).map_err(|_| "ArgumentOutOfRangeException".into())
}

pub(crate) fn put_string<H>(ctx: &mut Context<H>, address: u32, text: UStr) -> Result<(), Error> {
    crate::write(ctx, address, Value::String(text), "System.String")
}

pub(crate) fn register<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    argument_count: usize,
    handler: Handler<Context<H>>,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count,
        handler,
    })
}

/// `String.Substring(Int32, Int32)`: receiver, start, length, output.
pub fn register_string_substring<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 4, substring::<H>)
}

fn substring<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let text = receiver(ctx, args[0])?;
    let start = index(int32(ctx, args[1])?)?;
    let length = index(int32(ctx, args[2])?)?;
    let result = text
        .substring(start, length)
        .ok_or("ArgumentOutOfRangeException")?;
    ctx.heap.charge_work(length)?;
    put_string(ctx, args[3], result)
}

/// `String.Replace(String, String)` with ordinal matching: receiver, old, new, output.
pub fn register_string_replace<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 4, replace::<H>)
}

fn replace<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let text = receiver(ctx, args[0])?;
    let old = string(ctx, args[1])?.ok_or("ArgumentNullException")?;
    let new = string(ctx, args[2])?;
    if old.is_empty() {
        return Err("ArgumentException".into());
    }
    let new = new.as_ref().map_or(&[][..], UStr::units);
    let (haystack, needle) = (text.units(), old.units());
    ctx.heap.charge_work(haystack.len() + needle.len())?;
    let count = matches(haystack, needle).count();
    let result = if count == 0 {
        text.clone()
    } else {
        // Size the result before building it, so an oversized one fails without allocating.
        let length = (haystack.len() + count * new.len())
            .checked_sub(count * needle.len())
            .ok_or("string length overflow")?;
        typeudon_fold_core::limits::check_string_units(length)?;
        ctx.heap.charge_work(length)?;
        let mut out = Vec::with_capacity(length);
        let mut copied = 0;
        for at in matches(haystack, needle) {
            out.extend_from_slice(&haystack[copied..at]);
            out.extend_from_slice(new);
            copied = at + needle.len();
        }
        out.extend_from_slice(&haystack[copied..]);
        UStr::from(out)
    };
    put_string(ctx, args[3], result)
}

/// Start offsets of the non-overlapping ordinal matches, left to right, in linear time
/// (Knuth-Morris-Pratt), since the search runs inside one extern call.
pub(crate) fn matches<'a>(
    haystack: &'a [u16],
    needle: &'a [u16],
) -> impl Iterator<Item = usize> + 'a {
    let mut fail = vec![0usize; needle.len()];
    for i in 1..needle.len() {
        let mut k = fail[i - 1];
        while k > 0 && needle[i] != needle[k] {
            k = fail[k - 1];
        }
        fail[i] = k + usize::from(needle[i] == needle[k]);
    }
    let (mut state, mut at) = (0usize, 0usize);
    std::iter::from_fn(move || {
        while at < haystack.len() {
            let unit = haystack[at];
            at += 1;
            while state > 0 && unit != needle[state] {
                state = fail[state - 1];
            }
            if unit == needle[state] {
                state += 1;
            }
            if state == needle.len() {
                state = 0;
                return Some(at - needle.len());
            }
        }
        None
    })
}

/// `String.CompareOrdinal(String, Int32, String, Int32, Int32)`: a, indexA, b, indexB,
/// length, output. A null string is rejected: the documentation does not define it.
///
/// The result is the difference of the first differing UTF-16 units, else the
/// difference of the compared lengths. Documentation promises only its sign.
pub fn register_string_compare_ordinal<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 6, compare_ordinal::<H>)
}

fn compare_ordinal<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let a = string(ctx, args[0])?.ok_or("null CompareOrdinal operand unsupported")?;
    let b = string(ctx, args[2])?.ok_or("null CompareOrdinal operand unsupported")?;
    let (index_a, index_b) = (int32(ctx, args[1])?, int32(ctx, args[3])?);
    let length = int32(ctx, args[4])?;
    if length < 0 || index_a < 0 || index_b < 0 {
        return Err("ArgumentOutOfRangeException".into());
    }
    let (index_a, index_b, length) = (index_a as usize, index_b as usize, length as usize);
    let (left, right) = (window(&a, index_a, length)?, window(&b, index_b, length)?);
    ctx.heap.charge_work(left.len().min(right.len()))?;
    let result = left
        .iter()
        .zip(right)
        .find(|(x, y)| x != y)
        .map_or(left.len() as i32 - right.len() as i32, |(x, y)| {
            i32::from(*x) - i32::from(*y)
        });
    crate::write(ctx, args[5], Value::I32(result), "System.Int32")
}

fn window(text: &UStr, from: usize, length: usize) -> Result<&[u16], Error> {
    let rest = text
        .len()
        .checked_sub(from)
        .ok_or("ArgumentOutOfRangeException")?;
    Ok(&text.units()[from..from + rest.min(length)])
}

/// `Char.ToString(Char)`: the character, then the output.
pub fn register_char_to_string<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(registry, signature, 2, char_to_string::<H>)
}

fn char_to_string<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let slot = ctx.heap.get_ref(args[0])?;
    let unit = match (
        &slot.value,
        slot.declared_type.opaque,
        &*slot.declared_type.name,
    ) {
        (Value::U16(unit), false, "System.Char") => *unit,
        _ => return Err("expected Char".into()),
    };
    put_string(ctx, args[1], UStr::from(vec![unit]))
}
