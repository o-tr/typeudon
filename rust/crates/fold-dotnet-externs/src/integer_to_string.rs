use super::*;
use crate::string_members::{put_string, register};

/// `ToString()` on Int32, UInt32, Int64 and UInt64: the decimal digits with an ASCII `-`.
/// This is the text the source means (ECMAScript `String(n)` for an integer) and does not
/// depend on the host culture's negative sign.
pub fn register_integer_to_string<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(r, signature, 2, to_string::<H>)
}

fn to_string<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let text = match c.heap.get_value(a[0])? {
        Value::I32(v) => v.to_string(),
        Value::U32(v) => v.to_string(),
        Value::I64(v) => v.to_string(),
        Value::U64(v) => v.to_string(),
        _ => return Err("expected an integer".into()),
    };
    put_string(c, a[1], text.into())
}

/// `ToString(IFormatProvider)` on Int32, UInt32, Int64 and UInt64 with the invariant culture,
/// the only culture the host models: the same digits as `ToString()`.
pub fn register_integer_to_string_invariant<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(r, signature, 3, to_string_invariant::<H>)
}

fn to_string_invariant<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    if !matches!(c.heap.get_value(a[1])?, Value::CultureInfo) {
        return Err("expected the invariant culture".into());
    }
    to_string(c, &[a[0], a[2]])
}

/// `CultureInfo.InvariantCulture`: the output address only.
pub fn register_culture_invariant<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    register(r, signature, 1, culture_invariant::<H>)
}

fn culture_invariant<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    crate::write(
        c,
        a[0],
        Value::CultureInfo,
        "System.Globalization.CultureInfo",
    )
}
