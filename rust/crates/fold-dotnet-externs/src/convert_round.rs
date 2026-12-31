use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Registers a caller-selected signature using the host model: one Double input
/// address followed by one Int32 output address. This does not establish Udon ABI
/// availability or Unity behavior.
pub fn register_convert_to_int32_double<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: convert::<H>,
    })
}

fn convert<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let value = context.heap.get_value(args[0])?;
    let Value::F64(value) = value else {
        return Err("expected Double".into());
    };
    let result = convert_value(value).map_err(str::to_owned)?;
    crate::store(
        context,
        args[1],
        Value::I32(result),
        crate::Output::Exact("System.Int32", "expected Int32 output slot"),
    )
}

pub(super) fn convert_value(value: f64) -> Result<i32, &'static str> {
    // The lower midpoint rounds to the even minimum; the upper midpoint
    // rounds to 2^31 and is therefore outside the result range.
    if !(-2147483648.5..2147483647.5).contains(&value) {
        return Err("OverflowException");
    }
    let lower = value.floor();
    let fraction = value - lower;
    let rounded = if fraction > 0.5 || (fraction == 0.5 && (lower as i64) % 2 != 0) {
        lower + 1.0
    } else {
        lower
    };
    Ok(rounded as i32)
}

/// Registers a caller-selected signature using the host model: one Double input address followed
/// by one Int64 output address.
pub fn register_convert_to_int64_double<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: convert_int64::<H>,
    })
}

fn convert_int64<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let value = context.heap.get_value(args[0])?;
    let Value::F64(value) = value else {
        return Err("expected Double".into());
    };
    // Both bounds are exactly representable; a midpoint above the maximum rounds to 2^63.
    if !(-9223372036854775808.0..9223372036854775808.0).contains(&value) {
        return Err("OverflowException".into());
    }
    crate::store(
        context,
        args[1],
        Value::I64(value.round_ties_even() as i64),
        crate::Output::Exact("System.Int64", "expected Int64 output slot"),
    )
}

/// Host model: one Double input address followed by one UInt32 output address.
pub fn register_convert_to_uint32_double<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: convert_uint32::<H>,
    })
}

fn convert_uint32<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let value = context.heap.get_value(args[0])?;
    let Value::F64(value) = value else {
        return Err("expected Double".into());
    };
    // The lower midpoint rounds to the even zero; the upper one rounds to 2^32, past the range.
    if !(-0.5..4294967295.5).contains(&value) {
        return Err("OverflowException".into());
    }
    crate::store(
        context,
        args[1],
        Value::U32(value.round_ties_even() as u32),
        crate::Output::KeepDeclared("System.UInt32"),
    )
}

/// Host model: one UInt32 input address followed by one Double output address.
pub fn register_uint32_to_double<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: uint32_to_double::<H>,
    })
}

fn uint32_to_double<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let Value::U32(value) = context.heap.get_value(args[0])? else {
        return Err("expected UInt32".into());
    };
    crate::store(
        context,
        args[1],
        Value::F64(value.into()),
        crate::Output::KeepDeclared("System.Double"),
    )
}
