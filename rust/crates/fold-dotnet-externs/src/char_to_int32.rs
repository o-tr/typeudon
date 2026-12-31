use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

// Candidate .NET host model. The signature and ABI are caller supplied.
pub fn register_char_to_int32<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: convert::<H>,
    })
}
fn convert<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let input = ctx.heap.get_ref(args[0])?;
    if input.declared_type.opaque || input.declared_type.name.as_ref() != "System.Char" {
        return Err("expected Char input".into());
    }
    let value = match input.value {
        Value::U16(v) => i32::from(v),
        _ => return Err("expected Char value".into()),
    };
    crate::store(
        ctx,
        args[1],
        Value::I32(value),
        crate::Output::Exact("System.Int32", "expected Int32 output"),
    )
}

/// `Convert.ToChar(Int32)`, which throws `OverflowException` outside a UTF-16 code unit
/// (https://learn.microsoft.com/dotnet/api/system.convert.tochar).
pub fn register_int32_to_char<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: to_char::<H>,
    })
}
fn to_char<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let Value::I32(value) = ctx.heap.get_value(args[0])? else {
        return Err("expected Int32 value".into());
    };
    let unit = u16::try_from(value).map_err(|_| "OverflowException")?;
    crate::write(ctx, args[1], Value::U16(unit), "System.Char")
}
