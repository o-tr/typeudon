use typeudon_fold_core::{Error, Value, containers::Array};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Host model: receiver, start, length, output. The signature and ABI are caller supplied.
pub fn register<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 4,
        handler: convert::<H>,
    })
}
/// `ToCharArray()`: the whole string, so the host model of the ranged overload over `0..Length`.
/// Host model: receiver, output. The signature and ABI are caller supplied.
pub fn register_whole<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: convert_whole::<H>,
    })
}
fn receiver<H>(ctx: &Context<H>, address: u32) -> Result<typeudon_fold_core::UStr, Error> {
    match ctx.heap.get_value(address)? {
        Value::String(s) => Ok(s),
        Value::Null => Err("NullReferenceException".into()),
        _ => Err("expected String".into()),
    }
}
fn convert_whole<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    if args[0] == args[1] {
        return Err("output aliases input".into());
    }
    let input = receiver(ctx, args[0])?;
    store(ctx, args[1], input.units())
}
fn convert<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    if args[..3].contains(&args[3]) {
        return Err("output aliases input".into());
    }
    let input = receiver(ctx, args[0])?;
    let read_index = |address| match ctx.heap.get_value(address)? {
        Value::I32(v) => Ok(v),
        _ => Err(Error::from("expected Int32")),
    };
    let start = usize::try_from(read_index(args[1])?).map_err(|_| "ArgumentOutOfRangeException")?;
    let length =
        usize::try_from(read_index(args[2])?).map_err(|_| "ArgumentOutOfRangeException")?;
    let end = start
        .checked_add(length)
        .ok_or("ArgumentOutOfRangeException")?;
    let slice = input
        .units()
        .get(start..end)
        .ok_or("ArgumentOutOfRangeException")?;
    store(ctx, args[3], slice)
}
fn store<H>(ctx: &mut Context<H>, output: u32, slice: &[u16]) -> Result<(), Error> {
    let length = slice.len();
    ctx.heap.charge_work(length)?;
    typeudon_fold_core::limits::check_char_array_elements(length)?;
    let reservation = ctx.heap.reserve_array_for("System.Char", length)?;
    let mut array = Array::try_collect("System.Char", slice.iter().copied().map(Value::U16))?;
    array.set_reservation(reservation)?;
    crate::store(
        ctx,
        output,
        Value::Array(array),
        crate::Output::KeepDeclared("System.Char[]"),
    )
}
