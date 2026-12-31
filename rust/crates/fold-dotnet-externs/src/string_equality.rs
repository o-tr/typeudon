use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

#[path = "string_equality_core.rs"]
mod core;

/// An explicit host-side assumption; this does not establish Unity behavior.
#[derive(Clone, Copy)]
pub enum StringEqualityModel {
    Utf16Ordinal,
}

pub fn register_string_equality<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    model: StringEqualityModel,
) -> Result<(), RegistrationError> {
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match model {
        StringEqualityModel::Utf16Ordinal => equal::<H>,
    };
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    })
}
/// `String.op_Inequality`: the negation of the equality model.
pub fn register_string_inequality<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    model: StringEqualityModel,
) -> Result<(), RegistrationError> {
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match model {
        StringEqualityModel::Utf16Ordinal => not_equal::<H>,
    };
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    })
}
fn not_equal<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    compare(ctx, args, true)
}
fn equal<H>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    compare(ctx, args, false)
}
fn compare<H>(ctx: &mut Context<H>, args: &[u32], negate: bool) -> Result<(), Error> {
    let left = ctx.heap.get_value(args[0])?;
    let right = ctx.heap.get_value(args[1])?;
    let left = match &left {
        Value::Null => None,
        Value::String(s) => Some(s.units()),
        _ => return Err("expected String".into()),
    };
    let right = match &right {
        Value::Null => None,
        Value::String(s) => Some(s.units()),
        _ => return Err("expected String".into()),
    };
    ctx.heap.charge_work(
        left.map_or(0, <[u16]>::len)
            .min(right.map_or(0, <[u16]>::len)),
    )?;
    let result = core::utf16_ordinal(left, right);
    super::write(
        ctx,
        args[2],
        Value::Bool(result != negate),
        "System.Boolean",
    )
}
