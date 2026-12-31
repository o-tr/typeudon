use typeudon_fold_core::{Error, UStr, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Caller supplies the signature and explicitly opts into this host model.
/// This registration does not assert a Unity ABI or extern exists.
pub fn register_string_concat<H, const MAX_UNITS: usize>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler: concat::<H, MAX_UNITS>,
    })
}

fn concat<H, const MAX_UNITS: usize>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    // Read both values before writing so output may alias either input.
    fn read<H>(ctx: &Context<H>, address: u32) -> Result<&Value, Error> {
        let slot = ctx.heap.get_ref(address)?;
        if slot.declared_type.opaque || slot.declared_type.name.as_ref() != "System.String" {
            return Err("expected String input slot".into());
        }
        Ok(&slot.value)
    }
    let left = read(ctx, args[0])?;
    let right = read(ctx, args[1])?;
    fn text(v: &Value) -> Result<UStr, Error> {
        match v {
            Value::Null => Ok(UStr::default()),
            Value::String(s) => Ok(s.clone()),
            _ => Err("expected String".into()),
        }
    }
    let left = text(left)?;
    let right = text(right)?;
    let length = left
        .len()
        .checked_add(right.len())
        .ok_or("string length overflow")?;
    if length > MAX_UNITS {
        return Err("string concat max UTF-16 units exceeded".into());
    }
    ctx.heap.charge_work(length)?;
    super::write(
        ctx,
        args[2],
        Value::String(left.concat(&right)),
        "System.String",
    )
}
