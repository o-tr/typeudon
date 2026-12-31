use typeudon_fold_core::{Error, UStr, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// `String.Join(String, String[])` as the .NET documentation describes it: a null separator and
/// a null element contribute nothing, and a null array is an `ArgumentNullException`.
pub fn register_string_join<H, const MAX_UNITS: usize>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler: join::<H, MAX_UNITS>,
    })
}

fn join<H, const MAX_UNITS: usize>(ctx: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    fn text(value: Value) -> Result<UStr, Error> {
        match value {
            Value::Null => Ok(UStr::default()),
            Value::String(text) => Ok(text),
            _ => Err("expected String".into()),
        }
    }
    let separator = text(ctx.heap.get_value(args[0])?)?;
    let values = match ctx.heap.get_value(args[1])? {
        Value::Array(values) => values,
        Value::Null => return Err("ArgumentNullException".into()),
        _ => return Err("expected String[]".into()),
    };
    let mut result = Vec::new();
    for index in 0..values.len() {
        let element = text(values.get(index).ok_or("array element missing")?)?;
        let glue: &[u16] = if index == 0 { &[] } else { separator.units() };
        let length = result
            .len()
            .checked_add(glue.len())
            .and_then(|length| length.checked_add(element.len()))
            .filter(|length| *length <= MAX_UNITS)
            .ok_or("string join max UTF-16 units exceeded")?;
        ctx.heap.charge_work(length - result.len())?;
        result
            .try_reserve(length - result.len())
            .map_err(|_| "string join allocation failed")?;
        result.extend_from_slice(glue);
        result.extend_from_slice(element.units());
    }
    super::write(ctx, args[2], Value::String(result.into()), "System.String")
}
