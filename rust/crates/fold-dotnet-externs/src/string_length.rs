use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Caller supplies the signature and is responsible for the host ABI.
/// This candidate rejects null; the length is the number of UTF-16 code units (the .NET `String.Length` documentation), so unpaired surrogates count as one unit each.
pub fn register_string_length<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: length::<H>,
    })
}
fn length<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let value = context.heap.get_value(args[0])?;
    let Value::String(s) = value else {
        return Err("expected non-null string".into());
    };
    let len = i32::try_from(s.len()).map_err(|_| "string length exceeds Int32")?;
    crate::write(context, args[1], Value::I32(len), "System.Int32")
}
