use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Registers a caller-selected signature for a Double input and Double output.
/// This host model does not establish an extern's availability or ABI.
pub fn register_truncate_double<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: truncate::<H>,
    })
}

fn truncate<H>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let value = context.heap.get_value(args[0])?;
    let Value::F64(value) = value else {
        return Err("expected Double".into());
    };
    crate::store(
        context,
        args[1],
        Value::F64(value.trunc()),
        crate::Output::Exact("System.Double", "expected Double output slot"),
    )
}
