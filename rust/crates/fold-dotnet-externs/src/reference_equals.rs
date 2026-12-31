use crate::{Handler, declare_handled};
use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

declare_handled!(
    Handler::ReferenceEquals,
    Pure,
    true,
    "SystemObject.__ReferenceEquals__SystemObject_SystemObject__SystemBoolean"
);

/// `Object.ReferenceEquals` where the answer is the same on every runtime: a comparison with
/// null, and two references to arrays. Two strings or two boxed values are left to run time,
/// because whether equal ones are one object depends on interning and boxing, which the .NET
/// documentation does not fix.
pub fn register_reference_equals<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler: reference_equals::<H>,
    })
}

fn reference_equals<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let left = c.heap.get_value(a[0])?;
    let right = c.heap.get_value(a[1])?;
    let same = match (&left, &right) {
        (Value::Null, other) | (other, Value::Null) => matches!(other, Value::Null),
        (Value::Array(x), Value::Array(y)) => x.same_values(y),
        _ => return Err("ReferenceEquals is folded only against null or between arrays".into()),
    };
    super::write(c, a[2], Value::Bool(same), "System.Boolean")
}
