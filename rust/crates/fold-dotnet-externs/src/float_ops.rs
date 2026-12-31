//! `Convert.ToDouble(Int32)`.
use super::*;

/// `Convert.ToDouble(Int32)`: every Int32 is exactly representable.
pub fn register_int32_to_double<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    r.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: int32_to_double::<H>,
    })
}

fn int32_to_double<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let Value::I32(x) = c.heap.get_value(a[0])? else {
        return Err("expected Int32".into());
    };
    crate::write(c, a[1], Value::F64(f64::from(x)), "System.Double")
}

pub fn register_single_to_double<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    r.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: single_to_double::<H>,
    })
}

fn single_to_double<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let Value::F32(x) = c.heap.get_value(a[0])? else {
        return Err("expected Single".into());
    };
    crate::write(c, a[1], Value::F64(f64::from(x)), "System.Double")
}
