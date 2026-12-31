use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Host-only model. The caller supplies an opaque signature and asserts invariant
/// culture for any culture-sensitive conversion. This is not Unity ABI evidence.
#[derive(Clone, Copy)]
pub enum ObjectConversion {
    Boolean,
    Double,
    Int32,
    String,
}

pub enum CulturePolicy {
    Invariant,
}

pub fn register_object_conversion<H>(
    registry: &mut Registry<Context<H>>,
    signature: &str,
    conversion: ObjectConversion,
    _culture: CulturePolicy,
) -> Result<(), RegistrationError> {
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match conversion {
        ObjectConversion::Boolean => convert::<H, 0>,
        ObjectConversion::Double => convert::<H, 1>,
        ObjectConversion::Int32 => convert::<H, 2>,
        ObjectConversion::String => convert::<H, 3>,
    };
    registry.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler,
    })
}

fn convert<H, const OP: u8>(context: &mut Context<H>, args: &[u32]) -> Result<(), Error> {
    let slot = context.heap.get_ref(args[0])?;
    if slot.declared_type.opaque || slot.declared_type.name.as_ref() != "System.Object" {
        return Err("expected Object input slot".into());
    }
    let source = match &slot.value {
        v @ (Value::Null | Value::Bool(_) | Value::I32(_) | Value::F64(_) | Value::String(_)) => v,
        _ => return Err("unsupported Object value".into()),
    };
    let (value, ty) = match OP {
        0 => (
            Value::Bool(match source {
                Value::Null => false,
                Value::Bool(v) => *v,
                Value::I32(v) => *v != 0,
                Value::F64(v) => *v != 0.0,
                Value::String(v) => {
                    let s = v.to_rust_string().ok_or("unsupported Boolean string")?;
                    let s = s.trim_matches(|c: char| c.is_ascii_whitespace());
                    if s.eq_ignore_ascii_case("true") {
                        true
                    } else if s.eq_ignore_ascii_case("false") {
                        false
                    } else {
                        return Err("unsupported Boolean string".into());
                    }
                }
                _ => unreachable!(),
            }),
            "System.Boolean",
        ),
        1 => (
            Value::F64(match source {
                Value::Null => 0.0,
                Value::Bool(v) => u8::from(*v) as f64,
                Value::I32(v) => f64::from(*v),
                Value::F64(v) => *v,
                _ => return Err("unsupported Double conversion".into()),
            }),
            "System.Double",
        ),
        2 => (
            Value::I32(match source {
                Value::Null => 0,
                Value::Bool(v) => i32::from(*v),
                Value::I32(v) => *v,
                Value::F64(v) => super::convert_round::convert_value(*v)?,
                _ => return Err("unsupported Int32 conversion".into()),
            }),
            "System.Int32",
        ),
        3 => (
            match source {
                Value::Null => Value::string(""),
                Value::Bool(v) => Value::string(if *v { "True" } else { "False" }),
                Value::I32(v) => Value::string(&v.to_string()),
                Value::String(v) => Value::String(v.clone()),
                _ => return Err("unsupported String conversion".into()),
            },
            "System.String",
        ),
        _ => unreachable!(),
    };
    super::write(context, args[1], value, ty)
}
