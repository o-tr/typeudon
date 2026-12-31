use crate::{IntegerType, Overflow, write};
use typeudon_fold_core::{Error, Value};
use typeudon_fold_vm::bridge::Context;
use typeudon_fold_vm::registry::{Entry, RegistrationError, Registry};

/// Registers a candidate integer conversion. The caller supplies the opaque
/// signature and overflow policy; neither is evidence of a Unity ABI.
pub fn register_integer_conversion<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    source: IntegerType,
    destination: IntegerType,
    mode: Overflow,
) -> Result<(), RegistrationError> {
    macro_rules! destination {
        ($s:ty) => {
            match destination {
                IntegerType::U8 => handler!(H, $s, u8),
                IntegerType::U16 => handler!(H, $s, u16),
                IntegerType::I32 => handler!(H, $s, i32),
                IntegerType::U32 => handler!(H, $s, u32),
                IntegerType::I64 => handler!(H, $s, i64),
                IntegerType::U64 => handler!(H, $s, u64),
            }
        };
    }
    macro_rules! mode {
        ($s:ty, $d:ty) => {
            match mode {
                Overflow::Checked => convert::<H, $s, $d, true>,
                Overflow::Unchecked => convert::<H, $s, $d, false>,
            }
        };
    }
    // Bind policy in the function pointer because registry handlers are not closures.
    macro_rules! handler {
        ($h:ty, $s:ty, $d:ty) => {
            mode!($s, $d)
        };
    }
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match source {
        IntegerType::U8 => destination!(u8),
        IntegerType::U16 => destination!(u16),
        IntegerType::I32 => destination!(i32),
        IntegerType::U32 => destination!(u32),
        IntegerType::I64 => destination!(i64),
        IntegerType::U64 => destination!(u64),
    };
    r.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler,
    })
}

trait Integral: Sized {
    const NAME: &'static str;
    fn extract(value: Value) -> Option<i128>;
    fn from_number(value: i128, checked: bool) -> Result<Value, &'static str>;
}
macro_rules! integral {
    ($ty:ty, $variant:ident, $name:literal) => {
        impl Integral for $ty {
            const NAME: &'static str = $name;
            fn extract(value: Value) -> Option<i128> {
                if let Value::$variant(v) = value {
                    Some(v as i128)
                } else {
                    None
                }
            }
            fn from_number(value: i128, checked: bool) -> Result<Value, &'static str> {
                if checked && (value < <$ty>::MIN as i128 || value > <$ty>::MAX as i128) {
                    return Err("OverflowException");
                }
                Ok(Value::$variant(value as $ty))
            }
        }
    };
}
integral!(u8, U8, "System.Byte");
integral!(u16, U16, "System.UInt16");
integral!(i32, I32, "System.Int32");
integral!(u32, U32, "System.UInt32");
integral!(i64, I64, "System.Int64");
integral!(u64, U64, "System.UInt64");
fn convert<H, S: Integral, D: Integral, const CHECKED: bool>(
    c: &mut Context<H>,
    a: &[u32],
) -> Result<(), Error> {
    let value = super::read_integer_value(c, a[0], S::NAME)?
        .and_then(S::extract)
        .ok_or("integer type mismatch")?;
    let result = D::from_number(value, CHECKED).map_err(str::to_owned)?;
    write(c, a[1], result, D::NAME)
}
