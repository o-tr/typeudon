use super::*;

/// `System.Math.Min` and `Max` over two operands of one integer type.
#[derive(Clone, Copy)]
pub enum IntegerBound {
    Min,
    Max,
}

/// Documented as the smaller (larger) of the two values. Integers have no NaN or signed zero,
/// so the operand order does not matter. Only the 32- and 64-bit types have a handler.
pub fn register_integer_bound<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: IntegerType,
    bound: IntegerBound,
) -> Option<Result<(), RegistrationError>> {
    let max = matches!(bound, IntegerBound::Max);
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match (ty, max) {
        (IntegerType::I32, false) => min_i32::<H>,
        (IntegerType::I32, true) => max_i32::<H>,
        (IntegerType::U32, false) => min_u32::<H>,
        (IntegerType::U32, true) => max_u32::<H>,
        (IntegerType::I64, false) => min_i64::<H>,
        (IntegerType::I64, true) => max_i64::<H>,
        (IntegerType::U64, false) => min_u64::<H>,
        (IntegerType::U64, true) => max_u64::<H>,
        _ => return None,
    };
    Some(r.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    }))
}

macro_rules! bound {
    ($name:ident, $variant:ident, $type_name:literal, $pick:ident) => {
        fn $name<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
            let x = c.heap.get_value(a[0])?;
            let y = c.heap.get_value(a[1])?;
            match (x, y) {
                (Value::$variant(x), Value::$variant(y)) => {
                    write(c, a[2], Value::$variant(x.$pick(y)), $type_name)
                }
                _ => Err(concat!("expected ", $type_name).into()),
            }
        }
    };
}

bound!(min_i32, I32, "System.Int32", min);
bound!(max_i32, I32, "System.Int32", max);
bound!(min_u32, U32, "System.UInt32", min);
bound!(max_u32, U32, "System.UInt32", max);
bound!(min_i64, I64, "System.Int64", min);
bound!(max_i64, I64, "System.Int64", max);
bound!(min_u64, U64, "System.UInt64", min);
bound!(max_u64, U64, "System.UInt64", max);

/// `Int32` unary minus, unchecked: `MinValue` negates to itself.
pub fn register_int32_negate<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
) -> Result<(), RegistrationError> {
    r.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler: negate_i32::<H>,
    })
}

fn negate_i32<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let Value::I32(x) = c.heap.get_value(a[0])? else {
        return Err("expected Int32".into());
    };
    crate::write(c, a[1], Value::I32(x.wrapping_neg()), "System.Int32")
}
