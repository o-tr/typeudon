use super::*;

#[derive(Clone, Copy)]
pub enum FloatType {
    F32,
    F64,
}
#[derive(Clone, Copy)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// Registers an explicit candidate; Unity availability remains unverified.
pub fn register_float_comparison<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: FloatType,
    op: Comparison,
) -> Result<(), RegistrationError> {
    macro_rules! select {
        ($is32:expr) => {
            match op {
                Comparison::Equal => float::<H, 0, $is32>,
                Comparison::NotEqual => float::<H, 1, $is32>,
                Comparison::Less => float::<H, 2, $is32>,
                Comparison::LessEqual => float::<H, 3, $is32>,
                Comparison::Greater => float::<H, 4, $is32>,
                Comparison::GreaterEqual => float::<H, 5, $is32>,
            }
        };
    }
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match ty {
        FloatType::F32 => select!(true),
        FloatType::F64 => select!(false),
    };
    r.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    })
}
fn float<H, const OP: u8, const F32: bool>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let x = c.heap.get_value(a[0])?;
    let y = c.heap.get_value(a[1])?;
    let (x, y) = match (x, y) {
        (Value::F32(x), Value::F32(y)) if F32 => (f64::from(x), f64::from(y)),
        (Value::F64(x), Value::F64(y)) if !F32 => (x, y),
        _ => return Err("float type mismatch".into()),
    };
    let result = match OP {
        0 => x == y,
        1 => x != y,
        2 => x < y,
        3 => x <= y,
        4 => x > y,
        _ => x >= y,
    };
    write(c, a[2], Value::Bool(result), "System.Boolean")
}

#[derive(Clone, Copy)]
pub enum BinaryPrimitive {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
    Xor,
    LeftShift,
    RightShift,
}

/// Registers a caller-supplied candidate; availability requires independent evidence.
pub fn register_binary_primitive<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: IntegerType,
    op: BinaryPrimitive,
) -> Result<(), RegistrationError> {
    macro_rules! select {
        ($t:ty) => {
            match op {
                BinaryPrimitive::Equal => binary::<H, $t, 0>,
                BinaryPrimitive::NotEqual => binary::<H, $t, 1>,
                BinaryPrimitive::Less => binary::<H, $t, 2>,
                BinaryPrimitive::LessEqual => binary::<H, $t, 3>,
                BinaryPrimitive::Greater => binary::<H, $t, 4>,
                BinaryPrimitive::GreaterEqual => binary::<H, $t, 5>,
                BinaryPrimitive::And => binary::<H, $t, 6>,
                BinaryPrimitive::Or => binary::<H, $t, 7>,
                BinaryPrimitive::Xor => binary::<H, $t, 8>,
                BinaryPrimitive::LeftShift => binary::<H, $t, 9>,
                BinaryPrimitive::RightShift => binary::<H, $t, 10>,
            }
        };
    }
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match ty {
        IntegerType::U8 => select!(u8),
        IntegerType::U16 => select!(u16),
        IntegerType::I32 => select!(i32),
        IntegerType::U32 => select!(u32),
        IntegerType::I64 => select!(i64),
        IntegerType::U64 => select!(u64),
    };
    r.register(Entry {
        signature: signature.into(),
        argument_count: 3,
        handler,
    })
}

trait Primitive: Integer + PartialOrd {
    fn bit<const OP: u8>(self, rhs: Self) -> Value;
    fn shift<const OP: u8>(self, rhs: i32) -> Value;
    fn result_name() -> &'static str;
    fn invert(self) -> Value;
}
macro_rules! primitive {
    ($t:ty, $result:ty, $variant:ident, $name:literal, $mask:expr) => {
        impl Primitive for $t {
            fn bit<const OP: u8>(self, rhs: Self) -> Value {
                let (x, y) = (self as $result, rhs as $result);
                Value::$variant(match OP {
                    6 => x & y,
                    7 => x | y,
                    _ => x ^ y,
                })
            }
            fn shift<const OP: u8>(self, rhs: i32) -> Value {
                let x = self as $result;
                let count = (rhs as u32) & $mask;
                Value::$variant(if OP == 9 {
                    x.wrapping_shl(count)
                } else {
                    x.wrapping_shr(count)
                })
            }
            fn result_name() -> &'static str {
                $name
            }
            fn invert(self) -> Value {
                Value::$variant(!(self as $result))
            }
        }
    };
}

/// Registers a unary complement candidate; host availability is not established.
pub fn register_bitwise_not<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: IntegerType,
) -> Result<(), RegistrationError> {
    let handler: typeudon_fold_vm::registry::Handler<Context<H>> = match ty {
        IntegerType::U8 => invert::<H, u8>,
        IntegerType::U16 => invert::<H, u16>,
        IntegerType::I32 => invert::<H, i32>,
        IntegerType::U32 => invert::<H, u32>,
        IntegerType::I64 => invert::<H, i64>,
        IntegerType::U64 => invert::<H, u64>,
    };
    r.register(Entry {
        signature: signature.into(),
        argument_count: 2,
        handler,
    })
}
fn invert<H, T: Primitive>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let x = read_integer::<H, T>(c, a[0])?.ok_or("integer type mismatch")?;
    write(c, a[1], x.invert(), T::result_name())
}
primitive!(u8, i32, I32, "System.Int32", 31);
primitive!(u16, i32, I32, "System.Int32", 31);
primitive!(i32, i32, I32, "System.Int32", 31);
primitive!(u32, u32, U32, "System.UInt32", 31);
primitive!(i64, i64, I64, "System.Int64", 63);
primitive!(u64, u64, U64, "System.UInt64", 63);
fn binary<H, T: Primitive, const OP: u8>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let x = read_integer::<H, T>(c, a[0])?.ok_or("integer type mismatch")?;
    if OP >= 9 {
        let count = match c.heap.get_value(a[1])? {
            Value::I32(v) => v,
            _ => return Err("shift count type mismatch".into()),
        };
        return write(c, a[2], x.shift::<OP>(count), T::result_name());
    }
    let y = read_integer::<H, T>(c, a[1])?.ok_or("integer type mismatch")?;
    if OP <= 5 {
        let result = match OP {
            0 => x == y,
            1 => x != y,
            2 => x < y,
            3 => x <= y,
            4 => x > y,
            _ => x >= y,
        };
        write(c, a[2], Value::Bool(result), "System.Boolean")
    } else {
        write(c, a[2], x.bit::<OP>(y), T::result_name())
    }
}
