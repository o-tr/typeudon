use super::*;

/// `+`, `-`, `*`, `/` and `%` on Single and Double.
#[derive(Clone, Copy)]
pub enum FloatArithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    /// ECMAScript `Number::remainder`: a truncating fmod whose sign follows the dividend.
    Remainder,
}

/// IEEE 754 binary32/binary64 arithmetic with round-to-nearest-even, which .NET specifies for
/// these operators. Rust's `f32` and `f64` operators are that arithmetic, so a Single result is
/// rounded once to binary32 and not computed in double precision. Division by zero and invalid
/// operations give infinities and NaN instead of failing.
pub fn register_float_arithmetic<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    ty: FloatType,
    op: FloatArithmetic,
) -> Result<(), RegistrationError> {
    macro_rules! select {
        ($is32:expr) => {
            match op {
                FloatArithmetic::Add => arithmetic::<H, 0, $is32>,
                FloatArithmetic::Subtract => arithmetic::<H, 1, $is32>,
                FloatArithmetic::Multiply => arithmetic::<H, 2, $is32>,
                FloatArithmetic::Divide => arithmetic::<H, 3, $is32>,
                FloatArithmetic::Remainder => arithmetic::<H, 4, $is32>,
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

fn arithmetic<H, const OP: u8, const F32: bool>(
    c: &mut Context<H>,
    a: &[u32],
) -> Result<(), Error> {
    let x = c.heap.get_value(a[0])?;
    let y = c.heap.get_value(a[1])?;
    let (result, name) = match (x, y) {
        (Value::F32(x), Value::F32(y)) if F32 => (
            Value::F32(match OP {
                0 => x + y,
                1 => x - y,
                2 => x * y,
                3 => x / y,
                _ => x % y,
            }),
            "System.Single",
        ),
        (Value::F64(x), Value::F64(y)) if !F32 => (
            Value::F64(match OP {
                0 => x + y,
                1 => x - y,
                2 => x * y,
                3 => x / y,
                _ => x % y,
            }),
            "System.Double",
        ),
        _ => return Err("float type mismatch".into()),
    };
    write(c, a[2], result, name)
}
