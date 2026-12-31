use super::*;

/// The `System.Math` members on Double that have an exactly specified result, and Double
/// negation. Transcendental functions have none here: their results are not defined to the
/// last bit, so they stay unfolded.
#[derive(Clone, Copy)]
pub enum DoubleMath {
    Abs,
    Ceiling,
    Floor,
    Sqrt,
    Negate,
    Min,
    Max,
    Pow,
}

/// `abs`, `ceil`, `floor`, negation and `sqrt` are exact or correctly rounded under IEEE 754.
/// `Pow` folds only where the mathematical result is a double and every correctly implemented
/// `pow` returns it: a power of two with an integer exponent, whose result is a normal double, and
/// a power of ten with an integer exponent from 0 to 22, whose result (`5^22 * 2^22`) has a
/// significand of at most 53 bits. Every other operand pair is left to run time (the handler
/// answers NaN, which the fold host treats as a barrier), because the .NET documentation does
/// not define the last bits of `Pow`.
/// `Min` and `Max` return NaN when either operand is NaN. The .NET documentation does not say
/// which of `-0` and `+0` they return, so that pair is refused and the call stays unfolded.
pub fn register_double_math<H>(
    r: &mut Registry<Context<H>>,
    signature: &str,
    op: DoubleMath,
) -> Result<(), RegistrationError> {
    let (handler, argument_count): (typeudon_fold_vm::registry::Handler<Context<H>>, usize) =
        match op {
            DoubleMath::Abs => (unary::<H, 0>, 2),
            DoubleMath::Ceiling => (unary::<H, 1>, 2),
            DoubleMath::Floor => (unary::<H, 2>, 2),
            DoubleMath::Sqrt => (unary::<H, 3>, 2),
            DoubleMath::Negate => (unary::<H, 4>, 2),
            DoubleMath::Min => (binary::<H, false>, 3),
            DoubleMath::Max => (binary::<H, true>, 3),
            DoubleMath::Pow => (power::<H>, 3),
        };
    r.register(Entry {
        signature: signature.into(),
        argument_count,
        handler,
    })
}

fn double<H>(c: &Context<H>, address: u32) -> Result<f64, Error> {
    match c.heap.get_value(address)? {
        Value::F64(x) => Ok(x),
        _ => Err("expected System.Double".into()),
    }
}

fn unary<H, const OP: u8>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let x = double(c, a[0])?;
    let result = match OP {
        0 => x.abs(),
        1 => x.ceil(),
        2 => x.floor(),
        3 => x.sqrt(),
        _ => -x,
    };
    write(c, a[1], Value::F64(result), "System.Double")
}

fn binary<H, const MAX: bool>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (double(c, a[0])?, double(c, a[1])?);
    let result = if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x == y {
        if x.is_sign_negative() != y.is_sign_negative() {
            return Err(
                "Math.Min/Max of -0 and +0 is not defined by the .NET documentation".into(),
            );
        }
        x
    } else if (x > y) == MAX {
        x
    } else {
        y
    };
    write(c, a[2], Value::F64(result), "System.Double")
}

/// The exponent as an integer, or `None` when it has a fraction or is not finite.
fn integral(y: f64) -> Option<i32> {
    (y.is_finite() && y == y.trunc() && y.abs() <= f64::from(i32::MAX)).then_some(y as i32)
}

fn power<H>(c: &mut Context<H>, a: &[u32]) -> Result<(), Error> {
    let (x, y) = (double(c, a[0])?, double(c, a[1])?);
    let result = match integral(y) {
        Some(exponent) if x == 2.0 && (-1022..=1023).contains(&exponent) => {
            f64::from_bits(((exponent + 1023) as u64) << 52)
        }
        // Every partial product has at most 53 significant bits, so each step is exact.
        Some(exponent) if x == 10.0 && (0..=22).contains(&exponent) => {
            (0..exponent).fold(1.0, |product, _| product * 10.0)
        }
        // The fold host rejects a NaN result as a barrier (`Exactness::ExactPower` rejects these
        // operands as well), so the call stays at run time; an error here would fail the fold.
        _ => f64::NAN,
    };
    write(c, a[2], Value::F64(result), "System.Double")
}
