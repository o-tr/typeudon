//! The one evaluator of compile-time values. It follows ECMAScript and nothing else: what it
//! cannot compute exactly as the language does is no constant.
use crate::{
    BinaryOperator, CallTarget, Expr, ExprKind, FieldTarget, HostCall, Literal, LogicalOperator,
    NativeConstructor, NativeKind, NativeMember, NewTarget, StringSearch, UdonConverter,
    UnaryOperator,
};
use oxc_ecmascript::{StringToNumber, ToInt32};
use oxc_syntax::number::ToJsString;

/// A primitive value of the language. Why UTF-16 units: a lone surrogate is a legal string.
#[derive(Clone, Debug, PartialEq)]
pub enum Constant {
    Undefined,
    Null,
    Boolean(bool),
    Number(f64),
    String(Vec<u16>),
    /// A BigInt that fits `i128`; a larger one is no constant.
    BigInt(i128),
}

/// Exact ordinary scalar equality for authenticated constant read receipts.
pub fn same_ordinary_scalar(left: &Constant, right: &Constant) -> bool {
    match left {
        Constant::Number(a) => {
            if let Constant::Number(b) = right {
                a.to_bits() == b.to_bits()
            } else {
                false
            }
        }
        Constant::Boolean(a) => {
            if let Constant::Boolean(b) = right {
                a == b
            } else {
                false
            }
        }
        Constant::String(a) => {
            if let Constant::String(b) = right {
                a == b
            } else {
                false
            }
        }
        Constant::Undefined | Constant::Null | Constant::BigInt(_) => false,
    }
}

/// Occurrence-time receipts checked against actual immutable declarations in the resolved HIR.
/// Definitions supplies only declaration/no-write facts; it cannot establish a read's time.
/// A constant leaf must have its own receipt, including within an alias initializer.
pub struct OrdinaryReadValues<'p> {
    program: &'p crate::Program,
    definitions: Option<crate::definitions::Definitions<'p>>,
    values: std::cell::RefCell<crate::HashMap<crate::BindingId, Option<Constant>>>,
    capture_entries: std::cell::OnceCell<crate::call_graph::CaptureEntries<'p>>,
}

impl<'p> OrdinaryReadValues<'p> {
    pub fn of(program: &'p crate::Program) -> Self {
        Self {
            program,
            definitions: (!program.literals.ordinary_constants.is_empty())
                .then(|| crate::definitions::Definitions::of(program)),
            values: Default::default(),
            capture_entries: Default::default(),
        }
    }

    pub fn read(&self, expression: &Expr) -> Option<Constant> {
        let binding = crate::actions::direct_binding_read(expression)?;
        let expected = self
            .program
            .literals
            .ordinary_constants
            .get(&expression.id)?;
        let actual = self.binding(binding)?;
        same_ordinary_scalar(expected, &actual).then_some(actual)
    }

    fn binding(&self, binding: crate::BindingId) -> Option<Constant> {
        if let Some(cached) = self.values.borrow().get(&binding) {
            return cached.clone();
        }
        let definitions = self.definitions.as_ref()?;
        // Reserve a failed value first: a malformed declaration/call cycle cannot
        // supply its own receipt.
        self.values.borrow_mut().insert(binding, None);
        let value = if let Some(declaration) = definitions.declaration(binding) {
            (!declaration.binding.mutable)
                .then(|| evaluate(&declaration.initializer, &mut |leaf| self.read(leaf)))
                .flatten()
        } else if self.program.capture_parameters.contains_key(&binding)
            && definitions.assigned(binding).is_none()
        {
            self.captured_parameter(binding)
        } else {
            None
        };
        self.values.borrow_mut().insert(binding, value.clone());
        value
    }
    fn captured_parameter(&self, binding: crate::BindingId) -> Option<Constant> {
        let entries = self
            .capture_entries
            .get_or_init(|| crate::call_graph::CaptureEntries::of(self.program));
        let (_, calls) = entries.arguments(binding)?;
        let mut value = None;
        for argument in calls {
            let actual = evaluate(argument?, &mut |leaf| self.read(leaf))?;
            if value
                .as_ref()
                .is_some_and(|prior| !same_ordinary_scalar(prior, &actual))
            {
                return None;
            }
            value = Some(actual);
        }
        value
    }
}

/// An exact primitive truth operand without copying strings or rounding native integers.
/// Consumers project an already known value into this domain; no value inference happens here.
#[derive(Clone, Copy)]
pub enum TruthValue {
    Absent,
    Boolean(bool),
    Number(f64),
    TextLength(usize),
    Integer(i128),
}

impl TruthValue {
    pub fn truthy(self) -> bool {
        match self {
            Self::Absent => false,
            Self::Boolean(value) => value,
            Self::Number(value) => !(value.is_nan() || value == 0.0),
            Self::TextLength(length) => length != 0,
            Self::Integer(value) => value != 0,
        }
    }
}

/// The existing context-clone test domain, including the native literal widths. BigInt
/// literals that these clones did not previously decide remain undecided here.
pub fn literal_truthy(literal: &Literal) -> Option<bool> {
    Some(literal_value(literal)?.truthy())
}

/// Exact native integers are available for representation checks, without
/// giving them the wrapping or arithmetic semantics of any other carrier.
pub fn literal_value(literal: &Literal) -> Option<TruthValue> {
    use TruthValue as T;
    Some(match literal {
        Literal::Boolean(value) => T::Boolean(*value),
        Literal::Null | Literal::Undefined => T::Absent,
        Literal::Number(value) => T::Number(*value),
        Literal::Int32(value) => T::Integer(i128::from(*value)),
        Literal::Int64(value) => T::Integer(i128::from(*value)),
        Literal::UInt32(value) => T::Integer(i128::from(*value)),
        Literal::Byte(value) => T::Integer(i128::from(*value)),
        Literal::UInt64(value) => T::Integer(i128::from(*value)),
        Literal::String(value) => T::TextLength(value.len()),
        Literal::LoneSurrogateString(value) => T::TextLength(value.len()),
        Literal::BigInt(_) | Literal::Unset(_) => return None,
    })
}

/// Strict equality in the previously admitted literal test domain. Only Int32 has
/// the existing exact Number bridge; no wider native value becomes a JS Number.
pub fn literal_strict_equality(left: &Literal, right: &Literal) -> Option<bool> {
    fn test_constant(literal: &Literal) -> Option<Constant> {
        match literal {
            Literal::Int32(value) => Some(Constant::Number(f64::from(*value))),
            Literal::BigInt(_) | Literal::LoneSurrogateString(_) => None,
            _ => Constant::literal(literal),
        }
    }
    // Both well-formed UTF-8 strings compare identically to their UTF-16 encodings.
    // Avoid allocating normalized text for this common comparison.
    if let (Literal::String(a), Literal::String(b)) = (left, right) {
        return Some(a == b);
    }
    // Different admitted primitive kinds cannot be equal. Avoid encoding text just
    // to discover a different kind, but retain the existing unsupported domain.
    if matches!(left, Literal::String(_)) {
        return test_constant(right).map(|_| false);
    }
    if matches!(right, Literal::String(_)) {
        return test_constant(left).map(|_| false);
    }
    Some(strictly_equal(
        &test_constant(left)?,
        &test_constant(right)?,
    ))
}

/// A hash key under which Numbers that are strictly equal meet: the zeros share one. `NaN` has a
/// key though it equals nothing; [`literal_equals_nothing`] says so.
pub fn number_key(value: f64) -> u64 {
    (value + 0.0).to_bits()
}

/// Whether no value equals `literal`, itself included, strictly or loosely.
pub fn literal_equals_nothing(literal: &Literal) -> bool {
    literal_strict_equality(literal, literal) == Some(false)
}

/// `===`, or `==` where `loose`, of two literals; none where it is not told. Loose equality
/// covers the literals that [`Constant::literal`] takes.
pub fn literal_equality(left: &Literal, right: &Literal, loose: bool) -> Option<bool> {
    if loose {
        loosely_equal(&Constant::literal(left)?, &Constant::literal(right)?)
    } else {
        literal_strict_equality(left, right)
    }
}

/// The largest magnitude below which every integer is a Number.
const EXACT_INTEGERS: f64 = 9_007_199_254_740_992.0;

/// ECMAScript `Number::toString` in base ten: what `String(value)` answers, and the name of the
/// property that `value` as a key selects. Rust's own formatting is not it: that never writes an
/// exponent, so `1e21` and `1e-7` would name other properties.
pub fn number_text(value: f64) -> String {
    value.to_js_string()
}

impl Constant {
    pub fn string(text: &str) -> Self {
        Self::String(text.encode_utf16().collect())
    }

    /// The value of a literal of the typed IR. A literal of a .NET numeric type is none: its
    /// arithmetic wraps, which is not the arithmetic of a Number.
    pub fn literal(literal: &Literal) -> Option<Self> {
        Some(match literal {
            Literal::Number(value) => Self::Number(*value),
            Literal::Boolean(value) => Self::Boolean(*value),
            Literal::String(value) => Self::string(value),
            Literal::LoneSurrogateString(units) => Self::String(units.to_vec()),
            Literal::BigInt(digits) => Self::BigInt(digits.as_str().parse().ok()?),
            Literal::Null => Self::Null,
            Literal::Undefined => Self::Undefined,
            Literal::Int32(_)
            | Literal::Int64(_)
            | Literal::UInt32(_)
            | Literal::Byte(_)
            | Literal::UInt64(_)
            | Literal::Unset(_) => return None,
        })
    }

    /// A literal that keeps this value, including invalid UTF-16 and the exact Number bits.
    pub fn into_literal(self) -> Literal {
        match self {
            Self::Undefined => Literal::Undefined,
            Self::Null => Literal::Null,
            Self::Boolean(value) => Literal::Boolean(value),
            Self::Number(value) => Literal::Number(value),
            Self::String(units) => crate::literals::StringLiteral::from_units(units).into_literal(),
            Self::BigInt(value) => {
                Literal::BigInt(crate::literals::BigIntLiteral::from_i128(value))
            }
        }
    }

    pub fn number(&self) -> Option<f64> {
        match self {
            Self::Number(value) => Some(*value),
            _ => None,
        }
    }

    /// The value as an integer a Number holds exactly. `-0` is none: it is told apart from `0`.
    pub fn integer(&self) -> Option<i64> {
        let value = self.number()?;
        let negative_zero = value == 0.0 && value.is_sign_negative();
        (!negative_zero && value.fract() == 0.0 && value.abs() < EXACT_INTEGERS)
            .then_some(value as i64)
    }

    /// The text of a String value that is well formed UTF-16.
    pub fn text(&self) -> Option<String> {
        match self {
            Self::String(units) => String::from_utf16(units).ok(),
            _ => None,
        }
    }

    /// ToBoolean.
    pub fn truthy(&self) -> bool {
        match self {
            Self::Undefined | Self::Null => TruthValue::Absent,
            Self::Boolean(value) => TruthValue::Boolean(*value),
            Self::Number(value) => TruthValue::Number(*value),
            Self::String(units) => TruthValue::TextLength(units.len()),
            Self::BigInt(value) => TruthValue::Integer(*value),
        }
        .truthy()
    }

    /// ToNumber; a BigInt throws.
    fn to_number(&self) -> Option<f64> {
        Some(match self {
            Self::Undefined => f64::NAN,
            Self::Null => 0.0,
            Self::Boolean(value) => f64::from(u8::from(*value)),
            Self::Number(value) => *value,
            // A string with a lone surrogate is no numeral.
            Self::String(units) => {
                String::from_utf16(units).map_or(f64::NAN, |text| numeral(&text))
            }
            Self::BigInt(_) => return None,
        })
    }

    /// ECMAScript ToString, as UTF-8 where that representation is exact.
    /// Only an existing String with unpaired UTF-16 units can lack this view.
    pub fn coerced_text(&self) -> Option<String> {
        Some(match self {
            Self::String(_) => return self.text(),
            Self::Undefined => "undefined".to_owned(),
            Self::Null => "null".to_owned(),
            Self::Boolean(value) => value.to_string(),
            Self::Number(value) => number_text(*value),
            Self::BigInt(value) => value.to_string(),
        })
    }

    /// ECMAScript ToString in code units, including strings with lone surrogates.
    pub fn units(&self) -> Vec<u16> {
        match self {
            Self::String(units) => units.clone(),
            _ => self
                .coerced_text()
                .expect("a non-string primitive has well-formed text")
                .encode_utf16()
                .collect(),
        }
    }

    fn type_name(&self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::Null => "object",
            Self::Boolean(_) => "boolean",
            Self::Number(_) => "number",
            Self::String(_) => "string",
            Self::BigInt(_) => "bigint",
        }
    }
}

/// `operator value`, or none where the language throws or the result is not computed exactly.
pub fn unary(operator: UnaryOperator, value: &Constant) -> Option<Constant> {
    use Constant as C;
    Some(match (operator, value) {
        (UnaryOperator::UnaryNegation, C::BigInt(value)) => C::BigInt(value.checked_neg()?),
        (UnaryOperator::UnaryNegation, _) => C::Number(-value.to_number()?),
        (UnaryOperator::UnaryPlus, _) => C::Number(value.to_number()?),
        (UnaryOperator::BitwiseNot, C::BigInt(value)) => C::BigInt(!value),
        (UnaryOperator::BitwiseNot, _) => C::Number(f64::from(!value.to_number()?.to_int_32())),
        (UnaryOperator::LogicalNot, _) => C::Boolean(!value.truthy()),
        (UnaryOperator::Typeof, _) => C::string(value.type_name()),
        (UnaryOperator::Void, _) => C::Undefined,
    })
}

/// `left operator right`, or none where the language throws or the result is not computed exactly.
pub fn binary(operator: BinaryOperator, left: &Constant, right: &Constant) -> Option<Constant> {
    use BinaryOperator as Op;
    use Constant as C;
    Some(match operator {
        Op::StrictEquality => C::Boolean(strictly_equal(left, right)),
        Op::StrictInequality => C::Boolean(!strictly_equal(left, right)),
        Op::Equality => C::Boolean(loosely_equal(left, right)?),
        Op::Inequality => C::Boolean(!loosely_equal(left, right)?),
        Op::LessThan => C::Boolean(less(left, right)?.unwrap_or(false)),
        Op::GreaterThan => C::Boolean(less(right, left)?.unwrap_or(false)),
        // Why `is_some_and(!)`: an unordered pair answers false to every relation.
        Op::LessEqualThan => C::Boolean(less(right, left)?.is_some_and(|greater| !greater)),
        Op::GreaterEqualThan => C::Boolean(less(left, right)?.is_some_and(|smaller| !smaller)),
        Op::Addition if matches!(left, C::String(_)) || matches!(right, C::String(_)) => {
            let mut units = left.units();
            units.extend(right.units());
            C::String(units)
        }
        _ => match (left, right) {
            (C::BigInt(left), C::BigInt(right)) => C::BigInt(big_integer(operator, *left, *right)?),
            _ => C::Number(arithmetic(
                operator,
                left.to_number()?,
                right.to_number()?,
                true,
            )?),
        },
    })
}

/// The exact arithmetic of an ordinary Number operation already emitted as
/// one basic native operation. This consumer records only the five basic
/// arithmetic operations, not a source-level power or bitwise conversion.
pub fn basic_number_arithmetic(operator: BinaryOperator, left: f64, right: f64) -> Option<f64> {
    arithmetic(operator, left, right, false)
}

fn arithmetic(operator: BinaryOperator, left: f64, right: f64, extended: bool) -> Option<f64> {
    use BinaryOperator as Op;
    let shift = || right.to_int_32() as u32 & 31;
    Some(match operator {
        Op::Addition => left + right,
        Op::Subtraction => left - right,
        Op::Multiplication => left * right,
        Op::Division => left / right,
        // Rust's `%` keeps the sign of the dividend and answers NaN as the language does.
        Op::Remainder => left % right,
        Op::Exponential => extended.then(|| exponential(left, right)).flatten()?,
        Op::BitwiseAnd => extended.then(|| f64::from(left.to_int_32() & right.to_int_32()))?,
        Op::BitwiseOR => extended.then(|| f64::from(left.to_int_32() | right.to_int_32()))?,
        Op::BitwiseXor => extended.then(|| f64::from(left.to_int_32() ^ right.to_int_32()))?,
        Op::ShiftLeft => extended.then(|| f64::from(left.to_int_32().wrapping_shl(shift())))?,
        Op::ShiftRight => extended.then(|| f64::from(left.to_int_32() >> shift()))?,
        Op::ShiftRightZeroFill => {
            extended.then(|| f64::from((left.to_int_32() as u32) >> shift()))?
        }
        Op::LessThan
        | Op::LessEqualThan
        | Op::GreaterThan
        | Op::GreaterEqualThan
        | Op::Equality
        | Op::Inequality
        | Op::StrictEquality
        | Op::StrictInequality => return None,
    })
}

/// `**` where the engine's answer is certain. The language leaves the last bits of a general
/// power to the implementation, so only the fixed cases and exact integer powers are computed.
fn exponential(base: f64, exponent: f64) -> Option<f64> {
    if exponent == 0.0 {
        return Some(1.0);
    }
    if exponent.is_nan() || (exponent.is_infinite() && base.abs() == 1.0) {
        return Some(f64::NAN);
    }
    if let Some(power) = binary_power(base, exponent) {
        return Some(power);
    }
    if base.fract() != 0.0 || exponent.fract() != 0.0 || exponent.abs() > 1100.0 {
        return None;
    }
    let mut result = 1.0;
    for _ in 0..exponent.abs() as u32 {
        let next: f64 = result * base;
        // The rounding error of the product, which is zero only where no bit was lost.
        if !next.is_finite() || result.mul_add(base, -next) != 0.0 {
            return None;
        }
        result = next;
    }
    if exponent > 0.0 {
        Some(result)
    } else {
        // Only the reciprocal of a power of two is exact.
        let power_of_two = result.to_bits() & ((1 << 52) - 1) == 0 && result.is_normal();
        power_of_two.then(|| 1.0 / result)
    }
}

// Integer powers of a binary power have no significand rounding. Construct the
// IEEE representation directly instead of depending on a host pow approximation.
fn binary_power(base: f64, exponent: f64) -> Option<f64> {
    if !exponent.is_finite() || exponent.fract() != 0.0 || exponent.abs() > 1_000_000.0 {
        return None;
    }
    let bits = base.to_bits();
    let significand = bits & ((1u64 << 52) - 1);
    let biased = (bits >> 52) & 0x7ff;
    let binary_exponent = match biased {
        0 if significand.is_power_of_two() => i64::from(significand.trailing_zeros()) - 1074,
        1..=2046 if significand == 0 => biased as i64 - 1023,
        _ => return None,
    };
    let exponent = exponent as i64;
    let power = binary_exponent * exponent;
    let magnitude = match power {
        ..=-1075 => 0,
        -1074..=-1023 => 1u64 << (power + 1074),
        -1022..=1023 => ((power + 1023) as u64) << 52,
        1024.. => 0x7ff0_0000_0000_0000,
    };
    let sign = if exponent % 2 != 0 {
        bits & (1u64 << 63)
    } else {
        0
    };
    Some(f64::from_bits(magnitude | sign))
}

fn big_integer(operator: BinaryOperator, left: i128, right: i128) -> Option<i128> {
    use BinaryOperator as Op;
    match operator {
        Op::Addition => left.checked_add(right),
        Op::Subtraction => left.checked_sub(right),
        Op::Multiplication => left.checked_mul(right),
        // Division by zero throws, as does a negative exponent.
        Op::Division => left.checked_div(right),
        Op::Remainder => left.checked_rem(right),
        Op::Exponential => left.checked_pow(u32::try_from(right).ok()?),
        Op::BitwiseAnd => Some(left & right),
        Op::BitwiseOR => Some(left | right),
        Op::BitwiseXor => Some(left ^ right),
        Op::ShiftLeft
        | Op::ShiftRight
        | Op::ShiftRightZeroFill
        | Op::LessThan
        | Op::LessEqualThan
        | Op::GreaterThan
        | Op::GreaterEqualThan
        | Op::Equality
        | Op::Inequality
        | Op::StrictEquality
        | Op::StrictInequality => None,
    }
}

/// IsStrictlyEqual: `NaN` equals nothing and the zeros equal each other.
fn strictly_equal(left: &Constant, right: &Constant) -> bool {
    left == right
}

fn loosely_equal(left: &Constant, right: &Constant) -> Option<bool> {
    use Constant as C;
    Some(match (left, right) {
        (C::Undefined | C::Null, C::Undefined | C::Null) => true,
        (C::Undefined | C::Null, _) | (_, C::Undefined | C::Null) => false,
        (C::Number(_), C::Number(_))
        | (C::String(_), C::String(_))
        | (C::Boolean(_), C::Boolean(_))
        | (C::BigInt(_), C::BigInt(_)) => left == right,
        // A BigInt against another type compares mathematical values, which is not computed here.
        (C::BigInt(_), _) | (_, C::BigInt(_)) => return None,
        _ => left.to_number()? == right.to_number()?,
    })
}

/// IsLessThan: the inner none is the unordered answer of a comparison with `NaN`.
fn less(left: &Constant, right: &Constant) -> Option<Option<bool>> {
    use Constant as C;
    Some(match (left, right) {
        (C::String(left), C::String(right)) => Some(left < right),
        (C::BigInt(left), C::BigInt(right)) => Some(left < right),
        (C::BigInt(_), _) | (_, C::BigInt(_)) => return None,
        _ => {
            let (left, right) = (left.to_number()?, right.to_number()?);
            left.partial_cmp(&right).map(|order| order.is_lt())
        }
    })
}

/// StringToNumber.
fn numeral(text: &str) -> f64 {
    // Why checked here: `string_to_number` reads `0x+41` as 65, and JavaScript as no number.
    if let [b'0', b'x' | b'X' | b'o' | b'O' | b'b' | b'B', b'+', ..] = text
        .trim_start_matches(|c: char| c.is_whitespace() || c == '\u{feff}')
        .as_bytes()
    {
        return f64::NAN;
    }
    text.string_to_number()
}

/// ToIntegerOrInfinity of a Number. Adding +0 turns -0 into +0 and leaves every other value.
pub fn integer_or_infinity(number: f64) -> f64 {
    if number.is_nan() {
        0.0
    } else {
        number.trunc() + 0.0
    }
}

fn clamp_index(index: f64, length: usize) -> usize {
    let length = length as f64;
    if index <= 0.0 {
        0
    } else if index >= length {
        length as usize
    } else {
        index as usize
    }
}

/// The ECMAScript non-relative integer count clamped to a sequence length.
pub fn clamped_count(number: f64, length: usize) -> usize {
    clamp_index(integer_or_infinity(number), length)
}

/// The ECMAScript relative index of a Number in a sequence of known length.
pub fn relative_index(index: f64, length: usize) -> usize {
    let index = integer_or_infinity(index);
    if index < 0.0 {
        clamp_index(length as f64 + index, length)
    } else {
        clamp_index(index, length)
    }
}

mod strings;
pub use strings::{
    FOLDED_STRING_LIMIT, TRIM_UNITS, string_from_char_code, string_search, string_slice,
    string_to_string, string_transform,
};

/// The constant of an expression that reads nothing: literals, operators and admitted
/// pure calls on closed operands.
pub fn closed(expression: &Expr) -> Option<Constant> {
    evaluate(expression, &mut |_| None)
}

/// `toUdonFloat` of a known Number: non-finite input becomes +0; a finite input rounds to Single,
/// so overflow reaches infinity and a tiny negative keeps its sign.
pub fn udon_float(number: f64) -> f32 {
    if number.is_finite() {
        number as f32
    } else {
        0.0
    }
}

/// The Singles of a compile-time vector: of a named one such as `Vector3.zero`, of a `new Vector3`
/// or `new Vector2` whose every argument is one, or the one of the `UdonFloat` of a constant.
pub fn singles(expression: &Expr) -> Option<Vec<f32>> {
    let width = |kind: NativeKind| if kind == NativeKind::Vector3 { 3 } else { 2 };
    match &expression.kind {
        ExprKind::Get {
            target: FieldTarget::Native(NativeMember::VectorConstant(kind, constant)),
            receiver: None,
        } => Some(constant.components()[..width(*kind)].to_vec()),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::UdonConvert(UdonConverter::ToUdonFloat)),
            receiver: None,
            arguments,
        } => Some(vec![udon_float(closed(arguments.first()?)?.number()?)]),
        ExprKind::New {
            target: NewTarget::Native(constructor),
            arguments,
        } => {
            let width = match constructor {
                NativeConstructor::Vector3 => width(NativeKind::Vector3),
                NativeConstructor::Vector2 => width(NativeKind::Vector2),
                NativeConstructor::External(_)
                | NativeConstructor::List
                | NativeConstructor::Dictionary
                | NativeConstructor::Token(_)
                | NativeConstructor::TokenEnum(_)
                | NativeConstructor::TokenNative(_)
                | NativeConstructor::TokenNull => return None,
            };
            let components = arguments
                .iter()
                .map(|argument| match singles(argument)?.as_slice() {
                    [single] => Some(*single),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            (components.len() == width).then_some(components)
        }
        ExprKind::Get { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => None,
    }
}

/// The value of `expr`, asking `leaf` for what is no operator over literals. Operands are
/// evaluated only where the language evaluates them, so a caller may drop the whole expression
/// when `leaf` answers only for reads without effects.
pub fn evaluate(expr: &Expr, leaf: &mut dyn FnMut(&Expr) -> Option<Constant>) -> Option<Constant> {
    match &expr.kind {
        ExprKind::Literal(literal) => Constant::literal(literal),
        ExprKind::Unary { operator, argument } => unary(*operator, &evaluate(argument, leaf)?),
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            let left = evaluate(left, leaf)?;
            binary(*operator, &left, &evaluate(right, leaf)?)
        }
        ExprKind::Logical {
            operator,
            left,
            right,
        } => {
            let left = evaluate(left, leaf)?;
            let decided = match operator {
                LogicalOperator::And => !left.truthy(),
                LogicalOperator::Or => left.truthy(),
                LogicalOperator::Coalesce => !matches!(left, Constant::Undefined | Constant::Null),
            };
            if decided {
                Some(left)
            } else {
                evaluate(right, leaf)
            }
        }
        ExprKind::Conditional { test, yes, no } => {
            if evaluate(test, leaf)?.truthy() {
                evaluate(yes, leaf)
            } else {
                evaluate(no, leaf)
            }
        }
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringSearch(operation)),
            receiver,
            arguments,
        } => string_search(*operation, receiver.as_deref(), arguments, &mut |operand| {
            evaluate(operand, leaf)
        })
        .or_else(|| leaf(expr)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringTransform(operation)),
            receiver,
            arguments,
        } => string_transform(*operation, receiver.as_deref(), arguments, &mut |operand| {
            evaluate(operand, leaf)
        })
        .or_else(|| leaf(expr)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringSlice),
            receiver,
            arguments,
        } => string_slice(receiver.as_deref(), arguments, &mut |operand| {
            evaluate(operand, leaf)
        })
        .or_else(|| leaf(expr)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringFromCharCode),
            arguments,
            ..
        } => string_from_char_code(arguments, &mut |operand| evaluate(operand, leaf))
            .or_else(|| leaf(expr)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringToString { .. }),
            receiver,
            arguments,
        } => string_to_string(receiver.as_deref(), arguments, &mut |operand| {
            evaluate(operand, leaf)
        })
        .or_else(|| leaf(expr)),
        ExprKind::Call { .. } => leaf(expr),
        _ => leaf(expr),
    }
}
