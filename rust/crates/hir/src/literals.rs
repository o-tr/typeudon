//! Shared interpretations of HIR literals.
//!
//! `-0` is rejected rather than read as `0`: the two differ in `1 / x`, `Object.is` and
//! `Math.sign`, and a recognizer that matches "the literal zero" or a rewrite that spells a new
//! literal from the value would otherwise change a `-0` into a `0`. The range domain
//! (`integer_ranges::literal_range`) does not use this reader: it merges both zeros on purpose
//! and leaves the sign to the negative-zero analysis. The ToInt32 mask reader and the
//! bit-pattern constant evaluator read bits, not values, and are separate for that reason.

use crate::{Expr, ExprKind, Literal, ScalarKind, UnaryOperator, ValueType};
use std::cmp::Ordering;

/// Exact cooked ECMAScript string text. Keep ordinary UTF-8 in its existing
/// representation and use code units only where Rust String cannot hold the text.
/// Both source string literals and template segments enter this shared carrier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StringLiteral {
    Utf8(String),
    LoneSurrogate(std::sync::Arc<[u16]>),
}

impl StringLiteral {
    pub fn from_units(units: Vec<u16>) -> Self {
        match String::from_utf16(&units) {
            Ok(text) => Self::Utf8(text),
            Err(_) => Self::LoneSurrogate(units.into()),
        }
    }

    /// A parser already exposes exact UTF-8 where possible. The code-unit
    /// projection is needed only when that view is unavailable.
    pub fn from_text_or_units(text: Option<&str>, units: impl FnOnce() -> Vec<u16>) -> Self {
        match text {
            Some(text) => text.into(),
            None => Self::from_units(units()),
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Utf8(text) => Some(text),
            Self::LoneSurrogate(_) => None,
        }
    }

    pub fn is_ascii(&self) -> bool {
        self.as_str().is_some_and(str::is_ascii)
    }

    pub fn into_literal(self) -> Literal {
        match self {
            Self::Utf8(text) => Literal::String(text),
            Self::LoneSurrogate(units) => Literal::LoneSurrogateString(units),
        }
    }
}

impl From<String> for StringLiteral {
    fn from(value: String) -> Self {
        Self::Utf8(value)
    }
}

impl From<&str> for StringLiteral {
    fn from(value: &str) -> Self {
        value.to_owned().into()
    }
}

/// ECMAScript array indices are integral Number keys from zero through 2^32 - 2.
/// This is the language key domain, not the compiler's smaller allocation limit.
pub fn is_ecmascript_array_index(number: f64) -> bool {
    number >= 0.0 && number.fract() == 0.0 && number < f64::from(u32::MAX)
}

/// A finite constant Number key that denotes an own property, not an array element.
/// The shared evaluator recognizes equivalent spellings and expressions without
/// assuming a value for a local or field.
pub fn constant_numeric_array_property(index: &Expr) -> bool {
    crate::constant::evaluate(index, &mut |_| None)
        .and_then(|value| value.number())
        .is_some_and(|number| number.is_finite() && !is_ecmascript_array_index(number))
}

/// A mathematical BigInt literal, retaining the canonical decimal text used by
/// the runtime and the sign established when the literal is issued.
#[derive(Clone)]
pub struct BigIntLiteral {
    text: Box<str>,
    sign: Ordering,
}

impl std::fmt::Debug for BigIntLiteral {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.text, f)
    }
}

/// The single canonical decimal magnitude and sign. Oxc (or the checked
/// literal value) has already decoded the literal's radix.
fn decimal_parts(digits: &str, negative: bool) -> Option<(Ordering, &str)> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let digits = digits.trim_start_matches('0');
    let sign = if digits.is_empty() {
        Ordering::Equal
    } else if negative {
        Ordering::Less
    } else {
        Ordering::Greater
    };
    Some((sign, digits))
}

impl BigIntLiteral {
    /// Issue a literal from decoded decimal digits, including arbitrary width.
    pub fn from_decimal_digits(digits: &str, negative: bool) -> Option<Self> {
        let (sign, digits) = decimal_parts(digits, negative)?;
        if sign == Ordering::Equal {
            return Some(Self::from_i128(0));
        }
        let text = if negative {
            format!("-{digits}")
        } else {
            digits.to_owned()
        };
        Some(Self {
            text: text.into_boxed_str(),
            sign,
        })
    }

    /// A synthesized or folded literal whose mathematical integer is known.
    pub fn from_i128(value: i128) -> Self {
        Self {
            text: value.to_string().into_boxed_str(),
            sign: value.cmp(&0),
        }
    }

    pub fn sign(&self) -> Ordering {
        self.sign
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }

    pub fn into_text(self) -> String {
        self.text.into_string()
    }
}

/// The mathematical sign of a BigInt literal operand. The native Int32
/// literal bridge denotes that same integer in a different carrier.
pub fn bigint_literal_sign(expr: &Expr) -> Option<Ordering> {
    match &expr.kind {
        ExprKind::Literal(Literal::BigInt(literal)) => Some(literal.sign()),
        ExprKind::Literal(Literal::Int32(value)) => Some(value.cmp(&0)),
        _ => None,
    }
}

impl Literal {
    /// The type of the value produced by this literal.
    pub fn value_type(&self) -> ValueType {
        match self {
            Literal::Number(_) => ValueType::plain(ScalarKind::Number),
            Literal::Boolean(_) => ValueType::plain(ScalarKind::Boolean),
            Literal::String(_) | Literal::LoneSurrogateString(_) => {
                ValueType::plain(ScalarKind::String)
            }
            Literal::Int32(_) => ValueType::plain(ScalarKind::UdonInt),
            Literal::Int64(_) => ValueType::plain(ScalarKind::UdonLong),
            Literal::UInt32(_) => ValueType::plain(ScalarKind::UdonUInt),
            Literal::Byte(_) => ValueType::plain(ScalarKind::UdonByte),
            Literal::UInt64(_) => ValueType::plain(ScalarKind::UdonULong),
            Literal::BigInt(_) => ValueType::plain(ScalarKind::BigInt),
            Literal::Null => ValueType::NULL,
            Literal::Undefined => ValueType::UNDEFINED,
            Literal::Unset(payload) => ValueType {
                payload: Some(*payload),
                null: false,
                undefined: false,
            },
        }
    }
}

/// Check each value a conditional can produce. A literal null carries no value
/// to prove; an unknown value (including one with no known allocation) still
/// has to pass the present-value proof.
pub fn null_or_present_alternatives(expr: &Expr, present: &impl Fn(&Expr) -> bool) -> bool {
    all_conditional_values(expr, &mut |value| {
        matches!(value.direct_literal(), Some(Literal::Null)) || present(value)
    })
}

/// Require a proof for each result operand of a conditional, not for its
/// condition. Consumers decide which actual value (including absence) qualifies.
pub fn all_conditional_values<'p>(
    expr: &'p Expr,
    proof: &mut impl FnMut(&'p Expr) -> bool,
) -> bool {
    match &expr.kind {
        ExprKind::Conditional { yes, no, .. } => {
            all_conditional_values(yes, proof) && all_conditional_values(no, proof)
        }
        _ => proof(expr),
    }
}

/// The largest magnitude every `f64` integer below is exact in `i64`.
const EXACT: f64 = 9_007_199_254_740_992.0;

/// The integer a literal, or a negated literal, denotes: a finite whole Number other than `-0`,
/// or an Int32. Callers bound the result to what they can handle.
pub fn integer_literal(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::Literal(Literal::Number(n))
            if n.is_finite() && n.fract() == 0.0 && n.abs() < EXACT && !is_negative_zero(*n) =>
        {
            Some(*n as i64)
        }
        ExprKind::Literal(Literal::Int32(n)) => Some(i64::from(*n)),
        // `-0` spelled as a negation of `0` is the same `-0`.
        ExprKind::Unary {
            operator: UnaryOperator::UnaryNegation,
            argument,
        } => integer_literal(argument).filter(|n| *n != 0).map(|n| -n),
        _ => None,
    }
}

/// What a reader of a Number constant makes of `-0`, which no Int32 is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NegativeZero {
    Zero,
    Refused,
}

/// The Int32 a Number is, where it is a whole number between the ends of Int32.
pub fn int32_value(n: f64, negative_zero: NegativeZero) -> Option<i32> {
    let fits = n.fract() == 0.0
        && (f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&n)
        && (negative_zero == NegativeZero::Zero || !is_negative_zero(n));
    fits.then_some(n as i32)
}

/// The nonnegative Int32 a Number is, where negative zero counts as zero.
/// This proves only the numeric value, not how an expression produced it.
pub fn nonnegative_int32_value(n: f64) -> Option<i32> {
    int32_value(n, NegativeZero::Zero).filter(|value| *value >= 0)
}

fn is_negative_zero(n: f64) -> bool {
    n == 0.0 && n.is_sign_negative()
}
