//! Typed integer intervals shared by the range, extent and length analyses.
use crate::{BinaryOperator, ScalarKind, UnaryOperator, ValueType};
use oxc_ecmascript::ToInt32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntegerKind {
    Number,
    Int32,
    BigInt,
}

/// AND keeps only bits set by both operands. A nonnegative operand bounds the result even
/// when the other operand is an arbitrary signed BigInt of unbounded width.
fn bigint_and_interval(operands: impl IntoIterator<Item = (i128, i128)>) -> Option<(i128, i128)> {
    let high = operands
        .into_iter()
        .filter(|(low, _)| *low >= 0)
        .map(|(_, high)| high)
        .min()?;
    Some((0, high))
}

/// The interval of a bitwise operator or shift on two bigints. A bigint behaves as an infinite
/// two's complement integer, so an operand without a sign bit bounds `&`, and the bits an
/// operand can set bound `|` and `^`. A shift count is the exact second operand: a negative
/// one would shift the other way, and one of 64 or more cannot give a result in range, so
/// neither is given an interval. Operands must lie within 64 bits, signed or unsigned, so
/// that the corners of a shift fit `i128`.
pub fn bigint_bitwise_interval(
    op: BinaryOperator,
    (a, b): (i128, i128),
    (c, d): (i128, i128),
) -> Option<(i128, i128)> {
    const LIMIT: i128 = 1 << 64;
    if [a, b].iter().any(|value| value.abs() > LIMIT) {
        return None;
    }
    // The mask of every bit a value up to `high` can set.
    let mask = |high: i128| (((high + 1) as u128).next_power_of_two() - 1) as i128;
    match op {
        BinaryOperator::BitwiseAnd => bigint_and_interval([(a, b), (c, d)]),
        BinaryOperator::BitwiseOR if a >= 0 && c >= 0 => Some((a.max(c), mask(b.max(d)))),
        BinaryOperator::BitwiseXor if a >= 0 && c >= 0 => Some((0, mask(b.max(d)))),
        BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight if c >= 0 && d < 64 => {
            let shift = |value: i128, count: i128| {
                if op == BinaryOperator::ShiftLeft {
                    value << count
                } else {
                    value >> count
                }
            };
            // Monotone in the operand, and in the count for a fixed operand, so the corners bound it.
            let corners = [shift(a, c), shift(a, d), shift(b, c), shift(b, d)];
            Some((*corners.iter().min()?, *corners.iter().max()?))
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Range {
    pub min: i64,
    pub max: i64,
    pub kind: IntegerKind,
}
impl Range {
    pub fn new(min: i128, max: i128) -> Option<Self> {
        const EXACT: i128 = (1_i128 << 53) - 1;
        (min <= max && min >= -EXACT && max <= EXACT).then_some(Self {
            min: min as i64,
            max: max as i64,
            kind: IntegerKind::Number,
        })
    }
    pub fn number(n: f64) -> Option<Self> {
        (n.is_finite() && n.fract() == 0.0)
            .then(|| Self::new(n as i128, n as i128))
            .flatten()
    }
    pub fn join(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
            kind: self.kind,
        }
    }
    /// Whether both ends are Int32 values. The kind is the caller's to ask.
    pub fn fits_int32(self) -> bool {
        self.min >= i64::from(i32::MIN) && self.max <= i64::from(i32::MAX)
    }
    pub fn cast(self, kind: IntegerKind) -> Option<Self> {
        if kind == IntegerKind::Int32 && !self.fits_int32() {
            return None;
        }
        Some(Self { kind, ..self })
    }
    pub fn typed_join(self, other: Self) -> Option<Self> {
        (self.kind == other.kind).then(|| self.join(other))
    }
    pub fn unary(self, operator: UnaryOperator) -> Option<Self> {
        match operator {
            UnaryOperator::UnaryPlus => Some(self),
            UnaryOperator::UnaryNegation => Self::new(-i128::from(self.max), -i128::from(self.min))
                .and_then(|value| value.cast(self.kind)),
            // `~x` is `-x - 1` for the Int32 value `x` becomes; a wider operand wraps first.
            UnaryOperator::BitwiseNot if self.kind != IntegerKind::BigInt && self.fits_int32() => {
                Self::new(-i128::from(self.max) - 1, -i128::from(self.min) - 1)
                    .and_then(|value| value.cast(self.kind))
            }
            _ => None,
        }
    }
    /// A known displacement in the value's own arithmetic. Missing when the result
    /// could leave the exact integer domain or wrap in the destination kind.
    pub fn displaced(self, by: i64) -> Option<Self> {
        self.binary(
            BinaryOperator::Addition,
            Self {
                min: by,
                max: by,
                kind: self.kind,
            },
        )
    }
    pub fn binary(self, op: BinaryOperator, rhs: Self) -> Option<Self> {
        // A `UdonInt` meeting a plain bigint is bigint arithmetic, whose result is a bigint: the
        // Int32 operand is an exact integer, so the interval of the sum is the same.
        let (left, rhs) = match (self.kind, rhs.kind) {
            (IntegerKind::Int32, IntegerKind::BigInt) => (self.cast(IntegerKind::BigInt)?, rhs),
            (IntegerKind::BigInt, IntegerKind::Int32) => (self, rhs.cast(IntegerKind::BigInt)?),
            _ => (self, rhs),
        };
        if left.kind != rhs.kind {
            return None;
        }
        let (a, b, c, d) = (
            left.min as i128,
            left.max as i128,
            rhs.min as i128,
            rhs.max as i128,
        );
        let result = match op {
            BinaryOperator::Addition => Self::new(a + c, b + d),
            BinaryOperator::Subtraction => Self::new(a - d, b - c),
            BinaryOperator::Multiplication => {
                let products = [a * c, a * d, b * c, b * d];
                Self::new(*products.iter().min()?, *products.iter().max()?)
            }
            // The remainder takes the dividend's sign and is smaller in magnitude than the divisor,
            // so the largest divisor bounds it. A divisor that can be zero gives NaN, which a
            // Range cannot denote, so its lower bound has to be positive.
            BinaryOperator::Remainder if c > 0 => {
                if a >= 0 {
                    Self::new(0, b.min(d - 1))
                } else if b <= 0 {
                    Self::new(a.max(1 - d), 0)
                } else {
                    Self::new(a.max(1 - d), b.min(d - 1))
                }
            }
            // A bigint quotient truncates toward zero, and is monotonic in each operand while the
            // divisor keeps one sign, so the corners bound it.
            BinaryOperator::Division if left.kind == IntegerKind::BigInt && (c > 0 || d < 0) => {
                let quotients = [a / c, a / d, b / c, b / d];
                Self::new(*quotients.iter().min()?, *quotients.iter().max()?)
            }
            BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOR
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
                if left.kind == IntegerKind::BigInt =>
            {
                Self::bigint_bitwise(op, (a, b), (c, d))
            }
            _ => None,
        };
        result.and_then(|range| range.cast(left.kind))
    }
    /// An AND of two independently authenticated BigInt operands. Missing ranges say nothing
    /// about their sign or width; a nonnegative tracked operand alone bounds the result.
    pub fn bigint_and(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        let known = [a, b];
        if known
            .into_iter()
            .flatten()
            .any(|range| range.kind != IntegerKind::BigInt)
        {
            return None;
        }
        let (min, max) = bigint_and_interval(
            known
                .into_iter()
                .flatten()
                .map(|range| (i128::from(range.min), i128::from(range.max))),
        )?;
        Self::new(min, max)?.cast(IntegerKind::BigInt)
    }
    /// The interval of a bitwise operator or shift on two bigints, as `Range` keeps it.
    fn bigint_bitwise(op: BinaryOperator, left: (i128, i128), right: (i128, i128)) -> Option<Self> {
        let (min, max) = bigint_bitwise_interval(op, left, right)?;
        Self::new(min, max)
    }
    pub fn restrict(mut self, operator: BinaryOperator, right: Self) -> Option<Self> {
        use BinaryOperator as Op;
        match operator {
            Op::LessThan => self.max = self.max.min(right.max.saturating_sub(1)),
            Op::LessEqualThan => self.max = self.max.min(right.max),
            Op::GreaterThan => self.min = self.min.max(right.min.saturating_add(1)),
            Op::GreaterEqualThan => self.min = self.min.max(right.min),
            Op::Equality | Op::StrictEquality => {
                self.min = self.min.max(right.min);
                self.max = self.max.min(right.max);
            }
            Op::Inequality | Op::StrictInequality if right.min == right.max => {
                // Interval subtraction can represent an excluded endpoint,
                // but an interior hole must remain overapproximated.
                if self.min == right.min {
                    self.min += 1;
                }
                if self.max == right.max {
                    self.max -= 1;
                }
            }
            _ => {}
        }
        (self.min <= self.max).then_some(self)
    }
    pub fn compare(self, op: BinaryOperator, rhs: Self) -> Option<bool> {
        use BinaryOperator as Op;
        // Every Range denotes exact finite integers. Relational order is
        // shared across numeric carriers; equality and arithmetic are not.
        if self.kind != rhs.kind
            && !matches!(
                op,
                Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan
            )
        {
            return None;
        }
        let disjoint = self.max < rhs.min || rhs.max < self.min;
        let equal = self.min == self.max && self == rhs;
        match op {
            Op::Equality | Op::StrictEquality if equal || disjoint => Some(equal),
            Op::Inequality | Op::StrictInequality if equal || disjoint => Some(!equal),
            Op::LessThan if self.max < rhs.min => Some(true),
            Op::LessThan if self.min >= rhs.max => Some(false),
            Op::LessEqualThan if self.max <= rhs.min => Some(true),
            Op::LessEqualThan if self.min > rhs.max => Some(false),
            Op::GreaterThan => rhs.compare(Op::LessThan, self),
            Op::GreaterEqualThan => rhs.compare(Op::LessEqualThan, self),
            _ => None,
        }
    }
    pub fn matches_type(self, ty: ValueType) -> bool {
        match self.kind {
            IntegerKind::Number => ty == ValueType::plain(ScalarKind::Number),
            IntegerKind::Int32 => ty == ValueType::plain(ScalarKind::UdonInt),
            IntegerKind::BigInt => false,
        }
    }
    /// The ECMAScript ToInt32 of the single integer the range holds, when it holds only one.
    pub fn int32_constant(self) -> Option<i32> {
        (self.min == self.max).then(|| (self.min as f64).to_int_32())
    }
    pub fn array_length(self) -> bool {
        self.min >= 0 && self.max <= i64::from(i32::MAX)
    }
    pub fn array_index(self) -> bool {
        self.min >= 0 && self.max < i64::from(i32::MAX)
    }
    /// Whether a store at the index can grow a sparse array to hold it. The index `i32::MAX` is
    /// admitted: its length `2^31` does not fit an Int32, and the checked conversion that sizes
    /// the array fails there like any allocation the VM cannot satisfy.
    pub fn growth_index(self) -> bool {
        self.min >= 0 && self.max <= i64::from(i32::MAX)
    }
}

/// What the range analysis knows of one whole value: each of its ends, either of which may be
/// open, and whether it can be zero. An open end is held as the `i64` limit, which no exact
/// integer of the analysis reaches.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bounds {
    span: Range,
    nonzero: bool,
}
impl From<Range> for Bounds {
    fn from(span: Range) -> Self {
        Self {
            span,
            nonzero: false,
        }
    }
}
impl Bounds {
    /// A whole value of which neither end is known.
    pub fn open(kind: IntegerKind) -> Self {
        Range {
            min: i64::MIN,
            max: i64::MAX,
            kind,
        }
        .into()
    }
    pub fn kind(self) -> IntegerKind {
        self.span.kind
    }
    /// The interval, where both ends are known.
    pub fn closed(&self) -> Option<&Range> {
        (self.span.min != i64::MIN && self.span.max != i64::MAX).then_some(&self.span)
    }
    pub fn excludes_zero(self) -> bool {
        self.nonzero || self.span.min > 0 || self.span.max < 0
    }
    pub fn never_negative(self) -> bool {
        self.span.min >= 0
    }
    /// The stored interval, for a writer that knows both ends.
    pub fn span_mut(&mut self) -> &mut Range {
        &mut self.span
    }
    /// This value, which is also not zero where `other` is not.
    pub fn and_nonzero(self, other: Option<Self>) -> Option<Self> {
        if other.is_some_and(Self::excludes_zero) {
            self.without_zero()
        } else {
            Some(self)
        }
    }
    /// `None` where no value is left.
    pub fn without_zero(mut self) -> Option<Self> {
        self.nonzero = true;
        if self.span.min == 0 {
            self.span.min = 1;
        }
        if self.span.max == 0 {
            self.span.max = -1;
        }
        (self.span.min <= self.span.max).then_some(self)
    }
    /// What holds where `self <operator> right` does; `None` where nothing can.
    pub fn restrict(self, operator: BinaryOperator, right: Range) -> Option<Self> {
        let next = Self {
            span: self.span.restrict(operator, right)?,
            nonzero: self.nonzero,
        };
        let differs_from_zero = matches!(
            operator,
            BinaryOperator::Inequality | BinaryOperator::StrictInequality
        ) && right.min == 0
            && right.max == 0;
        if differs_from_zero || next.excludes_zero() {
            next.without_zero()
        } else {
            Some(next)
        }
    }
    /// What holds of either value; `None` for two kinds.
    pub fn join(self, other: Self) -> Option<Self> {
        Some(Self {
            span: self.span.typed_join(other.span)?,
            nonzero: self.excludes_zero() && other.excludes_zero(),
        })
    }
}
