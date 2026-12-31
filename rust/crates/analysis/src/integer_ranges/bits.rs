//! Facts about the 32-bit word produced by ECMAScript Number coercion.
//! The same word is read by ToInt32 and ToUint32; its interpretation is
//! chosen by the consumer, never by the masks. At most one set bit is a
//! separate relational component: joining 1 and 2 must not lose it.
use super::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Bits {
    zero: u32,
    one: u32,
    single: bool,
}

impl Bits {
    pub(super) const TOP: Self = Self {
        zero: 0,
        one: 0,
        single: false,
    };
    pub(super) fn exact(word: u32) -> Self {
        Self {
            zero: !word,
            one: word,
            single: word.count_ones() <= 1,
        }
    }

    pub(super) fn from_range(range: Range) -> Self {
        if range.kind != IntegerKind::Number {
            return Self::default();
        }
        const MODULUS: i64 = 1 << 32;
        if range.min.div_euclid(MODULUS) != range.max.div_euclid(MODULUS) {
            return Self::default();
        }
        let low = range.min as u32;
        let high = range.max as u32;
        if low == high {
            return Self::exact(low);
        }
        let varying = u32::MAX
            .checked_shr((low ^ high).leading_zeros())
            .unwrap_or(0);
        Self {
            zero: !(high | varying),
            one: low & !varying,
            single: false,
        }
    }

    pub(super) fn at_most_one(self) -> bool {
        self.single || (!self.zero).count_ones() <= 1
    }

    pub(super) fn only_single(self) -> Self {
        Self {
            single: self.at_most_one(),
            ..Self::default()
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        Self {
            zero: self.zero & other.zero,
            one: self.one & other.one,
            single: self.at_most_one() && other.at_most_one(),
        }
    }

    pub(super) fn meet(self, other: Self) -> Self {
        Self {
            zero: self.zero | other.zero,
            one: self.one | other.one,
            single: self.at_most_one() || other.at_most_one(),
        }
    }

    pub(super) fn clear(mask: u32) -> Self {
        Self {
            zero: mask,
            ..Self::default()
        }
    }

    pub(super) fn not(self) -> Self {
        Self {
            zero: self.one,
            one: self.zero,
            single: false,
        }
    }

    pub(super) fn binary(self, operator: BinaryOperator, other: Self) -> Self {
        use BinaryOperator as Op;
        match operator {
            Op::BitwiseAnd => Self {
                zero: self.zero | other.zero,
                one: self.one & other.one,
                single: self.at_most_one() || other.at_most_one(),
            },
            Op::BitwiseOR => Self {
                zero: self.zero & other.zero,
                one: self.one | other.one,
                single: (self.zero == u32::MAX && other.at_most_one())
                    || (other.zero == u32::MAX && self.at_most_one()),
            },
            Op::BitwiseXor => Self {
                zero: (self.zero & other.zero) | (self.one & other.one),
                one: (self.zero & other.one) | (self.one & other.zero),
                single: (self.zero == u32::MAX && other.at_most_one())
                    || (other.zero == u32::MAX && self.at_most_one()),
            },
            Op::ShiftLeft | Op::ShiftRight | Op::ShiftRightZeroFill => {
                let mut result = None;
                for count in 0..32 {
                    if count & other.zero != 0 || count & other.one & 31 != other.one & 31 {
                        continue;
                    }
                    let shifted = self.shift(operator, count);
                    result = Some(result.map_or(shifted, |old: Self| old.join(shifted)));
                }
                result.unwrap_or_default()
            }
            _ => Self::default(),
        }
    }

    fn shift(self, operator: BinaryOperator, count: u32) -> Self {
        use BinaryOperator as Op;
        let single = self.at_most_one();
        if count == 0 {
            return self;
        }
        match operator {
            Op::ShiftLeft => Self {
                zero: (self.zero << count) | ((1_u32 << count) - 1),
                one: self.one << count,
                single,
            },
            Op::ShiftRightZeroFill => Self {
                zero: (self.zero >> count) | (u32::MAX << (32 - count)),
                one: self.one >> count,
                single,
            },
            Op::ShiftRight => Self {
                zero: ((self.zero as i32) >> count) as u32,
                one: ((self.one as i32) >> count) as u32,
                single: single && self.zero & (1 << 31) != 0,
            },
            _ => unreachable!(),
        }
    }

    /// Project a comparison on the word back onto a known exact-integer
    /// interval. Signed ordering is unsigned ordering with the sign bit
    /// flipped. No inverse is assumed for wrapped or fractional Numbers.
    pub(super) fn guard_hull(self, range: Range) -> Option<Range> {
        if range.kind != IntegerKind::Number {
            return Some(range);
        }
        let flip = if range.min >= 0 && range.max <= i64::from(u32::MAX) {
            0
        } else if range.fits_int32() {
            1_u32 << 31
        } else {
            return Some(range);
        };
        let zero = (self.zero & !flip) | (self.one & flip);
        let one = (self.one & !flip) | (self.zero & flip);
        if zero & one != 0 {
            return None;
        }
        let lo = range.min as u32 ^ flip;
        let hi = range.max as u32 ^ flip;
        let first = next_matching(lo, zero, one)?;
        let last = !next_matching(!hi, one, zero)?;
        if first > last {
            return None;
        }
        let decode = |v| {
            if flip == 0 {
                i64::from(v)
            } else {
                i64::from((v ^ flip) as i32)
            }
        };
        Some(Range {
            min: decode(first),
            max: decode(last),
            ..range
        })
    }

    /// The period containing the ends of the entry interval, from the highest
    /// bit newly constrained by a branch. These are *proposals* for a loop
    /// invariant search, not bounds on a coerced Number. The actual back edges
    /// must still prove the proposed interval, including every step past a test.
    pub(super) fn branch_period(self, before: Self, entry: Range) -> Option<(i64, i64)> {
        if entry.kind != IntegerKind::Number || !entry.fits_int32() {
            return None;
        }
        let changed = (self.zero & !before.zero) | (self.one & !before.one);
        let bit = 1_i64 << changed.checked_ilog2()?;
        let period = bit * 2;
        let lower = (entry.min - bit).div_euclid(period) * period + bit;
        let upper = entry.max.div_euclid(period) * period + period - 1;
        Some((lower, upper))
    }

    /// What an operand of `a | b` must have when the result is `self`: a bit clear in the result
    /// is clear in both operands, while a bit set in the result does not say which operand set it.
    pub(super) fn or_operand(self) -> Self {
        Self {
            zero: self.zero,
            one: 0,
            single: false,
        }
    }

    /// What `x` must have when `x & mask` is `self`, or `None` when `self` has a bit set outside
    /// the mask (no `x` gives it).
    pub(super) fn before_mask(self, mask: u32) -> Option<Self> {
        (self.one & !mask == 0).then_some(Self {
            zero: self.zero & mask,
            one: self.one,
            single: false,
        })
    }

    /// What `x` must have when `x >> count` or `x >>> count` is `self`: result bit `i` below
    /// `32 - count` is bit `i + count` of `x`. The top `count` result bits are the sign (or zero)
    /// and say nothing about a single bit of `x`.
    pub(super) fn before_shift_right(self, count: u32) -> Self {
        let kept = u32::MAX >> count;
        Self {
            zero: (self.zero & kept) << count,
            one: (self.one & kept) << count,
            single: false,
        }
    }

    pub(super) fn known_set(self) -> u32 {
        self.one
    }

    /// The bits known to be clear.
    pub(super) fn known_clear(self) -> u32 {
        self.zero
    }

    /// Only project the coerced word onto an existing Number interval where
    /// the conversion has a unique inverse. Never infer Number integrality
    /// (or the absence of negative zero) from a word.
    pub(super) fn restrict(self, range: Range) -> Range {
        if range.kind != IntegerKind::Number || self.zero & self.one != 0 {
            return range;
        }
        let possible = !self.zero;
        let (low, high) = if range.min >= 0 && range.max <= i64::from(u32::MAX) {
            (i64::from(self.one), i64::from(possible))
        } else if range.fits_int32() {
            let sign = 1 << 31;
            (
                i64::from((self.one | (possible & sign)) as i32),
                i64::from((possible & !(sign & !self.one)) as i32),
            )
        } else {
            return range;
        };
        let min = range.min.max(low);
        let max = range.max.min(high);
        if min <= max {
            Range { min, max, ..range }
        } else {
            range
        }
    }
}

/// Smallest matching word not below the bound. If the bound itself
/// does not match, its first differing bit must rise; enumerate that bit,
/// retain the higher prefix and minimize the lower suffix.
fn next_matching(bound: u32, zero: u32, one: u32) -> Option<u32> {
    let mismatch = (bound & zero) | (!bound & one);
    if mismatch == 0 {
        return Some(bound);
    }
    let mut free_to_raise = !bound & !zero;
    while free_to_raise != 0 {
        let bit = 1_u32 << free_to_raise.trailing_zeros();
        let prefix = !(bit | (bit - 1));
        if mismatch & prefix == 0 {
            return Some((bound & prefix) | bit | (one & (bit - 1)));
        }
        free_to_raise &= free_to_raise - 1;
    }
    None
}

impl State {
    pub(super) fn bits(&self, id: BindingId) -> Bits {
        self.values().bits(&id)
    }

    pub(super) fn single_bit(&self, id: BindingId) -> bool {
        // Consumers use the Number itself (not just its coerced word).
        self.values().get(&id).is_some_and(|range| {
            range.kind == IntegerKind::Number && range.fits_int32() && self.bits(id).at_most_one()
        })
    }

    pub(super) fn narrow_bits(&mut self, id: BindingId, constraint: Bits) {
        // Store the independent word constraint, not the interval-derived
        // information that the read already meets with it. Otherwise a
        // repeated refinement turns the narrowed interval's high bits into
        // purported word relations and loses the guard's actual period.
        let explicit = self.values().explicit_bits(&id).meet(constraint);
        let word = self.bits(id).meet(constraint);
        if let Some(range) = self.values().get(&id).copied() {
            if range.kind != IntegerKind::Number {
                return;
            }
            let Some(narrowed) = word.guard_hull(range) else {
                self.live = false;
                return;
            };
            let pieces = self.pieces_of(id);
            // Why re-recorded: this narrowing keeps a subset of the values, so the
            // local's congruence class survives against the narrowed hull.
            let stride = self.stride_of(id);
            self.values_mut().insert(id, narrowed);
            if let Some(stride) = stride {
                self.record_stride(id, stride);
            }
            if let Some(pieces) = pieces
                && !self.record_pieces(id, pieces)
            {
                self.live = false;
                return;
            }
        }
        self.set_bits(id, explicit);
    }

    pub(super) fn set_bits(&mut self, id: BindingId, bits: Bits) {
        if let Some(range) = self.values().get(&id).copied()
            && range.kind == IntegerKind::Number
        {
            let narrowed = bits.restrict(range);
            if narrowed != range {
                let pieces = self
                    .intervals
                    .points_record(id)
                    .and_then(|_| self.pieces_of(id));
                // Why re-recorded: restricting to the word hull keeps a subset of
                // the values, so the congruence class survives the narrower hull.
                let stride = self.stride_of(id);
                self.values_mut().insert(id, narrowed);
                if let Some(stride) = stride {
                    self.record_stride(id, stride);
                }
                if let Some(pieces) = pieces
                    && !self.record_pieces(id, pieces)
                {
                    self.live = false;
                }
            }
        }
        self.values_mut().set_bits(&id, bits);
    }
}

/// Join the existing bounded finite-set representation without enumerating
/// its values. In particular a field or parameter with a hole can preserve
/// bits that its interval alone cannot express.
pub(super) fn from_pieces(range: Range, pieces: &[(i64, i64)]) -> Bits {
    pieces
        .iter()
        .filter_map(|&(min, max)| {
            let min = min.max(range.min);
            let max = max.min(range.max);
            (min <= max).then(|| Bits::from_range(Range { min, max, ..range }))
        })
        .reduce(Bits::join)
        .unwrap_or_default()
}

/// A return contract starts at bottom (no return), then joins word facts
/// by intersection. An unknown return is Some(top), not bottom.
pub(super) fn join_return(old: &mut Option<Bits>, next: Option<Bits>) -> bool {
    let Some(next) = next else {
        return false;
    };
    let joined = Some(old.map_or(next, |old| old.join(next)));
    let changed = *old != joined;
    *old = joined;
    changed
}

pub(super) fn assignment(operator: AssignmentOperator, old: Bits, rhs: Bits) -> Bits {
    if operator == AssignmentOperator::Assign {
        rhs
    } else {
        operator
            .to_binary_operator()
            .map_or_else(Bits::default, |op| old.binary(op, rhs))
    }
}

/// Inductive loop-write test using the same transfer as an evaluated
/// expression. Other locals are top; only the target's incoming word is
/// assumed to have at most one set bit. The loop write visitor separately
/// checks every nested write, including writes in shift operands.
pub(super) fn preserves(id: BindingId, op: AssignmentOperator, value: &Expr) -> bool {
    let incoming = Bits {
        single: true,
        ..Bits::default()
    };
    assignment(op, incoming, under_single(value, id, incoming)).at_most_one()
}

fn under_single(expr: &Expr, id: BindingId, incoming: Bits) -> Bits {
    use BinaryOperator as Op;
    use oxc_ecmascript::ToInt32;
    match &expr.kind {
        ExprKind::Local(read) if *read == id => incoming,
        ExprKind::Literal(Literal::Number(value)) => Bits::exact(value.to_int_32() as u32),
        ExprKind::Unary {
            operator: UnaryOperator::BitwiseNot,
            argument,
        } => under_single(argument, id, incoming).not(),
        ExprKind::Unary {
            operator: UnaryOperator::UnaryPlus,
            argument,
        } => under_single(argument, id, incoming),
        ExprKind::Binary {
            operator:
                op @ (Op::BitwiseAnd
                | Op::BitwiseOR
                | Op::BitwiseXor
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::ShiftRightZeroFill),
            left,
            right,
        } => under_single(left, id, incoming).binary(*op, under_single(right, id, incoming)),
        ExprKind::Conditional { yes, no, .. } => {
            under_single(yes, id, incoming).join(under_single(no, id, incoming))
        }
        _ => literal_range(expr).map_or_else(Bits::default, Bits::from_range),
    }
}
