//! Result bounds follow Number's fixed-width coercion, not input integrality.
use super::*;
use crate::numeric_demand::Demand;
mod carriers;
mod inverse;
pub(crate) use carriers::expression_payloads;
pub(super) use carriers::{PayloadSets, number_payloads};
pub(in crate::integer_ranges) use inverse::{
    clear_bits, narrow_clear_bits, narrow_shifted, narrow_word,
};

/// Where a local is strictly equal to a value that is certified `present` and lies inside Int32, the
/// local holds that integer (why present: an absent operand would equal an absent local and give it
/// a range it does not have): it gets the operand's range if it has none. This is how a round trip
/// through any Int32 coercion (`x === (x | 0)`, `x === x >> 0`, `~~x === x`) proves `x` integral.
/// Negative zero keeps its separate facts, since strict equality equates both zero signs. The
/// caller has already visited the operands, excluded writes, shown both sides are Numbers where
/// defined, and narrowed any existing range through the ordinary comparison.
pub(super) fn assume_int32_equal(
    plain: &Expr,
    present: bool,
    observed: Option<Range>,
    equal: &mut State,
) {
    if !equal.live {
        return;
    }
    let ExprKind::Local(binding) = plain.kind else {
        return;
    };
    let Some(result) = observed.filter(|r| present && int32_bounds(Some(*r)).is_some()) else {
        return;
    };
    if equal.values().get(&binding).is_none() {
        equal.values_mut().insert(binding, result);
    }
}

fn constant(expression: Option<&Expr>, range: Option<Range>) -> Option<i32> {
    if let Some(constant) = range
        .filter(|range| range.kind == IntegerKind::Number)
        .and_then(Range::int32_constant)
    {
        return Some(constant);
    }
    inverse::constant(expression?)
}
/// The ends of a range that holds Int32 values, which are the only ones the bitwise operators
/// leave as they are: a value outside Int32 wraps before the operator applies.
fn int32_bounds(range: Option<Range>) -> Option<(i64, i64)> {
    let range = range?;
    (range.kind == IntegerKind::Number && range.fits_int32()).then_some((range.min, range.max))
}
/// Possible shift counts after ToUint32 and masking to five bits, as a nonempty bit set.
pub(super) fn shift_counts(expression: &Expr, range: Option<Range>) -> u32 {
    if let Some(value) = constant(Some(expression), range) {
        return 1_u32 << ((value as u32) & 31);
    }
    shift_count_range(range)
}

/// Possible modulo-32 counts when only the Number interval is available.
pub fn shift_count_range(range: Option<Range>) -> u32 {
    let Some(range) = range.filter(|range| range.kind == IntegerKind::Number) else {
        return u32::MAX;
    };
    let width = range.max - range.min;
    if width >= 31 {
        return u32::MAX;
    }
    (u32::MAX >> (31 - width)).rotate_left(range.min.rem_euclid(32) as u32)
}

/// Correction required when representing a Number unsigned shift as an Int32 word.
/// An exact Number consumer still needs an unsigned view if the count can be zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnsignedFill {
    None,
    Keep(u32),
    Negative,
    BySign,
}

impl UnsignedFill {
    /// Can a signed Int32 carry the exact Number result? Only a possible
    /// zero count on a potentially negative word requires a wider view.
    pub fn for_number(left: Option<Range>, right: Option<Range>) -> Option<Self> {
        let counts = shift_count_range(right);
        // Exact demand never ignores the fill, even at count zero. Thus
        // None here proves a clear source sign independently of the count.
        let fill = Self::for_word(left, counts, Demand::Exact);
        (counts & 1 == 0 || fill == Self::None).then_some(fill)
    }

    pub fn for_word(left: Option<Range>, counts: u32, demand: Demand) -> Self {
        let word = left.map(bits::Bits::from_range).unwrap_or(bits::Bits::TOP);
        let sign = 1 << 31;
        if word.known_clear() & sign != 0 || demand.unsigned_fill_unobserved(counts) {
            Self::None
        } else if counts.is_power_of_two() {
            Self::Keep(u32::MAX >> counts.trailing_zeros())
        } else if word.known_set() & sign != 0 {
            Self::Negative
        } else {
            Self::BySign
        }
    }
}

/// Bounds after ToUint32 when the entire interval is in one monotone segment.
fn uint32_bounds(range: Option<Range>) -> Option<(i64, i64)> {
    let range = range.filter(|range| range.kind == IntegerKind::Number)?;
    let modulus = 1_i64 << 32;
    if range.min.div_euclid(modulus) != range.max.div_euclid(modulus) {
        return None;
    }
    Some((range.min.rem_euclid(modulus), range.max.rem_euclid(modulus)))
}
/// The smallest `2^k - 1` that is at least `high`, the mask of every bit a value up to it can set.
pub(super) fn bit_mask(high: i64) -> i64 {
    ((high as u64 + 1).next_power_of_two() - 1) as i64
}
/// The upper end of `a | b` for operands that both lack the sign bit: `a | b` is at most `a | m`
/// for the mask `m` of the bits `b` can set, and `x | m` rises with `x`.
fn nonnegative_or_high(high_a: i64, high_b: i64) -> i64 {
    (high_a | bit_mask(high_b)).min(high_b | bit_mask(high_a))
}
/// The ends of `a | b` where `b` has no sign bit and `a` is any Int32: a value only rises when bits
/// other than the sign bit are set, so `a` still bounds it from below; above, `a | b` is at most
/// `a | m` for the mask `m` of the bits `b` can set, which rises with `a` (the bits under `m` are
/// all set and the ones over it are `a`'s).
fn or_with_nonnegative(a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    let ((low_a, high_a), (low_b, high_b)) = (a, b);
    if low_b < 0 {
        return None;
    }
    let low = if low_a >= 0 { low_a.max(low_b) } else { low_a };
    let high = if low_a >= 0 {
        nonnegative_or_high(high_a, high_b)
    } else {
        high_a | bit_mask(high_b)
    };
    Some((low, high))
}
/// `left` is absent for a compound assignment, whose left operand is the target's old value.
pub(super) fn range(
    operator: BinaryOperator,
    left: Option<&Expr>,
    a: Option<Range>,
    right: &Expr,
    b: Option<Range>,
) -> Option<Range> {
    use BinaryOperator as Op;
    let signed = (i64::from(i32::MIN), i64::from(i32::MAX));
    let (min, max) = match operator {
        Op::BitwiseAnd => {
            let mask = constant(left, a)
                .into_iter()
                .chain(constant(Some(right), b))
                .filter(|mask| *mask >= 0)
                .map(i64::from);
            // The result keeps only bits the operand has, so a nonnegative operand bounds it.
            let nonnegative = [a, b]
                .into_iter()
                .filter_map(int32_bounds)
                .filter(|(min, _)| *min >= 0)
                .map(|(_, max)| max);
            mask.chain(nonnegative).min().map_or(signed, |max| (0, max))
        }
        Op::BitwiseOR | Op::BitwiseXor => {
            let bounds = |expression: Option<&Expr>, range: Option<Range>| {
                constant(expression, range)
                    .map(|value| (i64::from(value), i64::from(value)))
                    .or_else(|| int32_bounds(range))
            };
            // Zero changes no bit, so what is left is the other operand's Int32 value.
            match (constant(left, a), constant(Some(right), b)) {
                (Some(0), _) => int32_bounds(b),
                (_, Some(0)) => int32_bounds(a),
                _ => match (bounds(left, a), bounds(Some(right), b)) {
                    // Why only nonnegative operands: a negative one sets the sign bit, so the
                    // result can be any negative value and the highest bit bounds nothing.
                    (Some((low_a, high_a)), Some((low_b, high_b))) if low_a >= 0 && low_b >= 0 => {
                        if operator == Op::BitwiseOR {
                            Some((low_a.max(low_b), nonnegative_or_high(high_a, high_b)))
                        } else {
                            Some((0, bit_mask(high_a.max(high_b))))
                        }
                    }
                    // Why OR alone: setting bits that are not the sign bit never lowers a value,
                    // and a negative operand stays negative, which XOR does not keep.
                    (Some(general), Some(other)) if operator == Op::BitwiseOR => {
                        or_with_nonnegative(general, other)
                            .or_else(|| or_with_nonnegative(other, general))
                    }
                    _ => None,
                },
            }
            .unwrap_or(signed)
        }
        Op::ShiftLeft => {
            let counts = shift_counts(right, b);
            if let Some((min, max)) = int32_bounds(a) {
                let most = 31 - counts.leading_zeros();
                if min << most >= signed.0 && max << most <= signed.1 {
                    let least = counts.trailing_zeros();
                    (
                        (min << least).min(min << most),
                        (max << least).max(max << most),
                    )
                } else if min == max {
                    // The shift may wrap, but each possible count has an exact result.
                    let mut low = signed.1;
                    let mut high = signed.0;
                    let mut remaining = counts;
                    while remaining != 0 {
                        let value =
                            i64::from((min as i32).wrapping_shl(remaining.trailing_zeros()));
                        low = low.min(value);
                        high = high.max(value);
                        remaining &= remaining - 1;
                    }
                    (low, high)
                } else {
                    signed
                }
            } else {
                signed
            }
        }
        Op::ShiftRight => {
            let counts = shift_counts(right, b);
            let least = counts.trailing_zeros();
            let most = 31 - counts.leading_zeros();
            let (min, max) = int32_bounds(a).unwrap_or(signed);
            (
                (min >> least).min(min >> most),
                (max >> least).max(max >> most),
            )
        }
        Op::ShiftRightZeroFill => {
            let counts = shift_counts(right, b);
            let least = counts.trailing_zeros();
            let most = 31 - counts.leading_zeros();
            let (min, max) = uint32_bounds(a).unwrap_or((0, i64::from(u32::MAX)));
            (min >> most, max >> least)
        }
        _ => return None,
    };
    Range::new(i128::from(min), i128::from(max))
}

/// The range of a bitwise operator on two native Int32 values. A shift count outside 0..=31 and
/// a left shift that leaves Int32 are not given a range: the first is masked and the second
/// wraps.
pub(super) fn native(operator: BinaryOperator, a: Range, b: Range) -> Option<Range> {
    use BinaryOperator as Op;
    if a.kind != IntegerKind::Int32 || b.kind != IntegerKind::Int32 {
        return None;
    }
    let count = (b.min >= 0 && b.max <= 31).then_some((b.min, b.max));
    let (min, max) = match operator {
        // The result keeps only bits a nonnegative operand has.
        Op::BitwiseAnd => (
            0,
            [a, b]
                .into_iter()
                .filter(|range| range.min >= 0)
                .map(|range| range.max)
                .min()?,
        ),
        Op::BitwiseOR if a.min >= 0 && b.min >= 0 => {
            (a.min.max(b.min), nonnegative_or_high(a.max, b.max))
        }
        Op::BitwiseXor if a.min >= 0 && b.min >= 0 => (0, bit_mask(a.max.max(b.max))),
        Op::BitwiseOR => {
            let (low, high) = or_with_nonnegative((a.min, a.max), (b.min, b.max))
                .or_else(|| or_with_nonnegative((b.min, b.max), (a.min, a.max)))?;
            (low, high)
        }
        Op::ShiftLeft if a.min >= 0 => {
            let (least, most) = count?;
            (a.min << least, a.max << most)
        }
        // Monotone in the operand; in the count it falls for a nonnegative operand and rises
        // for a negative one, so the ends are among the four corners.
        Op::ShiftRight => {
            let (least, most) = count?;
            (
                (a.min >> least).min(a.min >> most),
                (a.max >> least).max(a.max >> most),
            )
        }
        _ => return None,
    };
    Range::new(i128::from(min), i128::from(max)).and_then(|range| range.cast(IntegerKind::Int32))
}
