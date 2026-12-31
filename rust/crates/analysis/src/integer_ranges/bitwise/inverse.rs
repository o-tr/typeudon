//! Inverse rules that correlate an expression with its operand terms: a test that bits of an
//! Int32 are clear bounds the locals it reads.
//!
//! `(sq & 0x88) === 0`, `((r | c) & -8) === 0`, `(x >> 3) === 0` and `(x >>> 3) === 0` all say
//! that `ToInt32(x)` has no bit under a mask. Every operand of an `|` chain then has none either,
//! because a bit is set in the result exactly where an operand sets it, and each operand whose
//! range lies inside Int32 (so that the coercion leaves it as it is) is bounded by the extreme
//! values of that range that have no bit under the mask.
use super::super::*;

/// The Int32 the operator sees in a constant operand, a mask such as `~7` or `1 << 3`.
pub(super) fn constant(expr: &Expr) -> Option<i32> {
    use oxc_ecmascript::ToInt32;
    match typeudon_hir::constant::closed(expr) {
        Some(value) => Some(value.number()?.to_int_32()),
        // A typed literal is no JavaScript constant, but its range is a point.
        None => literal_range(expr)
            .filter(|range| range.kind != IntegerKind::BigInt && range.min == range.max)
            // Why not the f64 round trip: a product of two exact constants can
            // exceed 2^53, where converting back through f64 would drop low bits
            // that ToInt32 must keep.
            .map(|range| range.min as i32),
    }
}

/// The operand and the mask when `expr` is zero exactly if the operand has no bit under the mask:
/// `x & M` and `M & x`, `x >>> k` and `x >> k` (whose zero results are the Int32 values below
/// `2^k`, the values with no bit of `-2^k`).
pub(in crate::integer_ranges) fn clear_bits(expr: &Expr) -> Option<(&Expr, i32)> {
    use BinaryOperator as Op;
    let ExprKind::Binary {
        operator,
        left,
        right,
    } = &expr.kind
    else {
        return None;
    };
    match operator {
        Op::BitwiseAnd => constant(right)
            .map(|mask| (&**left, mask))
            .or_else(|| constant(left).map(|mask| (&**right, mask))),
        Op::ShiftRight | Op::ShiftRightZeroFill => {
            let count = constant(right)? & 31;
            Some((&**left, (-1_i32).wrapping_shl(count as u32)))
        }
        _ => None,
    }
}

/// The reads (a local or a field) whose coerced word `word` of `expr` constrains, with the word
/// each must have. The word of an `|` result says which bits no operand has; the word of
/// `x & M` gives `x` the bits of the word under `M`; the word of `x >> k` and `x >>> k` is
/// `x`'s bits from `k` up. These correlate `expr` with its operand terms, which the independent
/// words of the operands cannot express.
fn pull_back<'a>(expr: &'a Expr, word: bits::Bits, reads: &mut Vec<(&'a Expr, bits::Bits)>) {
    use BinaryOperator as Op;
    match &expr.kind {
        ExprKind::Local(_) | ExprKind::Get { .. } => reads.push((expr, word)),
        ExprKind::Binary {
            operator: Op::BitwiseOR,
            left,
            right,
        } => {
            pull_back(left, word.or_operand(), reads);
            pull_back(right, word.or_operand(), reads);
        }
        ExprKind::Binary {
            operator: Op::BitwiseAnd,
            left,
            right,
        } => {
            let Some((operand, mask)) = constant(right)
                .map(|mask| (&**left, mask))
                .or_else(|| constant(left).map(|mask| (&**right, mask)))
            else {
                return;
            };
            if let Some(before) = word.before_mask(mask as u32) {
                pull_back(operand, before, reads);
            }
        }
        ExprKind::Binary {
            operator: Op::ShiftRight | Op::ShiftRightZeroFill,
            left,
            right,
        } => {
            if let Some(count) = constant(right) {
                pull_back(left, word.before_shift_right(count as u32 & 31), reads);
            }
        }
        _ => {}
    }
}

/// The locals whose bits an `|` chain sets; every other operand of the chain is left unbounded.
pub(in crate::integer_ranges) fn or_leaves(expr: &Expr, leaves: &mut Vec<BindingId>) {
    match &expr.kind {
        ExprKind::Local(binding) => leaves.push(*binding),
        ExprKind::Binary {
            operator: BinaryOperator::BitwiseOR,
            left,
            right,
        } => {
            or_leaves(left, leaves);
            or_leaves(right, leaves);
        }
        _ => {}
    }
}

/// The ends of the values in `[min, max]` (inside Int32) with no bit under `mask`, or `None`
/// when there are none.
fn hull(min: i64, max: i64, mask: i32) -> Option<(i64, i64)> {
    let range = Range::new(i128::from(min), i128::from(max))?;
    let narrowed = bits::Bits::clear(mask as u32).guard_hull(range)?;
    Some((narrowed.min, narrowed.max))
}

/// Inverse transfer for `expr === expected`: the word of `expected` is pulled back through the
/// terms of `expr` onto the locals and fields it reads. A clear output bit of OR is clear in both
/// inputs; a set output bit does not identify which input set it. This is a relation between
/// operand terms, not a forward bit-value operation.
pub(in crate::integer_ranges) fn narrow_word(expr: &Expr, expected: i64, state: &mut State) {
    if matches!(expr.kind, ExprKind::Local(_) | ExprKind::Get { .. }) {
        return;
    }
    let Ok(expected) = i32::try_from(expected) else {
        return;
    };
    let mut reads = Vec::new();
    pull_back(expr, bits::Bits::exact(expected as u32), &mut reads);
    for (read, word) in reads {
        match &read.kind {
            ExprKind::Local(id) => state.narrow_bits(*id, word),
            ExprKind::Get { target, receiver } => {
                let Some(key) = field_values::key(*target, receiver.as_deref()) else {
                    continue;
                };
                let word = state.fields().bits(&key).meet(word);
                if let Some(range) = state.fields().get(&key).copied() {
                    if range.kind != IntegerKind::Number {
                        continue;
                    }
                    let Some(range) = word.guard_hull(range) else {
                        state.live = false;
                        return;
                    };
                    state.fields_mut().insert(key.clone(), range);
                }
                state.fields_mut().set_bits(&key, word);
            }
            _ => {}
        }
    }
}

/// Bounds the locals of `left` after a test that it is zero, that is, has no bit under the masks
/// its terms give them.
pub(in crate::integer_ranges) fn narrow_clear_bits(
    left: &Expr,
    kind: IntegerKind,
    state: &mut State,
) {
    let mut reads = Vec::new();
    pull_back(left, bits::Bits::exact(0), &mut reads);
    for (read, word) in reads {
        let ExprKind::Local(binding) = read.kind else {
            continue;
        };
        let Some(mut old) = state.values().get(&binding).copied() else {
            continue;
        };
        if old.kind != kind || !old.fits_int32() {
            continue;
        }
        if kind == IntegerKind::Number && crate::effects::reads_only(left) {
            state.narrow_bits(binding, word);
            continue;
        }
        match hull(old.min, old.max, word.known_clear() as i32) {
            Some((min, max)) => {
                old.min = min;
                old.max = max;
                state.values_mut().insert(binding, old);
            }
            None => state.live = false,
        }
    }
}

/// Bounds the local of `x >> k` after a comparison of it with `right` held: `x >> k` is
/// `floor(x / 2^k)`, so a bound on it is the bound `lo * 2^k ..= (hi + 1) * 2^k - 1` on `x`. Why
/// only an `x` already inside Int32: the shift coerces with ToInt32, which leaves other values
/// changed.
pub(in crate::integer_ranges) fn narrow_shifted(
    left: &Expr,
    operator: BinaryOperator,
    right: Range,
    state: &mut State,
) {
    use BinaryOperator as Op;
    let ExprKind::Binary {
        operator: Op::ShiftRight,
        left: operand,
        right: count,
    } = &left.kind
    else {
        return;
    };
    let (ExprKind::Local(binding), Some(count)) = (&operand.kind, constant(count)) else {
        return;
    };
    let count = count & 31;
    let Some(old) = state.values().get(binding).copied() else {
        return;
    };
    if old.kind != IntegerKind::Number || right.kind != IntegerKind::Number || !old.fits_int32() {
        return;
    }
    let shifted = Range {
        min: old.min >> count,
        max: old.max >> count,
        kind: IntegerKind::Number,
    };
    match shifted.restrict(operator, right) {
        Some(kept) if kept != shifted => push_interval(left, kept, &HashMap::default(), state),
        Some(_) => {}
        None => state.live = false,
    }
}

/// Meets the range of a local that the coercion to Int32 leaves as it is with `min..=max`. Why
/// only a local already inside Int32: the operators that coerce change any other value, so a bound
/// on their result says nothing of it.
fn meet_local(binding: BindingId, min: i64, max: i64, state: &mut State) {
    let Some(mut old) = state.values().get(&binding).copied() else {
        return;
    };
    if old.kind != IntegerKind::Number || !old.fits_int32() {
        return;
    }
    old.min = old.min.max(min);
    old.max = old.max.min(max);
    if old.min > old.max {
        state.live = false;
    } else {
        state.values_mut().insert(binding, old);
    }
}

/// Bounds the locals `expr` reads once its value is known to lie in `result`. `x >> k` is
/// `floor(x / 2^k)`, so `lo..=hi` on it is `lo * 2^k ..= (hi + 1) * 2^k - 1` on `x`. A nonnegative
/// `|` result has no operand with the sign bit, and each operand is at most the result, because a
/// bit the operand has is a bit the result has; a result of an unknown sign bounds nothing, as any
/// operand may be the negative one. `aliases` maps a `const` local to the operands of the `|` it
/// holds.
fn push_interval(
    expr: &Expr,
    result: Range,
    aliases: &HashMap<BindingId, Vec<BindingId>>,
    state: &mut State,
) {
    if result.kind != IntegerKind::Number {
        return;
    }
    let mut leaves = Vec::new();
    match &expr.kind {
        ExprKind::Local(binding) => match aliases.get(binding) {
            Some(operands) => leaves.extend_from_slice(operands),
            None => return,
        },
        ExprKind::Binary {
            operator: BinaryOperator::BitwiseOR,
            ..
        } => or_leaves(expr, &mut leaves),
        ExprKind::Binary {
            operator: BinaryOperator::ShiftRight,
            left: operand,
            right: count,
        } => {
            if let (ExprKind::Local(binding), Some(count)) = (&operand.kind, constant(count)) {
                let count = count & 31;
                let min = i128::from(result.min) << count;
                let max = ((i128::from(result.max) + 1) << count) - 1;
                if let (Ok(min), Ok(max)) = (i64::try_from(min), i64::try_from(max)) {
                    meet_local(*binding, min, max, state);
                }
            }
            return;
        }
        _ => return,
    }
    if result.min < 0 {
        return;
    }
    for binding in leaves {
        meet_local(binding, 0, result.max, state);
        if !state.live {
            return;
        }
    }
}

impl Walk<'_> {
    /// Remembers the operands of `const m = a | b` that nothing writes, for `narrow_or_operands`.
    pub(in crate::integer_ranges) fn record_or_operands(
        &mut self,
        binding: BindingId,
        initializer: &Expr,
    ) {
        let mut leaves = Vec::new();
        or_leaves(initializer, &mut leaves);
        leaves.retain(|leaf| self.constants.contains(leaf) || self.unwritten.contains(leaf));
        if !leaves.is_empty() && matches!(initializer.kind, ExprKind::Binary { .. }) {
            self.or_operands.insert(binding, leaves);
        }
    }

    /// After `(a + b + k) & M === 0`, the sum has no bit under `M`, which bounds it by the ends of
    /// its interval that have none. The sum is a linear form, not a local, so the bound is kept as
    /// the two relations `form <= high` and `-form <= -low`, which the same sum read later in the
    /// branch meets (`this.at(sq + dir + 1)` after the guard on `sq + dir + 1`). Why only the
    /// operand's own interval from the terms: a bound the relations already give is not a bound on
    /// what the test excludes, so it is no worse than the one the terms give.
    pub(in crate::integer_ranges) fn narrow_clear_form(
        &self,
        expr: &Expr,
        operator: BinaryOperator,
        other: Option<Range>,
        state: &mut State,
    ) {
        if !state.live
            || !matches!(
                operator,
                BinaryOperator::Equality | BinaryOperator::StrictEquality
            )
            || other.is_none_or(|other| other.min != 0 || other.max != 0)
        {
            return;
        }
        let Some((operand, mask)) = clear_bits(expr) else {
            return;
        };
        if !matches!(
            operand.kind,
            ExprKind::Binary {
                operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
                ..
            }
        ) {
            return;
        }
        let mut kind = None;
        let Some(form) = self.linear(operand, &mut kind, true) else {
            return;
        };
        if form.terms().is_empty() {
            return;
        }
        let Some(kind) = kind.filter(|kind| *kind != IntegerKind::BigInt) else {
            return;
        };
        let (Some(high), Some(low)) = (
            self.upper(&form, state, 0),
            self.upper(&form.negated(), state, 0)
                .map(|negated| -negated),
        ) else {
            return;
        };
        let Some((low, high)) = i64::try_from(low)
            .ok()
            .zip(i64::try_from(high).ok())
            .filter(|(low, high)| {
                i32::try_from(*low).is_ok()
                    && i32::try_from(*high).is_ok()
                    && kind != IntegerKind::BigInt
            })
        else {
            return;
        };
        let Some((low, high)) = hull(low, high, mask) else {
            state.live = false;
            return;
        };
        let constant = form.addend();
        let (Some(upper), Some(lower)) = (high.checked_sub(constant), constant.checked_sub(low))
        else {
            return;
        };
        state.relations.at_most(form.terms(), upper);
        let negated = form.negated();
        state.relations.at_most(negated.terms(), lower);
    }
    /// After the comparison `expr operator other` held (`truth`) or failed: when `expr` is an `|`
    /// chain or a constant alias of one and the comparison bounds it, bounds its operands.
    ///
    /// A nonnegative result has no operand with the sign bit, and each operand is at most the
    /// result, because a bit the operand has is a bit the result has. A result of an unknown sign
    /// bounds nothing: any operand may be the negative one.
    pub(in crate::integer_ranges) fn narrow_or_operands(
        &self,
        expr: &Expr,
        operator: BinaryOperator,
        other: Option<Range>,
        truth: bool,
        state: &mut State,
    ) {
        use BinaryOperator as Op;
        if !state.live {
            return;
        }
        let Some(other) = other.filter(|other| other.kind == IntegerKind::Number) else {
            return;
        };
        let operator = if truth {
            operator
        } else {
            let Some(negated) = operator.negated() else {
                return;
            };
            negated
        };
        let base = match &expr.kind {
            ExprKind::Local(binding) if self.or_operands.contains_key(binding) => {
                state.values().get(binding).copied()
            }
            ExprKind::Binary {
                operator: Op::BitwiseOR,
                ..
            } => self.analysis.get(expr.id),
            _ => return,
        };
        // Why the whole Int32 range stands in for a result with no range: `|` always yields one.
        let base = base
            .filter(|base| base.kind == IntegerKind::Number)
            .unwrap_or(Range {
                kind: IntegerKind::Number,
                min: i64::from(i32::MIN),
                max: i64::from(i32::MAX),
            });
        let Some(result) = base.restrict(operator, other) else {
            state.live = false;
            return;
        };
        push_interval(expr, result, &self.or_operands, state);
    }
}
