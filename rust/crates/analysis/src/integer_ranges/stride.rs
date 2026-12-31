//! The congruence a local's values keep: every value is `residue` modulo `modulus`, so a
//! countdown by a divisor of the modulus cannot cross zero, and a remainder by a multiple of
//! the modulus is the value itself. An interval cannot say it: the multiples of six inside
//! `[6, 600]` are the whole interval as a range, and a loop head joined from the entry and the
//! back edge widens them away.
//!
//! Why a record valid only while the local still has the hull it was made for: as for the
//! pieces, every other writer of the local's range (hypotheses, calls) stays unaware of the
//! congruence, and a range that moved off the hull says the record may be stale. A guard only
//! narrows, which keeps every value it keeps in the class, so a narrowing re-records the class
//! against the narrowed hull.
use super::*;
use crate::effects::reads_only;

/// A congruence class of integers: the values `residue + modulus * k`. A modulus of zero is
/// the single exact value `residue`; a modulus of one is every integer and says nothing, so
/// it is never kept. `residue` is normalised into `[0, modulus)` for a positive modulus.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Congruence {
    pub(super) modulus: i64,
    pub(super) residue: i64,
}

impl Congruence {
    pub(super) fn exact(value: i64) -> Self {
        Self {
            modulus: 0,
            residue: value,
        }
    }

    /// The class of `value`, or `None` where it is every integer.
    fn of(modulus: i128, residue: i128) -> Option<Self> {
        if modulus == 0 {
            return Some(Self::exact(i64::try_from(residue).ok()?));
        }
        let modulus = modulus.unsigned_abs();
        if modulus <= 1 {
            return None;
        }
        Some(Self {
            modulus: i64::try_from(modulus).ok()?,
            residue: i64::try_from(residue.rem_euclid(modulus as i128)).ok()?,
        })
    }

    /// The class every value of the intervals `pieces` is in.
    fn of_pieces(pieces: &[(i64, i64)]) -> Option<Self> {
        let (&(first, _), _) = pieces.split_first()?;
        // A local with more values than are listed has no class from them.
        if pieces.len() > points::CAP {
            return None;
        }
        let mut modulus = 0_u64;
        for &(low, high) in pieces {
            // Why no walk over the values of an interval: two neighbours leave a modulus of
            // one, which says nothing.
            if low != high {
                return None;
            }
            let (mut a, mut b) = (modulus, low.abs_diff(first));
            while b != 0 {
                (a, b) = (b, a % b);
            }
            modulus = a;
            if modulus == 1 {
                return None;
            }
        }
        Self::of(i128::from(modulus), i128::from(first))
    }

    /// The values that are in either class: a value of the union is in both classes modulo
    /// the gcd of the two moduli and the difference of the residues.
    pub(super) fn join(self, other: Self) -> Option<Self> {
        let difference = i128::from(self.residue) - i128::from(other.residue);
        let modulus = gcd(
            gcd(i128::from(self.modulus), i128::from(other.modulus)),
            difference,
        );
        Self::of(modulus, i128::from(self.residue))
    }

    /// The class of a value that one of several paths leaves, each path giving its own.
    /// Why one path without a class ends the join: `None` is every integer, and a fold that
    /// also took it for "no path yet" would answer with the class of the paths after it.
    pub(super) fn join_all(classes: impl IntoIterator<Item = Option<Self>>) -> Option<Self> {
        let mut classes = classes.into_iter();
        let first = classes.next()??;
        classes.try_fold(first, |joined, class| joined.join(class?))
    }

    /// The class of `self + sign * other` for `sign` of one or minus one.
    pub(super) fn shifted(self, other: Self, sign: i128) -> Option<Self> {
        if self.modulus == 0 && other.modulus == 0 {
            return Some(Self::exact(
                i64::try_from(i128::from(self.residue) + sign * i128::from(other.residue)).ok()?,
            ));
        }
        // A sum is in both classes modulo the gcd of the moduli; an exact operand has
        // modulus zero and leaves the other modulus standing.
        let modulus = gcd(i128::from(self.modulus), i128::from(other.modulus));
        let residue = i128::from(self.residue) + sign * i128::from(other.residue);
        Self::of(modulus, residue)
    }

    /// The class of `self * other`.
    pub(super) fn product(self, other: Self) -> Option<Self> {
        if self.modulus == 0 && other.modulus == 0 {
            return Some(Self::exact(
                i64::try_from(i128::from(self.residue) * i128::from(other.residue)).ok()?,
            ));
        }
        if let (0, factor) = (self.modulus, self.residue) {
            return other.scaled(factor);
        }
        if let (0, factor) = (other.modulus, other.residue) {
            return self.scaled(factor);
        }
        // A product is in both factors' classes modulo the gcd of the moduli.
        let modulus = gcd(i128::from(self.modulus), i128::from(other.modulus));
        let residue = i128::from(self.residue) * i128::from(other.residue);
        Self::of(modulus, residue)
    }

    /// The class of `factor * self` for an exact `factor`.
    fn scaled(self, factor: i64) -> Option<Self> {
        if self.modulus == 0 {
            return Some(Self::exact(
                i64::try_from(i128::from(self.residue) * i128::from(factor)).ok()?,
            ));
        }
        if factor == 0 {
            return Some(Self::exact(0));
        }
        Self::of(
            i128::from(self.modulus) * i128::from(factor),
            i128::from(self.residue) * i128::from(factor),
        )
    }

    /// Whether every value of the class is a multiple of `divisor`.
    pub(super) fn divisible_by(self, divisor: i64) -> bool {
        divisor > 0
            && self.residue % divisor == 0
            && (self.modulus == 0 || self.modulus % divisor == 0)
    }

    /// The class of the values `value / divisor` takes over this class, for an exact
    /// nonzero `divisor` every value is a multiple of: the quotient stays in the class
    /// scaled down by the divisor. `None` where the division is not exact.
    pub(super) fn quotient(self, divisor: i64) -> Option<Self> {
        let magnitude = divisor.checked_abs()?;
        if !self.divisible_by(magnitude) {
            return None;
        }
        if self.modulus == 0 {
            return Some(Self::exact(self.residue / divisor));
        }
        Self::of(
            i128::from(self.modulus) / i128::from(magnitude),
            i128::from(self.residue / divisor),
        )
    }

    /// The nearest members strictly above and below a value, in that order. Only informative
    /// positive moduli have such recurring neighbors. A normalized residue can be near i64::MAX
    /// even when the value being compared is a small negative Number (or conversely).
    pub(super) fn strict_neighbors(self, value: i64) -> [Option<i64>; 2] {
        debug_assert!(self.modulus > 1);
        let residue = i128::from(self.residue);
        let wide = i128::from(value);
        let above = self.endpoint_offset(residue - wide, true);
        let below = self.endpoint_offset(wide - residue, true);
        [value.checked_add(above), value.checked_sub(below)]
    }

    /// The distance to the next class member. Bias strict requests by one before taking the
    /// residue, then restore that one. Keep the difference wide before the remainder, not the
    /// resulting bound: the positive modulus fits i64, and the remainder is smaller than it.
    fn endpoint_offset(self, difference: i128, strict: bool) -> i64 {
        let bias = i128::from(strict);
        ((difference - bias).rem_euclid(i128::from(self.modulus)) + bias) as i64
    }

    /// Intersect a range with this class, keeping its first and last members.
    pub(super) fn narrow(self, range: Range) -> Option<Range> {
        if range.kind != IntegerKind::Number {
            return None;
        }
        if self.modulus == 0 {
            return (range.min <= self.residue && self.residue <= range.max).then_some(Range {
                min: self.residue,
                max: self.residue,
                ..range
            });
        }
        let residue = i128::from(self.residue);
        let low = i128::from(range.min)
            + i128::from(self.endpoint_offset(residue - i128::from(range.min), false));
        let high = i128::from(range.max)
            - i128::from(self.endpoint_offset(i128::from(range.max) - residue, false));
        Range::new(low, high).map(|narrowed| Range {
            kind: range.kind,
            ..narrowed
        })
    }
}

fn gcd(first: i128, second: i128) -> i128 {
    let (mut a, mut b) = (first.unsigned_abs(), second.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a as i128
}

/// The congruence recorded for a local, against the hull its range had when it was made.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Stride {
    pub(super) hull: Range,
    pub(super) class: Congruence,
    /// A local this one is a multiple of, whatever value that one holds; see
    /// `State::divisor_of`. The class is then the empty one when no modulus is known.
    pub(super) divisor: Option<BindingId>,
}

/// What a state says of a local's multiples when two states join: the congruence class and
/// the divisor local both states agree on.
#[derive(Clone, Copy, Default)]
pub(super) struct Joined {
    pub(super) class: Option<Congruence>,
    pub(super) divisor: Option<BindingId>,
}

/// The class that says nothing, kept only beside a divisor.
pub(super) const EVERY_INTEGER: Congruence = Congruence {
    modulus: 1,
    residue: 0,
};

impl State {
    /// The congruence of a local: the recorded one while it matches its range, else the
    /// exact class of a range that is a single value.
    pub(super) fn stride_of(&self, id: BindingId) -> Option<Congruence> {
        let range = *self.values().get(&id)?;
        if range.kind != IntegerKind::Number {
            return None;
        }
        match self.intervals.stride_record(id) {
            Some(record) if record.hull == range && record.class.modulus != 1 => Some(record.class),
            _ if range.min == range.max => Some(Congruence::exact(range.min)),
            // Why the listed values count: their common class is a fact of the set alone, so
            // a local that holds a few values keeps a class no write has recorded.
            _ if range.min > 0 && self.single_bit(id) => {
                // Why the least power of two the hull reaches: every other member is a power
                // of two at least as large, so a multiple of it.
                let least = u32::try_from(range.min).ok()?.checked_next_power_of_two()?;
                Congruence::of(i128::from(least), 0)
            }
            // Why only recorded pieces: a range of more than one value is an interval.
            _ => Congruence::of_pieces(self.intervals.points_record(id)?.listed(range)?),
        }
    }

    /// Narrows the range of `id` to what `range` shares with it, and keeps the record of the
    /// local. Why not only the range: a record holds for the range it was made against,
    /// and a narrowing writes no value, so what was known of every value still holds.
    pub(super) fn narrow_keeping_stride(&mut self, id: BindingId, range: Range) {
        let record = self
            .intervals
            .stride_record(id)
            .filter(|record| self.values().get(&id) == Some(&record.hull))
            .copied();
        self.meet_range(id, range);
        if let Some(mut record) = record
            && let Some(hull) = self.values().get(&id).copied()
        {
            record.hull = hull;
            self.intervals.set_stride_record(id, Some(record));
        }
    }

    fn meet_range(&mut self, id: BindingId, range: Range) {
        let known = self.values_mut().entry_or_insert(id, range);
        if known.kind == range.kind && known.min.max(range.min) <= known.max.min(range.max) {
            known.min = known.min.max(range.min);
            known.max = known.max.min(range.max);
        }
    }

    /// Records `class` for the local against the range it has now. A class of every integer
    /// is not recorded: it says nothing the range does not.
    pub(super) fn record_stride(&mut self, id: BindingId, class: Congruence) {
        let Some(range) = self.values().get(&id).copied() else {
            return;
        };
        if range.kind != IntegerKind::Number {
            return;
        }
        let divisor = self.divisor_of(id);
        let record = (class.modulus != 1 || divisor.is_some()).then_some(Stride {
            hull: range,
            class,
            divisor,
        });
        self.intervals.set_stride_record(id, record);
    }

    /// The local `id` is a multiple of, while the range is the hull the record was made for.
    /// Why a local and not a value: the amount a countdown subtracts is different on each
    /// execution, so no fixed modulus holds, but every value of the counter stays a multiple of
    /// whichever one the amount has. The divisor is an immutable local, so the fact cannot go
    /// stale by a write to it; a rebinding of it forgets the record (`forget_local`).
    pub(super) fn divisor_of(&self, id: BindingId) -> Option<BindingId> {
        let range = *self.values().get(&id)?;
        let record = self.intervals.stride_record(id)?;
        (range.kind == IntegerKind::Number && record.hull == range)
            .then_some(record.divisor)
            .flatten()
    }

    /// Records that `id` is a multiple of the immutable local `divisor`, against the range it
    /// has now.
    pub(super) fn record_divisor(&mut self, id: BindingId, divisor: BindingId) {
        let Some(range) = self.values().get(&id).copied() else {
            return;
        };
        if range.kind != IntegerKind::Number || id == divisor {
            return;
        }
        let class = self.stride_of(id).unwrap_or(EVERY_INTEGER);
        self.intervals.set_stride_record(
            id,
            Some(Stride {
                hull: range,
                class,
                divisor: Some(divisor),
            }),
        );
        self.intervals.note_divisor();
    }
}

/// The congruences two states give a local, joined.
pub(super) fn join(left: &State, right: &State) -> HashMap<BindingId, Joined> {
    let mut joined = HashMap::default();
    for (id, unchanged) in left.intervals.shared_locals(&right.intervals) {
        // An unrecorded range of more than one value has a class only as a single bit, which
        // needs it above zero, and no divisor.
        if unchanged.is_some_and(|range| {
            range.min != range.max && (range.kind != IntegerKind::Number || range.min <= 0)
        }) {
            continue;
        }
        let class = left
            .stride_of(id)
            .and_then(|first| first.join(right.stride_of(id)?));
        let divisor = left
            .divisor_of(id)
            .filter(|divisor| right.divisor_of(id) == Some(*divisor));
        if class.is_some() || divisor.is_some() {
            joined.insert(id, Joined { class, divisor });
        }
    }
    joined
}

impl Walk<'_> {
    /// Independent classes lose the correlation between a local and its translates.
    /// In a linear form over one such family, replacing each term by base + offset
    /// leaves the sum of the coefficients times the base, plus a constant.
    pub(super) fn linear_stride(&self, expr: &Expr, state: &State) -> Option<Congruence> {
        use lengths::Reference;
        use relations::Term;

        // Even a cancelling term must have been exact before cancellation.
        let form = self.linear(expr, &mut Some(IntegerKind::Number), false)?;
        let Some(((Term::Value(Reference::Local(base)), first), rest)) = form.terms().split_first()
        else {
            return None;
        };
        let mut coefficient = i128::from(*first);
        let mut constant = i128::from(form.addend());
        if !rest.is_empty() {
            let offsets = state.relations.offsets_of(*base);
            for (term, weight) in rest {
                let Term::Value(Reference::Local(id)) = term else {
                    return None;
                };
                let (_, offset) = offsets.iter().find(|(other, _)| other == id)?;
                coefficient = coefficient.checked_add(i128::from(*weight))?;
                constant = constant.checked_add(i128::from(*weight) * i128::from(*offset))?;
            }
        }
        Congruence::of(coefficient, constant)
    }
}

/// The range of an exact division: the dividend range narrowed to the multiples of
/// `divisor` its class keeps, divided endpoint-wise. `None` unless the class is a
/// multiple of the divisor throughout.
pub(super) fn quotient_range(dividend: Range, class: Congruence, divisor: i64) -> Option<Range> {
    let magnitude = divisor.checked_abs()?;
    if magnitude == 0 || !class.divisible_by(magnitude) {
        return None;
    }
    let source = class.narrow(dividend)?;
    let (low, high) = (source.min / divisor, source.max / divisor);
    Range::new(i128::from(low.min(high)), i128::from(low.max(high)))
}

/// The congruence of an expression's value, from the congruences and exact ranges of the
/// locals it reads. Anything whose value is not an integer combination of those — a call, a
/// field read — has none, and the write that binds it drops the record instead. `ranges` must
/// hold the visit of `expr`.
///
/// Why every operation needs a range of its own: a class is arithmetic on exact integers, and an
/// operation whose exact value may pass 2^53 rounds, which moves the residue. Only `ranges` says
/// that it cannot.
pub(super) fn of(expr: &Expr, state: &State, ranges: &Analysis) -> Option<Congruence> {
    let of = |expr: &Expr| of(expr, state, ranges);
    match &expr.kind {
        ExprKind::Literal(Literal::Number(number)) => {
            Range::number(*number).map(|range| Congruence::exact(range.min))
        }
        ExprKind::Local(id) => state.stride_of(*id),
        ExprKind::Unary { operator, argument } => {
            ranges.raw(expr.id)?;
            let class = of(argument)?;
            match operator {
                UnaryOperator::UnaryPlus => Some(class),
                UnaryOperator::UnaryNegation => Congruence::exact(0).shifted(class, -1),
                _ => None,
            }
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            use BinaryOperator as Op;
            ranges.raw(expr.id)?;
            match operator {
                Op::Addition => of(left)?.shifted(of(right)?, 1),
                Op::Subtraction => of(left)?.shifted(of(right)?, -1),
                Op::Multiplication => match (of(left), of(right)) {
                    (Some(first), Some(second)) => first.product(second),
                    (Some(exact), None) if exact.modulus == 0 => {
                        scaled_local(right, exact.residue, state)
                    }
                    (None, Some(exact)) if exact.modulus == 0 => {
                        scaled_local(left, exact.residue, state)
                    }
                    _ => None,
                },
                // The remainder is the dividend minus a multiple of the divisor, so it keeps
                // the dividend's class modulo the divisor.
                Op::Remainder => remainder(of(left)?, of(right)?),
                Op::Division => {
                    let dividend = of(left)?;
                    let divisor = of(right)?;
                    if divisor.modulus != 0 {
                        return None;
                    }
                    dividend.quotient(divisor.residue)
                }
                // A left shift multiplies by a power of two; the Int32 wrap can break a
                // class the product would keep, so only an exact product small enough to
                // stay in Int32 is read, which is the shift of a single exact value.
                Op::ShiftLeft => {
                    let value = of(left)?;
                    let count = of(right)?;
                    if value.modulus != 0
                        || count.modulus != 0
                        || !(0..=30).contains(&count.residue)
                    {
                        return None;
                    }
                    let shifted = i128::from(value.residue) << count.residue;
                    i32::try_from(shifted)
                        .is_ok()
                        .then(|| Congruence::exact(shifted as i64))
                }
                _ => None,
            }
        }
        // Both arms are read in the state the test leaves: the test must not write, and
        // each arm is itself effect-free here, so the joined class holds on both paths.
        ExprKind::Conditional { test, yes, no } if reads_only(test) => {
            ranges.raw(expr.id)?;
            of(yes)?.join(of(no)?)
        }
        // Rounding an integer is the integer itself.
        ExprKind::Call {
            target:
                CallTarget::Host(HostCall::Math(
                    MathIntrinsic::Floor
                    | MathIntrinsic::Ceil
                    | MathIntrinsic::Trunc
                    | MathIntrinsic::Round,
                )),
            receiver: None,
            arguments,
        } => {
            let [argument] = arguments.as_slice() else {
                return None;
            };
            ranges.raw(expr.id)?;
            of(argument)
        }
        _ => None,
    }
}

/// The class of `dividend % divisor` for an exact nonzero `divisor`.
pub(super) fn remainder(dividend: Congruence, divisor: Congruence) -> Option<Congruence> {
    if divisor.modulus != 0 || divisor.residue == 0 {
        return None;
    }
    if dividend.modulus == 0 {
        return Some(Congruence::exact(dividend.residue % divisor.residue));
    }
    Congruence::of(
        gcd(i128::from(dividend.modulus), i128::from(divisor.residue)),
        i128::from(dividend.residue),
    )
}

/// The class of `factor * local` where only the factor's class is known: a multiple of an
/// exact factor is a multiple of the factor, whatever the local holds. The local must be
/// one the state holds an integer range for, which is what makes its values integers.
fn scaled_local(expr: &Expr, factor: i64, state: &State) -> Option<Congruence> {
    let ExprKind::Local(id) = expr.kind else {
        return None;
    };
    if !state
        .values()
        .get(&id)
        .is_some_and(|range| range.kind == IntegerKind::Number)
    {
        return None;
    }
    if factor == 0 {
        return Some(Congruence::exact(0));
    }
    Congruence::of(i128::from(factor), 0)
}

/// The congruence a compound write `local op= value` leaves, from the local's class before
/// the write and the value's class. Any other operator leaves none the transfer knows.
pub(super) fn after_compound(
    operator: BinaryOperator,
    local: BindingId,
    value: &Expr,
    state: &State,
    ranges: &Analysis,
) -> Option<Congruence> {
    let old = state.stride_of(local)?;
    let amount = of(value, state, ranges)?;
    match operator {
        BinaryOperator::Addition => old.shifted(amount, 1),
        BinaryOperator::Subtraction => old.shifted(amount, -1),
        BinaryOperator::Multiplication => old.product(amount),
        BinaryOperator::Division => {
            if amount.modulus != 0 {
                return None;
            }
            old.quotient(amount.residue)
        }
        BinaryOperator::Remainder => remainder(old, amount),
        _ => None,
    }
}
