//! The values a local can take, kept as a short sorted list of disjoint intervals inside its hull:
//! `{3, 20}`, the 64 squares `0..=63`, or `-1` and every square from `16` up (`[-1, 103]` without
//! `[0, 15]`). An interval alone joins them into a hull that bit operations, remainders and
//! floored quotients widen on every step, and that a guard `x >= 0` cannot narrow past `0`; the
//! pieces map through each operation exactly when they are few, and a guard cuts them.
//!
//! Why a record valid only while the local still has the hull it was made for: every other writer
//! of the local's range (hypotheses, calls) stays unaware of the pieces, and a range that moved
//! off the hull says the record may be stale.
//!
//! Why a cap: a set is evaluated by enumeration, so its size and the product of two operand sets
//! bound the work; pieces past the cap of pieces are coarsened by filling their smallest gaps.
use super::*;
use crate::effects::reads_only;
use std::sync::Arc as Rc;

/// The most values a set that is enumerated holds.
pub(super) const CAP: usize = 256;
/// The most operand pairs one binary operation enumerates.
const PAIRS: usize = 4096;
/// The most intervals a record holds.
const MAX_PIECES: usize = 64;

/// Sorted disjoint intervals that are not adjacent, and the hull the owner's range had when they
/// were recorded.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Points {
    hull: Range,
    pieces: Rc<[(i64, i64)]>,
}

impl Points {
    /// The pieces, while the range is the hull they were recorded for.
    pub(super) fn listed(&self, range: Range) -> Option<&[(i64, i64)]> {
        (self.hull == range).then_some(&self.pieces)
    }
    pub(super) fn bits(&self, range: Range) -> bits::Bits {
        if self.hull == range {
            bits::from_pieces(range, &self.pieces)
        } else {
            bits::Bits::default()
        }
    }
}

pub(super) type Pieces = Vec<(i64, i64)>;

/// The pieces a field's values are held to, shared between the solves that assume them.
pub(super) type Shape = Rc<[(i64, i64)]>;

/// The pieces of `shape` inside `range`, or `range` itself where there is no shape.
pub(super) fn clip(shape: Option<&Shape>, range: Range) -> Pieces {
    let Some(shape) = shape else {
        return vec![(range.min, range.max)];
    };
    shape
        .iter()
        .filter_map(|&(low, high)| {
            let (low, high) = (low.max(range.min), high.min(range.max));
            (low <= high).then_some((low, high))
        })
        .collect()
}

/// Whether the interval `low..=high` lies inside one piece of `shape`. Why one: pieces are
/// disjoint and not adjacent, so an interval that spans two contains a value of neither.
pub(super) fn covers(shape: &[(i64, i64)], low: i64, high: i64) -> bool {
    shape
        .iter()
        .any(|&(first, last)| first <= low && high <= last)
}

/// `pieces` with every gap but the widest filled: the two intervals around the widest gap.
pub(super) fn widest_gap_only(pieces: &[(i64, i64)]) -> Pieces {
    match (widest_gap(pieces), pieces.first(), pieces.last()) {
        (Some((low, high)), Some(first), Some(last)) => {
            vec![(first.0, low - 1), (high + 1, last.1)]
        }
        _ => pieces.to_vec(),
    }
}

fn count(pieces: &[(i64, i64)]) -> i128 {
    pieces
        .iter()
        .map(|(low, high)| i128::from(*high) - i128::from(*low) + 1)
        .sum()
}

/// The union of two lists, merged where they touch, with its smallest gaps filled past the cap.
pub(super) fn union(first: &[(i64, i64)], second: &[(i64, i64)]) -> Pieces {
    let mut all: Pieces = first.iter().chain(second).copied().collect();
    all.sort_unstable();
    let mut merged: Pieces = Vec::new();
    for (low, high) in all {
        match merged.last_mut() {
            Some(last) if low <= last.1.saturating_add(1) => last.1 = last.1.max(high),
            _ => merged.push((low, high)),
        }
    }
    while merged.len() > MAX_PIECES {
        let at = (1..merged.len())
            .min_by_key(|&index| merged[index].0 - merged[index - 1].1)
            .unwrap_or(1);
        let (_, high) = merged.remove(at);
        merged[at - 1].1 = high;
    }
    merged
}

/// The widest gap between the pieces.
fn widest_gap(pieces: &[(i64, i64)]) -> Option<(i64, i64)> {
    pieces
        .windows(2)
        .map(|pair| (pair[0].1 + 1, pair[1].0 - 1))
        .max_by_key(|(low, high)| high - low)
}

pub(super) fn pieces_of_values(values: &[i64]) -> Pieces {
    let mut pieces: Pieces = Vec::new();
    for &value in values {
        match pieces.last_mut() {
            Some(last) if value == last.1 + 1 => last.1 = value,
            _ => pieces.push((value, value)),
        }
    }
    pieces
}

fn normalised(mut values: Vec<i64>) -> Option<Vec<i64>> {
    values.sort_unstable();
    values.dedup();
    (!values.is_empty() && values.len() <= CAP).then_some(values)
}

/// The pieces of a value that crosses a call: what every call site passed, or every return gave.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) enum PieceSet {
    /// No call or return seen yet.
    #[default]
    Bottom,
    Known(Rc<[(i64, i64)]>),
    Top,
}

impl PieceSet {
    /// The pieces of a value with this range, or `Top` where it has none.
    pub(super) fn of_range(range: Option<Range>) -> Self {
        match range {
            Some(range) if range.kind == IntegerKind::Number => {
                Self::Known(vec![(range.min, range.max)].into())
            }
            _ => Self::Top,
        }
    }
    pub(super) fn known(pieces: Pieces) -> Self {
        Self::Known(pieces.into())
    }
    /// Joins `next` in and says whether more than a range changed: a contiguous range moves
    /// with the interval that carries it, and only pieces with a gap are this set's to track.
    pub(super) fn join(&mut self, next: &Self) -> bool {
        let joined = match (&*self, next) {
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (Self::Bottom, other) | (other, Self::Bottom) => other.clone(),
            (Self::Known(first), Self::Known(second)) => Self::known(union(first, second)),
        };
        let gappy = |set: &Self| matches!(set, Self::Known(pieces) if pieces.len() > 1);
        let changed = joined != *self && (gappy(&joined) || gappy(self));
        *self = joined;
        changed
    }
    /// The pieces, when they have the hull `range` has and more than one piece.
    pub(super) fn pieces_in(&self, range: Range) -> Option<Pieces> {
        match self {
            Self::Known(pieces)
                if pieces.len() > 1
                    && range.kind == IntegerKind::Number
                    && pieces.first().map(|p| p.0) == Some(range.min)
                    && pieces.last().map(|p| p.1) == Some(range.max) =>
            {
                Some(pieces.to_vec())
            }
            _ => None,
        }
    }
    /// The values of a set of at most `CAP` values.
    pub(super) fn values(&self) -> Option<Vec<i64>> {
        let Self::Known(pieces) = self else {
            return None;
        };
        (count(pieces) <= CAP as i128)
            .then(|| pieces.iter().flat_map(|(low, high)| *low..=*high).collect())
    }
}

/// The values of `pieces`, when they are few.
pub(super) fn values(pieces: &[(i64, i64)]) -> Option<Vec<i64>> {
    (count(pieces) <= CAP as i128)
        .then(|| pieces.iter().flat_map(|(low, high)| *low..=*high).collect())
}

/// The pieces a call passes for `argument`, whose range is `range`.
pub(super) fn argument_pieces(
    argument: &Expr,
    range: Option<Range>,
    state: &State,
    results: &Results,
) -> PieceSet {
    let Some(range) = range.filter(|range| range.kind == IntegerKind::Number) else {
        return PieceSet::Top;
    };
    let pieces = match &argument.kind {
        ExprKind::Local(id) => state.pieces_of(*id),
        _ => of(argument, state, results).map(|values| pieces_of_values(&values)),
    };
    match pieces {
        Some(pieces)
            if pieces.first().map(|p| p.0) == Some(range.min)
                && pieces.last().map(|p| p.1) == Some(range.max) =>
        {
            PieceSet::known(pieces)
        }
        _ => PieceSet::of_range(Some(range)),
    }
}

impl State {
    /// The pieces of a local: the recorded ones while they match its range, else the range.
    pub(super) fn pieces_of(&self, id: BindingId) -> Option<Pieces> {
        let range = *self.values().get(&id)?;
        if range.kind != IntegerKind::Number {
            return None;
        }
        match self.intervals.points_record(id) {
            Some(points) if points.hull == range => Some(points.pieces.to_vec()),
            _ => Some(vec![(range.min, range.max)]),
        }
    }
    /// The values of a local that has few.
    pub(super) fn point_values(&self, id: BindingId) -> Option<Vec<i64>> {
        values(&self.pieces_of(id)?)
    }
    /// Records `values` for the local and narrows its range to their hull.
    pub(super) fn record_points(&mut self, id: BindingId, values: Vec<i64>) {
        self.record_pieces(id, pieces_of_values(&values));
    }
    /// Records `pieces` for the local, cut to its range, and narrows the range to their hull.
    /// Returns whether any value is left.
    pub(super) fn record_pieces(&mut self, id: BindingId, pieces: Pieces) -> bool {
        let Some(range) = self.values().get(&id).copied() else {
            return true;
        };
        if range.kind != IntegerKind::Number {
            return true;
        }
        let cut: Pieces = pieces
            .into_iter()
            .filter_map(|(low, high)| {
                let (low, high) = (low.max(range.min), high.min(range.max));
                (low <= high).then_some((low, high))
            })
            .collect();
        let (Some(first), Some(last)) = (cut.first(), cut.last()) else {
            return false;
        };
        let hull = Range {
            min: first.0,
            max: last.1,
            kind: IntegerKind::Number,
        };
        self.values_mut().insert(id, hull);
        // Pieces that fill their hull say nothing an interval does not.
        let record = (cut.len() > 1).then(|| Points {
            hull,
            pieces: cut.into(),
        });
        self.intervals.set_points_record(id, record);
        true
    }
}

/// The values of `left op right` for each pair, or `None` where one pair has no exact integer
/// result.
fn pairs(left: &[i64], right: &[i64], each: impl Fn(i64, i64) -> Option<i64>) -> Option<Vec<i64>> {
    if left.len().checked_mul(right.len())? > PAIRS {
        return None;
    }
    let mut out = Vec::new();
    for &a in left {
        for &b in right {
            out.push(each(a, b)?);
        }
    }
    normalised(out)
}

fn exact(value: i128) -> Option<i64> {
    Range::new(value, value).map(|range| range.min)
}

fn int32(value: i64) -> Option<i32> {
    i32::try_from(value).ok()
}

fn binary(operator: BinaryOperator, left: &[i64], right: &[i64]) -> Option<Vec<i64>> {
    use BinaryOperator as Op;
    match operator {
        Op::Addition => pairs(left, right, |a, b| exact(i128::from(a) + i128::from(b))),
        Op::Subtraction => pairs(left, right, |a, b| exact(i128::from(a) - i128::from(b))),
        Op::Multiplication => pairs(left, right, |a, b| exact(i128::from(a) * i128::from(b))),
        // The remainder keeps the dividend's sign, as `%` does for integers; a zero divisor is
        // NaN, which no integer set denotes.
        Op::Remainder => pairs(left, right, |a, b| (b != 0).then(|| a % b)),
        Op::BitwiseAnd => pairs(left, right, |a, b| Some(i64::from(int32(a)? & int32(b)?))),
        Op::BitwiseOR => pairs(left, right, |a, b| Some(i64::from(int32(a)? | int32(b)?))),
        Op::BitwiseXor => pairs(left, right, |a, b| Some(i64::from(int32(a)? ^ int32(b)?))),
        Op::ShiftLeft => pairs(left, right, |a, b| {
            Some(i64::from(int32(a)? << (int32(b)? & 31)))
        }),
        Op::ShiftRight => pairs(left, right, |a, b| {
            Some(i64::from(int32(a)? >> (int32(b)? & 31)))
        }),
        Op::ShiftRightZeroFill => pairs(left, right, |a, b| {
            Some(i64::from((int32(a)? as u32) >> (int32(b)? & 31)))
        }),
        _ => None,
    }
}

/// The exact `round(a / b)` where `round` is floor, ceiling or truncation, for integers whose
/// quotient is far from the double rounding margin (both are below 2^53).
fn quotient(round: MathIntrinsic, left: &[i64], right: &[i64]) -> Option<Vec<i64>> {
    pairs(left, right, |a, b| {
        if b == 0 {
            return None;
        }
        let (a, b) = (i128::from(a), i128::from(b));
        let truncated = a / b;
        let inexact = a % b != 0;
        let floor = if inexact && ((a < 0) != (b < 0)) {
            truncated - 1
        } else {
            truncated
        };
        exact(match round {
            MathIntrinsic::Trunc => truncated,
            MathIntrinsic::Floor => floor,
            MathIntrinsic::Ceil if inexact => floor + 1,
            MathIntrinsic::Ceil => truncated,
            _ => return None,
        })
    })
}

/// The set of values `expr` takes, from sets and small ranges of the locals it reads.
pub(super) fn of(expr: &Expr, state: &State, results: &Results) -> Option<Vec<i64>> {
    if !reads_only(expr) && !calls_only(expr) {
        return None;
    }
    evaluate(expr, state, results)
}

/// What the walk knows about the values behind a call or a field read.
pub(super) trait Oracle {
    /// The values a project function returns at every call, when they are few.
    fn result(&self, function: FunctionId) -> Option<Vec<i64>>;
    /// The values the field holds whenever it is read, when they are few.
    fn field(&self, shape: ShapeId, field: FieldId) -> Option<Vec<i64>>;
}

pub(super) type Results<'a> = dyn Oracle + 'a;

/// Whether the only impure parts of `expr` are calls of project functions whose arguments are
/// pure: the walk of such a call changes no local, and the values it returns do not depend on
/// the state of the caller.
fn calls_only(expr: &Expr) -> bool {
    struct Calls(bool);
    impl Visit for Calls {
        fn expr(&mut self, value: &Expr) {
            match &value.kind {
                ExprKind::Call {
                    target: CallTarget::Project { .. },
                    receiver,
                    arguments,
                    ..
                } => {
                    self.0 &= arguments.iter().all(reads_only)
                        && receiver.as_deref().is_none_or(reads_only);
                }
                _ => {
                    self.0 &= crate::effects::node_reads_only(value);
                    visit::walk_expr(self, value);
                }
            }
        }
    }
    let mut calls = Calls(true);
    calls.expr(expr);
    calls.0
}

fn evaluate(expr: &Expr, state: &State, results: &Results) -> Option<Vec<i64>> {
    match &expr.kind {
        ExprKind::Literal(Literal::Number(number)) => {
            Range::number(*number).map(|range| vec![range.min])
        }
        ExprKind::Local(id) => state.point_values(*id),
        ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            ..
        } => results.field(*shape, *field),
        ExprKind::Unary { operator, argument } => {
            let values = evaluate(argument, state, results)?;
            match operator {
                UnaryOperator::UnaryPlus => Some(values),
                UnaryOperator::UnaryNegation => {
                    normalised(values.iter().map(|value| -value).collect())
                }
                UnaryOperator::BitwiseNot => normalised(
                    values
                        .iter()
                        .map(|value| int32(*value).map(|v| i64::from(!v)))
                        .collect::<Option<_>>()?,
                ),
                _ => None,
            }
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => binary(
            *operator,
            &evaluate(left, state, results)?,
            &evaluate(right, state, results)?,
        ),
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => results.result(*function),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::Math(intrinsic)),
            arguments,
            ..
        } => match (intrinsic, arguments.as_slice()) {
            (MathIntrinsic::Floor | MathIntrinsic::Ceil | MathIntrinsic::Trunc, [argument]) => {
                match &argument.kind {
                    ExprKind::Binary {
                        operator: BinaryOperator::Division,
                        left,
                        right,
                    } => quotient(
                        *intrinsic,
                        &evaluate(left, state, results)?,
                        &evaluate(right, state, results)?,
                    ),
                    // A set holds integers, which these functions leave alone.
                    _ => evaluate(argument, state, results),
                }
            }
            (MathIntrinsic::Abs, [argument]) => normalised(
                evaluate(argument, state, results)?
                    .into_iter()
                    .map(i64::abs)
                    .collect(),
            ),
            (MathIntrinsic::Max | MathIntrinsic::Min, [first, second]) => {
                let maximum = *intrinsic == MathIntrinsic::Max;
                pairs(
                    &evaluate(first, state, results)?,
                    &evaluate(second, state, results)?,
                    |a, b| Some(if maximum { a.max(b) } else { a.min(b) }),
                )
            }
            _ => None,
        },
        _ => None,
    }
}

/// The range of `expr` cut to the hull of its values, when the values of its operands are known.
pub(super) fn tighten(expr: &Expr, range: Range, state: &State, results: &Results) -> Range {
    // Intersecting an already exact interval cannot narrow it further; an empty
    // intersection leaves the original interval below. Avoid re-enumerating the
    // operands of every ancestor whose interval already gives the exact value.
    if range.kind == IntegerKind::Number
        && range.min < range.max
        && let Some(values) = of(expr, state, results)
        && let (Some(&low), Some(&high)) = (values.first(), values.last())
    {
        let narrowed = Range {
            min: range.min.max(low),
            max: range.max.min(high),
            ..range
        };
        if narrowed.min <= narrowed.max {
            return narrowed;
        }
    }
    range
}

/// The pieces two states give a local, joined, where they leave a gap inside the hull.
pub(super) fn join(left: &State, right: &State) -> HashMap<BindingId, Pieces> {
    let mut joined = HashMap::default();
    for (id, unchanged) in left.intervals.shared_locals(&right.intervals) {
        // One range on both sides and no recorded pieces: the union is that range, one piece.
        if unchanged.is_some() {
            continue;
        }
        let (Some(first), Some(second)) = (left.pieces_of(id), right.pieces_of(id)) else {
            continue;
        };
        let union = union(&first, &second);
        if union.len() > 1 {
            joined.insert(id, union);
        }
    }
    joined
}

/// Narrows a local the guard `local operator right` constrains: its range to `narrowed`, its
/// pieces to what lies in it and, for `!=` of one value, without that value. Returns whether the
/// state is still reachable.
pub(super) fn narrow(
    state: &mut State,
    id: BindingId,
    narrowed: Range,
    operator: BinaryOperator,
    right: Range,
) -> bool {
    use BinaryOperator as Op;
    let before = state.pieces_of(id);
    // Why only a test that leaves a value out rounds the ends: it takes one end of the hull
    // away, and the next member of the class is the end that is left. A bound the other
    // comparisons give already is one, and rounding it moved proofs that rest on it.
    let class = state.stride_of(id);
    let excludes = matches!(operator, Op::Inequality | Op::StrictInequality);
    let narrowed = class
        .filter(|_| excludes)
        .and_then(|class| class.narrow(narrowed))
        .unwrap_or(narrowed);
    // Why the amount: a positive multiple of a local is at least that local.
    let divisor = state.divisor_of(id);
    let narrowed = divisor
        .filter(|_| excludes && narrowed.min > 0)
        .and_then(|amount| state.values().get(&amount).copied())
        .filter(|amount| amount.kind == IntegerKind::Number && amount.min > narrowed.min)
        .and_then(|amount| Range::new(i128::from(amount.min), i128::from(narrowed.max)))
        .map(|rounded| Range {
            kind: narrowed.kind,
            ..rounded
        })
        .unwrap_or(narrowed);
    state.values_mut().insert(id, narrowed);
    if let Some(class) = class {
        state.record_stride(id, class);
    }
    if let Some(amount) = divisor {
        state.record_divisor(id, amount);
    }
    let Some(mut pieces) = before else {
        return true;
    };
    if matches!(operator, Op::Inequality | Op::StrictInequality)
        && right.min == right.max
        && right.kind == IntegerKind::Number
    {
        let value = right.min;
        pieces = pieces
            .into_iter()
            .flat_map(|(low, high)| {
                if (low..=high).contains(&value) {
                    vec![(low, value - 1), (value + 1, high)]
                } else {
                    vec![(low, high)]
                }
            })
            .filter(|(low, high)| low <= high)
            .collect();
    }
    state.record_pieces(id, pieces)
}
