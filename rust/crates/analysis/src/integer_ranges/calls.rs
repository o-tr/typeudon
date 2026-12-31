//! One monotone input/result contract per owned callable. Heap facts are frozen
//! between solves; neither provisional reachability nor selected callers publish.
use super::relations::{Form, Term};
use super::*;
mod dependencies;
mod memo;
mod overdue;
mod schedule;
use memo::Contracts;
pub(super) use memo::Memo;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum ResultRange {
    #[default]
    Bottom,
    Known(Range),
    Top,
}
impl From<Option<Range>> for ResultRange {
    fn from(value: Option<Range>) -> Self {
        value.map_or(Self::Top, Self::Known)
    }
}
impl ResultRange {
    pub(super) fn join(&mut self, next: Self, widen: Option<&Thresholds>) -> bool {
        let value = match (*self, next) {
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (Self::Bottom, value) | (value, Self::Bottom) => value,
            (Self::Known(a), Self::Known(b)) => match a.typed_join(b) {
                Some(joined) => widen
                    .map_or(Some(joined), |w| w.expand(a, joined))
                    .map_or(Self::Top, Self::Known),
                None => Self::Top,
            },
        };
        let changed = *self != value;
        *self = value;
        changed
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Argument {
    numeric: ResultRange,
    bits: bits::Bits,
    undefined: bool,
    /// The range the argument has when it is not undefined.
    defined: ResultRange,
    /// The most elements the argument holds when it is an array (`[0, most]`); top where no
    /// bound is known. Why it joins by hull and never widens: only literals, allocation sizes and
    /// the bounds the program names produce one, so a chain of joins is short.
    length: ResultRange,
    presence: coverage::Presence,
    /// Every actual member of a multi-array coverage group was the same object.
    same_coverage_group: bool,
    /// How many times joining a later call grew `numeric` or `defined`: the first few joins are
    /// exact, and only a contract that keeps growing widens to a threshold.
    grown: u8,
}
impl From<Option<Range>> for Argument {
    fn from(value: Option<Range>) -> Self {
        Self {
            numeric: ResultRange::from(value),
            bits: value.map_or_else(bits::Bits::default, bits::Bits::from_range),
            undefined: value.is_none(),
            defined: ResultRange::from(value),
            length: ResultRange::Top,
            presence: coverage::Presence::Unknown,
            same_coverage_group: false,
            grown: 0,
        }
    }
}
impl Argument {
    pub(super) fn with_presence(
        mut self,
        presence: coverage::Presence,
        same_coverage_group: bool,
    ) -> Self {
        self.presence = presence;
        self.same_coverage_group = same_coverage_group;
        self
    }
    pub(super) fn with_bits(mut self, word: bits::Bits) -> Self {
        if !matches!(self.numeric, ResultRange::Known(range) if range.kind != IntegerKind::Number) {
            self.bits = self.bits.meet(word);
        }
        self
    }
    /// The argument with the array length bound `most`, if there is one.
    pub(super) fn with_length(self, most: Option<u32>) -> Self {
        Self {
            length: most.map_or(ResultRange::Top, |most| {
                ResultRange::Known(Range {
                    kind: IntegerKind::Number,
                    min: 0,
                    max: i64::from(most),
                })
            }),
            ..self
        }
    }
    /// The most elements the callers pass, once every one of them states a bound.
    pub(super) fn length_bound(&self) -> Option<u32> {
        match self.length {
            ResultRange::Known(range) => u32::try_from(range.max).ok(),
            _ => None,
        }
    }
    pub(super) const UNDEFINED: Self = Self {
        numeric: ResultRange::Bottom,
        bits: bits::Bits::TOP,
        undefined: true,
        defined: ResultRange::Bottom,
        length: ResultRange::Top,
        presence: coverage::Presence::Unknown,
        same_coverage_group: false,
        grown: 0,
    };
    const UNKNOWN: Self = Self {
        numeric: ResultRange::Top,
        bits: bits::Bits::TOP,
        undefined: true,
        defined: ResultRange::Top,
        length: ResultRange::Top,
        presence: coverage::Presence::Unknown,
        same_coverage_group: false,
        grown: 0,
    };
    /// An argument whose value has no range, but which has `defined` when it is not undefined.
    pub(super) fn conditional(value: Option<Range>, defined: ResultRange) -> Self {
        Self {
            defined: if value.is_some() {
                ResultRange::from(value)
            } else {
                defined
            },
            ..Self::from(value)
        }
    }
    /// A value that is `undefined` or else in `defined`: what a callee with a default for
    /// the parameter joins with the default.
    pub(super) fn maybe_undefined(defined: ResultRange) -> Self {
        let known = match defined {
            ResultRange::Known(range) => Some(range),
            _ => None,
        };
        Self {
            numeric: defined,
            bits: known.map_or_else(bits::Bits::default, bits::Bits::from_range),
            defined,
            ..Self::UNDEFINED
        }
    }
    fn join(self, other: Self, widen: Option<&Thresholds>, exact: u8) -> Self {
        // Why the first joins are exact: a contract on a cycle through the heap grows because an
        // assumed family range grew, by amounts a threshold overshoots (`[-32, 159]` widened to
        // `[-32, 255]`), and a bit-twiddling guard then finds more room than the program has.
        let widen = Thresholds::tier(widen, self.grown, exact);
        let mut numeric = self.numeric;
        numeric.join(other.numeric, widen);
        let mut defined = self.defined;
        defined.join(other.defined, widen);
        let mut word = self.bits.join(other.bits);
        let mut presence = self.presence.join(other.presence);
        let growing = numeric != self.numeric
            || defined != self.defined
            || word != self.bits
            || presence != self.presence;
        if widen.is_some() && presence != self.presence {
            presence = coverage::Presence::Unknown;
        }
        // Both components describe one value. Keeping fixed bits from an
        // exact iterate after interval widening would undo the widening on
        // entry to the callee, allowing arithmetic feedback to advance by one.
        if widen.is_some() && growing {
            word = bits::Bits::default();
        }
        let grown = if growing {
            self.grown.saturating_add(1)
        } else {
            self.grown
        };
        let mut length = self.length;
        length.join(other.length, None);
        Self {
            numeric,
            bits: word,
            undefined: self.undefined || other.undefined,
            defined,
            length,
            presence,
            same_coverage_group: self.same_coverage_group && other.same_coverage_group,
            grown,
        }
    }
}
/// How many times a cyclic argument may grow by an exact join before it widens.
const EXACT_JOINS: u8 = 6;
// Cyclic shared contracts widen to these finite source-derived thresholds.
pub(super) struct Thresholds(Vec<i64>, Option<Box<Thresholds>>);
/// How many times a cyclic contract may climb from one source-derived threshold to the next
/// before it widens to the powers of two.
const FINE_STEPS: u8 = 8;
impl Thresholds {
    /// The table a contract that has outgrown `FINE_STEPS` widens to. Why a second table: the
    /// literals of a program can be dense (every tile code from 0 to 33), and a contract that
    /// climbs through them takes a round for each, though every one of its rounds walks the
    /// functions it feeds again.
    pub(super) fn coarse(&self) -> &Self {
        self.1.as_deref().unwrap_or(self)
    }
    /// `widen` for a contract that has grown `grown` times, where `exact` joins were exact.
    pub(super) fn tier(widen: Option<&Self>, grown: u8, exact: u8) -> Option<&Self> {
        widen.filter(|_| grown >= exact).map(|table| {
            if grown >= exact.saturating_add(FINE_STEPS) {
                table.coarse()
            } else {
                table
            }
        })
    }
    /// The thresholds the literals of `program` name, sorted. Why apart from `collect`: they are
    /// the same for every solve of one program, and finding them reads all of it.
    fn literals(program: &Program) -> Vec<i64> {
        struct Bounds(Vec<i64>);
        impl Visit for Bounds {
            fn expr(&mut self, expr: &Expr) {
                if let Some(range) = literal_range(expr) {
                    for value in [range.min, range.max] {
                        self.0
                            .extend([value.saturating_sub(1), value, value.saturating_add(1)]);
                        // `1 - x` and `-x` turn a bound the program names into its mirror, which
                        // a cycle that flips a sign would otherwise widen past.
                        let mirror = value.saturating_neg();
                        self.0
                            .extend([mirror.saturating_sub(1), mirror, mirror.saturating_add(1)]);
                    }
                }
                visit::walk_expr(self, expr);
            }
        }
        // The Int32 bounds end every widening that stays an Int32, instead of leaving the range
        // unknown past the largest literal of the program.
        let mut bounds = Bounds(vec![0, i64::from(i32::MIN), i64::from(i32::MAX)]);
        visit::program(&mut bounds, program);
        bounds.0.sort_unstable();
        bounds.0.dedup();
        bounds.0
    }
    fn collect(literals: &[i64], fields: &HashMap<(ShapeId, FieldId), Range>) -> Self {
        let mut bounds = literals.to_vec();
        for value in fields.values() {
            bounds.extend([value.min, value.max]);
        }
        bounds.sort_unstable();
        bounds.dedup();
        let mut coarse = vec![0, i64::from(i32::MIN), i64::from(i32::MAX)];
        // Why every fourth power: a climb takes at most eight rounds more, and the bounds of
        // the program that matter more than that are in the fine table already.
        for power in (4..32).step_by(4).map(|bit| 1_i64 << bit) {
            coarse.extend([power - 1, -power, power, 1 - power]);
        }
        coarse.sort_unstable();
        coarse.dedup();
        Self(bounds, Some(Box::new(Self(coarse, None))))
    }
    /// The least threshold that is not below `bound`.
    fn at_least(&self, bound: i64) -> Option<i64> {
        self.0.get(self.0.partition_point(|n| *n < bound)).copied()
    }
    fn expand(&self, old: Range, next: Range) -> Option<Range> {
        // The table is sorted and deduplicated by `collect`, so the nearest threshold on each
        // side is a binary search.
        let min = if next.min < old.min {
            let above = self.0.partition_point(|n| *n <= next.min);
            *self.0[..above].last()?
        } else {
            next.min
        };
        let max = if next.max > old.max {
            let below = self.0.partition_point(|n| *n < next.max);
            *self.0.get(below)?
        } else {
            next.max
        };
        Range::new(i128::from(min), i128::from(max))?.cast(next.kind)
    }
}
/// `parameter + receiver.field <= bound` at every return that may answer `true`, or, with a
/// `capacity`, `parameter + receiver.field <= receiver.capacity.length + bound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TrueFact {
    pub(super) parameter: usize,
    pub(super) shape: ShapeId,
    pub(super) field: FieldId,
    pub(super) capacity: Option<(ShapeId, FieldId)>,
    pub(super) bound: i64,
}
impl TrueFact {
    pub(super) fn same_subject(&self, other: &Self) -> bool {
        (self.parameter, self.shape, self.field, self.capacity)
            == (other.parameter, other.shape, other.field, other.capacity)
    }
}
fn join_returns(
    old: &mut Option<Vec<ResultRange>>,
    next: Option<Vec<ResultRange>>,
    widen: Option<&Thresholds>,
) -> bool {
    let Some(next) = next else {
        return false;
    };
    match old {
        Some(old) => {
            let mut changed = false;
            for (old, next) in old.iter_mut().zip(next) {
                changed |= old.join(next, widen);
            }
            changed
        }
        none => {
            *none = Some(next);
            true
        }
    }
}
/// The largest `c` in `result <= parameter.length + c` a summary keeps.
const MAX_RESULT_BOUND: i64 = 16;
/// The pieces of one value of a contract, and how often joining grew them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Tracked {
    set: points::PieceSet,
    grown: u8,
}
/// How many times the pieces of a contract may grow before they are given up: an interval that
/// grows by a step per round is the range's to widen, and pieces with a gap that do so never end.
const PIECE_GROWTH: u8 = 12;
impl Tracked {
    fn join(&mut self, next: &points::PieceSet) -> bool {
        let changed = self.set.join(next);
        if changed {
            self.grown += 1;
            if self.grown > PIECE_GROWTH {
                self.set = points::PieceSet::Top;
            }
        }
        changed
    }
    pub(super) fn set(&self) -> &points::PieceSet {
        &self.set
    }
}
/// How far a method moves a field of its receiver from the value it found there, as an interval;
/// an end is `None` where no relation of the walk bounds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}
impl Span {
    pub(super) fn join(self, other: Self) -> Self {
        Self {
            least: self.least.zip(other.least).map(|(a, b)| a.min(b)),
            most: self.most.zip(other.most).map(|(a, b)| a.max(b)),
        }
    }
}
/// The relational call summary of a field delta: the distance a method moves `field` of its
/// receiver, by the kind of result it returns. `None` for a kind the method never returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FieldDelta {
    pub(super) field: (ShapeId, FieldId),
    pub(super) defined: Option<Span>,
    pub(super) undefined: Option<Span>,
    /// The entry value the method needs of the field so that none of its steps (nor those of a
    /// method it calls on `this`) leaves it below zero; `None` where a step has no bound.
    pub(super) need: Option<i64>,
    /// The most the field is above its entry value at any point, a call on `this` included.
    pub(super) peak: Option<i64>,
    /// The greatest literal the method stores into the field outright.
    pub(super) literals: i64,
    /// The stores that move the field by an amount the walk proved.
    pub(super) steps: HashSet<ExprId>,
    /// Nothing the method runs can write the field behind the walk, so a caller may shift what it
    /// knows of the field by the distances.
    pub(super) exact: bool,
}
impl FieldDelta {
    pub(super) fn new(field: (ShapeId, FieldId), exact: bool) -> Self {
        Self {
            exact,
            field,
            defined: None,
            undefined: None,
            need: Some(0),
            peak: Some(0),
            literals: 0,
            steps: HashSet::default(),
        }
    }
    /// A step or a call that can leave the field `below` its entry value needs the entry value
    /// to be at least `below`; an unknown `below` loses the need.
    pub(super) fn require(&mut self, below: Option<i64>) {
        self.need = self.need.zip(below).map(|(need, below)| need.max(below));
    }
    pub(super) fn rise(&mut self, above: Option<i64>) {
        self.peak = self.peak.zip(above).map(|(peak, above)| peak.max(above));
    }
    /// Something the walk does not follow may write the field.
    pub(super) fn lose(&mut self) {
        self.need = None;
        self.peak = None;
    }
    /// The least and the most the field moves where the result is defined, and where it is not,
    /// when all four ends are known.
    pub(super) fn spans(&self) -> Option<((i64, i64), (i64, i64))> {
        let pair = |span: &Option<Span>| {
            let span = span.as_ref()?;
            Some((span.least?, span.most?))
        };
        Some((pair(&self.defined)?, pair(&self.undefined)?))
    }
    /// What a call moves the field by whichever kind of result it returns, when both ends are
    /// bounded.
    pub(super) fn both(&self) -> Option<(i64, i64)> {
        let span = match (self.defined, self.undefined) {
            (Some(a), Some(b)) => a.join(b),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => return None,
        };
        span.least.zip(span.most)
    }
    pub(super) fn record(&mut self, span: Span, defined: bool, undefined: bool) {
        for (possible, slot) in [
            (defined, &mut self.defined),
            (undefined, &mut self.undefined),
        ] {
            if possible {
                *slot = Some(slot.map_or(span, |old| old.join(span)));
            }
        }
    }
}
/// How far the array a method leaves in a field of its receiver is from the length of an array
/// parameter it never assigns, at every return: `least <= field.length - parameter.length <=
/// most`; an end is `None` where no relation of the walk bounds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LengthLink {
    pub(super) field: (ShapeId, FieldId),
    pub(super) parameter: usize,
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}
/// Which parameter length a `ResultLink` measures its result against.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ResultBase {
    /// The length of the parameter local where the function returns (the array it holds then).
    AtReturn,
    /// The length of the allocation the required parameter received at function entry.
    AtEntry,
}
/// How far the length of the array a function returns is from a length of an array parameter at
/// every return: `least <= result.length - base <= most`; an end is `None` where no relation of
/// the walk bounds it. `AtReturn` is only for a parameter the function never assigns;
/// `AtEntry` is the immutable incoming allocation snapshot and remains valid after the parameter
/// local is reassigned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ResultLink {
    pub(super) base: ResultBase,
    pub(super) parameter: usize,
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}
/// How long an array field of the object a method returns is against an array field of its
/// receiver, at every return: `least <= result.field.length - this.source.length <= most`. The
/// object is one the method made, so no other path names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ObjectLink {
    pub(super) field: (ShapeId, FieldId),
    pub(super) source: (ShapeId, FieldId),
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}
/// How far the length of the array a method leaves in a field of its receiver is from the length
/// the array had where the method was entered, at every return: `least <= after - before <=
/// most`; an end is `None` where no relation of the walk bounds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LengthEffect {
    pub(super) field: (ShapeId, FieldId),
    pub(super) least: Option<i64>,
    pub(super) most: Option<i64>,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Summary {
    /// The call summary of the one field the method moves; see `FieldDelta`.
    field_deltas: Vec<FieldDelta>,
    inputs: Option<Vec<Argument>>,
    /// Relations between the parameters and the receiver's fields that every call site proved.
    relations: relations::Facts,
    returns_nothing: bool,
    pub(super) result: ResultRange,
    pub(super) defined_result: ResultRange,
    /// How many times `result` or `defined_result` grew; see `EXACT_JOINS`.
    result_grown: u8,
    /// The range of each parameter at the returns that may answer `true`, once there is one.
    true_returns: Option<Vec<ResultRange>>,
    /// The same for the returns that may answer `false`.
    false_returns: Option<Vec<ResultRange>>,
    /// What every return that may answer `true` guarantees about a parameter and a field of the
    /// receiver, once there is one.
    true_facts: Option<Vec<TrueFact>>,
    /// For each array parameter the callee never assigns, the `c` with
    /// `result <= parameter.length + c` at every return. It starts at 0 for each and only grows or
    /// is dropped: the callers' relations that the callee relies on to prove a bound are made from
    /// the bound itself.
    bounds: Vec<(usize, i64)>,
    /// The pieces of each parameter at every call site, and of the result at every return.
    input_pieces: Option<Vec<Tracked>>,
    result_pieces: Tracked,
    result_bits: Option<bits::Bits>,
    /// Whether the callee lies on no cycle of shared contracts, which only a widening of its own
    /// contract ends.
    acyclic: bool,
    /// The ranges the fields of `this` have at every call of the function made on `this`: the
    /// facts the body may assume where it starts. A field is kept only where every call knows it,
    /// and a call made after one whose callee had not been walked yet states nothing.
    field_inputs: Option<Vec<(lengths::Reference, Argument)>>,
    /// The ranges the fields of `this` have where the function returns, once it has returned.
    field_exits: Option<Vec<(lengths::Reference, Argument)>>,
    /// The lengths of the arrays in fields of `this` against the array parameters, where the
    /// function returns, once it has returned; see `LengthLink`.
    length_links: Option<Vec<LengthLink>>,
    /// The distance of the length of each array field of `this` from its length at entry, where
    /// the function returns, once it has returned; see `LengthEffect`.
    length_effects: Option<Vec<LengthEffect>>,
    /// The length of the array the function returns against its array parameters, once it has
    /// returned; see `ResultLink`.
    result_links: Option<Vec<ResultLink>>,
    /// The array fields of the object returned against array fields of the receiver; see
    /// `ObjectLink`.
    object_links: Option<Vec<ObjectLink>>,
    /// Whether every evaluated return gives a complete array.
    result_full: bool,
    result_presence: Option<coverage::Presence>,
    /// The shared input origin at all ordinary exits.
    parameter_presence: Option<coverage::Presence>,
}
/// The facts of `next` that `old` also has, each joined: what holds on both paths.
pub(super) fn join_fields(
    old: &mut Vec<(lengths::Reference, Argument)>,
    next: &[(lengths::Reference, Argument)],
    widen: Option<&Thresholds>,
    exact: u8,
) -> bool {
    let before = old.clone();
    old.retain_mut(
        |(key, argument)| match next.iter().find(|(other, _)| other == key) {
            Some((_, other)) => {
                *argument = argument.join(*other, widen, exact);
                true
            }
            None => false,
        },
    );
    *old != before
}
fn argument_range(argument: &Argument) -> Option<Range> {
    match argument.numeric {
        ResultRange::Known(range) => Some(range),
        _ => None,
    }
}
impl Summary {
    /// The ranges the fields of `this` start with in the function, for the walk.
    pub(super) fn entry_fields(
        &self,
    ) -> impl Iterator<Item = (&lengths::Reference, Option<Range>, bits::Bits)> {
        self.field_inputs
            .iter()
            .flatten()
            .map(|(key, argument)| (key, argument_range(argument), argument.bits))
    }
    /// The ranges the fields of `this` have after a call that returned.
    pub(super) fn exit_fields(
        &self,
    ) -> impl Iterator<Item = (&lengths::Reference, Option<Range>, bits::Bits)> {
        self.field_exits
            .iter()
            .flatten()
            .map(|(key, argument)| (key, argument_range(argument), argument.bits))
    }
    pub(super) fn join_field_exits(
        &mut self,
        next: Option<Vec<(lengths::Reference, Argument)>>,
        widen: Option<&Thresholds>,
        exact: u8,
    ) -> bool {
        let Some(next) = next else {
            return false;
        };
        match &mut self.field_exits {
            Some(old) => join_fields(old, &next, widen, exact),
            none => {
                *none = Some(next);
                true
            }
        }
    }
}
impl Summary {
    /// The call summary of the one field the method moves, where the method moves no other and
    /// nothing it runs can write the field behind the walk.
    pub(super) fn field_delta(&self) -> Option<&FieldDelta> {
        match self.field_deltas.as_slice() {
            [one] if one.exact => Some(one),
            _ => None,
        }
    }
    pub(super) fn field_entries(&self) -> &[FieldDelta] {
        &self.field_deltas
    }
    /// Why the latest walk replaces the summary where the other joins widen: a callee not walked
    /// yet states nothing, so an earlier walk bounds the delta by less than a later one proves,
    /// and a join would keep the first.
    fn replace_field_delta(&mut self, next: Vec<FieldDelta>) -> bool {
        let changed = self.field_deltas != next;
        self.field_deltas = next;
        changed
    }
    pub(super) fn bounds(&self) -> &[(usize, i64)] {
        &self.bounds
    }
    pub(super) fn length_effects(&self) -> &[LengthEffect] {
        self.length_effects.as_deref().unwrap_or_default()
    }
    /// Why the latest walk replaces the effects where the links join: as for `replace_field_delta`,
    /// a callee not walked yet states nothing, and a join would keep that. A bound past a few
    /// elements is dropped instead of followed, as for `bounds`.
    fn replace_length_effects(&mut self, next: Option<Vec<LengthEffect>>) -> bool {
        let Some(mut next) = next else {
            return false;
        };
        let near = |bound: Option<i64>| bound.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
        for effect in &mut next {
            effect.least = near(effect.least);
            effect.most = near(effect.most);
        }
        next.retain(|effect| effect.least.is_some() || effect.most.is_some());
        let next = Some(next);
        let changed = self.length_effects != next;
        self.length_effects = next;
        changed
    }
    pub(super) fn result_links(&self) -> &[ResultLink] {
        self.result_links.as_deref().unwrap_or_default()
    }
    pub(super) fn full_result(&self) -> bool {
        self.result_full
    }
    pub(super) fn result_presence(&self) -> coverage::Presence {
        self.result_presence.unwrap_or(coverage::Presence::Unknown)
    }
    pub(super) fn parameter_presence(&self) -> coverage::Presence {
        self.parameter_presence
            .unwrap_or(coverage::Presence::Unknown)
    }
    fn replace_parameter_presence(&mut self, next: coverage::Presence) -> bool {
        let changed = self.parameter_presence != Some(next);
        self.parameter_presence = Some(next);
        changed
    }
    fn replace_result_presence(&mut self, next: coverage::Presence) -> bool {
        let changed = self.result_presence != Some(next);
        self.result_presence = Some(next);
        changed
    }
    fn replace_result_full(&mut self, next: Option<bool>) -> bool {
        let next = next.unwrap_or(false);
        let changed = self.result_full != next;
        self.result_full = next;
        changed
    }
    /// The links of the latest walk, as `replace_length_effects`: a callee not walked yet states
    /// nothing.
    fn replace_result_links(&mut self, next: Option<Vec<ResultLink>>) -> bool {
        let Some(mut next) = next else {
            return false;
        };
        let near = |bound: Option<i64>| bound.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
        for link in &mut next {
            link.least = near(link.least);
            link.most = near(link.most);
        }
        next.retain(|link| link.least.is_some() || link.most.is_some());
        let next = Some(next);
        let changed = self.result_links != next;
        self.result_links = next;
        changed
    }
    pub(super) fn object_links(&self) -> &[ObjectLink] {
        self.object_links.as_deref().unwrap_or_default()
    }
    /// The links of the latest walk, as `replace_result_links`.
    fn replace_object_links(&mut self, next: Option<Vec<ObjectLink>>) -> bool {
        let Some(mut next) = next else {
            return false;
        };
        for link in &mut next {
            link.least = link.least.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
            link.most = link.most.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
        }
        next.retain(|link| link.least.is_some() || link.most.is_some());
        let next = Some(next);
        let changed = self.object_links != next;
        self.object_links = next;
        changed
    }
    pub(super) fn length_links(&self) -> &[LengthLink] {
        self.length_links.as_deref().unwrap_or_default()
    }
    /// The links of the latest walk, as `replace_length_effects`: a callee not walked yet states
    /// nothing, and a join would keep that, as it did for a constructor whose first walk ran
    /// before the call it makes had a summary. A bound past a few elements is dropped instead of
    /// followed, as for `bounds`: a recursive callee can raise it by one each round.
    fn replace_length_links(&mut self, next: Option<Vec<LengthLink>>) -> bool {
        let Some(mut next) = next else {
            return false;
        };
        for link in &mut next {
            link.least = link.least.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
            link.most = link.most.filter(|bound| bound.abs() <= MAX_RESULT_BOUND);
        }
        next.retain(|link| link.least.is_some() || link.most.is_some());
        let next = Some(next);
        let changed = self.length_links != next;
        self.length_links = next;
        changed
    }
    /// Whether a call with `arguments` passes a number with a narrower range than the callee's
    /// joined inputs give the parameter, so that the callee's body may return less for it. Why
    /// only a callee on no cycle: a result taken from the arguments of one call bypasses the
    /// widening of the callee's own contract, which a cycle that feeds back into itself needs.
    pub(super) fn narrows(&self, arguments: &[Argument], literal: bool) -> bool {
        // Why a cycle still admits a call whose numbers are all written as literals: that walk
        // reads the callee's contract only through summaries that widen, and no result of the
        // cycle reaches an argument that is a literal, so it adds no step to the chain a cycle
        // needs widened (`f(f(0))` passes a result, and stays refused).
        (self.acyclic || literal)
            && self.inputs.as_ref().is_some_and(|inputs| {
                inputs.iter().zip(arguments).any(|(input, argument)| {
                    match (input.numeric, argument.numeric) {
                        (ResultRange::Top, ResultRange::Known(_)) => true,
                        (ResultRange::Known(input), ResultRange::Known(argument)) => {
                            argument.min >= input.min
                                && argument.max <= input.max
                                && (argument.min, argument.max) != (input.min, input.max)
                        }
                        _ => false,
                    }
                })
            })
    }
    fn join_bounds(&mut self, next: Option<Vec<(usize, i64)>>) -> bool {
        let Some(next) = next else {
            return false;
        };
        let before = self.bounds.clone();
        self.bounds.retain_mut(|(index, bound)| {
            match next.iter().find(|(other, _)| other == index) {
                Some((_, other)) => {
                    *bound = (*bound).max(*other);
                    // A recursive callee can raise its own bound by one each round, so a bound
                    // past a few elements is dropped instead of followed.
                    *bound <= MAX_RESULT_BOUND
                }
                None => false,
            }
        });
        self.bounds != before
    }
    pub(super) fn true_facts(&self) -> Option<&[TrueFact]> {
        self.true_facts.as_deref()
    }
    /// Keeps the facts that every return states, at the weakest bound. A bound that grows while
    /// the summary is still being solved is dropped instead of followed, as for `bounds`.
    fn join_true_facts(&mut self, next: Option<Vec<TrueFact>>) -> bool {
        let Some(next) = next else {
            return false;
        };
        let Some(old) = &mut self.true_facts else {
            self.true_facts = Some(next);
            return true;
        };
        let before = old.len();
        let mut changed = false;
        old.retain(|fact| {
            next.iter()
                .find(|other| other.same_subject(fact))
                .is_some_and(|other| other.bound <= fact.bound)
        });
        changed |= old.len() != before;
        changed
    }
    pub(super) fn true_returns(&self) -> Option<&[ResultRange]> {
        self.true_returns.as_deref()
    }
    pub(super) fn false_returns(&self) -> Option<&[ResultRange]> {
        self.false_returns.as_deref()
    }
    fn join_results(
        &mut self,
        result: ResultRange,
        defined_result: ResultRange,
        result_bits: Option<bits::Bits>,
        widen: Option<&Thresholds>,
        exact: u8,
    ) -> bool {
        let widen = Thresholds::tier(widen, self.result_grown, exact);
        let mut changed = self.result.join(result, widen);
        changed |= self.defined_result.join(defined_result, widen);
        changed |= bits::join_return(&mut self.result_bits, result_bits);
        if changed {
            self.result_grown = self.result_grown.saturating_add(1);
            if widen.is_some() {
                self.result_bits = Some(bits::Bits::default());
            }
        }
        changed
    }
    fn join_true_returns(
        &mut self,
        next: Option<Vec<ResultRange>>,
        widen: Option<&Thresholds>,
    ) -> bool {
        join_returns(&mut self.true_returns, next, widen)
    }
    fn join_false_returns(
        &mut self,
        next: Option<Vec<ResultRange>>,
        widen: Option<&Thresholds>,
    ) -> bool {
        join_returns(&mut self.false_returns, next, widen)
    }
    pub(super) fn seeded(&self) -> bool {
        self.inputs.is_some()
    }
    /// A callee without a value that nobody has analysed yet: whether it returns is still open.
    pub(super) fn unanalysed_void(&self) -> bool {
        self.returns_nothing && self.inputs.is_none()
    }
    /// `snap` is set for a callee whose relations can feed back into themselves.
    fn inputs(
        &mut self,
        call: &Site,
        arity: usize,
        widen: Option<&Thresholds>,
        snap: Option<&Thresholds>,
        exact: u8,
    ) -> bool {
        let arguments: Vec<_> = (0..arity)
            .map(|i| {
                call.arguments
                    .get(i)
                    .copied()
                    .unwrap_or(Argument::UNDEFINED)
            })
            .collect();
        // A relation's bound has no widening threshold, and one that feeds back would rise by
        // one per round. Raising every such bound to a threshold, not only one that grew, keeps
        // the contract a function of the bounds joined and not of the order they arrived in.
        let relations = match snap {
            Some(thresholds) => call.relations.raised(|bound| thresholds.at_least(bound)),
            None => call.relations.clone(),
        };
        let fields = call.fields.clone();
        let pieces: Vec<points::PieceSet> = (0..arity)
            .map(|i| call.pieces.get(i).cloned().unwrap_or(points::PieceSet::Top))
            .collect();
        let Some(old) = &mut self.inputs else {
            self.inputs = Some(arguments);
            self.input_pieces = Some(
                pieces
                    .into_iter()
                    .map(|set| Tracked { set, grown: 0 })
                    .collect(),
            );
            self.relations = relations;
            self.field_inputs = fields;
            return true;
        };
        let before = self.relations.clone();
        self.relations.join(&relations);
        let mut changed = self.relations != before;
        match (&mut self.field_inputs, fields) {
            (Some(old), Some(next)) => changed |= join_fields(old, &next, widen, exact),
            (none @ None, Some(next)) => {
                *none = Some(next);
                changed = true;
            }
            (_, None) => {}
        }
        for (old, next) in old.iter_mut().zip(arguments) {
            let joined = old.join(next, widen, exact);
            changed |= *old != joined;
            *old = joined;
        }
        if let Some(tracked) = &mut self.input_pieces {
            for (old, next) in tracked.iter_mut().zip(&pieces) {
                changed |= old.join(next);
            }
        }
        changed
    }
    /// The pieces the parameter at `index` has at every call, when they have gaps.
    pub(super) fn input_pieces(&self, index: usize) -> Option<&points::PieceSet> {
        Some(self.input_pieces.as_ref()?.get(index)?.set())
    }
    /// The values the function returns at every call, when they are few and the hull of their
    /// pieces is the result range.
    pub(super) fn result_values(&self) -> Option<Vec<i64>> {
        let ResultRange::Known(range) = self.result else {
            return None;
        };
        self.result_pieces.set().pieces_in(range)?;
        self.result_pieces.set().values()
    }
    /// A hash of some of the contract: equal contracts hash alike.
    fn fingerprint(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.inputs.hash(&mut hasher);
        self.result.hash(&mut hasher);
        self.defined_result.hash(&mut hasher);
        self.result_grown.hash(&mut hasher);
        self.bounds.hash(&mut hasher);
        hasher.finish()
    }
    fn pieces(&self) -> (Option<Vec<Tracked>>, Tracked) {
        (self.input_pieces.clone(), self.result_pieces.clone())
    }
    pub(super) fn result_bits(&self) -> bits::Bits {
        if !matches!(self.result, ResultRange::Known(range) if range.kind != IntegerKind::Number) {
            self.result_bits.unwrap_or_default()
        } else {
            bits::Bits::default()
        }
    }
    fn join_result_pieces(&mut self, next: &points::PieceSet) -> bool {
        self.result_pieces.join(next)
    }
}
#[derive(Clone, PartialEq)]
pub(super) struct Site {
    pub(super) function: FunctionId,
    pub(super) arguments: Vec<Argument>,
    /// The pieces of each argument, by position.
    pub(super) pieces: Vec<points::PieceSet>,
    pub(super) relations: relations::Facts,
    /// The ranges of the fields of `this` at a call made on `this`, or none where the walk had not
    /// seen what an earlier call left in them, which the walk of a later round states.
    pub(super) fields: Option<Vec<(lengths::Reference, Argument)>>,
}
impl Site {
    pub(super) fn merge(&mut self, other: &Self) {
        self.relations.join(&other.relations);
        match (&mut self.fields, &other.fields) {
            (Some(old), Some(next)) => {
                join_fields(old, next, None, 0);
                // Site visits used to join field ranges without consuming
                // the summary's widening budget. Keep that boundary.
                old.retain_mut(|(_, argument)| {
                    argument.grown = 0;
                    argument_range(argument).is_some() || argument.bits != bits::Bits::default()
                });
            }
            (none @ None, Some(next)) => *none = Some(next.clone()),
            (_, None) => {}
        }
        for (old, next) in self.arguments.iter_mut().zip(&other.arguments) {
            *old = old.join(*next, None, 0);
        }
        for (index, next) in other.pieces.iter().enumerate() {
            match self.pieces.get_mut(index) {
                Some(old) => {
                    old.join(next);
                }
                None => self.pieces.push(next.clone()),
            }
        }
    }
}
// Counts belong to one solve, not the outer frozen-heap reanalysis loop.

pub(super) struct Solved {
    pub(super) analysis: Analysis,
    pub(super) covered: HashSet<ExprId>,
    /// What the solve ended with, which a later solve may continue from.
    pub(super) state: Fixpoint,
    /// The walks of the solve, which a later solve may replay.
    pub(super) memo: Memo,
    /// Whether the solve stopped before its fixpoint, because the watch found a hypothesis it
    /// does not keep. `analysis` then holds only the walks of the functions that store into the
    /// watched fields, and `state` is the climb so far, which a later solve may continue from.
    pub(super) stopped: bool,
}

/// What an assumed solve watches while it climbs: the hypotheses on fields, and the stores that
/// are checked against them.
pub(super) struct Watch<'w> {
    pub(super) fields: &'w HashSet<(ShapeId, FieldId)>,
    pub(super) stores: &'w HashSet<ExprId>,
    /// Applies what the partial analysis shows to the hypotheses, and reports whether any moved.
    pub(super) fails: &'w mut dyn FnMut(&Analysis) -> bool,
}

/// The fixpoint a solve reached: the summaries and everything the scheduler keeps beside them.
#[derive(Clone)]
pub(super) struct Fixpoint {
    summaries: Contracts,
    sites: HashMap<ExprId, Site>,
    /// The statements the latest walk of each function found dead.
    dead: HashMap<FunctionId, HashSet<StmtId>>,
    /// The call sites the latest walk of each function reached only in a dead state.
    dead_calls: HashMap<FunctionId, HashSet<ExprId>>,
    boot_dead: HashSet<ExprId>,
    poisoned: HashSet<ExprId>,
    schedule: schedule::Schedule,
    /// The fields the latest walk of each function asked the range of.
    field_reads: HashMap<FunctionId, HashSet<(ShapeId, FieldId)>>,
    /// The analysis of the latest walk of each function, which a solve that restarts publishes
    /// for every function it does not walk again.
    latest: HashMap<FunctionId, std::sync::Arc<Analysis>>,
}

impl Fixpoint {
    /// The entry-value summary of each function that moves a field of its receiver.
    pub(super) fn field_deltas(&self) -> HashMap<FunctionId, Vec<FieldDelta>> {
        self.summaries
            .iter()
            .filter(|(_, summary)| !summary.field_deltas.is_empty())
            .map(|(id, summary)| (*id, summary.field_deltas.clone()))
            .collect()
    }

    pub(super) fn parameter_caps(
        &self,
        shapes: &HashMap<FunctionId, Shape>,
    ) -> HashMap<BindingId, u32> {
        let mut caps = HashMap::default();
        for (id, summary) in self.summaries.iter() {
            let (Some(inputs), Some(shape)) = (&summary.inputs, shapes.get(id)) else {
                continue;
            };
            for (index, binding) in &shape.length_parameters {
                if let Some(most) = inputs.get(*index).and_then(Argument::length_bound) {
                    caps.insert(*binding, most.max(1));
                }
            }
        }
        caps
    }
    /// The functions whose latest walk asked the range of one of `fields`.
    pub(super) fn readers(&self, fields: &HashSet<(ShapeId, FieldId)>) -> HashSet<FunctionId> {
        self.field_reads
            .iter()
            .filter(|(_, asked)| !asked.is_disjoint(fields))
            .map(|(id, _)| *id)
            .collect()
    }
}

/// The fixpoint of an earlier solve and the functions whose walks read something that changed
/// since. Why a solve may start from it: see `solve_from`.
pub(super) struct Restart {
    pub(super) state: Fixpoint,
    pub(super) dirty: HashSet<FunctionId>,
}
/// What a walk reads that changes while the solves of one analysis run: the ranges assumed for
/// the fields, the contracts of the functions and the caps of the arrays, with which of them it
/// read. Why record the reads: when an assumption widens, only the functions that read the field
/// are walked again, and a walk whose reads all hold what they held in an earlier walk of the
/// function is that walk again (`memo`).
pub(super) struct Observed<'a> {
    ranges: &'a HashMap<(ShapeId, FieldId), Range>,
    summaries: &'a Contracts,
    caps: &'a HashMap<BindingId, u32>,
    given: &'a Given,
    /// For the lengths of arrays, which the passes of `solve` set or retract.
    arrays: &'a super::super::array_lengths::Analysis,
    asked: std::cell::RefCell<HashSet<(ShapeId, FieldId)>>,
    contracts: std::cell::RefCell<HashSet<FunctionId>>,
    capped: std::cell::RefCell<HashSet<BindingId>>,
    taken: std::cell::RefCell<memo::GivenReads>,
    /// The specialised walks of this `Observed` alone, and of all that share its state.
    own_specialisations: Specialisations,
    shared_specialisations: Option<&'a Specialisations>,
}
/// The reads one walk made through `Observed`.
#[derive(Clone)]
pub(super) struct Reads {
    pub(super) fields: HashSet<(ShapeId, FieldId)>,
    pub(super) contracts: HashSet<FunctionId>,
    pub(super) caps: HashSet<BindingId>,
    pub(super) given: memo::GivenReads,
}
impl<'a> Observed<'a> {
    pub(super) fn new(
        ranges: &'a HashMap<(ShapeId, FieldId), Range>,
        summaries: &'a Contracts,
        given: &'a Given,
        arrays: &'a super::super::array_lengths::Analysis,
    ) -> Self {
        Self {
            ranges,
            summaries,
            caps: &arrays.caps,
            given,
            arrays,
            asked: Default::default(),
            contracts: Default::default(),
            capped: Default::default(),
            taken: Default::default(),
            own_specialisations: Default::default(),
            shared_specialisations: None,
        }
    }
    /// Shares the specialised walks with every other `Observed` of the same four inputs.
    fn sharing(mut self, specialisations: &'a Specialisations) -> Self {
        self.shared_specialisations = Some(specialisations);
        self
    }
    fn note(&self, read: impl FnOnce(&mut memo::GivenReads)) {
        read(&mut self.taken.borrow_mut());
    }
    pub(super) fn element(&self, array: ExprId) -> Option<Range> {
        self.note(|reads| {
            reads.elements.insert(array);
        });
        self.given.elements.get(&array).copied()
    }
    pub(super) fn cells(&self, array: ExprId) -> Option<element_cells::Ranges> {
        self.note(|reads| {
            reads.cells.insert(array);
        });
        self.given.cells.get(&array).cloned()
    }
    pub(super) fn prefix(&self, array: ExprId) -> Option<u32> {
        self.note(|reads| {
            reads.prefixes.insert(array);
        });
        self.given.prefixes.get(&array).copied()
    }
    pub(super) fn dense(&self, array: ExprId) -> bool {
        self.note(|reads| {
            reads.dense.insert(array);
        });
        self.given.dense.contains(&array)
    }
    /// Whether the search of the loop whose body is `body` assumes relations.
    pub(super) fn searches_relations(&self, body: &Stmt) -> bool {
        let effort = self.given.effort;
        let outer = effort.reads_nesting() && typeudon_hir::effort::contains_loop(body);
        self.note(|reads| {
            reads.loops.insert(outer);
        });
        let searches = effort.searches_relations(outer);
        if !searches {
            self.given
                .narrowed
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        searches
    }
    pub(super) fn relations(
        &self,
        shape: ShapeId,
    ) -> impl Iterator<Item = &'a field_relations::Invariant> + use<'a> {
        self.note(|reads| {
            reads.relations.insert(shape);
        });
        self.given
            .assumed
            .relations
            .iter()
            .filter(move |relation| relation.shape == shape)
    }
    pub(super) fn pieces(&self, key: (ShapeId, FieldId)) -> Option<&'a points::Shape> {
        self.note(|reads| {
            reads.pieces.insert(key);
        });
        self.given.assumed.pieces.get(&key)
    }
    /// What `array_lengths::Analysis::fields` holds for the read `expression`.
    pub(super) fn array_field_length(&self, expression: &Expr) -> Option<(u32, u32)> {
        let key = array_field(expression)?;
        self.note(|reads| {
            reads.array_fields.insert(key);
        });
        self.arrays.fields.get(&key).copied()
    }
    pub(super) fn field(&self, key: &(ShapeId, FieldId)) -> Option<&'a Range> {
        self.asked.borrow_mut().insert(*key);
        self.ranges.get(key)
    }
    pub(super) fn summary(&self, function: &FunctionId) -> Option<&'a Summary> {
        self.contracts.borrow_mut().insert(*function);
        self.summaries.get(function)
    }
    /// The length `arrays.lengths` gives the array held by `id`.
    pub(super) fn array_length(&self, id: BindingId) -> Option<u32> {
        self.note(|reads| {
            reads.array_lengths.insert(id);
        });
        self.arrays.lengths.get(&id).copied()
    }
    /// The range of the numbers in the array held by `id`. Why not recorded: no pass of `solve`
    /// changes it.
    pub(super) fn array_numbers(&self, id: BindingId) -> Option<Range> {
        self.arrays.numbers.get(&id).copied()
    }
    /// The most elements `arrays.caps` gives the array held by `id`.
    pub(super) fn cap(&self, id: &BindingId) -> Option<u32> {
        self.capped.borrow_mut().insert(*id);
        self.caps.get(id).copied()
    }
    /// Counts `reads` as made through this `Observed`.
    fn add(&self, reads: &Reads) {
        let Reads {
            fields,
            contracts,
            caps,
            given,
        } = reads;
        self.asked.borrow_mut().extend(fields.iter().copied());
        self.contracts
            .borrow_mut()
            .extend(contracts.iter().copied());
        self.capped.borrow_mut().extend(caps.iter().copied());
        self.taken.borrow_mut().absorb(given);
    }
    fn take(&self) -> Reads {
        Reads {
            fields: std::mem::take(&mut self.asked.borrow_mut()),
            contracts: std::mem::take(&mut self.contracts.borrow_mut()),
            caps: std::mem::take(&mut self.capped.borrow_mut()),
            given: std::mem::take(&mut self.taken.borrow_mut()),
        }
    }
}
fn array_field(expression: &Expr) -> Option<(ShapeId, FieldId)> {
    match expression.kind {
        ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            ..
        } => Some((shape, field)),
        _ => None,
    }
}
/// Which copied parameters lose an Int32 expression or write when given the full
/// domain. Keep accepted widenings in the next trial: two inputs that can each
/// widen alone need not be able to widen together. These hypothetical walks
/// never publish facts. The normal solve sees only the emitted calls.
pub fn entry_windows(
    program: &Program,
    copies: &[(FunctionId, &[usize])],
    budget: &typeudon_hir::budget::CompilationBudget,
) -> HashSet<BindingId> {
    use typeudon_hir_passes::split_entries::HEADROOM;
    let carriers = Carriers::new_with_budget(program, budget);
    let arrays = crate::array_lengths::analyze(program);
    let (fields, given, extents) = Default::default();
    // A missing summary means a call has not returned yet in the fixed point.
    // A trial has no later round, so allow the continuation with an unknown result.
    let summaries = Contracts::from(
        program
            .functions
            .keys()
            .map(|&id| {
                (
                    id,
                    Summary {
                        result: ResultRange::Top,
                        defined_result: ResultRange::Top,
                        ..Summary::default()
                    },
                )
            })
            .collect::<HashMap<_, _>>(),
    );
    let observed = Observed::new(&fields, &summaries, &given, &arrays);
    let half = Argument::from(Range::new(-i128::from(HEADROOM), i128::from(HEADROOM) - 1));
    let full = Argument::from(Range::new(i128::from(i32::MIN), i128::from(i32::MAX)));
    let mut narrow = HashSet::default();
    for &(id, parameters) in copies {
        let copy = &program.functions[&id];
        let measure = |inputs: &[Argument]| {
            let mut walk = walker(None, &extents, &carriers, &observed);
            function(
                &mut walk,
                copy,
                inputs,
                &relations::Facts::default(),
                &Summary::default(),
            );
            walk.analysis
        };
        let mut inputs = vec![Argument::UNKNOWN; copy.parameters.len()];
        for &index in parameters {
            inputs[index] = half;
        }
        let baseline = measure(&inputs);
        let fits = |value: Option<Range>| {
            value.is_some_and(|r| r.kind == IntegerKind::Number && r.fits_int32())
        };
        let expressions: Vec<_> = baseline
            .ranges
            .keys()
            .copied()
            .filter(|&id| fits(baseline.get(id)))
            .collect();
        let stores: Vec<_> = baseline
            .known_stores()
            .filter(|&id| fits(baseline.stored(id)))
            .collect();
        for &index in parameters {
            inputs[index] = full;
            let trial = measure(&inputs);
            if expressions.iter().any(|&id| !fits(trial.get(id)))
                || stores.iter().any(|&id| !fits(trial.stored(id)))
            {
                narrow.insert(copy.parameters[index].binding);
                inputs[index] = half;
            }
        }
    }
    narrow
}

fn walker<'a>(
    program: Option<&'a Program>,
    extents: &'a array_extents::Analysis,
    carriers: &'a Carriers<'a>,
    observed: &'a Observed<'a>,
) -> Walk<'a> {
    Walk {
        analysis: Analysis::default(),
        program,
        extents,
        carriers,
        ready_object_reads: false,
        observed,
        calls: Default::default(),
        dead_calls: HashSet::default(),
        reads: HashSet::default(),
        return_facts: ReturnFacts::default(),
        resized_fields: Vec::new(),
        last_bits: bits::Bits::default(),
        last_ordered: None,
        parameters: Vec::new(),
        unassigned: HashSet::default(),
        provisional_fields: false,
        array_parameters: Vec::new(),
        entry_parameters: Vec::new(),
        coverage_parameter: None,
        parameter_caps: HashMap::default(),
        dropped_relations: HashMap::default(),
        loop_heads: HashMap::default(),
        search_ordinals: HashMap::default(),
        call_outcome: None,
        coverage_seen_origins: HashSet::default(),
        frames: Vec::new(),
        initial_fields: HashMap::default(),
        defined_expressions: Default::default(),
        constants: HashSet::default(),
        flags: HashMap::default(),
        tests: HashMap::default(),
        unwritten: HashSet::default(),
        or_operands: HashMap::default(),
        wide: HashMap::default(),
        above: HashMap::default(),
    }
}

fn top_for(ty: ValueType) -> Option<Range> {
    (ty == ValueType::plain(ScalarKind::UdonInt)).then_some(Range {
        min: i64::from(i32::MIN),
        max: i64::from(i32::MAX),
        kind: IntegerKind::Int32,
    })
}
/// What walking a callee for one call's arguments found.
pub(super) struct Specialised {
    pub(super) result: ResultRange,
    pub(super) bits: bits::Bits,
    /// The functions the calls of the callee's body enter.
    pub(super) callees: Vec<FunctionId>,
    /// What the walk read, which every caller that takes this answer has read too.
    reads: Reads,
}
/// The specialised walks asked for while the inputs of `Observed` stay the same, by callee and
/// arguments. Why it holds nothing else of the caller: such a walk starts from no facts.
#[derive(Default)]
struct Specialisations {
    cells: std::sync::Mutex<HashMap<SpecialisedKey, Cell>>,
    /// Where the walks outlive these inputs, for a later round or solve that reads the same.
    kept: Option<std::sync::Arc<std::sync::Mutex<memo::SpecialisedWalks>>>,
}
impl Specialisations {
    fn keeping(memo: &Memo) -> Self {
        Self {
            cells: Default::default(),
            kept: Some(memo.specialised.clone()),
        }
    }
}
type SpecialisedKey = (FunctionId, Box<[Argument]>);
/// Filled by the first walk that asks, while the others that ask wait.
type Cell = std::sync::Arc<std::sync::OnceLock<std::sync::Arc<Specialised>>>;
/// Walks `callee` as if the call being walked were its only one. A loop search asks this again
/// with the same arguments in every rerun, and so do other callers, so each answer is kept.
fn specialised_walk<R>(
    walk: &Walk<'_>,
    callee: &Function,
    inputs: Box<[Argument]>,
    answer: impl FnOnce(&Specialised) -> R,
) -> R {
    let observed = walk.observed;
    let specialisations = observed
        .shared_specialisations
        .unwrap_or(&observed.own_specialisations);
    let key: SpecialisedKey = (callee.id, inputs.clone());
    let cell = specialisations
        .cells
        .lock()
        .unwrap()
        .entry(key.clone())
        .or_default()
        .clone();
    // Why the lock is not held here: walks of a round run side by side, and only those asking
    // for this callee and these arguments wait for the answer.
    let found = cell.get_or_init(|| {
        if let Some(kept) = &specialisations.kept
            && let Some(found) = kept.lock().unwrap().specialised(&key, observed)
        {
            return found;
        }
        let outer = observed.take();
        let mut nested = walker(None, walk.extents, walk.carriers, observed);
        function(
            &mut nested,
            callee,
            &inputs,
            &relations::Facts::default(),
            &Summary::default(),
        );
        let reads = observed.take();
        observed.add(&outer);
        let found = std::sync::Arc::new(Specialised {
            result: nested.return_facts.numeric,
            bits: nested.return_facts.bits.unwrap_or_default(),
            callees: nested.calls.values().map(|call| call.function).collect(),
            reads,
        });
        if let Some(kept) = &specialisations.kept {
            kept.lock()
                .unwrap()
                .keep_specialised(key.clone(), observed, found.clone());
        }
        found
    });
    observed.add(&found.reads);
    answer(found)
}
/// What `callee` returns when its only caller is the call being walked, and the calls its body
/// makes then. A callee nobody has analysed has no result yet, which would end the caller's walk
/// at that call and leave every later call to be found one round at a time. The value is a lower
/// bound of the final result, so what the caller derives from it is only ever joined into inputs
/// that later rounds widen.
pub(super) fn provisional_result(
    walk: &Walk<'_>,
    callee: &Function,
    arguments: &[Argument],
) -> (ResultRange, bits::Bits, Vec<FunctionId>) {
    let inputs = (0..callee.parameters.len())
        .map(|i| arguments.get(i).copied().unwrap_or(Argument::UNDEFINED))
        .collect();
    specialised_walk(walk, callee, inputs, |found| {
        (found.result, found.bits, found.callees.clone())
    })
}
/// What the body and parameters of a function fix, which every walk of it needs and none changes.
#[derive(PartialEq)]
pub(super) struct Shape {
    array_parameters: Vec<(usize, BindingId)>,
    /// Required array parameters of a synchronous, non-recursive function: each gets an
    /// immutable entry-length term shared with its current length at entry and with ResultLink.
    entry_parameters: Vec<(usize, BindingId)>,
    /// A closed routine's scalar array parameters. Multiple members need an
    /// actual same-object receipt from every call; no disjointness is assumed.
    pub(super) coverage_parameters: Vec<(usize, BindingId)>,
    /// Demand an exit receipt only for a mutable ordinary closed array group.
    pub(super) coverage_exit: bool,
    /// Whether this ordinary synchronous result can carry a scalar array receipt.
    coverage_result: bool,
    /// The parameters whose callers' array length bounds are a contract: the ones the body only
    /// reads, of a function no caller outside the program can enter.
    length_parameters: Vec<(usize, BindingId)>,
    unwritten: HashSet<BindingId>,
    /// For a synchronous function returning a Boolean: its parameters and those it never assigns.
    boolean: Option<(Vec<BindingId>, HashSet<BindingId>)>,
    /// The same for a synchronous function returning a Number, whose returns may read a cell of
    /// a field array by a parameter (`cell_reads`).
    number: Option<(Vec<BindingId>, HashSet<BindingId>)>,
    /// Whether the function returns by a path the walk does not follow to the caller: an
    /// `async` function, or one with a `try`, whose finalizer runs after the state a `return`
    /// sees.
    opaque_exits: bool,
    pub(super) positions: std::sync::Arc<index_sources::Positions>,
}
/// Why computed once per program: the fixed point walks a function many times, and each walk
/// would otherwise visit the whole body twice more to find what it writes.
pub(super) fn shapes(
    program: &Program,
    read_only: &HashSet<BindingId>,
) -> HashMap<FunctionId, Shape> {
    // Why a constructor that a ready object is made with arguments is open too: that `New` is not
    // a call site here.
    struct Ready<'a>(&'a Program, HashSet<FunctionId>);
    impl Visit for Ready<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
            } = &expr.kind
                && !arguments.is_empty()
                && let Some(function) = self.0.objects.constructors.get(shape)
            {
                self.1.insert(*function);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut ready = Ready(program, HashSet::default());
    visit::program(&mut ready, program);
    let mut sources = dependencies::sources(program);
    let mut open = super::super::call_graph::open_functions_following_new(program);
    open.extend(ready.1);
    let graph = super::super::call_graph::analyze(program);
    program
        .functions
        .iter()
        .map(|(id, function)| {
            let mut writes = Writes::default();
            for statement in &function.body.statements {
                writes.stmt(statement);
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(initializer) = &parameter.initialization {
                    writes.expr(initializer);
                }
            }
            let array_parameters = function
                .parameters
                .iter()
                .enumerate()
                .filter(|(_, parameter)| {
                    matches!(
                        parameter.ty.payload,
                        Some(PayloadKind::TypedArray(_) | PayloadKind::Array(_))
                    ) && !writes.0.contains(&parameter.binding)
                })
                .map(|(index, parameter)| (index, parameter.binding))
                .collect();
            // Why only a function that can return an array: the entry snapshot feeds array
            // result links and call-result reads. Seeding it in a function with a known scalar,
            // void or object result adds no result fact and can perturb unrelated loop relation
            // room.
            let returns_array = matches!(
                &function.return_kind,
                ReturnKind::Value(ty)
                    if matches!(
                        ty.payload,
                        Some(
                            PayloadKind::TypedArray(_)
                                | PayloadKind::Array(_)
                                | PayloadKind::Unknown
                        )
                    )
            );
            let entry_parameters = if function.is_async || graph.recursive(*id) || !returns_array {
                Vec::new()
            } else {
                function
                    .parameters
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| {
                        matches!(
                            parameter.ty.payload,
                            Some(PayloadKind::TypedArray(_) | PayloadKind::Array(_))
                        ) && matches!(parameter.initialization, ParameterInit::Required)
                    })
                    .map(|(index, parameter)| (index, parameter.binding))
                    .collect()
            };
            let coverage_parameters = if !open.contains(id)
                && !function.is_async
                && function.parameters.iter().all(|p| matches!(p.initialization, ParameterInit::Required))
            {
                let mut arrays = Vec::new();
                for (index, parameter) in function.parameters.iter().enumerate() {
                    match parameter.ty.payload {
                        Some(PayloadKind::Array(ArrayElementKind::Scalar(_))) => arrays.push((index, parameter.binding)),
                        Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_)) => {
                            arrays.clear();
                            break;
                        }
                        _ => {}
                    }
                }
                arrays
            } else {
                Vec::new()
            };
            let length_parameters = if open.contains(id) {
                Vec::new()
            } else {
                function
                    .parameters
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| {
                        // Why not a default: it replaces the argument, whose length no call states.
                        read_only.contains(&parameter.binding)
                            && !matches!(parameter.initialization, ParameterInit::Default(_))
                    })
                    .map(|(index, parameter)| (index, parameter.binding))
                    .collect()
            };
            let boolean = (!function.is_async
                && matches!(&function.return_kind, ReturnKind::Value(ty) if *ty == ValueType::plain(ScalarKind::Boolean)))
            .then(|| {
                let parameters: Vec<BindingId> =
                    function.parameters.iter().map(|p| p.binding).collect();
                let unassigned = parameters
                    .iter()
                    .filter(|id| !writes.0.contains(id))
                    .copied()
                    .collect();
                (parameters, unassigned)
            });
            let number = (!function.is_async
                && function
                    .parameters
                    .iter()
                    .all(|parameter| matches!(parameter.initialization, ParameterInit::Required))
                && matches!(&function.return_kind, ReturnKind::Value(ty) if *ty == ValueType::plain(ScalarKind::Number)))
            .then(|| {
                let parameters: Vec<BindingId> =
                    function.parameters.iter().map(|p| p.binding).collect();
                let unassigned = parameters
                    .iter()
                    .filter(|id| !writes.0.contains(id))
                    .copied()
                    .collect();
                (parameters, unassigned)
            });
            struct Tries(bool);
            impl Visit for Tries {
                fn stmt(&mut self, stmt: &Stmt) {
                    self.0 |= matches!(stmt.kind, StmtKind::Try { .. });
                    visit::walk_stmt(self, stmt);
                }
            }
            let mut tries = Tries(function.is_async);
            for statement in &function.body.statements {
                tries.stmt(statement);
            }
            let unwritten = function
                .parameters
                .iter()
                .map(|parameter| parameter.binding)
                .filter(|binding| !writes.0.contains(binding))
                .collect();
            (
                *id,
                Shape {
                    array_parameters,
                    entry_parameters,
                    coverage_exit: !tries.0 && coverage_parameters.iter().any(|(_, binding)| !read_only.contains(binding)),
                    coverage_parameters,
                    coverage_result: !function.is_async
                        && matches!(
                            &function.return_kind,
                            ReturnKind::Value(ty)
                                if matches!(ty.payload, Some(PayloadKind::Array(_)))
                        ),
                    length_parameters,
                    unwritten,
                    boolean,
                    number,
                    opaque_exits: tries.0,
                    positions: index_sources::Positions::new(sources.remove(id).unwrap_or_default()),
                },
            )
        })
        .collect()
}
/// `work` over `items` on every core, in the order of `items`. Why a pool kept for the process and
/// not a scope of threads per call: a round is a few milliseconds, which the spawn of a thread
/// costs about as much as. Why the stack size: a walk recurses as deep as the program nests, like
/// the compile thread that asks.
fn parallel<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync + Send) -> Vec<R> {
    use rayon::prelude::*;
    const PARALLEL_MINIMUM: usize = 16;
    const STACK_BYTES: usize = 256 << 20;
    static POOL: std::sync::OnceLock<Option<rayon::ThreadPool>> = std::sync::OnceLock::new();
    // Why the length is checked before the pool exists: a program too small to need the pool
    // should not start a thread per core and reserve a stack for each.
    if items.len() < PARALLEL_MINIMUM {
        return items.iter().map(work).collect();
    }
    let pool = POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .stack_size(STACK_BYTES)
            .thread_name(|index| format!("integer-ranges-{index}"))
            .build()
            .ok()
    });
    match pool {
        Some(pool) => pool.install(|| items.par_iter().map(&work).collect()),
        None => items.iter().map(work).collect(),
    }
}
fn function(
    walk: &mut Walk<'_>,
    function: &Function,
    inputs: &[Argument],
    relations: &relations::Facts,
    own: &Summary,
) {
    walk.ready_object_reads = function.kind != CallableKind::Constructor;
    walk.return_facts = ReturnFacts::default();
    walk.provisional_fields = false;
    let shape = &walk.carriers.shapes[&function.id];
    walk.return_facts.presence = shape.coverage_result.then_some(coverage::Presence::Pending);
    walk.return_facts.parameter_presence =
        shape.coverage_exit.then_some(coverage::Presence::Pending);
    walk.coverage_parameter = shape
        .coverage_exit
        .then(|| shape.coverage_parameters[0])
        .and_then(|(index, binding)| {
            (inputs.get(index)?.presence != coverage::Presence::Pending).then_some(binding)
        });
    walk.array_parameters.clone_from(&shape.array_parameters);
    walk.entry_parameters.clone_from(&shape.entry_parameters);
    walk.parameter_caps.clear();
    for (index, binding) in &shape.length_parameters {
        if let Some(most) = inputs.get(*index).and_then(Argument::length_bound) {
            // Why at least one: an exactly empty array makes every guarded read of it dead code,
            // and a read the walk never visits is not proven present.
            walk.parameter_caps.insert(*binding, most.max(1));
        }
    }
    walk.unwritten.clone_from(&shape.unwritten);
    walk.parameters.clear();
    if let Some((parameters, unassigned)) = &shape.boolean {
        walk.parameters.clone_from(parameters);
        walk.unassigned.clone_from(unassigned);
    }
    let mut state = State::new();
    state.relations.set_positions(&shape.positions);
    // initialize_object runs before parameter bindings/defaults in expand_function.
    if let Some(fields) = &function.object_fields {
        for field in fields {
            if let Some(value) = &field.initializer {
                walk.expr(value, &mut state);
                if function.kind == CallableKind::Constructor
                    && let Some(shape) = function.object_shape
                {
                    walk.seed_element_reference(
                        lengths::Reference::Field(
                            Box::new(lengths::Reference::This),
                            shape,
                            field.identity,
                        ),
                        value,
                        &mut state,
                    );
                }
            }
            state.lengths_mut().clear();
        }
    }
    // Why before the parameters: a default's calls and stores move the fields as the body's do.
    walk.seed_moved(function, &mut state);
    for (index, (parameter, input)) in function.parameters.iter().zip(inputs).enumerate() {
        let mut value = match input.numeric {
            ResultRange::Known(value) => Some(value),
            ResultRange::Top => top_for(parameter.ty),
            ResultRange::Bottom => None,
        };
        if input.undefined {
            if let ParameterInit::Default(expression) = &parameter.initialization {
                let mut default = state.clone();
                let default_value = walk.expr(expression, &mut default);
                if input.numeric == ResultRange::Bottom {
                    state = default;
                    value = default_value;
                } else {
                    state = join(state, &default);
                    value = value.zip(default_value).and_then(|(a, b)| a.typed_join(b));
                }
            } else {
                // Why the range an argument has when defined is the parameter's: a value that may
                // be undefined cannot be stored where the declared type excludes undefined, and the
                // backend refuses the program that does.
                let defined = match input.defined {
                    ResultRange::Known(defined) if !parameter.ty.undefined => Some(defined),
                    _ => None,
                };
                if parameter.ty != ValueType::plain(ScalarKind::UdonInt) {
                    value = defined;
                } else if let Some(defined) = defined.and_then(|r| r.cast(IntegerKind::Int32)) {
                    value = Some(defined);
                }
            }
        }
        bind(&mut state, parameter.binding, value);
        // Passed on to another call, a parameter a caller may omit is still `undefined` or one
        // of the values callers give, so a default of the receiving parameter applies there.
        if input.undefined
            && input.defined != ResultRange::Top
            && !matches!(parameter.initialization, ParameterInit::Default(_))
        {
            state.defined.insert(parameter.binding, input.defined);
        }
        if !input.undefined
            && let Some(pieces) = own
                .input_pieces(index)
                .zip(value)
                .and_then(|(set, range)| set.pieces_in(range))
        {
            state.record_pieces(parameter.binding, pieces);
        }
        if !input.undefined || !matches!(parameter.initialization, ParameterInit::Default(_)) {
            state.set_bits(parameter.binding, input.bits);
        }
    }
    if let Some(&(index, _)) = shape.coverage_parameters.first()
        && let Some(input) = inputs.get(index)
        && (shape.coverage_parameters.len() == 1 || input.same_coverage_group)
    {
        Walk::seed_parameter_coverage(&shape.coverage_parameters, input.presence, &mut state);
    }
    // A default replaces an absent argument, so a relation about the argument says nothing of
    // the parameter then.
    if !function
        .parameters
        .iter()
        .any(|parameter| matches!(parameter.initialization, ParameterInit::Default(_)))
    {
        let initializer_ghosts = state.relations.ghost_only();
        state.relations = relations.clone();
        state.relations.set_positions(&shape.positions);
        for (key, bound) in initializer_ghosts {
            state.relations.at_most(&key, bound);
        }
    }
    for (index, binding) in &shape.entry_parameters {
        let mut form = Form::term(Term::Length(lengths::Reference::Local(*binding)));
        if form
            .add(
                &Form::term(Term::Length(lengths::Reference::Entry(*index))),
                -1,
            )
            .is_some()
        {
            state.relations.equal(&form);
        }
    }
    walk.seed_resized(function, &mut state);
    if let Some(receiver_shape) = function.object_shape {
        let seeds = walk
            .observed
            .relations(receiver_shape)
            .filter_map(|relation| field_invariants::seed(relation, function))
            .collect();
        state.relations.seed(seeds);
    }
    if walk.ready_object_reads {
        for (key, range, bits) in own.entry_fields() {
            if let Some(range) = range {
                state.fields_mut().insert(key.clone(), range);
            }
            state.fields_mut().set_bits(key, bits);
        }
    }
    walk.statements(&function.body.statements, &mut state);
    if state.live {
        walk.return_facts.full_result = Some(false);
        if walk.return_facts.presence.is_some() {
            walk.return_facts.presence = Some(coverage::Presence::Unknown);
        }
        walk.record_exit(&state);
        walk.record_delta(&state, false, true);
        walk.return_facts.numeric.join(ResultRange::Top, None);
        walk.return_facts.pieces = points::PieceSet::Top;
        walk.return_facts.bits = Some(bits::Bits::default());
        walk.return_facts.bounds = Some(Vec::new());
        if !walk.parameters.is_empty() || walk.return_facts.true_ranges.is_some() {
            walk.record_true_return(&state);
            walk.record_false_return(&state);
        }
    }
    if shape.opaque_exits {
        walk.return_facts.exit_fields = Some(Vec::new());
        walk.return_facts.links = Some(Vec::new());
        walk.return_facts.effects = Some(Vec::new());
        walk.return_facts.result_links = Some(Vec::new());
        walk.return_facts.object_links = Some(Vec::new());
        walk.return_facts.full_result = Some(false);
        if walk.return_facts.presence.is_some() {
            walk.return_facts.presence = Some(coverage::Presence::Unknown);
        }
    }
}
fn field_literal_range(kind: ScalarKind, text: &str) -> Option<Range> {
    match kind {
        ScalarKind::Number => {
            let bits = u64::from_str_radix(text, 16).ok()?;
            Range::number(f64::from_bits(bits))
        }
        ScalarKind::UdonInt => Range::new(text.parse().ok()?, text.parse().ok()?),
        _ => None,
    }
}
fn bootstrap(walk: &mut Walk<'_>, program: &Program) {
    let mut state = State::new();
    for global in &program.modules {
        walk.expr(&global.initializer, &mut state);
        state.lengths_mut().clear();
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            walk.expr(value, &mut state);
        }
        state.lengths_mut().clear();
        // Why only a field with no Inspector or sync value: those are stored before the first
        // event, so its literal is not what the initializers below read.
        if !field.host_writable()
            && let FieldInitializer::ScalarLiteral(kind, text) = &field.initializer
            && let Some(range) = field_literal_range(*kind, text)
        {
            walk.initial_fields.insert(field.identity, range);
        }
    }
    walk.initial_fields.clear();
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            walk.expr(value, &mut state);
        }
        state.lengths_mut().clear();
    }
}
fn merge_analysis(output: &mut Analysis, input: &Analysis) {
    output.old_stores.merge(&input.old_stores);
    output.stores.merge(&input.stores);
    output.pushes.merge(&input.pushes);

    for &id in input.unknown.keys() {
        output.unknown.insert(id, ());
        output.ranges.remove(&id);
    }
    for (&id, &range) in input.ranges.iter() {
        if output.unknown.contains(&id) {
            continue;
        }
        let old = output.ranges.get(&id).copied();
        let joined = match old {
            Some(old) => old.join(range),
            None => Some(range),
        };
        match joined {
            Some(joined) => {
                output.ranges.insert(id, joined);
            }
            None => {
                output.ranges.remove(&id);
                output.unknown.insert(id, ());
            }
        }
    }
    for (&id, &range) in input.when_defined.iter() {
        output.when_defined.upsert(id, range, |slot| {
            *slot = match (*slot, range) {
                (Some(old), Some(next)) => old.typed_join(next),
                _ => None,
            };
        });
    }
    for (&id, form) in input.parameter_forms.iter() {
        output.parameter_forms.upsert(id, form.clone(), |slot| {
            if *slot != *form {
                *slot = None;
            }
        });
    }
    for &id in input.dead_statements.keys() {
        output.dead_statements.insert(id, ());
    }
    for &id in input.dead_branches.keys() {
        output.dead_branches.insert(id, ());
    }
    for &id in input.live_branches.keys() {
        output.live_branches.insert(id, ());
    }
    output.room.merge(&input.room);
    output.set_room.merge(&input.set_room);
    output.bound_room.merge(&input.bound_room);
    output.range_room.merge(&input.range_room);
    output.view_room.merge(&input.view_room);
    output.local_length.merge(&input.local_length);
    output.store_room.merge(&input.store_room);
    output.read_present.merge(&input.read_present);
    output.full_covered.merge(&input.full_covered);
    output.semantic_covered.merge(&input.semantic_covered);
    output.index_from_zero.merge(&input.index_from_zero);
    output.below_cursor.merge(&input.below_cursor);
    output.nonempty_removals.merge(&input.nonempty_removals);
    output.trips.merge(&input.trips);
    output.invariants.merge(&input.invariants);
}
/// What the solve reads of the program and nothing else, so one value serves every solve of an
/// analysis: building it walks the whole program several times.
pub(super) struct Static {
    graph: super::super::call_graph::Analysis,
    ids: Vec<FunctionId>,
    cycles: dependencies::Cycles,
    inventory: HashMap<ExprId, Site>,
    placement: HashMap<ExprId, (FunctionId, StmtId)>,
    open: HashSet<FunctionId>,
    callers: HashMap<FunctionId, Vec<ExprId>>,
    literals: Vec<i64>,
}
impl Static {
    pub(super) fn new(program: &Program) -> Self {
        Self::from_graph(program, super::super::call_graph::analyze(program))
    }

    fn from_graph(program: &Program, graph: super::super::call_graph::Analysis) -> Self {
        let mut ids: Vec<_> = program.functions.keys().copied().collect();
        ids.sort_unstable_by_key(|id| (graph.component(*id), *id));
        let cycles = dependencies::analyze(program);
        // The source inventory is intentionally independent of inferred dead paths.
        struct Inventory(HashMap<ExprId, Site>, Option<FunctionId>);
        impl Visit for Inventory {
            fn expr(&mut self, expr: &Expr) {
                // The text of a Number is an argument of the printer.
                let printer = match &expr.kind {
                    ExprKind::NumberText { value, .. } => self
                        .1
                        .map(|printer| (printer, std::slice::from_ref(&**value))),
                    _ => None,
                };
                match &expr.kind {
                    ExprKind::Call {
                        target: CallTarget::Project { function, .. },
                        arguments,
                        ..
                    }
                    | ExprKind::New {
                        target: NewTarget::Constructor { function, .. },
                        arguments,
                    } => {
                        self.insert(expr.id, *function, arguments);
                    }
                    _ => {}
                }
                if let Some((function, arguments)) = printer {
                    self.insert(expr.id, function, arguments);
                }
                visit::walk_expr(self, expr);
            }
        }
        impl Inventory {
            fn insert(&mut self, id: ExprId, function: FunctionId, arguments: &[Expr]) {
                self.0.insert(
                    id,
                    Site {
                        function,
                        arguments: arguments
                            .iter()
                            .map(|argument| {
                                if matches!(argument.kind, ExprKind::Literal(Literal::Undefined)) {
                                    Argument::UNDEFINED
                                } else {
                                    Argument::from(literal_range(argument))
                                }
                            })
                            .collect(),
                        pieces: Vec::new(),
                        relations: relations::Facts::default(),
                        fields: Some(Vec::new()),
                    },
                );
            }
        }
        let mut inventory = Inventory(HashMap::default(), program.number_text);
        visit::program(&mut inventory, program);
        // Where each call site sits: the function and the innermost statement. A walk that finds a
        // statement dead never visits what is inside it, so a site whose statement a walk found dead is
        // dead too, which an unvisited site in a live statement (an expression the walk does not model)
        // is not.
        struct Placement {
            owner: Option<FunctionId>,
            stmt: Option<StmtId>,
            at: HashMap<ExprId, (FunctionId, StmtId)>,
        }
        impl Visit for Placement {
            fn stmt(&mut self, stmt: &Stmt) {
                let outer = self.stmt.replace(stmt.id);
                visit::walk_stmt(self, stmt);
                self.stmt = outer;
            }
            fn expr(&mut self, expr: &Expr) {
                if let (Some(owner), Some(stmt)) = (self.owner, self.stmt)
                    && matches!(
                        expr.kind,
                        ExprKind::Call {
                            target: CallTarget::Project { .. },
                            ..
                        } | ExprKind::New {
                            target: NewTarget::Constructor { .. },
                            ..
                        } | ExprKind::NumberText { .. }
                    )
                {
                    self.at.insert(expr.id, (owner, stmt));
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut placement = Placement {
            owner: None,
            stmt: None,
            at: HashMap::default(),
        };
        for function in program.functions.values() {
            placement.owner = Some(function.id);
            for statement in &function.body.statements {
                placement.stmt(statement);
            }
        }
        let placement = placement.at;
        let open = super::super::call_graph::open_functions(program);
        let mut callers: HashMap<FunctionId, Vec<ExprId>> = HashMap::default();
        for (site, call) in &inventory.0 {
            callers.entry(call.function).or_default().push(*site);
        }
        Self {
            graph,
            ids,
            cycles,
            inventory: inventory.0,
            placement,
            open,
            callers,
            literals: Thresholds::literals(program),
        }
    }
}
#[allow(clippy::too_many_arguments)]
pub(super) fn solve(
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::super::array_lengths::Analysis,
    carriers: &Carriers<'_>,
    given: &Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    statics: &Static,
    memo: Option<&Memo>,
) -> Solved {
    solve_scheduled::<true>(
        program, extents, arrays, carriers, given, fields, statics, None, memo, None,
    )
}
/// Solves from the fixpoint of an earlier solve instead of from nothing. Why it is sound: every
/// iteration walks again each function that reads something that moved, and the solve ends only
/// when a round moves nothing, so the state it ends in absorbs the walk of every function under
/// the assumptions of this solve whatever it started from. The caller supplies the dirty
/// functions, those whose walks read an assumption that differs from the earlier solve's, and
/// starts cold unless every assumption only widened, so that the summaries it starts from are
/// below the fixpoint that a join only climbs to.
#[allow(clippy::too_many_arguments)]
pub(super) fn solve_from(
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::super::array_lengths::Analysis,
    carriers: &Carriers<'_>,
    given: &Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    statics: &Static,
    restart: Restart,
    memo: Option<&Memo>,
) -> Solved {
    solve_scheduled::<true>(
        program,
        extents,
        arrays,
        carriers,
        given,
        fields,
        statics,
        Some(restart),
        memo,
        None,
    )
}
/// `solve` and `solve_from` that stop as soon as the walks of the functions that store into the
/// watched fields show a hypothesis failing, before the functions that only read those fields
/// are walked. Why that order: a reader walked under a hypothesis that is about to move is
/// walked again under the next one, and a reader can cost far more than the stores it follows.
#[allow(clippy::too_many_arguments)]
pub(super) fn solve_watched(
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::super::array_lengths::Analysis,
    carriers: &Carriers<'_>,
    given: &Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    statics: &Static,
    restart: Option<Restart>,
    memo: Option<&Memo>,
    watch: Watch<'_>,
) -> Solved {
    solve_scheduled::<true>(
        program,
        extents,
        arrays,
        carriers,
        given,
        fields,
        statics,
        restart,
        memo,
        Some(watch),
    )
}
/// The fixpoint a solve starts from: the one it restarts, or one with every summary empty.
fn initial_fixpoint(
    program: &Program,
    carriers: &Carriers<'_>,
    statics: &Static,
    restart: Option<Restart>,
) -> Fixpoint {
    let Static {
        graph, ids, cycles, ..
    } = statics;
    match restart {
        Some(Restart { state, dirty }) => {
            let mut state = state;
            state.summaries.invalidate();
            // Why a dirty function drops its walk: it read an assumption that moved.
            for id in &dirty {
                state.latest.remove(id);
            }
            state.schedule.restart(dirty);
            state
        }
        None => {
            let mut summaries: HashMap<_, _> = program
                .functions
                .keys()
                .map(|id| {
                    (
                        *id,
                        Summary {
                            returns_nothing: matches!(
                                program.functions[id].return_kind,
                                ReturnKind::Void
                            ),
                            bounds: carriers.shapes[id]
                                .array_parameters
                                .iter()
                                .map(|(index, _)| (*index, 0))
                                .collect(),
                            acyclic: !(cycles.input(*id)
                                || cycles.result(*id)
                                || graph.recursive(*id)),
                            result_presence: carriers.shapes[id]
                                .coverage_result
                                .then_some(coverage::Presence::Pending),
                            parameter_presence: carriers.shapes[id]
                                .coverage_exit
                                .then_some(coverage::Presence::Pending),
                            ..Summary::default()
                        },
                    )
                })
                .collect();
            // Why also the functions the backend calls without a call expression: the sites above
            // are not all of their callers (the Number printer prints a thrown number or a number
            // read out of a union), so their parameters take any value, as an entry's do.
            for entry in program
                .entry_ids()
                .chain(super::super::call_graph::unconstrained_functions(program))
            {
                summaries.get_mut(&entry).unwrap().inputs =
                    Some(vec![
                        Argument::UNKNOWN;
                        program.functions[&entry].parameters.len()
                    ]);
                summaries.get_mut(&entry).unwrap().field_inputs = Some(Vec::new());
            }
            Fixpoint {
                summaries: summaries.into(),
                sites: HashMap::default(),
                dead: HashMap::default(),
                dead_calls: HashMap::default(),
                boot_dead: HashSet::default(),
                poisoned: HashSet::default(),
                // Why the implicit functions are scheduled too: their inputs are known from the
                // start, so nothing calls them into a walk, and a summary left at `Bottom` kills
                // the state after every call to them.
                schedule: schedule::Schedule::new(
                    ids,
                    program
                        .entry_ids()
                        .chain(super::super::call_graph::implicit_functions(program)),
                ),
                latest: HashMap::default(),
                field_reads: HashMap::default(),
            }
        }
    }
}

/// Marks every statement of the unreached functions dead. Why not left unmarked: no walk enters
/// them, so nothing else records that they never run, and the code emitted for them must not be
/// held to proofs it cannot have. Why free functions alone: a public method may be run from
/// outside the program, which the call sites do not list.
fn mark_never_run(program: &Program, never_run: &HashSet<FunctionId>, analysis: &mut Analysis) {
    struct Dead<'a>(&'a mut journal::Journal<StmtId, ()>);
    impl Visit for Dead<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            self.0.insert(stmt.id, ());
            visit::walk_stmt(self, stmt);
        }
    }
    let free = never_run
        .iter()
        .map(|id| &program.functions[id])
        .filter(|function| function.kind == CallableKind::FreeFunction);
    for function in free {
        for statement in &function.body.statements {
            Dead(&mut analysis.dead_statements).stmt(statement);
        }
    }
}

/// Gives every function no visited call site enters and that is not unreached the unknown
/// arguments of an entry, and returns how many it seeded.
fn seed_dormant(
    program: &Program,
    ids: &[FunctionId],
    unreached: &HashSet<FunctionId>,
    summaries: &mut Contracts,
    schedule: &mut schedule::Schedule,
) -> usize {
    let mut seeded = 0;
    for id in ids {
        if summaries[id].inputs.is_none() && !unreached.contains(id) {
            seeded += 1;
            summaries.update(id, |summary| {
                summary.inputs = Some(vec![
                    Argument::UNKNOWN;
                    program.functions[id].parameters.len()
                ]);
                summary.field_inputs = Some(Vec::new());
                true
            });
            schedule.input_changed(*id);
        }
    }
    seeded
}

/// Joins what a walk of a function returned into its summary, and whether the summary changed.
fn join_walk(
    summary: &mut Summary,
    walked: &memo::Walked,
    widen: Option<&Thresholds>,
    exact_joins: u8,
    overdue: bool,
) -> bool {
    // Why an overdue contract states nothing where the latest walk replaces instead of joining:
    // no threshold ends a part that walks can keep changing.
    // Why a list that may be absent is emptied: `None` leaves what an earlier, narrower walk
    // stated in place.
    fn kept<T: Clone>(walked: &Option<Vec<T>>, overdue: bool) -> Option<Vec<T>> {
        if overdue {
            Some(Vec::new())
        } else {
            walked.clone()
        }
    }
    let mut updated = summary.join_results(
        walked.returns,
        walked.defined_returns,
        walked.result_bits,
        widen,
        exact_joins,
    );
    updated |= summary.join_result_pieces(&walked.result_pieces);
    updated |= summary.join_true_returns(walked.true_returns.clone(), widen);
    updated |= summary.join_false_returns(walked.false_returns.clone(), widen);
    updated |= summary.join_true_facts(walked.true_facts.clone());
    updated |= summary.join_bounds(walked.bounds.clone());
    updated |= summary.join_field_exits(walked.exits.clone(), widen, exact_joins);
    updated |= summary.replace_length_links(kept(&walked.links, overdue));
    updated |= summary.replace_length_effects(kept(&walked.effects, overdue));
    updated |= summary.replace_result_links(kept(&walked.result_links, overdue));
    updated |= summary.replace_object_links(kept(&walked.object_links, overdue));
    updated |= summary.replace_result_full(if overdue { None } else { walked.result_full });
    if let Some(presence) = walked.result_presence {
        updated |= summary.replace_result_presence(if overdue {
            coverage::Presence::Unknown
        } else {
            presence
        });
    }
    if let Some(presence) = walked.parameter_presence {
        updated |= summary.replace_parameter_presence(if overdue {
            coverage::Presence::Unknown
        } else {
            presence
        });
    }
    updated |= summary.replace_field_delta(if overdue {
        Vec::new()
    } else {
        walked.deltas.clone()
    });
    updated
}

/// What a solve walks over: the program and the analyses its walks read.
struct Env<'a> {
    program: &'a Program,
    extents: &'a array_extents::Analysis,
    arrays: &'a super::super::array_lengths::Analysis,
    carriers: &'a Carriers<'a>,
    given: &'a Given,
    fields: &'a HashMap<(ShapeId, FieldId), Range>,
}

/// The analysis of every function and the call sites it covered, from the walks of the stable
/// summaries, and how many functions it walked afresh.
fn publish(
    env: &Env<'_>,
    ids: &[FunctionId],
    summaries: &Contracts,
    latest: &HashMap<FunctionId, std::sync::Arc<Analysis>>,
    schedule: &schedule::Schedule,
    field_reads: &mut HashMap<FunctionId, HashSet<(ShapeId, FieldId)>>,
    // The walks to reuse, and where this run's walks are recorded.
    (memo, recorded): (Option<&Memo>, &mut Memo),
) -> (Analysis, HashSet<ExprId>, usize) {
    let Env {
        program,
        extents,
        arrays,
        carriers,
        given,
        fields,
    } = *env;
    // Publish only fresh walks under stable contracts. Provisional Bottom paths
    // never escape the solver as a throw-removal or safe-integer certificate.
    let mut analysis = Analysis::default();
    let mut covered = HashSet::default();
    let specialisations = Specialisations::keeping(recorded);
    let observed = Observed::new(fields, summaries, given, arrays).sharing(&specialisations);
    let mut boot = walker(Some(program), extents, carriers, &observed);
    bootstrap(&mut boot, program);
    covered.extend(boot.calls.keys().copied());
    merge_analysis(&mut analysis, &boot.analysis);
    // Why a walk of the iteration can be published: the loop ends in a round that moved nothing,
    // and every function whose walk reads something that moved was walked again, so the latest
    // walk of a function read the summaries that are final. A solve that restarted holds the walks
    // of the earlier solve for the functions it did not walk again: its caller named the ones that
    // read an assumption that changed, and those were dropped.
    let missing: Vec<&FunctionId> = ids.iter().filter(|id| !latest.contains_key(*id)).collect();
    let walked_afresh = std::sync::atomic::AtomicUsize::new(0);
    let mut fresh = parallel(&missing, |id| {
        // An unreached function is walked under unknown arguments, which no call feeds into a
        // callee: its facts hold for any input, and nothing else depends on them.
        let unknown;
        let inputs = match summaries[*id].inputs.as_ref() {
            Some(inputs) => inputs,
            None => {
                unknown = vec![Argument::UNKNOWN; program.functions[*id].parameters.len()];
                &unknown
            }
        };
        let observed = Observed::new(fields, summaries, given, arrays).sharing(&specialisations);
        // Why the memo here too: a solve under a partial assumption leaves the same functions
        // unreached as the solve before it.
        if let Some(trace) = memo.and_then(|memo| memo.recall(**id, &observed)) {
            return trace;
        }
        walked_afresh.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut walk = walker(Some(program), extents, carriers, &observed);
        function(
            &mut walk,
            &program.functions[*id],
            inputs,
            &summaries[*id].relations,
            &summaries[*id],
        );
        let mut trace = record_walk(walk, **id, &observed);
        trace.unreached = true;
        std::sync::Arc::new(trace)
    })
    .into_iter();
    for id in ids {
        match latest.get(id) {
            Some(walked) => {
                covered.extend(schedule.sites(schedule::Owner::Function(*id)));
                merge_analysis(&mut analysis, walked);
            }
            None => {
                let trace = fresh.next().unwrap();
                covered.extend(trace.walked.calls.keys().copied());
                field_reads.insert(*id, trace.walked.fields.clone());
                merge_analysis(&mut analysis, &trace.walked.analysis);
                recorded.record(*id, trace);
            }
        }
    }
    (analysis, covered, walked_afresh.into_inner())
}

// Why a recursive callee widens at once: its contract grows by a step per round, and every
// exact join is a round more before the threshold ends it.
fn exact_joins(graph: &super::super::call_graph::Analysis, function: FunctionId) -> u8 {
    if graph.recursive(function) {
        0
    } else {
        EXACT_JOINS
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_scheduled<const DIRTY: bool>(
    program: &Program,
    extents: &array_extents::Analysis,
    arrays: &super::super::array_lengths::Analysis,
    carriers: &Carriers<'_>,
    given: &Given,
    fields: &HashMap<(ShapeId, FieldId), Range>,
    statics: &Static,
    restart: Option<Restart>,
    memo: Option<&Memo>,
    mut watch: Option<Watch<'_>>,
) -> Solved {
    let mut recorded = Memo::joining(memo);
    let Static {
        graph,
        ids,
        cycles,
        inventory,
        placement,
        open,
        callers,
        literals,
    } = statics;
    let Fixpoint {
        mut summaries,
        mut sites,
        mut dead,
        mut dead_calls,
        mut boot_dead,
        mut poisoned,
        mut schedule,
        mut latest,
        mut field_reads,
    } = initial_fixpoint(program, carriers, statics, restart);
    let thresholds = Thresholds::collect(literals, fields);
    // Why the readers of the watched fields wait for the rest: see `solve_watched`. A function
    // that stores into one is not held, since its stores are what the watch looks at.
    let held = held_readers(watch.as_ref(), memo, ids);
    let mut watching = !held.is_empty();
    let mut overdue = overdue::Overdue::default();
    let never_run;
    let calls = overdue::Calls::new(program, graph, cycles, &thresholds);
    loop {
        let mut changed = false;
        summaries.seal(&recorded.versions);
        let (run_bootstrap, mut dirty) = schedule.round();
        if watching {
            match hold_readers(
                &mut watch,
                &held,
                &mut watching,
                &dirty,
                &mut schedule,
                &latest,
            ) {
                Held::Walk(now) => {
                    changed |= now.len() < dirty.len();
                    dirty = now;
                }
                Held::Stop(partial) => {
                    return Solved {
                        analysis: *partial,
                        covered: HashSet::default(),
                        state: Fixpoint {
                            summaries,
                            sites,
                            dead,
                            dead_calls,
                            boot_dead,
                            poisoned,
                            schedule,
                            latest,
                            field_reads,
                        },
                        memo: recorded,
                        stopped: true,
                    };
                }
            }
        }
        // The full schedule is instantiated only by the test oracle. Both modes
        // publish updates after all walks, never into another walk in this round.
        let active = if DIRTY { &dirty } else { ids };
        // One per round: no summary changes before every walk of the round is done.
        let specialisations = Specialisations::keeping(&recorded);
        if run_bootstrap || !DIRTY {
            let observed =
                Observed::new(fields, &summaries, given, arrays).sharing(&specialisations);
            let mut boot = walker(Some(program), extents, carriers, &observed);
            bootstrap(&mut boot, program);
            boot_dead = std::mem::take(&mut boot.dead_calls);
            boot_dead.retain(|site| !boot.calls.contains_key(site));
            schedule.replace(
                schedule::Owner::Bootstrap,
                boot.calls.into_map(),
                boot.reads,
            );
        }
        // Why the walks of a round run side by side: each reads the summaries of the round before
        // and publishes into nothing shared, so their order cannot show in the result.
        let walked = parallel(
            &active
                .iter()
                .filter(|id| summaries[*id].inputs.is_some())
                .collect::<Vec<_>>(),
            |id| {
                let own = &summaries[*id];
                let observed =
                    Observed::new(fields, &summaries, given, arrays).sharing(&specialisations);
                if let Some(trace) = memo.and_then(|memo| memo.recall(**id, &observed)) {
                    return (**id, trace, true);
                }
                let mut walk = walker(Some(program), extents, carriers, &observed);
                function(
                    &mut walk,
                    &program.functions[id],
                    own.inputs.as_ref().unwrap(),
                    &own.relations,
                    own,
                );
                (
                    **id,
                    std::sync::Arc::new(record_walk(walk, **id, &observed)),
                    false,
                )
            },
        );
        for (id, trace, _replayed) in &walked {
            let walked = &trace.walked;
            dead.insert(*id, walked.dead_statements.clone());
            dead_calls.insert(*id, walked.never_live.clone());
            schedule.replace(
                schedule::Owner::Function(*id),
                walked.calls.clone(),
                walked.reads.clone(),
            );
            latest.insert(*id, walked.analysis.clone());
            field_reads.insert(*id, walked.fields.clone());
        }
        for (id, trace, _) in walked {
            let walked = &trace.walked;
            let late = overdue.is(id);
            let widen = (late || cycles.result(id)).then_some(&thresholds);
            let exact = if late { 0 } else { exact_joins(graph, id) };
            let updated = summaries.update(&id, |summary| {
                join_walk(summary, walked, widen, exact, late)
            });
            changed |= updated;
            if updated {
                overdue.moved(id);
                schedule.result_changed(id);
            }
            recorded.record(id, trace);
        }
        for (site, call) in schedule.incoming() {
            sites
                .entry(site)
                .and_modify(|old: &mut Site| old.merge(&call))
                .or_insert(call.clone());
            let late = overdue.is(call.function);
            let updated =
                summaries.update(&call.function, |summary| calls.join(summary, &call, late));
            changed |= updated;
            if updated {
                overdue.moved(call.function);
                schedule.input_changed(call.function);
            }
        }
        overdue.end_round();
        if changed {
            continue;
        }
        // Dormant roots still receive unknown inputs, but their bodies may
        // derive unconditional carrier/field facts. Analyze them before the
        // irreversible fallback for sites that remain genuinely unvisited.
        // A closed function that every call site of which is dead stays unreached: seeding it
        // with unknown arguments would hand them to its callees, which no execution does.
        // A dead call needs no statement placement: calls in parameter defaults and field
        // initializers have none, so a lookup nested in `placement` would call them live.
        let dead_sites = every_dead_site(&dead_calls, &boot_dead);
        let unreached = unreached_functions(
            ids,
            &summaries,
            open,
            callers,
            placement,
            &dead,
            &dead_sites,
        );
        let seeded = seed_dormant(program, ids, &unreached, &mut summaries, &mut schedule);
        changed |= seeded > 0;
        if changed {
            continue;
        }
        // Unvisited sources must not borrow a selected caller's contract. Literal
        // arguments remain literal; everything else is unknown, including dead sites.
        let mut missing: Vec<_> = inventory.iter().collect();
        missing.sort_unstable_by_key(|(site, _)| **site);
        for (site, call) in missing {
            let site_is_dead = dead_sites.contains(site)
                || placement.get(site).is_some_and(|(owner, stmt)| {
                    unreached.contains(owner)
                        || dead.get(owner).is_some_and(|dead| dead.contains(stmt))
                });
            if !site_is_dead && !sites.contains_key(site) && poisoned.insert(*site) {
                let late = overdue.is(call.function);
                let updated =
                    summaries.update(&call.function, |summary| calls.join(summary, call, late));
                changed |= updated;
                if updated {
                    schedule.input_changed(call.function);
                }
            }
        }
        if !changed {
            never_run = unreached;
            break;
        }
    }
    let env = Env {
        program,
        extents,
        arrays,
        carriers,
        given,
        fields,
    };
    summaries.seal(&recorded.versions);
    let (mut analysis, mut covered, _fresh) = publish(
        &env,
        ids,
        &summaries,
        &latest,
        &schedule,
        &mut field_reads,
        (memo, &mut recorded),
    );
    mark_never_run(program, &never_run, &mut analysis);
    // A site absent in any solver coverage round was conservatively seeded, but
    // still cannot certify that every construction was analyzed with real inputs.
    covered.retain(|site| !poisoned.contains(site));
    Solved {
        analysis,
        covered,
        state: Fixpoint {
            summaries,
            sites,
            dead,
            dead_calls,
            boot_dead,
            poisoned,
            schedule,
            latest,
            field_reads,
        },
        memo: recorded,
        stopped: false,
    }
}

/// The calls that no walk of a function or of the bootstrap found live.
fn every_dead_site<'a>(
    functions: impl IntoIterator<Item = (&'a FunctionId, &'a HashSet<ExprId>)>,
    bootstrap: &'a HashSet<ExprId>,
) -> HashSet<ExprId> {
    functions
        .into_iter()
        .flat_map(|(_, sites)| sites)
        .chain(bootstrap)
        .copied()
        .collect()
}

/// The trace of a walk: what it ended with and what it read, for a later walk to replay.
fn record_walk(mut walk: Walk<'_>, id: FunctionId, observed: &Observed<'_>) -> memo::Trace {
    let reads = observed.take();
    let mut never_live = std::mem::take(&mut walk.dead_calls);
    never_live.retain(|site| !walk.calls.contains_key(site));
    let walked = memo::Walked {
        dead_statements: walk.analysis.dead_statements.keys().copied().collect(),
        never_live,
        returns: walk.return_facts.numeric,
        defined_returns: walk.return_facts.defined,
        result_pieces: std::mem::take(&mut walk.return_facts.pieces),
        result_bits: walk.return_facts.bits,
        true_returns: walk.return_facts.true_ranges.take(),
        false_returns: walk.return_facts.false_ranges.take(),
        true_facts: walk.return_facts.if_true.take(),
        bounds: walk.return_facts.bounds.take(),
        exits: walk.return_facts.exit_fields.take(),
        links: walk.return_facts.links.take(),
        effects: walk.return_facts.effects.take(),
        result_links: walk.return_facts.result_links.take(),
        object_links: walk.return_facts.object_links.take(),
        result_full: walk.return_facts.full_result,
        result_presence: walk.return_facts.presence,
        parameter_presence: walk.return_facts.parameter_presence,
        deltas: std::mem::take(&mut walk.return_facts.deltas),
        calls: walk.calls.into_map(),
        reads: walk.reads,
        analysis: std::sync::Arc::new(walk.analysis),
        fields: reads.fields.clone(),
    };
    memo::Trace::new(id, reads, observed, walked)
}

/// The functions whose earlier walks only read the watched fields.
fn held_readers(
    watch: Option<&Watch<'_>>,
    memo: Option<&Memo>,
    ids: &[FunctionId],
) -> HashSet<FunctionId> {
    match (watch, memo) {
        (Some(watch), Some(memo)) => ids
            .iter()
            .copied()
            .filter(|id| memo.only_reads(*id, watch.fields, watch.stores))
            .collect(),
        _ => HashSet::default(),
    }
}

/// What a round of a watched solve does with the functions it has to walk.
enum Held {
    /// Walk these; the readers that were left out are scheduled again.
    Walk(Vec<FunctionId>),
    /// The stores of the functions walked so far break a hypothesis, which `Watch::fails` has
    /// moved; this is the analysis of them.
    Stop(Box<Analysis>),
}

/// Holds the readers of the watched fields back while any other function is dirty. Once only
/// readers are left it asks the watch about the stores the walks so far have shown, and stops
/// the solve if one of them breaks a hypothesis; the readers stay scheduled for the solve that
/// continues from it.
fn hold_readers(
    watch: &mut Option<Watch<'_>>,
    held: &HashSet<FunctionId>,
    watching: &mut bool,
    dirty: &[FunctionId],
    schedule: &mut schedule::Schedule,
    latest: &HashMap<FunctionId, std::sync::Arc<Analysis>>,
) -> Held {
    if dirty.iter().any(|id| !held.contains(id)) {
        let (now, later): (Vec<_>, Vec<_>) = dirty.iter().partition(|id| !held.contains(id));
        for id in later {
            schedule.input_changed(id);
        }
        return Held::Walk(now);
    }
    *watching = false;
    let Some(watch) = watch.as_mut() else {
        return Held::Walk(dirty.to_vec());
    };
    let mut partial = Analysis::default();
    for walked in latest.values() {
        if watch.stores.iter().any(|id| walked.stored(*id).is_some()) {
            merge_analysis(&mut partial, walked);
        }
    }
    if !(watch.fails)(&partial) {
        return Held::Walk(dirty.to_vec());
    }
    for id in dirty {
        schedule.input_changed(*id);
    }
    Held::Stop(Box::new(partial))
}

/// The closed functions no visited call site enters and whose every call site is dead: in a
/// statement a walk found dead, or in a function that is itself unreached. Why only closed ones:
/// an open function is entered from outside the model, so no list of its call sites is complete.
fn unreached_functions(
    ids: &[FunctionId],
    summaries: &HashMap<FunctionId, Summary>,
    open: &HashSet<FunctionId>,
    callers: &HashMap<FunctionId, Vec<ExprId>>,
    placement: &HashMap<ExprId, (FunctionId, StmtId)>,
    dead: &HashMap<FunctionId, HashSet<StmtId>>,
    dead_sites: &HashSet<ExprId>,
) -> HashSet<FunctionId> {
    let mut unreached: HashSet<FunctionId> = ids
        .iter()
        .copied()
        .filter(|id| {
            summaries[id].inputs.is_none() && !open.contains(id) && callers.contains_key(id)
        })
        .collect();
    loop {
        let live: Vec<FunctionId> = unreached
            .iter()
            .copied()
            .filter(|id| {
                callers[id].iter().any(|site| {
                    !dead_sites.contains(site)
                        && !placement.get(site).is_some_and(|(owner, stmt)| {
                            unreached.contains(owner)
                                || dead.get(owner).is_some_and(|dead| dead.contains(stmt))
                        })
                })
            })
            .collect();
        if live.is_empty() {
            return unreached;
        }
        for id in live {
            unreached.remove(&id);
        }
    }
}
