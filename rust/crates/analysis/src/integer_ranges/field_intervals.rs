//! The interval kind of the field invariants: candidate bounds are hypotheses until independent
//! bases and every store close them.
use super::*;
use crate::numeric_storage::FieldValue;
use field_inventory::Inventory;
type Key = (ShapeId, FieldId);
#[derive(Clone)]
struct Evidence {
    inv: Inventory,
    /// The hypothesis the stores are checked against. It starts as the join of what the field
    /// starts as and grows to the join of what the stores then write, a few times; after that it
    /// is the non-negative Int32s and, for a field whose stores need more room, everything ToInt32
    /// and ToUint32 can produce.
    bound: Range,
    /// The bound a narrower hypothesis replaced, and whether the narrower one was tried already.
    tightened: Tightening,
    /// How often `tighten` lowered the bound. Why capped: a field that stores a decremented copy
    /// of itself lowers its own hull by one per round, which would not end in practice.
    lowered: u8,
    /// How many times the bound grew to what the stores wrote.
    grown: u8,
    /// The join of what the field starts as, the first hypothesis after the Int32s fail.
    starts: Option<Range>,
    /// How often `shrink_to_gaps` narrowed the bound.
    shrunk: u8,
    /// What the entry-value proofs of this field read, once they are assumed.
    entries: Option<std::sync::Arc<field_entries::Entries>>,
    /// The cap has been summed anew once (`confirm_caps`).
    resummed: bool,
}
#[derive(Clone, Copy, PartialEq)]
enum Tightening {
    Untried,
    Assumed,
    Spent,
}
/// How many times a bound may grow to the join of the stores before it falls back to the fixed
/// ranges. A counter that grows without end reaches them in few rounds this way.
const GROWTH: u8 = 3;
#[derive(Clone)]
pub(super) struct Intervals(HashMap<Key, Evidence>);
const MAX_LOWERINGS: u8 = 4;
fn narrow() -> Range {
    Range {
        min: 0,
        max: i64::from(i32::MAX),
        kind: IntegerKind::Number,
    }
}
/// Why this range: a field that only ever holds a bitwise result (a bit buffer written by `|=` and
/// `>>>=`) is an Int32 or a Uint32, and both are integers in it.
fn wide() -> Range {
    Range {
        min: i64::from(i32::MIN),
        max: i64::from(u32::MAX),
        kind: IntegerKind::Number,
    }
}
/// The magnitude a decimal-text bigint may have to live in an Int64 cell, far inside Int64.
use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;
fn safe_bigint() -> Range {
    Range {
        min: -SAFE,
        max: SAFE,
        kind: IntegerKind::BigInt,
    }
}
fn within(value: Option<Range>, bound: Range) -> bool {
    value.is_some_and(|value| {
        value.kind == bound.kind && value.min >= bound.min && value.max <= bound.max
    })
}
impl Intervals {
    pub(super) fn new(
        program: &Program,
        first: &Analysis,
        eligible: HashSet<Key>,
        eligible_bigints: HashSet<Key>,
        ready_starts: &HashMap<Key, Range>,
    ) -> Self {
        let mut fields: HashMap<Key, Evidence> =
            Inventory::scan(program, eligible, eligible_bigints, ready_starts)
                .into_iter()
                .map(|(key, inv)| {
                    let bound = if inv.big { safe_bigint() } else { narrow() };
                    (
                        key,
                        Evidence {
                            inv,
                            bound,
                            tightened: Tightening::Untried,
                            lowered: 0,
                            grown: 0,
                            starts: None,
                            shrunk: 0,
                            resummed: false,
                            entries: None,
                        },
                    )
                })
                .collect();
        fields.retain(|_, evidence| {
            // Why dropped here: every later bound of a field is taken over its followed writes.
            if evidence.inv.unfollowed {
                return false;
            }
            if evidence.inv.initializers.is_empty()
                && evidence.inv.bases.is_empty()
                && evidence.inv.literals.is_empty()
            {
                return false;
            }
            let starts_within = |bound| {
                evidence
                    .inv
                    .initializers
                    .iter()
                    .all(|id| within(first.raw(*id), bound))
                    && evidence
                        .inv
                        .literals
                        .iter()
                        .all(|range| within(Some(*range), bound))
                    && evidence
                        .inv
                        .bases
                        .iter()
                        .all(|id| within(first.stored(*id), bound))
            };
            // Why the join of the starts is kept: a field that holds a flag or a small index
            // (`side = 1 - side`) is closed by the range of what it starts as and then stores, once
            // the non-negative Int32s did not hold.
            let (kind, limit) = if evidence.inv.big {
                (IntegerKind::BigInt, safe_bigint())
            } else {
                (IntegerKind::Number, wide())
            };
            evidence.starts = evidence
                .inv
                .initializers
                .iter()
                .map(|id| first.raw(*id))
                .chain(evidence.inv.literals.iter().map(|range| Some(*range)))
                .chain(evidence.inv.bases.iter().map(|id| first.stored(*id)))
                .try_fold(None::<Range>, |joined, range| {
                    let range = range.filter(|range| range.kind == kind)?;
                    Some(Some(joined.map_or(range, |joined| joined.join(range))))
                })
                .flatten()
                .filter(|starts| within(Some(*starts), limit));
            if evidence.inv.big {
                // The safe range is the first hypothesis; the starts and their growth follow.
                return starts_within(safe_bigint());
            }
            if starts_within(narrow()) {
                return true;
            }
            // Why the starts come first here too: a field that starts below zero (`ep = -1`) fails
            // the non-negative Int32s at once, and jumping to the wide range would leave it
            // outside the Int32s a flag or index holds.
            match evidence.starts {
                Some(starts) => {
                    evidence.bound = starts;
                    evidence.grown = 1;
                }
                None => {
                    evidence.bound = wide();
                    evidence.grown = GROWTH + 1;
                }
            }
            starts_within(evidence.bound)
        });
        Self(fields)
    }
    /// Assumes, for each field with a store whose range reaches below zero, that the entry-value
    /// proof keeps its stores at or above zero, and, for each field whose stores outgrow the
    /// hypothesis, that its steps sum to a bound inside the Int32s. Why assumed and not proved:
    /// the walks that follow the distance of a field from its entry value need the ranges of the
    /// fields, which only a solve under the hypotheses has; `verify_entries` ends each solve by
    /// checking what it assumed against the walks of that solve.
    pub(super) fn assume_entries(
        &mut self,
        program: &Program,
        effects: &write_effects::Analysis,
        first: &Analysis,
    ) {
        if self.0.is_empty() {
            return;
        }
        let entries = std::sync::Arc::new(field_entries::Entries::scan(program, effects));
        for (key, evidence) in &mut self.0 {
            if evidence.inv.big || !entries.admits(*key) {
                continue;
            }
            // Why only fields with a store the ranges cannot show non-negative: the others need no proof.
            // Why only from starts at or above zero: the entry-value proof is an induction from them.
            let lowered = evidence.starts.is_some_and(|starts| starts.min >= 0)
                && evidence.inv.stores.iter().any(|id| {
                    first
                        .stored(*id)
                        .is_none_or(|range| range.kind != IntegerKind::Number || range.min < 0)
                });
            // Why only a field with a store that outgrows the hypothesis: every other field is
            // closed by the ranges of its stores.
            let outgrows = evidence.inv.stores.iter().any(|id| {
                first.stored(*id).is_none_or(|range| {
                    range.kind != IntegerKind::Number || range.max > narrow().max
                })
            });
            if lowered {
                evidence.inv.balanced = evidence.inv.stores.iter().copied().collect();
            }
            // Why the values of the stores decide: a store of anything but a literal, a local or a
            // sum is no step and no literal, so no bound sums over it.
            let summable = evidence.inv.values.iter().all(|value| {
                typeudon_hir::literals::integer_literal(value).is_some()
                    || matches!(
                        value.kind,
                        ExprKind::Local(_)
                            | ExprKind::Binary {
                                operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
                                ..
                            }
                    )
            });
            if outgrows && summable && evidence.starts.is_some() {
                evidence.inv.cap = Some((
                    field_entries::Cap::pending(evidence.inv.stores.iter().copied().collect()),
                    narrow().max,
                ));
            }
            if lowered || evidence.inv.cap.is_some() {
                evidence.entries = Some(entries.clone());
            }
        }
    }
    /// Checks what `assume_entries` assumed against `analysis` and the walks of its solve, which
    /// ran under it, and reports whether a store that needed an assumption lost it. Why after the
    /// solve and not in it: the summaries are only complete at its fixpoint.
    pub(super) fn verify_entries(
        &mut self,
        program: &Program,
        analysis: &Analysis,
        effects: &write_effects::Analysis,
        deltas: &HashMap<FunctionId, Vec<calls::FieldDelta>>,
    ) -> bool {
        let mut executions = ExecutionCounts::default();
        let mut changed = false;
        for (key, evidence) in &mut self.0 {
            let Some(entries) = evidence.entries.clone() else {
                continue;
            };
            if !evidence.inv.balanced.is_empty() {
                let proved = field_entries::certify(program, effects, &entries, deltas, *key)
                    .unwrap_or_default();
                let needed = evidence.inv.balanced.iter().any(|id| {
                    !proved.contains(id)
                        && analysis
                            .stored(*id)
                            .is_some_and(|range| range.kind == IntegerKind::Number && range.min < 0)
                });
                evidence.inv.balanced = proved;
                changed |= needed;
            }
            let Some((cap, _)) = &evidence.inv.cap else {
                continue;
            };
            if !cap.pending {
                continue;
            }
            let found = found_cap(
                program,
                analysis,
                effects,
                &entries,
                deltas,
                *key,
                evidence,
                &mut executions,
            );
            match found {
                Some(found) => evidence.inv.cap = Some(found),
                None => {
                    let outgrew = cap.steps.iter().any(|id| {
                        analysis
                            .stored(*id)
                            .is_some_and(|range| range.max > narrow().max)
                    });
                    evidence.inv.cap = None;
                    if outgrew {
                        evidence.bound = narrow();
                        evidence.tightened = Tightening::Spent;
                        changed = true;
                    }
                }
            }
        }
        changed
    }
    /// Sums each cap again from the walks of a solve that nothing else changes, and reports
    /// whether one moved. Why: `verify_entries` sums a cap from the walks of the first solve that
    /// assumed it, where the element and loop hypotheses of that solve are not yet checked, and a
    /// walk under one that fails can take a loop body that steps the field for dead. Only the
    /// walks of the last solve are proved. A larger bound is taken once, to be confirmed by the
    /// solve it starts; a field that fails again has no cap.
    pub(super) fn confirm_caps(
        &mut self,
        program: &Program,
        analysis: &Analysis,
        effects: &write_effects::Analysis,
        deltas: &HashMap<FunctionId, Vec<calls::FieldDelta>>,
    ) -> bool {
        let mut executions = ExecutionCounts::default();
        let mut changed = false;
        for (key, evidence) in &mut self.0 {
            let (Some(entries), Some((_, bound))) = (&evidence.entries, &evidence.inv.cap) else {
                continue;
            };
            let bound = *bound;
            let found = found_cap(
                program,
                analysis,
                effects,
                entries,
                deltas,
                *key,
                evidence,
                &mut executions,
            );
            match found {
                Some((_, found)) if found <= bound => {}
                Some(found) if !evidence.resummed => {
                    evidence.inv.cap = Some(found);
                    evidence.resummed = true;
                    changed = true;
                }
                _ => {
                    evidence.inv.cap = None;
                    evidence.bound = narrow();
                    evidence.tightened = Tightening::Spent;
                    changed = true;
                }
            }
        }
        changed
    }
    /// Gives up the cap of each field whose bound the trips of `analysis` no longer support,
    /// and reports whether any was given up. Why after the solve: the trips were walked under
    /// the hypotheses of the field bounds, one of which is the cap itself, so the cap is a
    /// hypothesis until a solve that assumed it finds the sum no larger.
    fn drop_unsupported_caps(&mut self, program: &Program, analysis: &Analysis) -> bool {
        let mut executions = ExecutionCounts::default();
        let mut dropped = false;
        for evidence in self.0.values_mut() {
            let Some((cap, bound)) = &evidence.inv.cap else {
                continue;
            };
            if cap.pending {
                continue;
            }
            let counts = executions.get(program, analysis, cap.each_entry);
            if cap.bound(counts).is_some_and(|found| found <= *bound) {
                continue;
            }
            evidence.inv.cap = None;
            evidence.bound = narrow();
            evidence.tightened = Tightening::Spent;
            dropped = true;
        }
        dropped
    }
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The number fields still candidates, whose reads the `-0` pass may assume never `-0`.
    pub(super) fn keys(&self) -> HashSet<Key> {
        self.0
            .iter()
            .filter(|(_, evidence)| !evidence.inv.big)
            .map(|(key, _)| *key)
            .collect()
    }
    /// Narrows the bound of each field to the hull of what its stores left in it under the gaps
    /// now assumed, and reports whether any was narrowed. Why: a bound grown before a gap was
    /// proposed is a join over values the gap rules out, and a bound only ever grows from its
    /// hypothesis. Why the copies of other fields stay out of the hull: two fields that copy each
    /// other would keep each other's wide bound forever. As in `tighten`, the next solve re-checks every store against the hull while
    /// every read assumes it.
    pub(super) fn shrink_to_gaps(&mut self, analysis: &Analysis, gaps: &field_gaps::Gaps) -> bool {
        if gaps.is_empty() {
            return false;
        }
        // The least hull each field holds when it starts as what its own stores leave in it and
        // takes in what the fields it copies hold, found by iterating from nothing: two fields
        // that copy each other do not keep each other's wide bound that way.
        let mut hull: HashMap<Key, Option<(i64, i64)>> = HashMap::default();
        for (key, evidence) in &self.0 {
            if evidence.inv.big {
                continue;
            }
            let own = evidence.inv.stored_pieces(analysis, false).map(|pieces| {
                (
                    pieces.iter().map(|(low, _)| *low).min(),
                    pieces.iter().map(|(_, high)| *high).max(),
                )
            });
            hull.insert(
                *key,
                match own {
                    Some((Some(low), Some(high))) => Some((low, high)),
                    _ => None,
                },
            );
        }
        // Why a field with a copy of a field outside the candidates keeps its bound: nothing says
        // what that field holds.
        let sound: HashSet<Key> = self
            .0
            .iter()
            .filter(|(key, evidence)| {
                hull.get(key).is_some_and(Option::is_some)
                    && evidence
                        .inv
                        .copies
                        .values()
                        .all(|source| hull.get(source).is_some_and(Option::is_some))
            })
            .map(|(key, _)| *key)
            .collect();
        loop {
            let mut moved = false;
            for (key, evidence) in &self.0 {
                if !sound.contains(key) {
                    continue;
                }
                let Some((mut low, mut high)) = hull[key] else {
                    continue;
                };
                for source in evidence.inv.copies.values() {
                    if let Some(Some((other_low, other_high))) = hull.get(source) {
                        low = low.min(*other_low);
                        high = high.max(*other_high);
                    }
                }
                if hull[key] != Some((low, high)) {
                    hull.insert(*key, Some((low, high)));
                    moved = true;
                }
            }
            if !moved {
                break;
            }
        }
        let mut narrowed = false;
        for (key, evidence) in &mut self.0 {
            // Why only constant initializers: one that reads another candidate could outgrow the
            // narrowed bound later, which would widen the field again after its shrink was spent.
            let constant_starts = evidence.inv.initializers.iter().all(|id| {
                analysis
                    .raw(*id)
                    .is_some_and(|range| range.min == range.max)
            });
            if evidence.inv.big
                || evidence.shrunk >= MAX_LOWERINGS
                || !sound.contains(key)
                || !constant_starts
            {
                continue;
            }
            let Some(Some((low, high))) = hull.get(key).copied() else {
                continue;
            };
            if low >= evidence.bound.min
                && high <= evidence.bound.max
                && (low, high) != (evidence.bound.min, evidence.bound.max)
            {
                evidence.bound.min = low;
                evidence.bound.max = high;
                evidence.shrunk += 1;
                narrowed = true;
            }
        }
        narrowed
    }
    pub(super) fn ranges(&self) -> impl Iterator<Item = (Key, Range)> + '_ {
        self.0.iter().map(|(key, evidence)| (*key, evidence.bound))
    }
    /// The Value of every Number field the stores were proved against: the hypothesis they all
    /// satisfy, and whether any can be `-0`. Which cell holds it is `numeric_storage`'s decision.
    pub(super) fn values(
        &self,
        ranges: &Analysis,
        zeros: &negative_zero::Analysis,
    ) -> HashMap<Key, FieldValue> {
        self.0
            .iter()
            .filter(|(_, evidence)| !evidence.inv.big)
            .map(|(key, evidence)| {
                let may_be_negative_zero = evidence.inv.may_be_negative_zero
                    || !evidence
                        .inv
                        .values
                        .iter()
                        .all(|value| zeros.never_negative_zero(value, ranges));
                (
                    *key,
                    FieldValue {
                        range: evidence.bound,
                        may_be_negative_zero,
                    },
                )
            })
            .collect()
    }
    /// The bigint fields every store keeps a safe integer, so that an Int64 cell holds exactly
    /// what the decimal text would.
    pub(super) fn int64_fields(&self) -> HashSet<Key> {
        self.0
            .iter()
            .filter(|(_, evidence)| evidence.inv.big)
            .map(|(key, _)| *key)
            .collect()
    }
    /// Narrows each field the stores keep inside the non-negative Int32s to the hull of the ranges
    /// they stored in that proof, and reports whether any was narrowed: the next solve checks the
    /// hull the same way it checked the Int32s, so a hull that does not hold again is given up.
    /// Why this is an induction and not a guess: every store is re-checked against the hull
    /// while every read of the field assumes it.
    pub(super) fn tighten(&mut self, analysis: &Analysis) -> bool {
        let mut narrowed = false;
        for evidence in self.0.values_mut() {
            if evidence.inv.big
                || evidence.tightened == Tightening::Spent
                || evidence.lowered >= MAX_LOWERINGS
                || !within_hypothesis(evidence.bound)
            {
                continue;
            }
            let stored = evidence
                .inv
                .stores
                .iter()
                .map(|id| evidence.inv.certified(*id, analysis.stored(*id)))
                .chain(evidence.inv.initializers.iter().map(|id| analysis.raw(*id)))
                .chain(evidence.inv.literals.iter().map(|range| Some(*range)));
            let mut top = 0;
            for range in stored {
                match range {
                    Some(range) if range.kind == IntegerKind::Number && range.min >= 0 => {
                        top = top.max(range.max)
                    }
                    _ => top = i64::MAX,
                }
            }
            if top < evidence.bound.max {
                evidence.bound.max = top;
                evidence.tightened = Tightening::Assumed;
                evidence.lowered += 1;
                narrowed = true;
            }
            // Why not `Spent` here: a store that reads another candidate field saw that field's
            // broad hypothesis; the next round, after it narrows, may narrow this one too. A
            // round that narrows nothing ends the loop, so the retries are bounded.
        }
        narrowed
    }
    /// Checks every store against the bound of its field and moves the bound of one that fails.
    /// `settled` is false while other hypotheses may still change: a store no visit reached yet
    /// is then let through, since under a narrower hypothesis of another field its branch is
    /// ruled out and the wide fallback would stick to the field for good. The last round
    /// settles: a store still unreached keeps the field from a bound that only the code that
    /// runs proves.
    pub(super) fn remove_unproved(
        &mut self,
        program: &Program,
        analysis: &Analysis,
        settled: bool,
    ) -> bool {
        self.retire(Some(program), analysis, settled)
    }
    /// Moves the fields whose stores `analysis` already shows outside the bound, where the next
    /// bound does not depend on what the stores write; reports whether any moved. Why that is
    /// sound on an analysis that is not a fixpoint yet: a solve only climbs, so a store that is
    /// outside the bound in a walk of it stays outside in the fixpoint, and the move is the one
    /// `remove_unproved` makes there. Why only these moves: the next bound of a growing field is
    /// the join of what its stores write, which a partial analysis may still understate.
    pub(super) fn remove_failed(&mut self, analysis: &Analysis) -> bool {
        self.retire(None, analysis, false)
    }
    /// The fields of the hypotheses, and the stores that are checked against them.
    pub(super) fn watched(&self) -> (HashSet<Key>, HashSet<ExprId>) {
        let stores = self
            .0
            .values()
            .flat_map(|evidence| evidence.inv.stores.iter().copied())
            .collect();
        (self.0.keys().copied().collect(), stores)
    }
    /// `program` is absent for a partial analysis: the caps are judged by the trips of a whole
    /// solve, and a partial one has walked too few of them.
    fn retire(&mut self, program: Option<&Program>, analysis: &Analysis, settled: bool) -> bool {
        let partial = program.is_none();
        let before = self.0.len();
        let mut moved =
            program.is_some_and(|program| self.drop_unsupported_caps(program, analysis));
        self.0.retain(|_, evidence| {
            let bound = evidence.bound;
            if evidence
                .inv
                .taken(analysis, settled)
                .all(|range| within(range, bound))
            {
                return true;
            }
            // Why a growing bound waits: see `remove_failed`.
            if partial
                && (evidence.inv.big || evidence.tightened != Tightening::Assumed)
                && !(evidence.grown == 0 && evidence.starts.is_some())
                && (1..=GROWTH).contains(&evidence.grown)
            {
                return true;
            }
            moved = true;
            // Why widen once instead of removing: the stores are only known not to fit the
            // narrow hypothesis; the next round checks them against the wide one.
            if !evidence.inv.big && evidence.tightened == Tightening::Assumed {
                evidence.bound = narrow();
                evidence.tightened = Tightening::Spent;
                evidence.grown = 0;
                return true;
            }
            // Why the hull of the starts after the Int32s: the stores are only known not to fit the
            // narrow hypothesis, and a flag or an index is closed by what it starts as and stores.
            if evidence.grown == 0
                && let Some(starts) = evidence.starts
            {
                evidence.bound = starts;
                evidence.grown = 1;
                return true;
            }
            // What the field takes under the hypothesis is the next one, while every value has a
            // range, so a closed set of values is found without a guess at its bounds.
            let written = evidence
                .inv
                .taken(analysis, settled)
                .try_fold(bound, |joined, range| {
                    Some(joined.join(range.filter(|range| range.kind == bound.kind)?))
                });
            let limit = if evidence.inv.big {
                safe_bigint()
            } else {
                wide()
            };
            if (1..=GROWTH).contains(&evidence.grown)
                && let Some(grown) = written.filter(|grown| within(Some(*grown), limit))
            {
                evidence.bound = grown;
                evidence.grown += 1;
                return true;
            }
            if !evidence.inv.big && bound != wide() {
                evidence.bound = wide();
                evidence.grown = GROWTH + 1;
                return true;
            }
            false
        });
        self.0.len() != before || moved
    }
}

/// What the gap kind of `field_invariants` reads of a field, which the bound's own state decides.
pub(super) struct GapSource<'a>(&'a Evidence);

impl GapSource<'_> {
    /// Whether a gap may be proposed: the bound is not a bigint's.
    pub(super) fn eligible(&self) -> bool {
        !self.0.inv.big
    }
    /// Whether some store copies another object field.
    pub(super) fn has_copies(&self) -> bool {
        !self.0.inv.big && !self.0.inv.copies.is_empty()
    }
    /// The fields the copying stores read.
    pub(super) fn copied(&self) -> impl Iterator<Item = Key> + '_ {
        self.0.inv.copies.values().copied()
    }
    /// Whether every store that is no copy of a field, and every start, leaves the field in
    /// `shape`.
    pub(super) fn keeps_without_copies(&self, analysis: &Analysis, shape: &[(i64, i64)]) -> bool {
        self.0.inv.keeps_without_copies(analysis, shape)
    }
    /// Whether every store, initializer and start leaves the field in `shape`.
    pub(super) fn keeps(&self, analysis: &Analysis, shape: &[(i64, i64)]) -> bool {
        self.0.inv.keeps(analysis, shape)
    }
    /// The intervals the stores that are no copies, and the starts, leave the field in.
    pub(super) fn stored_pieces(&self, analysis: &Analysis) -> Option<Vec<(i64, i64)>> {
        self.0.inv.stored_pieces(analysis, false)
    }
}

impl Intervals {
    pub(super) fn gap_sources(&self) -> impl Iterator<Item = (Key, GapSource<'_>)> {
        self.0
            .iter()
            .map(|(key, evidence)| (*key, GapSource(evidence)))
    }
    pub(super) fn gap_source(&self, key: &Key) -> Option<GapSource<'_>> {
        self.0.get(key).map(GapSource)
    }
}

/// A hypothesis `tighten` may still lower: the Int32 range or a hull inside it. The wide bound is
/// never lowered because it was reached only after the Int32 hypothesis failed.
fn within_hypothesis(bound: Range) -> bool {
    bound.min == 0 && bound.max <= narrow().max
}

/// Lazily compute each execution domain at most once per range-solving pass.
#[derive(Default)]
struct ExecutionCounts {
    program: Option<executions::Executions>,
    entry: Option<executions::Executions>,
}

impl ExecutionCounts {
    fn get(
        &mut self,
        program: &Program,
        analysis: &Analysis,
        entry: bool,
    ) -> &executions::Executions {
        if entry {
            self.entry.get_or_insert_with(|| {
                executions::each_entry(program, |stmt| analysis.trip_bound(stmt))
            })
        } else {
            self.program.get_or_insert_with(|| {
                executions::analyze(program, |stmt| analysis.trip_bound(stmt))
            })
        }
    }
}

/// The cap of `key` that the walks of `analysis` support: the plan of the entry-value walks, or
/// else the count of its stores.
#[allow(clippy::too_many_arguments)]
fn found_cap(
    program: &Program,
    analysis: &Analysis,
    effects: &write_effects::Analysis,
    entries: &field_entries::Entries,
    deltas: &HashMap<FunctionId, Vec<calls::FieldDelta>>,
    key: Key,
    evidence: &Evidence,
    executions: &mut ExecutionCounts,
) -> Option<(field_entries::Cap, i64)> {
    let init = evidence.starts?.max;
    let mut sum_bound = |plan: &field_entries::Cap| {
        let counts = executions.get(program, analysis, plan.each_entry);
        plan.bound(counts)
    };
    if let Some(plan) = field_entries::cap(program, effects, entries, deltas, key, init)
        && let Some(bound) = sum_bound(&plan)
    {
        return Some((plan, bound));
    }
    let inv = &evidence.inv;
    let mut plan = field_entries::counted(program, key, &inv.stores, &inv.bases, init)?;
    if let Some(bound) = sum_bound(&plan) {
        return Some((plan, bound));
    }
    // Why reuse: the reset proof reads only immutable source and effects.
    // Rewalking it on every range-solve confirmation would repeat the
    // same proof. Every changed step/read plan must prove it afresh.
    plan.each_entry = true;
    if !inv.cap.as_ref().is_some_and(|(old, _)| old == &plan) {
        plan = field_entries::reset_counted(plan, program, effects, entries, key)?;
    }
    sum_bound(&plan).map(|bound| (plan, bound))
}
