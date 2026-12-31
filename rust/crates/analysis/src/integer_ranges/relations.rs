//! Linear relations (integer coefficients, a constant) between current integer terms, made
//! from guards and aliases. Every term of a relation had an exact range when it was made, so none rests on a
//! wrapped, fractional or non-finite value; a write to any term drops the relation.
use super::lengths::LONGEST_ARRAY;
use super::*;
use crate::refine::{LeftUndefined, undefined_test};
use lengths::Reference;
use std::cmp::Reverse;
use std::sync::{Arc, OnceLock};
use typeudon_hir::actions::runs_no_code;
use typeudon_hir::flow::{self, Ordering};
use typeudon_hir::write::Operand;

mod access;
mod contracts;
mod upper;
pub(super) use upper::{Component, UpperCache, UpperQuery};
use upper::{RelationIndex, interval};

/// How many proved relations of one kind a state keeps (the seeded field relations are not
/// counted). The query search combines them, so its cost grows with this number.
///
/// Below it every relation is kept. In a fuller table:
/// - a relation that an array position can depend on (`index_sources::Positions`) is kept while
///   fewer such relations than this name each of its terms. The relations of one array so take
///   the place of another's only where both share a term, such as one length for all of them.
///   What is dropped then is reported with a refusal.
/// - of the others this many are kept. A new one first evicts a restated one (`gather`), then one
///   about a finished local. Counters that index nothing so never displace what an access needs.
/// - a restated relation is not kept.
///
/// Loop head hypotheses follow the same rule, with the guesses among them limited to terms that
/// the loop names together.
///
/// Why not one count for the whole state: unrelated counters beside a loop then decided whether
/// its accesses were proved, at any count. Why not every relation: the search follows every
/// relation of a term it meets, and a longer answer key than the cache takes is searched again.
///
/// Why not lower: at 48 a counting sort into buckets and a prefix decoder that compares and
/// subtracts two loop-carried values are refused (both pass at 50), and at 32 a block decoder
/// runs more instructions.
pub(super) const FACTS: usize = 64;
/// How many relations name each term.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Named(HashMap<Term, usize>);
impl Named {
    pub(super) fn note(&mut self, key: &[(Term, i64)]) {
        for (term, _) in key {
            *self.0.entry(term.clone()).or_default() += 1;
        }
    }
    /// Whether `limit` relations or more name one of the terms of `key`.
    pub(super) fn crowded(&self, key: &[(Term, i64)], limit: usize) -> bool {
        key.iter()
            .any(|(term, _)| self.0.get(term).is_some_and(|count| *count >= limit))
    }
}
/// What the limits of a table ask about it.
#[derive(Clone, Debug, Default, PartialEq)]
struct Counts {
    /// The relations about positions that name each term.
    named: Named,
    /// The relations about a local that no array position depends on.
    idle: usize,
}
impl Counts {
    fn note(&mut self, key: &[(Term, i64)], position: bool) {
        if position {
            self.named.note(key);
        } else {
            self.idle += 1;
        }
    }
}
/// The most finished locals that a state remembers while no relation names them.
const FINISHED: usize = 64;
pub(super) const DEPTH: u8 = 2;
pub(super) const WIDTH: usize = 4;
/// The largest coefficient a relation keeps. One past it is dropped, which is always sound, and
/// little is lost: no exact Number is as large.
const COEFFICIENT: i64 = typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Term {
    Value(Reference),
    Length(Reference),
    /// What every element of one array that no other name reaches (`private_arrays`) is at most:
    /// it starts at the fill, only rises, by what a store is above it (`raise_elements`), and a
    /// write the walk cannot follow ends it with the array's hull (`State::drop_hulls`). Elements
    /// that read as `undefined` (a hole, a position past the end) are outside the term.
    Elem(Reference),
    /// The ghost distance a field of the receiver has moved from the value it had where the
    /// function was entered (`field_entries`): a recognised step of the field moves it, a call
    /// moves it by what the callee's summary states, and any other write drops what holds it.
    Moved(Reference),
    /// How far the length of the array a field of the receiver holds is from its length where the
    /// function was entered (`length_effects`): a push or an insertion into the array moves it,
    /// and a call or write that may resize the array drops what holds it.
    Resized(Reference),
    /// The number of contiguous present elements from a covered frontier of an array.
    /// A present store with no gap raises it by one past its frontier-relative index;
    /// losing its coverage or changing a tail's exact extent ends the relation.
    Covered(super::coverage::ArrayId, super::coverage::Frontier),
}
impl Term {
    /// The term that `expr` itself reads, whether or not the walk has a range for it.
    pub(super) fn of(expr: &Expr) -> Option<Self> {
        match &expr.kind {
            ExprKind::Local(_)
            | ExprKind::Get {
                target: FieldTarget::Object { .. },
                ..
            } => Reference::array(expr).map(Term::Value),
            ExprKind::Get {
                target: FieldTarget::ArrayLength | FieldTarget::StringLength,
                ..
            } => Reference::length_operand(expr).map(Term::Length),
            _ => None,
        }
    }
    /// Whether the term is a ghost counter, which no program write moves.
    pub(super) fn ghost(&self) -> bool {
        matches!(self, Self::Moved(_))
    }
    pub(super) fn uses_binding(&self, id: BindingId) -> bool {
        match self {
            Self::Value(reference)
            | Self::Length(reference)
            | Self::Elem(reference)
            | Self::Moved(reference)
            | Self::Resized(reference) => reference.uses_binding(id),
            // Why no binding: it is of the array, whatever local names it.
            Self::Covered(..) => false,
        }
    }
    pub(super) fn touched(&self, effects: &write_effects::Effects) -> bool {
        self.touched_except(effects, &|_| false)
    }
    /// `touched`, for a call that cannot reach the arrays `unreached` names.
    fn touched_except(
        &self,
        effects: &write_effects::Effects,
        unreached: &dyn Fn(&Reference) -> bool,
    ) -> bool {
        match self {
            Self::Length(reference) if unreached(reference) => false,
            // The entry length is an immutable snapshot, not a current array length.
            Self::Length(Reference::Entry(_)) => false,
            // Why not `touches`: a callee writes no local of its caller, and a call it makes
            // that the footprint cannot name (`unknown`) is no exception.
            Self::Value(Reference::Local(_)) => false,
            Self::Value(reference) => effects.touches(reference),
            Self::Length(reference) | Self::Resized(reference) => {
                effects.resizes.may(reference) || effects.touches(reference)
            }
            // Why not an effect: no other name reaches the array, so the walk sees each write of
            // an element, which raises the term or drops it with the hull.
            Self::Elem(_) => false,
            // Why not an effect: a step moves it through `tick`; any other write of the field is
            // dropped by `forget_moved`, which a step of the field does not call.
            Self::Moved(_) => false,
            // Why not an effect: the coverage of the array ends it, and a present store keeps it.
            Self::Covered(..) => false,
        }
    }
}

/// `sum(coefficient * term) + constant`, terms sorted and none with a zero coefficient.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Form {
    terms: Vec<(Term, i64)>,
    constant: i64,
}
impl Clone for Form {
    fn clone(&self) -> Self {
        Self {
            terms: self.terms.clone(),
            constant: self.constant,
        }
    }
    fn clone_from(&mut self, source: &Self) {
        self.terms.clone_from(&source.terms);
        self.constant = source.constant;
    }
}
impl Form {
    /// The sum of `terms`, given in any order and with repeats; none when a merged coefficient
    /// overflows. Why no constructor takes the list as it is: `add` and the upper bound search
    /// rely on each term being held once, in order.
    pub(super) fn of<'t>(terms: impl IntoIterator<Item = &'t (Term, i64)>) -> Option<Self> {
        let mut form = Self::default();
        for (term, coefficient) in terms {
            form.add_term(term, *coefficient)?;
        }
        Some(form)
    }
    /// `left - right`.
    pub(super) fn difference(left: &Term, right: &Term) -> Self {
        let mut form = Self::term(left.clone());
        // Two single terms with coefficient one cannot overflow.
        let _ = form.add(&Self::term(right.clone()), -1);
        form
    }
    pub(super) fn terms(&self) -> &[(Term, i64)] {
        &self.terms
    }
    pub(super) fn addend(&self) -> i64 {
        self.constant
    }
    pub(super) fn term(term: Term) -> Self {
        Self {
            terms: vec![(term, 1)],
            constant: 0,
        }
    }
    pub(super) fn with_constant(mut self, constant: i64) -> Self {
        self.constant = constant;
        self
    }
    /// Restates `sum(key) <= bound` as
    /// `weight * sum(key) + coefficient * (term - entry) <= weight * bound`
    /// at the exact entry value of `term`. The positive weight changes no entry proof.
    /// This constructs a candidate, not a proof about the loop's continuing edges.
    pub(super) fn anchored_entry(
        key: &[(Term, i64)],
        bound: i64,
        term: Term,
        coefficient: i64,
        entry: i64,
        weight: i64,
    ) -> Option<(Self, i64)> {
        if weight <= 0 {
            return None;
        }
        let bound = displaced_bound(bound.checked_mul(weight)?, coefficient, entry)?;
        let mut form = Self::of(key)?.scaled(weight)?;
        form.add(&Self::term(term), coefficient)?;
        Some((form, bound))
    }
    /// Anchors the difference of two weighted terms at their given entry values.
    /// Subtraction is checked after both products: negating the right product or multiplying
    /// by the negated coefficient would reject or accept different i64 extremes.
    pub(super) fn anchored_difference(
        left: (Term, i64, i64),
        right: (Term, i64, i64),
    ) -> Option<(Self, i64)> {
        let (left, weight, start) = left;
        let (right, slope, entry) = right;
        let form = Self::of(&[(left, weight), (right, slope.checked_neg()?)])?;
        let bound =
            checked_linear_bound(weight.checked_mul(start)?, slope, entry, i64::checked_sub)?;
        Some((form, bound))
    }
    fn constant(constant: i64) -> Self {
        Self {
            terms: Vec::new(),
            constant,
        }
    }
    pub(super) fn add(&mut self, other: &Self, sign: i64) -> Option<()> {
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(sign)?)?;
        for (term, coefficient) in &other.terms {
            self.add_term(term, coefficient.checked_mul(sign)?)?;
        }
        Some(())
    }
    /// Adds `delta * term`.
    fn add_term(&mut self, term: &Term, delta: i64) -> Option<()> {
        if delta == 0 {
            return Some(());
        }
        match self.terms.binary_search_by(|(known, _)| known.cmp(term)) {
            Ok(at) => {
                self.terms[at].1 = self.terms[at].1.checked_add(delta).and_then(negatable)?;
                if self.terms[at].1 == 0 {
                    self.terms.remove(at);
                }
            }
            Err(at) => self.terms.insert(at, (term.clone(), negatable(delta)?)),
        }
        Some(())
    }
    /// `factor * self`, in place of the copy.
    pub(super) fn scaled(mut self, factor: i64) -> Option<Self> {
        if factor == 0 {
            return Some(Self::constant(0));
        }
        for (_, coefficient) in &mut self.terms {
            *coefficient = coefficient.checked_mul(factor).and_then(negatable)?;
        }
        self.constant = self.constant.checked_mul(factor)?;
        Some(self)
    }
    pub(super) fn negated(&self) -> Self {
        Self {
            terms: self.terms.iter().map(|(t, c)| (t.clone(), -c)).collect(),
            constant: -self.constant,
        }
    }
}

/// `coefficient`, unless it is the one `i64` that has no negation, no absolute value and no
/// quotient by minus one, which the proofs take of every coefficient.
fn negatable(coefficient: i64) -> Option<i64> {
    (coefficient != i64::MIN).then_some(coefficient)
}

/// The bound after one linear term moves by an exact amount. Keep both the product and the
/// sum checked in i64: a partial overflow cannot manufacture a new relation by cancellation.
pub(super) fn displaced_bound(bound: i64, coefficient: i64, step: i64) -> Option<i64> {
    checked_linear_bound(bound, coefficient, step, i64::checked_add)
}

/// Apply one checked product to a bound in the requested arithmetic order.
fn checked_linear_bound(
    bound: i64,
    coefficient: i64,
    step: i64,
    combine: fn(i64, i64) -> Option<i64>,
) -> Option<i64> {
    combine(bound, coefficient.checked_mul(step)?)
}

/// `bound` of the relation `key` after each of `fields` has moved by an amount between its
/// `least` and `most`: each of its terms over a field moves the bound by the end of that range
/// that keeps the relation true.
fn moved_bound(key: &[(Term, i64)], bound: i64, shifts: &[(Term, i64, i64)]) -> Option<i64> {
    let mut shifted = Some(bound);
    for (term, coefficient) in key {
        for (shifting, least, most) in shifts {
            if term == shifting {
                let step = if *coefficient > 0 { *most } else { *least };
                shifted = shifted.and_then(|bound| displaced_bound(bound, *coefficient, step));
            }
        }
    }
    shifted
}
/// Each entry is `sum(coefficient * term) <= bound`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Facts {
    linear: Arc<LinearFacts>,
    cursors: Vec<Cursor>,
    reads: Vec<Read>,
    predicates: Vec<Predicate>,
    /// The locals that no later statement names: after restated ones, their relations go first
    /// when the table is full.
    finished: Vec<BindingId>,
    /// Which locals of the function no array position is computed from: a full table takes no
    /// relation about them.
    positions: Arc<index_sources::Positions>,
}
#[derive(Clone, Debug, Default)]
struct LinearFacts {
    mutable: HashMap<Key, i64>,
    fixed: Fixed,
    /// The index of the relations as they are now, built by the first proof that needs one.
    index: OnceLock<Arc<RelationIndex>>,
    /// The index of the relations before the latest changes, which the next one starts from.
    prior: Option<Arc<RelationIndex>>,
    /// The counts of the relations as they are now, made by the first limit that asks. Why kept: a
    /// transfer states several relations in a row, and a scan of the table for each makes the work
    /// the product of the two.
    counts: OnceLock<Arc<Counts>>,
    /// The finished locals of which `drop_spent` found none to drop in the relations as they are
    /// now, kept for the same reason.
    unspent: OnceLock<Vec<BindingId>>,
    /// The keys `gather` made. Such a relation repeats what the table said when it was made, so it
    /// uses only places no other relation asks for. Why keys and not a mark on the entry: a write
    /// that keeps the key leaves the mark standing, and a transfer that states the relation anew
    /// passes it on (`repeats`). Why not compared: the mark states
    /// nothing about values. It decides which relations go first and which loop head proposals
    /// start from (`own_iter`), so two equal states can prove different amounts, never wrong ones.
    restated: Arc<HashSet<Key>>,
}
impl PartialEq for LinearFacts {
    fn eq(&self, other: &Self) -> bool {
        self.mutable == other.mutable && self.fixed == other.fixed
    }
}
impl Eq for LinearFacts {}

/// Cursor facts hold on every incoming edge and expire with their operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Cursor {
    /// A saved limit of the written prefix, even if the field later changes.
    Copy { local: BindingId, array: Reference },
    /// A completed indexed store on this receiver, before advancing the field.
    /// This records a single position, never a prefix on its own.
    Written((ShapeId, FieldId), FieldId),
}
/// A local that holds an indexed element read, as the read made it: when the local is not
/// `undefined`, the index is inside the array. Why not a relation: the bound holds only on the
/// branch where the read found an element, and a test of the local decides which branch that is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Read {
    pub(super) local: BindingId,
    pub(super) array: Reference,
    pub(super) index: Form,
}
impl Read {
    fn uses_binding(&self, id: BindingId) -> bool {
        self.local == id
            || self.array.uses_binding(id)
            || self
                .index
                .terms
                .iter()
                .any(|(term, _)| term.uses_binding(id))
    }
    fn touched(&self, effects: &write_effects::Effects) -> bool {
        effects.touches(&self.array)
            || self
                .index
                .terms
                .iter()
                .any(|(term, _)| term.touched(effects))
    }
}
/// A Boolean local that holds the value of a test over numbers, locals, fields and lengths: where
/// the local is tested, the test itself is what holds. Why not a relation: the test may be a
/// disjunction or a negation, which no conjunction of bounds states; the branch of the local
/// replays the test instead. Every term the test reads is listed, so a write to one of them drops
/// the predicate, which is how a flag whose operands moved stops standing for the test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Predicate {
    pub(super) local: BindingId,
    /// The test the local stands for; none for a call result (`Outcome`).
    pub(super) test: Option<ExprId>,
    pub(super) terms: Vec<Term>,
    pub(super) outcome: Option<Outcome>,
}
/// What a call that moved a field of the receiver by a different amount where its result is
/// defined than where it is not has to say about the relations over that field: the relations
/// before the call, and the span of the field's movement for each outcome. The test of the result
/// against `undefined` replaces the one shift that covers both outcomes (`Facts::moved_by`) with
/// the span of the branch. Why it lives with the predicates: a write to any term it lists, or to
/// the local, ends it in the same places.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Outcome {
    field: Reference,
    defined: (i64, i64),
    undefined: (i64, i64),
    before: Vec<(Vec<(Term, i64)>, i64)>,
}
impl Outcome {
    pub(super) fn new(
        field: Reference,
        defined: (i64, i64),
        undefined: (i64, i64),
        before: Vec<(Vec<(Term, i64)>, i64)>,
    ) -> Self {
        Self {
            field,
            defined,
            undefined,
            before,
        }
    }
    fn terms(&self) -> Vec<Term> {
        let mut terms: Vec<Term> = self
            .before
            .iter()
            .flat_map(|(key, _)| key.iter().map(|(term, _)| term.clone()))
            .collect();
        terms.sort();
        terms.dedup();
        terms
    }
}
impl Predicate {
    fn uses_binding(&self, id: BindingId) -> bool {
        self.local == id || self.terms.iter().any(|term| term.uses_binding(id))
    }
    fn touched(&self, effects: &write_effects::Effects) -> bool {
        self.terms.iter().any(|term| {
            term.touched(effects) || matches!(term, Term::Moved(field) if effects.touches(field))
        })
    }
}
impl Cursor {
    fn uses_binding(&self, id: BindingId) -> bool {
        match self {
            Self::Copy { local, array } => *local == id || array.uses_binding(id),
            Self::Written(..) => false,
        }
    }
    fn touched(&self, effects: &write_effects::Effects) -> bool {
        match self {
            Self::Copy { array, .. } => effects.touches(array),
            Self::Written((shape, array), cursor) => {
                let field = |id| Reference::Field(Box::new(Reference::This), *shape, id);
                Term::Value(field(*cursor)).touched(effects)
                    || Term::Length(field(*array)).touched(effects)
            }
        }
    }
}
/// Relations between fields of `this` that every write keeps (`field_relations`): no write or call
/// breaks them, so no effect drops them.
type Fixed = std::sync::Arc<[(Key, i64)]>;
/// Why shared and not owned: a walk copies the whole `State` at every branch, and a vector per
/// relation was the largest part of that copy.
type Key = std::sync::Arc<[(Term, i64)]>;
impl Facts {
    fn linear_mut(&mut self) -> &mut LinearFacts {
        let linear = Arc::make_mut(&mut self.linear);
        if let Some(index) = linear.index.take() {
            linear.prior = Some(index);
        }
        linear.counts.take();
        linear.unspent.take();
        linear
    }
    fn map_mut(&mut self) -> &mut HashMap<Key, i64> {
        &mut self.linear_mut().mutable
    }
    fn retain(&mut self, keep: impl Fn(&Key, &i64) -> bool) {
        if self
            .linear
            .mutable
            .iter()
            .any(|(key, bound)| !keep(key, bound))
        {
            let linear = self.linear_mut();
            // Why the keys go too: the code may state a dropped one again, on its own.
            if !linear.restated.is_empty() {
                let dropped = linear
                    .mutable
                    .iter()
                    .filter(|(key, bound)| !keep(key, bound));
                let dropped: Vec<Key> = dropped.map(|(key, _)| key.clone()).collect();
                let restated = Arc::make_mut(&mut linear.restated);
                for key in &dropped {
                    restated.remove(key);
                }
            }
            linear.mutable.retain(|key, bound| keep(key, bound));
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.linear.mutable.is_empty()
            && self.linear.fixed.is_empty()
            && self.cursors.is_empty()
            && self.reads.is_empty()
            && self.predicates.is_empty()
    }
    pub(super) fn seed(&mut self, facts: Vec<(Form, i64)>) {
        self.linear_mut().fixed = facts
            .into_iter()
            .map(|(form, bound)| (Key::from(form.terms), bound))
            .collect();
    }
    /// Drops the relations of `seed`, which hold between statements and not inside an expression.
    pub(super) fn unseed(&mut self) {
        if !self.linear.fixed.is_empty() {
            self.linear_mut().fixed = Fixed::from(Vec::new());
        }
    }
    pub(super) fn cursors(&self) -> &[Cursor] {
        &self.cursors
    }
    pub(super) fn reads(&self) -> &[Read] {
        &self.reads
    }
    pub(super) fn predicate(&self, local: BindingId) -> Option<&Predicate> {
        self.predicates
            .iter()
            .find(|predicate| predicate.local == local)
    }
    pub(super) fn add_outcome(&mut self, local: BindingId, outcome: Outcome) {
        if outcome.before.is_empty() {
            return;
        }
        let terms = outcome.terms();
        self.add_predicate(Predicate {
            local,
            test: None,
            terms,
            outcome: Some(outcome),
        });
    }
    pub(super) fn add_predicate(&mut self, predicate: Predicate) {
        self.predicates.retain(|old| old.local != predicate.local);
        if self.predicates.len() < 8 {
            self.predicates.push(predicate);
        }
    }
    pub(super) fn add_read(&mut self, read: Read) {
        self.reads.retain(|old| old.local != read.local);
        if self.reads.len() < 8 {
            self.reads.push(read);
        }
    }
    pub(super) fn add_cursor(&mut self, cursor: Cursor) {
        if !self.cursors.contains(&cursor) && self.cursors.len() < 8 {
            self.cursors.push(cursor);
        }
    }
    /// The relations that are not repeats of others (`restated`): what loop head proposals start
    /// from and what takes places in their room.
    pub(super) fn own_iter(&self) -> impl Iterator<Item = (&[(Term, i64)], i64)> {
        self.linear
            .mutable
            .iter()
            .filter(|(key, _)| !self.linear.restated.contains(*key))
            .map(|(key, bound)| (&**key, *bound))
    }
    pub(super) fn iter(&self) -> impl Iterator<Item = (&[(Term, i64)], i64)> {
        self.linear
            .mutable
            .iter()
            .map(|(key, bound)| (&**key, *bound))
    }
    pub(super) fn mentions(&self, term: &Term) -> bool {
        self.iter()
            .any(|(key, _)| key.iter().any(|(held, _)| held == term))
    }
    /// The locals the relations hold at a fixed distance from `local`: each `(other, k)` with
    /// `other == local + k`, through any chain of such pairs.
    pub(super) fn offsets_of(&self, local: BindingId) -> Vec<(BindingId, i64)> {
        let mut found = vec![(local, 0_i64)];
        let mut next = 0;
        while let Some(&(from, distance)) = found.get(next) {
            next += 1;
            // `other - from` is at most `bound` where the key has `other` positive, and at
            // least `-bound` where it has `from` positive.
            let (mut most, mut least) = (Vec::new(), Vec::new());
            for (key, bound) in self.iter() {
                let [
                    (Term::Value(Reference::Local(a)), x),
                    (Term::Value(Reference::Local(b)), y),
                ] = key
                else {
                    continue;
                };
                let (other, sign) = match (*a == from, *b == from) {
                    (true, false) => (*b, *y),
                    (false, true) => (*a, *x),
                    _ => continue,
                };
                if x.checked_add(*y) != Some(0) {
                    continue;
                }
                match sign {
                    1 => most.push((other, bound)),
                    -1 => least.extend(bound.checked_neg().map(|bound| (other, bound))),
                    _ => {}
                }
            }
            for (other, step) in most {
                if least.contains(&(other, step))
                    && !found.iter().any(|(seen, _)| *seen == other)
                    && let Some(total) = distance.checked_add(step)
                {
                    found.push((other, total));
                }
            }
        }
        found.remove(0);
        found
    }
    /// Records `sum(key) <= bound`.
    pub(super) fn at_most(&mut self, key: &[(Term, i64)], bound: i64) {
        self.state_at_most(key, bound, false);
    }
    /// `at_most`; `restated` is that of the relation `sum(key) <= bound` was made from.
    fn state_at_most(&mut self, key: &[(Term, i64)], bound: i64, restated: bool) {
        if let (Some(constant), Some(form)) = (bound.checked_neg(), Form::of(key)) {
            self.state_at_most_zero(&form.with_constant(constant), restated);
        }
    }
    fn restate_at_most(&mut self, key: &[(Term, i64)], bound: i64, restated: bool) {
        if let (Some(constant), Some(form)) = (bound.checked_neg(), Form::of(key)) {
            self.restate(&form.with_constant(constant), restated);
        }
    }
    /// Whether the relation over `key` is a repeat of others (`gather`). A transfer that states
    /// one relation again in another form keeps this of the one it came from.
    fn repeats(&self, key: &[(Term, i64)]) -> bool {
        self.linear.restated.contains(key)
    }
    /// The relations after `local` became its old value plus `delta`, which does not mention it.
    /// A relation over the old value holds over `local - delta`. When that has more terms than
    /// the relation had, the relation is kept over the new value with `delta` replaced by the
    /// end of its interval that keeps it true; `least` and `greatest` are that interval.
    fn shift_local(
        &mut self,
        local: BindingId,
        delta: &Form,
        least: Option<i64>,
        greatest: Option<i64>,
    ) {
        let own = Term::Value(Reference::Local(local));
        self.cursors.retain(|cursor| !cursor.uses_binding(local));
        self.reads.retain(|read| !read.uses_binding(local));
        self.predicates
            .retain(|predicate| !predicate.uses_binding(local));
        // Why a copy: a relation stated again below may take the key of one not yet read.
        let marks = self.linear.restated.clone();
        let mut gained = Vec::new();
        for (key, bound) in std::mem::take(self.map_mut()) {
            let users = key.iter().filter(|(t, _)| t.uses_binding(local)).count();
            let coefficient = key.iter().find(|(t, _)| *t == own).map(|(_, c)| *c);
            match (users, coefficient) {
                (0, _) => {
                    self.map_mut().insert(key, bound);
                }
                (1, Some(coefficient)) => {
                    let width = key.len();
                    let mut form = Form {
                        terms: key.to_vec(),
                        constant: -bound,
                    };
                    if form.add(delta, -coefficient).is_none() {
                        continue;
                    }
                    let restated = marks.contains(&key);
                    if form.terms.len() <= width {
                        self.restate_moved(&key, form, restated, &mut gained);
                    } else if let Some(slack) = if coefficient > 0 { greatest } else { least }
                        && let Some(moved) = displaced_bound(bound, coefficient, slack)
                    {
                        self.restate_at_most(&key, moved, restated);
                    }
                }
                _ => {}
            }
        }
        self.state_gained(gained);
    }
    /// Every relation over the length of `from` stated again over the length of `to`, once `to`
    /// holds the array `from` holds.
    pub(super) fn copy_length(&mut self, from: &Reference, to: &Reference) {
        let (from, to) = (Term::Length(from.clone()), Term::Length(to.clone()));
        for (key, bound) in self.linear.mutable.clone() {
            if !key.iter().any(|(term, _)| *term == from) || key.iter().any(|(term, _)| *term == to)
            {
                continue;
            }
            let mut form = Form::constant(-bound);
            let kept = key.iter().all(|(term, coefficient)| {
                let term = if *term == from { &to } else { term };
                form.add(&Form::term(term.clone()), *coefficient).is_some()
            });
            if kept {
                let restated = self.repeats(&key);
                self.state_at_most_zero(&form, restated);
            }
        }
    }
    /// Records `small <= large`, or `small < large` when `strict`.
    pub(super) fn ordered(&mut self, small: &Form, large: &Form, strict: bool) {
        let mut form = small.clone();
        if form.add(large, -1).is_some() {
            form.constant += i64::from(strict);
            self.at_most_zero(&form);
        }
    }
    /// The relations after a present store raised what `array` is covered to past `index`. Why the
    /// bounds from above go: the term only grew, so the ones from below still hold.
    pub(super) fn cover(
        &mut self,
        array: super::coverage::ArrayId,
        frontier: super::coverage::Frontier,
        index: &Form,
    ) {
        let term = Term::Covered(array, frontier);
        self.retain(|key, _| !key.iter().any(|(held, sign)| *held == term && *sign > 0));
        let mut form = index.clone().with_constant(index.constant + 1);
        if form.add_term(&term, -1).is_some() {
            self.at_most_zero(&form);
        }
    }
    /// Drops the relations over the covered length of each array `held` says no to.
    pub(super) fn retain_covered(
        &mut self,
        held: impl Fn(super::coverage::ArrayId, super::coverage::Frontier) -> bool,
    ) {
        self.retain(|key, _| {
            !key.iter()
                .any(|(term, _)| matches!(term, Term::Covered(array, frontier) if !held(*array, *frontier)))
        });
    }
    /// The relations after the ghost counter `ghost` grew by `step`: one over its old value holds
    /// over `ghost - step`, which moves the bound by the coefficient times the step.
    pub(super) fn tick(&mut self, ghost: &Term, step: i64) {
        if !self
            .linear
            .mutable
            .keys()
            .any(|key| key.iter().any(|(term, _)| term == ghost))
        {
            return;
        }
        for (key, bound) in std::mem::take(self.map_mut()) {
            let Some((_, coefficient)) = key.iter().find(|(term, _)| term == ghost) else {
                self.map_mut().insert(key, bound);
                continue;
            };
            if let Some(bound) = displaced_bound(bound, *coefficient, step) {
                self.map_mut().insert(key, bound);
            }
        }
    }
    /// The relations after a store into `array` of a value at most `by` above what its elements
    /// were at most: one that adds them holds with its bound raised, one that subtracts them
    /// holds as it is, since they only rise.
    pub(super) fn raise_elements(&mut self, array: &Reference, by: i64) {
        if by <= 0 {
            return;
        }
        let element = Term::Elem(array.clone());
        let adds = |key: &[(Term, i64)]| {
            key.iter()
                .find(|(term, coefficient)| *term == element && *coefficient > 0)
                .map(|(_, coefficient)| *coefficient)
        };
        if !self.linear.mutable.keys().any(|key| adds(key).is_some()) {
            return;
        }
        for (key, bound) in std::mem::take(self.map_mut()) {
            let bound = match adds(&key) {
                Some(coefficient) => displaced_bound(bound, coefficient, by),
                None => Some(bound),
            };
            if let Some(bound) = bound {
                self.map_mut().insert(key, bound);
            }
        }
    }
    /// Drops the relations over the elements of an array that `held` does not name.
    pub(super) fn retain_elements(&mut self, held: impl Fn(&Reference) -> bool) {
        let lost = |key: &[(Term, i64)]| {
            key.iter()
                .any(|(term, _)| matches!(term, Term::Elem(array) if !held(array)))
        };
        if self.linear.mutable.keys().any(|key| lost(key)) {
            self.retain(|key, _| !lost(key));
        }
    }
    /// Drops the relations that a construct which stores into `arrays` any number of times may
    /// break: those that add their elements.
    pub(super) fn elements_stored(&mut self, arrays: &HashSet<Reference>) {
        let broken = |key: &[(Term, i64)]| {
            key.iter().any(|(term, coefficient)| {
                *coefficient > 0 && matches!(term, Term::Elem(array) if arrays.contains(array))
            })
        };
        if self.linear.mutable.keys().any(|key| broken(key)) {
            self.retain(|key, _| !broken(key));
        }
    }
    /// The least `k` with `local - elements of an array <= k` held, for each such array.
    pub(super) fn above_elements(&self, local: BindingId) -> Option<(Reference, i64)> {
        let own = Term::Value(Reference::Local(local));
        self.linear
            .mutable
            .iter()
            .filter_map(|(key, bound)| match &key[..] {
                [(first, a), (second, b)] => {
                    [((first, *a), (second, *b)), ((second, *b), (first, *a))]
                        .into_iter()
                        .find_map(|((value, one), (element, minus))| match element {
                            Term::Elem(array) if *value == own && one == 1 && minus == -1 => {
                                Some((array.clone(), *bound))
                            }
                            _ => None,
                        })
                }
                _ => None,
            })
            .min()
    }
    /// The relations over ghost terms alone, which no write of the program moves.
    pub(super) fn ghost_only(&self) -> Vec<(Vec<(Term, i64)>, i64)> {
        self.linear
            .mutable
            .iter()
            .filter(|(key, _)| key.iter().all(|(term, _)| term.ghost()))
            .map(|(key, bound)| (key.to_vec(), *bound))
            .collect()
    }
    pub(super) fn clear(&mut self) {
        if !self.linear.mutable.is_empty() {
            let linear = self.linear_mut();
            linear.mutable.clear();
            linear.restated = Arc::default();
        }
        self.cursors.clear();
        self.finished.clear();
        self.reads.clear();
        self.predicates.clear();
    }
    /// Adds every relation of `other`, keeping the tighter bound of one both state.
    pub(super) fn merge(&mut self, other: &Self) {
        for (key, bound) in other.iter() {
            if let Some(constant) = bound.checked_neg() {
                let form = Form {
                    terms: key.to_vec(),
                    constant,
                };
                self.state_at_most_zero(&form, other.linear.restated.contains(key));
            }
        }
    }
    /// Records `form <= 0`.
    pub(super) fn at_most_zero(&mut self, form: &Form) {
        self.state_at_most_zero(form, false);
    }
    /// `at_most_zero`; `restated` says that the relation repeats others (`gather`).
    fn state_at_most_zero(&mut self, form: &Form, restated: bool) {
        self.place(form, restated, false);
    }
    /// `state_at_most_zero` for what a held relation became after a write, over the terms it had.
    /// Why it asks for no room: the write moves one relation after another through a half-filled
    /// table, and each takes the place it had.
    fn restate(&mut self, form: &Form, restated: bool) {
        self.place(form, restated, true);
    }
    /// `restate` for what the relation over `key` became, unless that needs a place the relation
    /// did not have: it names another term, or it is about positions now and was not. Those wait
    /// in `gained` for `state_gained`.
    fn restate_moved(
        &mut self,
        key: &[(Term, i64)],
        form: Form,
        restated: bool,
        gained: &mut Vec<(bool, Form)>,
    ) {
        let kept = |(term, _): &(Term, i64)| key.iter().any(|(old, _)| old == term);
        if form.terms.iter().all(kept)
            && self.about_positions(&form.terms) == self.about_positions(key)
        {
            self.restate(&form, restated);
        } else {
            gained.push((restated, form));
        }
    }
    /// States what a write left in `gained` once the table holds every other relation: a term that
    /// many relations came to name through the write has no more places than any other. The order
    /// of the relations is that of their terms, so the same ones are kept on every run.
    fn state_gained(&mut self, mut gained: Vec<(bool, Form)>) {
        gained.sort_unstable_by(|(a, left), (b, right)| {
            (a, &left.terms, left.constant).cmp(&(b, &right.terms, right.constant))
        });
        for (restated, form) in gained {
            self.state_at_most_zero(&form, restated);
        }
    }
    fn place(&mut self, form: &Form, restated: bool, moved: bool) {
        let Some(bound) = form.constant.checked_neg() else {
            return;
        };
        if form.terms.is_empty() || form.terms.iter().any(|(_, c)| c.abs() > COEFFICIENT) {
            return;
        }
        // Every term is an exact integer, so `g * sum <= bound` is `sum <= floor(bound / g)`.
        let divisor = form
            .terms
            .iter()
            .fold(0, |divisor, (_, c)| gcd(divisor, c.abs()));
        let key: Key = if divisor > 1 {
            form.terms
                .iter()
                .map(|(t, c)| (t.clone(), c / divisor))
                .collect()
        } else {
            form.terms.as_slice().into()
        };
        let bound = bound.div_euclid(divisor);
        if let Some(old) = self.linear.mutable.get(&key).copied() {
            // Why: what the code states of a held relation makes it no longer a repeat.
            if !restated && self.linear.restated.contains(&key) {
                Arc::make_mut(&mut self.linear_mut().restated).remove(&key);
            }
            if bound < old {
                // The same relations are held, so what is known of them stands.
                let counts = self.linear.counts.clone();
                let unspent = self
                    .unspent()
                    .cloned()
                    .map(OnceLock::from)
                    .unwrap_or_default();
                let linear = self.linear_mut();
                (linear.counts, linear.unspent) = (counts, unspent);
                linear.mutable.insert(key, bound);
            }
        } else {
            let position = self.about_positions(&key);
            if !moved && !restated && self.full() {
                if position {
                    self.drop_spent();
                } else {
                    self.make_room();
                }
            }
            // Why a restated one asks for the whole table: it repeats what others say, and there
            // is one for each relation of a sum's terms.
            let room = if moved {
                true
            } else if restated {
                !self.full()
            } else if position {
                !self.crowded(&key)
            } else {
                self.idle() < FACTS
            };
            if room {
                // Why also remove: a key dropped since it was marked may be stated on its own.
                if restated {
                    Arc::make_mut(&mut self.linear_mut().restated).insert(key.clone());
                } else if self.linear.restated.contains(&key) {
                    Arc::make_mut(&mut self.linear_mut().restated).remove(&key);
                }
                self.insert_counted(key, bound, position);
            } else if !restated && position {
                self.positions.note_dropped();
            }
        }
    }
    /// The relations after `local` became `factor * local` (`factor` at least two) without
    /// wrapping. `sum(a_i t_i) + c local <= b` held over the old value, so
    /// `factor * sum(a_i t_i) + c local' <= factor * b` holds over the new one; a relation that
    /// names `local` through any other term is dropped.
    fn scale_local(&mut self, local: BindingId, factor: i64) {
        let own = Term::Value(Reference::Local(local));
        self.cursors.retain(|cursor| !cursor.uses_binding(local));
        self.reads.retain(|read| !read.uses_binding(local));
        self.predicates
            .retain(|predicate| !predicate.uses_binding(local));
        // Why a copy: a relation stated again below may take the key of one not yet read.
        let marks = self.linear.restated.clone();
        for (key, bound) in std::mem::take(self.map_mut()) {
            let users = key.iter().filter(|(t, _)| t.uses_binding(local)).count();
            if users == 0 {
                self.map_mut().insert(key, bound);
                continue;
            }
            if users != 1 || !key.iter().any(|(t, _)| *t == own) {
                continue;
            }
            let scaled = key
                .iter()
                .map(|(term, c)| {
                    Some((
                        term.clone(),
                        if *term == own {
                            *c
                        } else {
                            c.checked_mul(factor)?
                        },
                    ))
                })
                .collect::<Option<Vec<_>>>();
            if let (Some(terms), Some(bound)) = (scaled, bound.checked_mul(factor)) {
                let restated = marks.contains(&key);
                self.restate_at_most(&terms, bound, restated);
            }
        }
    }
    /// The relations after `local` became its old value plus an amount in `least..=greatest`.
    fn raise_local(&mut self, local: BindingId, least: i64, greatest: i64) {
        self.cursors.retain(|cursor| !cursor.uses_binding(local));
        self.reads.retain(|read| !read.uses_binding(local));
        self.predicates
            .retain(|predicate| !predicate.uses_binding(local));
        let own = Term::Value(Reference::Local(local));
        // Why a copy: a relation stated again below may take the key of one not yet read.
        let marks = self.linear.restated.clone();
        for (key, bound) in std::mem::take(self.map_mut()) {
            let users = key.iter().filter(|(t, _)| t.uses_binding(local)).count();
            if users == 0 {
                self.map_mut().insert(key, bound);
                continue;
            }
            let Some(coefficient) = key.iter().find(|(t, _)| *t == own).map(|(_, c)| *c) else {
                continue;
            };
            let slack = if coefficient > 0 { greatest } else { least };
            if users == 1
                && let Some(moved) = displaced_bound(bound, coefficient, slack)
            {
                let restated = marks.contains(&key);
                self.restate_at_most(&key, moved, restated);
            }
        }
    }
    /// Whether `sum(key) <= bound` is one side of an equality.
    fn exact(&self, key: &[(Term, i64)], bound: i64) -> bool {
        let opposite: Vec<_> = key.iter().map(|(term, c)| (term.clone(), -c)).collect();
        self.linear
            .mutable
            .get(opposite.as_slice())
            .is_some_and(|other| bound.checked_neg() == Some(*other))
    }
    /// When a guard pins a local, restate its relations without it so the join
    /// can keep the same bound as a path that consumed the local in a sum.
    pub(super) fn gather_constant(&mut self, local: BindingId, value: i64) {
        self.gather(
            &Form::constant(value),
            &Form::term(Term::Value(Reference::Local(local))),
        );
    }
    /// Every relation that holds all the terms of `sum`, which `whole` was just made equal to,
    /// stated again with `whole` in their place: after `size <= n - p` and `end = p + size` this
    /// gives `end <= n`, which a later write of `p` or `size` leaves standing. Why not from an
    /// equality: every local earlier set to the same sum holds one, so k such locals would take
    /// k * k places of the table.
    fn gather(&mut self, whole: &Form, sum: &Form) {
        if sum.terms.is_empty() {
            return;
        }
        let mut gathered: Vec<Form> = self
            .iter()
            .flat_map(|(key, bound)| [1, -1].map(|sign| (key, bound, sign)))
            .filter_map(|(key, bound, sign)| {
                let part = |term: &Term, coefficient: i64| {
                    let coefficient = coefficient.checked_mul(sign);
                    key.iter()
                        .any(|(held, c)| held == term && Some(*c) == coefficient)
                };
                if !sum.terms.iter().all(|(term, c)| part(term, *c)) || self.exact(key, bound) {
                    return None;
                }
                // `sign * (whole - sum.constant) + rest <= bound`.
                let mut form = Form {
                    terms: key.to_vec(),
                    constant: bound.checked_neg()?,
                };
                form.add(sum, -sign)?;
                form.add(whole, sign)?;
                Some(form)
            })
            .collect();
        // The table is unordered and may not take all of them, so the order is fixed here.
        gathered.sort_by(|a, b| (&a.terms, a.constant).cmp(&(&b.terms, b.constant)));
        for form in &gathered {
            self.state_at_most_zero(form, true);
        }
    }
    pub(super) fn equal(&mut self, form: &Form) {
        self.at_most_zero(form);
        self.at_most_zero(&form.negated());
    }
    /// These relations with each bound replaced by `raise` of it; a relation without one is
    /// dropped. `raise` must not lower a bound.
    pub(super) fn raised(&self, raise: impl Fn(i64) -> Option<i64>) -> Self {
        Self {
            linear: Arc::new(LinearFacts {
                mutable: self
                    .linear
                    .mutable
                    .iter()
                    .filter_map(|(key, bound)| Some((key.clone(), raise(*bound)?)))
                    .collect(),
                fixed: self.linear.fixed.clone(),
                index: OnceLock::new(),
                prior: None,
                counts: OnceLock::new(),
                unspent: OnceLock::new(),
                restated: self.linear.restated.clone(),
            }),
            ..self.emptied()
        }
    }
    pub(super) fn join(&mut self, other: &Self) {
        self.cursors.retain(|cursor| other.cursors.contains(cursor));
        for local in &other.finished {
            self.note_finished(*local);
        }
        self.reads.retain(|read| other.reads.contains(read));
        self.predicates
            .retain(|predicate| other.predicates.contains(predicate));
        if !Arc::ptr_eq(&self.linear, &other.linear)
            && self.linear.mutable.iter().any(|(key, bound)| {
                other
                    .linear
                    .mutable
                    .get(key)
                    .is_none_or(|other| other > bound)
            })
        {
            self.map_mut()
                .retain(|key, bound| match other.linear.mutable.get(key) {
                    Some(other) => {
                        *bound = (*bound).max(*other);
                        true
                    }
                    None => false,
                });
        }
        // Every key left is held by both; one that either side states on its own stays so.
        if !Arc::ptr_eq(&self.linear, &other.linear)
            && !self.linear.restated.is_subset(&other.linear.restated)
        {
            let linear = self.linear_mut();
            Arc::make_mut(&mut linear.restated).retain(|key| other.linear.restated.contains(key));
        }
    }
    /// The relations over a length that follow from the ones over the local `id` before it goes
    /// out of scope: `id + a <= b` and `c <= id + d` give `c + a <= b + d`. Why a local counter
    /// at or below the length of an array `grows` accepts is the one case taken: a counter that
    /// a test bounds from below then leaves the length itself above that bound. Only a result that
    /// bounds a length from below by at most one other term is kept, because every relation kept
    /// takes room of the few the state holds (`FACTS`). The product of the two sides is capped so
    /// a loop with many relations stays cheap; past the cap the counter is dropped as before.
    pub(super) fn eliminate(&mut self, id: BindingId, grows: impl Fn(&Reference) -> bool) {
        const PAIRS: usize = 64;
        let own = Term::Value(Reference::Local(id));
        let (mut above, mut below) = (Vec::new(), Vec::new());
        for (key, bound) in self.iter() {
            if key
                .iter()
                .any(|(term, _)| *term != own && term.uses_binding(id))
            {
                continue;
            }
            match key.iter().find(|(term, _)| *term == own) {
                Some((_, 1))
                    if key.iter().any(|(term, _)| match term {
                        Term::Length(array) => grows(array),
                        Term::Covered(..) => true,
                        _ => false,
                    }) =>
                {
                    above.push((key.to_vec(), bound));
                }
                Some((_, -1)) => below.push((key.to_vec(), bound)),
                _ => {}
            }
        }
        if above.len().saturating_mul(below.len()) > PAIRS {
            return;
        }
        for (up, up_bound) in &above {
            for (down, down_bound) in &below {
                let mut form = Form {
                    terms: up.clone(),
                    constant: -up_bound,
                };
                let other = Form {
                    terms: down.clone(),
                    constant: -down_bound,
                };
                if form.add(&other, 1).is_some()
                    && form.terms.len() <= 2
                    && form.terms.iter().any(|(term, c)| {
                        matches!(term, Term::Length(_) | Term::Covered(..)) && *c == -1
                    })
                {
                    self.at_most_zero(&form);
                }
            }
        }
    }
    /// The bounds of the lengths that the range of the local `id` gives before it goes out of
    /// scope. For either sign of the length term, subtract the minimum contribution of
    /// the local from the existing upper bound: `+id` contributes its minimum and `-id`
    /// contributes its negated maximum. A weighted length term is divided by its
    /// positive magnitude using the ordinary integer fact normalization (floor).
    /// The counter remains a signed unit term, and no other subject is erased.
    pub(super) fn bound_lengths_by(&mut self, id: BindingId, range: Range) {
        let own = Term::Value(Reference::Local(id));
        let found: Vec<(Term, i64, i64)> = self
            .iter()
            .filter_map(|(key, bound)| match key {
                [
                    (term @ (Term::Length(_) | Term::Covered(..)), of_length),
                    (other, of_local),
                ]
                | [
                    (other, of_local),
                    (term @ (Term::Length(_) | Term::Covered(..)), of_length),
                ] if *other == own && matches!(*of_local, -1 | 1) && *of_length != 0 => {
                    let end = if *of_local == 1 {
                        bound.checked_sub(range.min)?
                    } else {
                        bound.checked_add(range.max)?
                    };
                    Some((term.clone(), *of_length, end))
                }
                _ => None,
            })
            .collect();
        for (term, sign, bound) in found {
            self.at_most(&[(term, sign)], bound);
        }
    }
    /// Restates the relations over the local `id` through the term it equals, before the local goes
    /// out of scope: with `id == other + offset`, `a + id <= b` becomes `a + other <= b - offset`.
    /// Why only a block's end calls it: the equality is dropped when either side is written, so a
    /// local that is read until its scope ends still holds it, and the relations that named the
    /// local (the bound a loop left on a counter, stored to a field) go on bounding the term.
    pub(super) fn substitute_local(&mut self, id: BindingId) {
        let own = Term::Value(Reference::Local(id));
        let held: Vec<(Vec<(Term, i64)>, i64)> = self
            .iter()
            .filter(|(key, _)| key.iter().any(|(term, _)| *term == own))
            .map(|(key, bound)| (key.to_vec(), bound))
            .collect();
        let equal = held.iter().find_map(|(key, bound)| match key.as_slice() {
            [(first, a), (second, b)] if a.abs() == 1 && *b == -*a => {
                let (other, sign) = if *first == own {
                    (second, *a)
                } else if *second == own {
                    (first, *b)
                } else {
                    return None;
                };
                // `sign * (id - other) <= bound`; the other direction must hold with the same
                // bound for the two to be one equality.
                let offset = bound.checked_mul(sign)?;
                let back = [(other.clone(), sign), (own.clone(), -sign)];
                let reverse = held.iter().find(|(held, _)| {
                    held.len() == 2 && back.iter().all(|term| held.contains(term))
                })?;
                (reverse.1.checked_mul(sign)? == offset.checked_neg()? && !other.uses_binding(id))
                    .then(|| (other.clone(), offset))
            }
            _ => None,
        });
        let Some((other, offset)) = equal else {
            return;
        };
        for (key, bound) in held {
            let Some((_, coefficient)) = key.iter().find(|(term, _)| *term == own) else {
                continue;
            };
            if key
                .iter()
                .any(|(term, _)| *term != own && term.uses_binding(id))
            {
                continue;
            }
            let rest: Vec<_> = key
                .iter()
                .filter(|(term, _)| *term != own)
                .cloned()
                .collect();
            let Some(mut form) = Form::of(&rest) else {
                continue;
            };
            let Some(constant) = coefficient
                .checked_mul(offset)
                .and_then(|moved| moved.checked_sub(bound))
            else {
                continue;
            };
            form.constant = constant;
            if form.add(&Form::term(other.clone()), *coefficient).is_some() {
                self.at_most_zero(&form);
            }
        }
    }
    /// Remembers a local that no later statement names. Why not drop its relations now: a relation
    /// through such a local (`wanted = used + more`) still proves what follows from it. Why
    /// remember it: the lowered loop of each array callback leaves relations between its own
    /// counters and every array length, and a full table refuses the guard relation that a later
    /// loop needs.
    pub(super) fn finish(&mut self, id: BindingId) {
        self.note_finished(id);
    }
    fn note_finished(&mut self, id: BindingId) {
        // Why not before: most finished locals leave the table on their own.
        if self.finished.len() >= FINISHED {
            let relations = &self.linear.mutable;
            self.finished.retain(|local| {
                let mut terms = relations.keys().flat_map(|key| key.iter());
                terms.any(|(term, _)| term.uses_binding(*local))
            });
        }
        if !self.finished.contains(&id) {
            self.finished.push(id);
        }
    }
    /// No relation, for the same function.
    pub(super) fn emptied(&self) -> Self {
        Self {
            positions: self.positions.clone(),
            ..Self::default()
        }
    }
    pub(super) fn set_positions(&mut self, positions: &Arc<index_sources::Positions>) {
        if !Arc::ptr_eq(&self.positions, positions) {
            self.positions.clone_from(positions);
            self.linear_mut();
        }
    }
    /// Whether every term of `key` may be part of what an array position is computed from.
    pub(super) fn about_positions(&self, key: &[(Term, i64)]) -> bool {
        key.iter().all(|(term, _)| {
            !matches!(term, Term::Value(Reference::Local(id)) if self.positions.is_idle(*id))
        })
    }
    pub(super) fn full(&self) -> bool {
        self.linear.mutable.len() >= FACTS
    }
    fn counts(&self) -> &Arc<Counts> {
        self.linear.counts.get_or_init(|| {
            let mut counts = Counts::default();
            for key in self.linear.mutable.keys() {
                counts.note(key, self.about_positions(key));
            }
            Arc::new(counts)
        })
    }
    /// Adds a relation that the table does not hold; the counts follow without a scan. Only a
    /// relation over a finished local can be one that `drop_spent` drops.
    fn insert_counted(&mut self, key: Key, bound: i64, position: bool) {
        let counts = self.linear.counts.get().cloned();
        let unspent = self.unspent().filter(|finished| {
            let mut pairs = key
                .iter()
                .flat_map(|(term, _)| finished.iter().map(move |id| (term, id)));
            !pairs.any(|(term, id)| term.uses_binding(*id))
        });
        let unspent = unspent.cloned().map(OnceLock::from).unwrap_or_default();
        let linear = self.linear_mut();
        linear.unspent = unspent;
        if let Some(mut counts) = counts {
            Arc::make_mut(&mut counts).note(&key, position);
            linear.counts = OnceLock::from(counts);
        }
        linear.mutable.insert(key, bound);
    }
    /// The finished locals, when it is known that `drop_spent` finds none of them to drop. A list
    /// made before another local finished answers for less, and gives way to the next one.
    fn unspent(&self) -> Option<&Vec<BindingId>> {
        let known = self.linear.unspent.get();
        known.filter(|finished| **finished == self.finished)
    }
    /// How many relations are about a local that no array position depends on.
    fn idle(&self) -> usize {
        self.counts().idle
    }
    /// Whether a term of `key` is already named by `FACTS` relations about positions. Why not the
    /// others: they have places of their own, and a counter compared with many of them has not
    /// used up its places for the arrays it indexes.
    fn crowded(&self, key: &[(Term, i64)]) -> bool {
        // Why first: a term cannot be named by more relations than there are.
        self.full() && self.counts().named.crowded(key, FACTS)
    }
    /// Drops the relations that lead only to a finished local: one bounded from one side only is the
    /// end of every chain of relations it is in. What its own range said of the other term goes
    /// with them, which a full table accepts. Why not every relation over
    /// finished locals, as `make_room` does for a relation that has no other place: `length <= size`
    /// and `size <= at` still join two live terms after the last statement that names `size`.
    fn drop_spent(&mut self) {
        while !self.finished.is_empty() && self.unspent().is_none() {
            let mut sides: HashMap<&Term, (bool, bool)> = HashMap::default();
            for (term, coefficient) in self.linear.mutable.keys().flat_map(|key| key.iter()) {
                let (above, below) = sides.entry(term).or_default();
                *above |= *coefficient > 0;
                *below |= *coefficient < 0;
            }
            let ends: HashSet<Term> = sides
                .into_iter()
                .filter(|(term, (above, below))| {
                    !(*above && *below) && self.finished.iter().any(|id| term.uses_binding(*id))
                })
                .map(|(term, _)| term.clone())
                .collect();
            if ends.is_empty() {
                // It fails while an older list is held, which the next change removes.
                let _ = self.linear.unspent.set(self.finished.clone());
                break;
            }
            self.map_mut()
                .retain(|key, _| !key.iter().any(|(term, _)| ends.contains(term)));
        }
    }
    /// Makes room for one relation by dropping a restated one, else one over a finished local.
    /// Of those, the one with the fewest terms over anything else goes first, then the one with
    /// the most over finished locals: a later query asks about live terms, so that relation is the
    /// farthest from any of them. Why one and not all: the rank ends in the order of the keys, so
    /// the same relations go on every run.
    fn make_room(&mut self) {
        if self.idle() < FACTS {
            return;
        }
        let restated = self
            .linear
            .restated
            .iter()
            .filter(|key| self.linear.mutable.contains_key(*key) && !self.about_positions(key))
            .min();
        let victim = restated.or_else(|| {
            self.linear
                .mutable
                .keys()
                .filter(|key| !self.about_positions(key))
                .filter_map(|key| {
                    let finished = key
                        .iter()
                        .filter(|(term, _)| self.finished.iter().any(|id| term.uses_binding(*id)))
                        .count();
                    (finished > 0).then_some((key.len() - finished, Reverse(finished), key))
                })
                .min()
                .map(|(_, _, key)| key)
        });
        if let Some(victim) = victim.cloned() {
            self.map_mut().remove(&victim);
        }
    }
    /// Exact length substitutions available at this point. Each equality contributes
    /// both directions, since its two inequalities have opposite signs.
    fn equal_lengths(&self) -> impl Iterator<Item = (&Term, &Term)> {
        self.iter().filter_map(|(key, bound)| {
            let [(a @ Term::Length(_), x), (b @ Term::Length(_), y)] = key else {
                return None;
            };
            if bound != 0 || x.abs() != 1 || *y != -*x || !self.exact(key, bound) {
                return None;
            }
            Some(if *x > 0 { (a, b) } else { (b, a) })
        })
    }

    /// Restates every relation over a current parameter length that still equals its immutable
    /// entry length with that entry length before an operation may drop the equality. The
    /// snapshot was true when it was stated, so it remains valid after the binding or array is
    /// changed; relations involving another term that the operation changes are still dropped by
    /// that operation.
    fn project_entry_lengths(&mut self) {
        if !self.iter().any(|(key, _)| {
            key.iter()
                .any(|(term, _)| matches!(term, Term::Length(Reference::Entry(_))))
        }) {
            return;
        }
        let facts: Vec<(Vec<(Term, i64)>, i64)> = self
            .iter()
            .map(|(key, bound)| (key.to_vec(), bound))
            .collect();
        let equalities: Vec<_> = self
            .equal_lengths()
            .filter(|(local, entry)| {
                matches!(local, Term::Length(Reference::Local(_)))
                    && matches!(entry, Term::Length(Reference::Entry(_)))
            })
            .map(|(local, entry)| (local.clone(), entry.clone()))
            .collect();
        for (local, entry) in equalities {
            let projected: Vec<(Vec<(Term, i64)>, i64)> = facts
                .iter()
                .filter(|(key, _)| key.iter().any(|(term, _)| *term == local))
                .map(|(key, bound)| {
                    let terms = key
                        .iter()
                        .map(|(term, coefficient)| {
                            if *term == local {
                                (entry.clone(), *coefficient)
                            } else {
                                (term.clone(), *coefficient)
                            }
                        })
                        .collect::<Vec<_>>();
                    (terms, *bound)
                })
                .collect();
            for (terms, bound) in projected {
                let Some(mut form) = Form::of(terms.iter()) else {
                    continue;
                };
                if form.terms().is_empty() || bound == i64::MIN {
                    continue;
                }
                form.constant = form.constant.saturating_sub(bound);
                self.state_at_most_zero(&form, false);
            }
        }
    }
    pub(super) fn binding(&mut self, id: BindingId) {
        self.project_entry_lengths();
        self.cursors.retain(|cursor| !cursor.uses_binding(id));
        self.finished.retain(|local| *local != id);
        self.reads.retain(|read| !read.uses_binding(id));
        self.predicates
            .retain(|predicate| !predicate.uses_binding(id));
        self.retain(|key, _| !key.iter().any(|(term, _)| term.uses_binding(id)));
    }
    /// The relations after an array may have grown: those over a length go, except the length of
    /// an array `read_only` proves no call changes.
    pub(super) fn resized(&mut self, read_only: &dyn Fn(&Reference) -> bool) {
        self.cursors.clear();
        self.reads.clear();
        self.predicates.clear();
        self.project_entry_lengths();
        self.retain(|key, _| {
            !key.iter().any(|(term, _)| match term {
                Term::Length(Reference::Entry(_)) => false,
                Term::Length(reference) | Term::Resized(reference) => !read_only(reference),
                _ => false,
            })
        });
    }
    /// The relations after some array was shortened: those over a length go, except a lower bound
    /// of the length of an array that no code of the program shortens or that `read_only` names.
    pub(super) fn shortened(
        &mut self,
        extents: &array_extents::Analysis,
        read_only: &dyn Fn(&Reference) -> bool,
    ) {
        self.project_entry_lengths();
        self.cursors.clear();
        self.reads.clear();
        self.predicates.clear();
        self.retain(|key, _| {
            key.iter().all(|(term, coefficient)| match term {
                Term::Length(Reference::Entry(_)) => true,
                Term::Length(reference) => {
                    read_only(reference) || (*coefficient < 0 && stable(reference, extents))
                }
                Term::Elem(..) | Term::Resized(_) => false,
                _ => true,
            })
        });
    }
    /// The relations after `count` elements were inserted into `array` at a position the walk
    /// does not name, without removing any: as `grown`, and what depends on which element is
    /// where goes, because an insertion in the middle moves the elements behind it.
    pub(super) fn inserted(
        &mut self,
        array: &Reference,
        count: i64,
        distinct: impl Fn(&Reference) -> bool,
    ) {
        self.project_entry_lengths();
        self.retain(|key, _| !key.iter().any(|(term, _)| matches!(term, Term::Elem(_))));
        self.grown(array, count, distinct);
    }
    /// The relations after `count` elements were pushed to `array`: a relation over its length
    /// and nothing else holds over the new length with its bound moved by the count. A relation
    /// over another length goes unless `distinct` says that array cannot be the one pushed to,
    /// which it may be under another name.
    pub(super) fn grown(
        &mut self,
        array: &Reference,
        count: i64,
        distinct: impl Fn(&Reference) -> bool,
    ) {
        self.project_entry_lengths();
        self.cursors.clear();
        self.reads.clear();
        self.predicates.clear();
        let length = Term::Length(array.clone());
        let resized = Term::Resized(array.clone());
        for (key, bound) in std::mem::take(self.map_mut()) {
            if !key
                .iter()
                .any(|(term, _)| matches!(term, Term::Length(_) | Term::Resized(_)))
            {
                self.map_mut().insert(key, bound);
                continue;
            }
            // Why a negative coefficient stays: growth only raises a length, so a relation that
            // bounds a sum from above holds on with that length larger.
            if key.iter().any(|(term, coefficient)| {
                !matches!(term, Term::Length(Reference::Entry(_)))
                    && matches!(term, Term::Length(other) | Term::Resized(other)
                        if *other != *array && !distinct(other))
                    && *coefficient > 0
            }) {
                continue;
            }
            // Why both: the distance from the entry length moves with the length itself.
            let coefficient = key
                .iter()
                .filter(|(term, _)| *term == length || *term == resized)
                .fold(0i64, |sum, (_, coefficient)| {
                    sum.saturating_add(*coefficient)
                });
            if let Some(bound) = displaced_bound(bound, coefficient, count) {
                self.map_mut().insert(key, bound);
            }
        }
        // The pushed elements are there whatever the length was before.
        self.at_most(&[(length, -1)], -count);
    }
    pub(super) fn effect(
        &mut self,
        effects: &write_effects::Effects,
        extents: &array_extents::Analysis,
    ) {
        self.effect_except(effects, extents, &|_| false);
    }
    /// `effect` of a call that cannot reach the arrays `unreached` names: their lengths stay.
    pub(super) fn effect_except(
        &mut self,
        effects: &write_effects::Effects,
        extents: &array_extents::Analysis,
        unreached: &dyn Fn(&Reference) -> bool,
    ) {
        self.project_entry_lengths();
        self.forget_moved(effects);
        self.cursors.retain(|cursor| !cursor.touched(effects));
        self.reads.retain(|read| {
            !read.touched(effects)
                && length_minimum_survives(&read.array, effects, extents, unreached)
        });
        self.predicates
            .retain(|predicate| !predicate.touched(effects));
        // Why a negative coefficient: the relation bounds the sum from above, so a term that only
        // grows and is subtracted can only lower the sum.
        self.retain(|key, _| {
            key.iter().all(|(term, coefficient)| match term {
                Term::Length(reference) if *coefficient < 0 => {
                    length_minimum_survives(reference, effects, extents, unreached)
                }
                _ => {
                    !term.touched_except(effects, unreached)
                        || (*coefficient < 0
                            && matches!(term, Term::Value(reference) if effects.grows(reference)))
                }
            })
        });
    }
    /// Drops the relations over the distance of a field that `effects` may write.
    pub(super) fn forget_moved(&mut self, effects: &write_effects::Effects) {
        self.retain(|key, _| {
            !key.iter()
                .any(|(term, _)| matches!(term, Term::Moved(field) if effects.touches(field)))
        });
    }
    /// The relations after a call that moved `field` of the receiver by an amount between `least`
    /// and `most` and wrote nothing else that `effects` does not name: a relation whose only
    /// terms the call touches are the field and its distance holds with each bound moved by the
    /// end of that range that keeps it true. Every other relation the call may break is dropped
    /// as by `effect_except`.
    pub(super) fn moved_by(
        &mut self,
        shifts: &[(Term, i64, i64)],
        effects: &write_effects::Effects,
        extents: &array_extents::Analysis,
        unreached: &dyn Fn(&Reference) -> bool,
    ) -> Vec<(Vec<(Term, i64)>, i64)> {
        let ours_of = |term: &Term| shifts.iter().any(|(shifting, ..)| term == shifting);
        let mut kept = Vec::new();
        let mut before = Vec::new();
        for (key, bound) in self.iter() {
            let bound_before = bound;
            let ours = key.iter().any(|(term, _)| ours_of(term));
            let others_untouched = key.iter().all(|(term, _)| {
                ours_of(term)
                    || !(term.touched_except(effects, unreached)
                        || matches!(term, Term::Moved(other) if effects.touches(other)))
            });
            if !ours || !others_untouched {
                continue;
            }
            if let Some(bound) = moved_bound(key, bound, shifts) {
                kept.push((key.to_vec(), bound, self.repeats(key)));
                before.push((key.to_vec(), bound_before));
            }
        }
        self.effect_except(effects, extents, unreached);
        for (key, bound, restated) in kept {
            self.state_at_most(&key, bound, restated);
        }
        before
    }
    /// The relations of the outcome of `local` for one branch of its test against `undefined`.
    pub(super) fn apply_outcome(&mut self, local: BindingId, defined: bool) {
        let Some(outcome) = self
            .predicates
            .iter()
            .find_map(|predicate| {
                predicate
                    .outcome
                    .as_ref()
                    .filter(|_| predicate.local == local)
            })
            .cloned()
        else {
            return;
        };
        let (least, most) = if defined {
            outcome.defined
        } else {
            outcome.undefined
        };
        for (key, bound) in &outcome.before {
            if let Some(bound) = moved_bound(
                key,
                *bound,
                &[
                    (Term::Value(outcome.field.clone()), least, most),
                    (Term::Moved(outcome.field.clone()), least, most),
                ],
            ) {
                let restated = self.repeats(key);
                self.state_at_most(key, bound, restated);
            }
        }
    }
    /// `term` now holds its old value plus `delta`, so a relation over the old value holds over
    /// `term - delta`. A relation about another term the write may have changed is dropped.
    fn shift(&mut self, term: &Term, delta: &Form, written: &write_effects::Effects) {
        self.cursors.retain(|cursor| !cursor.touched(written));
        self.reads.retain(|read| !read.touched(written));
        self.predicates
            .retain(|predicate| !predicate.touched(written));
        // Why a copy: a relation stated again below may take the key of one not yet read.
        let marks = self.linear.restated.clone();
        let mut gained = Vec::new();
        for (key, bound) in std::mem::take(self.map_mut()) {
            let touched = key.iter().filter(|(t, _)| t.touched(written)).count();
            let coefficient = key.iter().find(|(t, _)| t == term).map(|(_, c)| *c);
            match (touched, coefficient) {
                (0, _) => {
                    self.map_mut().insert(key, bound);
                }
                (1, Some(coefficient)) => {
                    let mut form = Form {
                        terms: key.to_vec(),
                        constant: -bound,
                    };
                    if form.add(delta, -coefficient).is_some() {
                        let restated = marks.contains(&key);
                        self.restate_moved(&key, form, restated, &mut gained);
                    }
                }
                _ => {}
            }
        }
        self.state_gained(gained);
    }
}

/// The object a call on `receiver` runs on, when the caller can name it: its own `this`, or a
/// local.
fn receiver_root(receiver: Option<&Expr>) -> Option<Reference> {
    match receiver.map(|receiver| &receiver.kind) {
        None | Some(ExprKind::This) => Some(Reference::This),
        Some(ExprKind::Local(id)) => Some(Reference::Local(*id)),
        _ => None,
    }
}
fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// Whether no code of the program shortens the array `reference` names.
fn stable(reference: &Reference, extents: &array_extents::Analysis) -> bool {
    match reference {
        Reference::Local(id) => extents.stable_array(*id),
        Reference::Field(_, shape, field) => extents.stable_field(*shape, *field),
        Reference::Entry(_) => true,
        _ => false,
    }
}
/// Whether a lower bound of the length survives an effect. The index of a stored read
/// gives this same lower bound only if the read is later found to be defined, so that
/// pending proof has to survive by the same decision.
fn length_minimum_survives(
    reference: &Reference,
    effects: &write_effects::Effects,
    extents: &array_extents::Analysis,
    unreached: &dyn Fn(&Reference) -> bool,
) -> bool {
    if !Term::Length(reference.clone()).touched_except(effects, unreached) {
        return true;
    }
    // Why `unknown` leaves a stable local: no call writes the local, and no code
    // shortens the array it holds. An object field must also still name the same array.
    match reference {
        Reference::Entry(_) => true,
        Reference::Local(id) if extents.stable_array(*id) => true,
        Reference::Field(root, shape, field) if extents.stable_field(*shape, *field) => {
            !effects.touches(root) && !effects.objects.contains(&(*shape, *field))
        }
        _ => !(effects.shrinks && effects.resizes.may(reference)) && !effects.touches(reference),
    }
}
/// Whether the call shortens its receiver and changes nothing else the walk tracks.
fn shortens_receiver_only(call: &HostCall) -> bool {
    use crate::host_effects::{Length, Reach, host_effect};
    let effect = host_effect(call);
    matches!(effect.length, Length::RemovesOne | Length::Shrinks)
        && matches!(effect.reach, Reach::Contained)
        && !effect.runs_project_code
}
fn invalidate(
    expr: &Expr,
    state: &mut State,
    effects: &write_effects::Analysis,
    extents: &array_extents::Analysis,
    unreached: &HashSet<BindingId>,
    read_only: &HashSet<BindingId>,
) {
    let read_only_reference =
        |reference: &Reference| matches!(reference, Reference::Local(id) if read_only.contains(id));
    match &expr.kind {
        ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => {
            state.relations.effect_except(
                &effects.written_by(target),
                extents,
                &read_only_reference,
            );
        }
        ExprKind::Call {
            target: CallTarget::Project { .. },
            ..
        } => {
            let footprint = effects.node(expr);
            // Why a read-only array parameter keeps its length: no call changes that array through
            // the parameter or a name it is passed on under
            // (`array_arguments::read_only_parameters`).
            state
                .relations
                .effect_except(&footprint, extents, &|reference| {
                    matches!(
                        reference,
                        Reference::Local(id)
                            if unreached.contains(id) || read_only.contains(id)
                    )
                });
        }
        // Why a constructor like a call, less the fields it assigns on the object it makes: its
        // body is a function with a footprint, and that object is nothing a relation names.
        ExprKind::New { target, .. } if effects.constructed(target).is_some() => {
            let footprint = effects.node(expr);
            state
                .relations
                .effect_except(&footprint, extents, &|reference| {
                    matches!(reference, Reference::Local(id) if unreached.contains(id) || read_only.contains(id))
                });
        }
        ExprKind::Call {
            target: CallTarget::Host(call),
            ..
        } if write_effects::inert(call)
            && !crate::host_effects::host_effect(call).writes_elements => {}
        // Why only the lengths: a pop or shift writes no local or field, and the array it
        // shortens is no array that nothing shortens.
        ExprKind::Call {
            target: CallTarget::Host(call),
            ..
        } if shortens_receiver_only(call) => {
            state.relations.shortened(extents, &read_only_reference)
        }
        // Why only the lengths: a relation over Number locals and fields cannot be changed by
        // appending to an array, which a `push` of every move generator does between them.
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayPush | HostCall::ArrayPushHole),
            ..
        } => state.relations.resized(&read_only_reference),
        // A relation over what the node may change goes. A footprint names no local, so a node
        // that changes nothing else ends none here.
        _ => {
            let footprint = effects.node(expr);
            if footprint.writes_storage() {
                state
                    .relations
                    .effect_except(&footprint, extents, &read_only_reference);
            }
        }
    }
}

impl Walk<'_> {
    /// Whether evaluating `value` writes no local the path of `reference` runs through and no
    /// field or element it reaches, so the name still holds the array it held before.
    pub(super) fn leaves_name(&self, reference: &Reference, value: &Expr) -> bool {
        // Why a fixed array needs only the syntax: its binding is immutable and no call resizes
        // it, so only a push or a store on its own name inside `value` changes what it names.
        if matches!(reference, Reference::Local(id) if self.carriers.fixed_arrays.contains(id)) {
            struct Names<'r>(&'r Reference, bool);
            impl Visit for Names<'_> {
                fn expr(&mut self, expr: &Expr) {
                    self.1 |= lengths::resized(crate::effects::named_change(expr)).as_ref()
                        == Some(self.0);
                    visit::walk_expr(self, expr);
                }
            }
            let mut names = Names(reference, false);
            names.expr(value);
            return !names.1;
        }
        let mut writes = Writes::default();
        writes.expr(value);
        let effects = self
            .carriers
            .write_effects
            .of(|collector| collector.expr(value));
        // Why no resize: `a.push(a.pop())` leaves the length where it was, which a count of the
        // pushed elements would call a rise.
        !effects.touches(reference)
            && !effects.unknown
            && !effects.resizes.any()
            && !effects.shrinks
            && !writes.0.iter().any(|id| reference.uses_binding(*id))
    }
    /// Whether `reference` is a local array that no other name can reach.
    pub(super) fn private_array(&self, reference: &Reference) -> bool {
        matches!(reference, Reference::Local(id) if self.carriers.private_arrays.contains(id))
    }
    /// What the array `reference` holds at most after the `push` call: the sum of the pushes of
    /// the loops around it is what the relations of the state bound (`length_peaks`).
    fn record_push(&mut self, call: &Expr, reference: &Reference, count: usize, state: &mut State) {
        // Why the interval is set aside: it describes the length before the push, and the range of
        // the term would answer with it. The relations were moved by `grown` already.
        let before = state.lengths().get(reference).copied();
        state.lengths_mut().retain(|other, _| other != reference);
        let by_relations = self.upper(&Form::term(Term::Length(reference.clone())), state, DEPTH);
        let by_interval = before.map(|before| i128::from(before.max).saturating_add(count as i128));
        let most = match (by_relations, by_interval) {
            (Some(left), Some(right)) => Some(left.min(right)),
            (left, right) => left.or(right),
        };
        let range = most
            .and_then(|most| i64::try_from(most).ok())
            .and_then(|most| Range::new(0, i128::from(most)));
        self.analysis.pushes.record(call.id, range);
    }
    /// Drops the relations `expr` may break. A `+=` or `-=` of a field by a linear amount that the
    /// walk proved exact keeps them, restated over the field's new value; `value` is the range
    /// of the result of `expr`.
    pub(super) fn invalidate_relations(
        &mut self,
        expr: &Expr,
        value: Option<Range>,
        state: &mut State,
    ) {
        let stored = stored_range(expr, value);
        let following = !self.return_facts.deltas.is_empty();
        if following {
            self.note_field_calls(expr, state);
        }
        let step = self.shift_relations(expr, stored, state);
        self.relate_linked_lengths(expr, state);
        if following {
            self.note_field_store(expr, stored, state, step);
        }
    }
    /// After a call of a method on a named receiver: the lengths of the array fields the callee
    /// leaves against the arrays passed as its parameters, as its summary states them. Why only a
    /// local argument that no argument writes: the callee saw the array that local names, and a
    /// write inside the arguments would make the local another one at the call.
    fn relate_linked_lengths(&self, expr: &Expr, state: &mut State) {
        let ExprKind::Call {
            target: CallTarget::Project { function, kind, .. },
            receiver,
            arguments,
        } = &expr.kind
        else {
            return;
        };
        if !matches!(
            kind,
            CallableKind::ObjectMethod | CallableKind::InstanceMethod
        ) || !state.live
            || self.is_async(*function)
            || self.carriers.write_effects.recursive(*function)
        {
            return;
        }
        let root = match receiver.as_deref() {
            None => Reference::This,
            Some(Expr {
                kind: ExprKind::This,
                ..
            }) => Reference::This,
            Some(Expr {
                kind: ExprKind::Local(id),
                ..
            }) => Reference::Local(*id),
            Some(_) => return,
        };
        let Some(summary) = self.observed.summary(function) else {
            return;
        };
        let mut writes = Writes::default();
        arguments.iter().for_each(|argument| writes.expr(argument));
        if summary.length_links().is_empty() || !writes.0.is_empty() {
            return;
        }
        for link in summary.length_links() {
            let Some(ExprKind::Local(array)) =
                arguments.get(link.parameter).map(|argument| &argument.kind)
            else {
                continue;
            };
            if root == Reference::Local(*array) {
                continue;
            }
            let field = Form::term(Term::Length(Reference::Field(
                Box::new(root.clone()),
                link.field.0,
                link.field.1,
            )));
            let parameter = Form::term(Term::Length(Reference::Local(*array)));
            let mut difference = field.clone();
            if difference.add(&parameter, -1).is_none() {
                continue;
            }
            if let Some(most) = link.most {
                let mut form = difference.clone();
                form.constant = form.constant.saturating_sub(most);
                state.relations.at_most_zero(&form);
            }
            if let Some(least) = link.least {
                let mut form = difference.negated();
                form.constant = form.constant.saturating_add(least);
                state.relations.at_most_zero(&form);
            }
        }
    }
    /// The entry-value hypothesis of each field this function moves, at a call: the callee's need
    /// is met by what the caller knows of the field, or becomes the caller's own need; a call
    /// that may write the field where no distance follows it ends the proofs that rest on one.
    fn note_field_calls(&mut self, expr: &Expr, state: &State) {
        let (function, receiver, kind) = match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Host(call),
                ..
            } => {
                if !(crate::effects::runs_no_project_code(call) || write_effects::inert(call)) {
                    for delta in &mut self.return_facts.deltas {
                        delta.lose();
                    }
                }
                return;
            }
            ExprKind::Call {
                target: CallTarget::Project { function, kind, .. },
                receiver,
                ..
            } => (*function, receiver.as_deref(), Some(*kind)),
            ExprKind::New { target, .. } => match self.carriers.write_effects.constructed(target) {
                Some(function) => (function, None, None),
                None => return,
            },
            _ => return,
        };
        let footprint = self.carriers.write_effects.get(function);
        let this_call = matches!(
            kind,
            Some(CallableKind::ObjectMethod | CallableKind::InstanceMethod)
        ) && receiver
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
            && !self.is_async(function)
            && !self.carriers.write_effects.recursive(function);
        let callee = this_call
            .then(|| self.observed.summary(&function))
            .flatten();
        for index in 0..self.return_facts.deltas.len() {
            let key = self.return_facts.deltas[index].field;
            let moved_callee = callee
                .and_then(|summary| {
                    summary
                        .field_entries()
                        .iter()
                        .find(|delta| delta.field == key)
                })
                .cloned();
            let Some(callee) = moved_callee else {
                // Why the footprint decides: a function that only steps the field up cannot take
                // it below what the walk knows, but no distance follows its rise.
                let delta = &mut self.return_facts.deltas[index];
                match footprint {
                    Some(footprint) if !footprint.unknown && !footprint.lowered.contains(&key) => {
                        if footprint.objects.contains(&key) {
                            delta.rise(None);
                        }
                    }
                    _ => delta.lose(),
                }
                continue;
            };
            let reference = Reference::Field(Box::new(Reference::This), key.0, key.1);
            let moved = Term::Moved(reference.clone());
            let before = self.moved_bounds(&moved, state);
            let floor = state
                .fields()
                .get(&reference)
                .map_or(0, |range| range.min.max(0));
            let delta = &mut self.return_facts.deltas[index];
            delta.literals = delta.literals.max(callee.literals);
            delta.rise(
                before
                    .1
                    .zip(callee.peak)
                    .and_then(|(most, peak)| most.checked_add(peak)),
            );
            match callee.need {
                None => delta.require(None),
                Some(need) if floor < need => {
                    delta.require(before.0.and_then(|least| need.checked_sub(least)));
                }
                Some(_) => {}
            }
        }
    }
    /// How far below and above its value at entry the field is where `state` stands.
    fn moved_bounds(&self, moved: &Term, state: &State) -> (Option<i64>, Option<i64>) {
        let bound = |form: Form| {
            self.upper(&form, state, DEPTH)
                .and_then(|value| i64::try_from(value).ok())
                .filter(|value| value.abs() < 1 << 40)
        };
        (
            bound(Form::term(moved.clone()).negated()).map(|below| -below),
            bound(Form::term(moved.clone())),
        )
    }
    /// A store of a field this function moves: a step the walk followed keeps its distance and
    /// needs the entry value to cover what it takes below zero; any other store is a literal the
    /// field is set to or ends the proofs.
    fn note_field_store(&mut self, expr: &Expr, stored: Option<Range>, state: &State, step: bool) {
        let (target, value) = match &expr.kind {
            ExprKind::Assign { target, value, .. } => (target, Some(&**value)),
            ExprKind::Update { target, .. } => (target, None),
            _ => return,
        };
        let Place::Field {
            target: FieldTarget::Object { shape, field },
            receiver,
        } = target
        else {
            return;
        };
        if !receiver
            .as_deref()
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
        {
            return;
        }
        let key = (*shape, *field);
        let Some(index) = self
            .return_facts
            .deltas
            .iter()
            .position(|delta| delta.field == key)
        else {
            return;
        };
        let moved = Term::Moved(Reference::Field(Box::new(Reference::This), key.0, key.1));
        let (least, most) = self.moved_bounds(&moved, state);
        let delta = &mut self.return_facts.deltas[index];
        let negative = stored.is_none_or(|range| range.min < 0);
        if step {
            delta.steps.insert(expr.id);
            delta.rise(most);
            if negative {
                delta.require(least.and_then(i64::checked_neg));
            }
            return;
        }
        // Why a literal is no rise: it sets the field outright, and a cap by the steps adds the
        // greatest literal once.
        match value.and_then(typeudon_hir::literals::integer_literal) {
            Some(literal) if literal >= 0 => delta.literals = delta.literals.max(literal),
            _ => delta.rise(None),
        }
        if negative {
            delta.require(None);
        }
    }
    fn shift_relations(&mut self, expr: &Expr, stored: Option<Range>, state: &mut State) -> bool {
        if let ExprKind::Call {
            target,
            receiver: Some(array),
            arguments,
        } = &expr.kind
            && let Some(count) = array_extents::appended_positions(target, arguments)
            && let Some(reference) = Reference::array(array)
            // Why only arguments that leave the name alone: in `a.push((a = [x])[0])` the push
            // goes to the array `a` named before the argument ran, while `a` already names another.
            && arguments.iter().all(|argument| {
                runs_no_code(argument, &|_| false) || self.leaves_name(&reference, argument)
            })
        {
            state.relations.grown(&reference, count as i64, |other| {
                self.private_array(&reference)
                    || self.private_array(other)
                    || self.carriers.fresh_slots.distinct(&reference, other)
                    || matches!(other, Reference::Local(id) if self.carriers.read_only.contains(id))
            });
            self.record_push(expr, &reference, count, state);
            return false;
        }
        // Why only a zero deletion count written as a literal: the splice then adds the inserted
        // elements wherever it is, which is all a length relation needs of it.
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArraySplice),
            receiver: Some(array),
            arguments,
        } = &expr.kind
            && let Some(reference) = Reference::array(array)
            && arguments.len() > 2
            && matches!(
                arguments[1].kind,
                ExprKind::Literal(Literal::Number(0.0) | Literal::Int32(0))
            )
            && arguments.iter().all(|argument| {
                runs_no_code(argument, &|_| false) || self.leaves_name(&reference, argument)
            })
        {
            state
                .relations
                .inserted(&reference, (arguments.len() - 2) as i64, |other| {
                    self.private_array(&reference)
                        || self.private_array(other)
                        || self.carriers.fresh_slots.distinct(&reference, other)
                        || matches!(other, Reference::Local(id) if self.carriers.read_only.contains(id))
                });
            return false;
        }
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayPush),
            ..
        } = &expr.kind
        {
            self.analysis.pushes.record(expr.id, None);
        }
        if state.relations.is_empty() {
            return false;
        }
        if let ExprKind::Call {
            target: CallTarget::Project { function, kind, .. },
            receiver,
            ..
        } = &expr.kind
            && matches!(
                kind,
                CallableKind::ObjectMethod | CallableKind::InstanceMethod
            )
            && !self.is_async(*function)
            && !self.carriers.write_effects.recursive(*function)
            && let Some(root) = receiver_root(receiver.as_deref())
            && let Some(footprint) = self.carriers.write_effects.get(*function)
            && let Some(summary) = self.observed.summary(function)
            // Why the distances of the fields only through `this`: the summary names them as
            // fields of the callee's receiver, whose steps the caller follows on its own.
            && (summary.field_entries().is_empty()
                || (root == Reference::This
                    && summary.field_entries().iter().all(|delta| delta.exact)))
            && (!summary.field_entries().is_empty() || !summary.length_effects().is_empty())
        {
            let mut shifts: Vec<(Term, i64, i64)> = Vec::new();
            let mut moved = Vec::new();
            for delta in summary.field_entries() {
                let Some((least, most)) = delta.both() else {
                    continue;
                };
                let field =
                    Reference::Field(Box::new(Reference::This), delta.field.0, delta.field.1);
                shifts.push((Term::Value(field.clone()), least, most));
                shifts.push((Term::Moved(field.clone()), least, most));
                moved.push((field, least, most));
            }
            for effect in summary.length_effects() {
                let (Some(least), Some(most)) = (effect.least, effect.most) else {
                    continue;
                };
                let field =
                    Reference::Field(Box::new(root.clone()), effect.field.0, effect.field.1);
                if root == Reference::This {
                    shifts.push((Term::Resized(field.clone()), least, most));
                }
                shifts.push((Term::Length(field), least, most));
            }
            let unreached = &self.carriers.unreached_arrays;
            let before = state
                .relations
                .moved_by(&shifts, footprint, self.extents, &|reference| {
                    matches!(
                        reference,
                        Reference::Local(id)
                            if unreached.contains(id)
                                || self.carriers.read_only.contains(id)
                    )
                });
            // Why the outcome of a lone field only: the result's definedness splits one distance.
            self.call_outcome = summary
                .field_delta()
                .and_then(|delta| delta.spans().map(|spans| (delta, spans)))
                .zip(moved.first())
                .filter(|_| moved.len() == 1 && root == Reference::This)
                .map(|((_, (defined, undefined)), (field, ..))| {
                    (
                        expr.id,
                        relations::Outcome::new(field.clone(), defined, undefined, before),
                    )
                });
            return false;
        }
        // Why a store below the length keeps the relations over it: it overwrites a position the
        // list has, so the length stays, which a store that may reach the end cannot promise.
        if let ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target: target @ Place::Index { array, index },
            ..
        } = &expr.kind
            && !matches!(index.kind, ExprKind::Update { .. })
            && crate::effects::reads_only(index)
            && matches!(&array.kind, ExprKind::Local(id) if self.carriers.list_arrays.contains(id))
            && self
                .analysis
                .get(index.id)
                .is_some_and(|range| range.min >= 0)
            && self
                .access_room(array, index, state)
                .is_some_and(|room| room < 0)
        {
            let mut effects = self.carriers.write_effects.written_by(target);
            effects.resizes = Default::default();
            state.relations.effect(&effects, self.extents);
            return false;
        }
        let step = expr.write().and_then(|write| {
            let target @ Place::Field {
                target: field,
                receiver,
            } = write.target
            else {
                return None;
            };
            // A step of one whose result the walk proved exact, which `++` and `--` of a field
            // have as much as `+= 1` does.
            if let Some((operator, Operand::One)) = write.combined() {
                self.analysis.stores.get(expr.id)?;
                let step = if operator == BinaryOperator::Addition {
                    1
                } else {
                    -1
                };
                return Some((
                    target,
                    *field,
                    receiver,
                    Form::default().with_constant(step),
                ));
            }
            stored?;
            let reference = field_values::key(*field, receiver.as_deref());
            reference
                .as_ref()
                .and_then(|_| self_update(expr))
                .and_then(|(sign, operand)| {
                    let mut delta = Form::default();
                    self.linear(operand, &mut None, false)
                        .filter(|amount| delta.add(amount, sign).is_some())
                        .map(|_| (target, *field, receiver, delta))
                })
                .or_else(|| {
                    // Why a relation and not the spelling: `const d = this.n - 1; this.n = d;`
                    // moves the field as `this.n -= 1` does, whatever local carries the sum.
                    let reference = reference?;
                    let mut distance = self.linear(write.stored?, &mut None, false)?;
                    distance.add(&Form::term(Term::Value(reference)), -1)?;
                    let most = self.upper(&distance, state, DEPTH)?;
                    let least = self
                        .upper(&distance.negated(), state, DEPTH)?
                        .checked_neg()?;
                    // Why not a zero distance: a rewrite of the field with its own value
                    // (`this.n = this.n * 1`) is no step to follow.
                    (most == least && most != 0).then_some(())?;
                    let step = i64::try_from(most).ok()?;
                    Some((
                        target,
                        *field,
                        receiver,
                        Form::default().with_constant(step),
                    ))
                })
        });
        if let Some((target, field, receiver, delta)) = step
            && let Some(reference) = field_values::key(field, receiver.as_deref())
        {
            let written = self.carriers.write_effects.written_by(target);
            if !delta.terms.iter().any(|(term, _)| term.touched(&written)) {
                // Why only a constant step moves the distance: a step by a local or a field has
                // no amount to add to a bound.
                // Why only a step of the receiver's own field: a step of the field of another
                // object may be of this one through an alias, which no ghost of it follows.
                let followed = delta.terms.is_empty()
                    && matches!(&reference, Reference::Field(root, ..) if **root == Reference::This);
                if followed {
                    state
                        .relations
                        .tick(&Term::Moved(reference.clone()), delta.constant);
                } else {
                    state.relations.forget_moved(&written);
                }
                state
                    .relations
                    .shift(&Term::Value(reference), &delta, &written);
                return followed;
            }
        }
        invalidate(
            expr,
            state,
            &self.carriers.write_effects,
            self.extents,
            &self.carriers.unreached_arrays,
            &self.carriers.read_only,
        );
        false
    }
    /// The one value of `expr`, where reading it is all it does. Why that too: a call that
    /// returns one value may still write a term of the other operand.
    fn constant_operand(&self, expr: &Expr) -> Option<i64> {
        self.analysis
            .raw(expr.id)
            .filter(|range| range.min == range.max && crate::effects::reads_only(expr))
            .map(|range| range.min)
    }
    /// `expr` as a linear form of terms whose ranges the walk proved. Intermediate sums need a
    /// proved range, which excludes wrapping; `top` skips that check for the expression whose own
    /// range is being decided.
    pub(super) fn linear(
        &self,
        expr: &Expr,
        kind: &mut Option<IntegerKind>,
        top: bool,
    ) -> Option<Form> {
        self.linear_under(expr, kind, top, false)
    }
    /// `linear`, where `pure` says that an expression holding `expr` was found to only read.
    /// Why handed down: asking again of every operand costs the square of a sum's length.
    fn linear_under(
        &self,
        expr: &Expr,
        kind: &mut Option<IntegerKind>,
        top: bool,
        pure: bool,
    ) -> Option<Form> {
        let same = |kind: &mut Option<IntegerKind>, found: IntegerKind| {
            (*kind.get_or_insert(found) == found).then_some(())
        };
        let raw = self.analysis.raw(expr.id);
        // Why only effect-free operations: the terms name what the operands hold now,
        // and an operand that writes may have changed what an earlier one read.
        if let Some((left, right, sign)) = flow::additive_operands(expr)
            && (pure || crate::effects::reads_only(expr))
        {
            if !top {
                same(kind, raw?.kind)?;
            }
            let mut form = self.linear_under(left, kind, false, true)?;
            form.add(&self.linear_under(right, kind, false, true)?, sign)?;
            return Some(form);
        }
        match &expr.kind {
            ExprKind::Literal(Literal::Number(_) | Literal::Int32(_)) => {
                let range = raw?;
                same(kind, range.kind)?;
                Some(Form::constant(range.min))
            }
            // A product with a constant scales the form of the other factor. Why only an exact
            // constant: a product of two terms is not linear.
            ExprKind::Binary {
                operator: BinaryOperator::Multiplication,
                left,
                right,
            } if pure || crate::effects::reads_only(expr) => {
                if !top {
                    same(kind, raw?.kind)?;
                }
                let (factor, other) =
                    match (self.constant_operand(left), self.constant_operand(right)) {
                        (Some(factor), None) => (factor, right),
                        (None, Some(factor)) => (factor, left),
                        _ => return None,
                    };
                self.linear_under(other, kind, false, true)?.scaled(factor)
            }
            // A conversion between Number and Int32 leaves an integer that fits both unchanged.
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        call @ (HostCall::Number
                        | HostCall::UdonConvert(
                            UdonConverter::ToUdonInt | UdonConverter::TruncToUdonInt,
                        )),
                    ),
                arguments,
                ..
            } if arguments.len() == 1 => {
                let input = self.analysis.raw(arguments[0].id)?;
                let (from, to) = match call {
                    HostCall::Number => (IntegerKind::Int32, IntegerKind::Number),
                    _ => (IntegerKind::Number, IntegerKind::Int32),
                };
                if input.kind != from || !input.fits_int32() {
                    return None;
                }
                same(kind, to)?;
                self.linear_under(&arguments[0], &mut None, false, pure)
            }
            // The conversion to a bigint keeps an integer whose range it accepts, so the bigint
            // is the same exact integer as the number it was made from.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::BigInt(representation)),
                arguments,
                ..
            } if arguments.len() == 1 => {
                let to = match representation {
                    BigIntRepresentation::NativeInt32 => IntegerKind::Int32,
                    _ => IntegerKind::BigInt,
                };
                self.analysis.raw(arguments[0].id)?.cast(to)?;
                same(kind, to)?;
                self.linear_under(&arguments[0], &mut None, false, pure)
            }
            _ => {
                let term = Term::of(expr)?;
                same(kind, raw?.kind)?;
                Some(Form::term(term))
            }
        }
    }
    pub(super) fn term_range(&self, term: &Term, state: &State) -> Option<Range> {
        match term {
            Term::Value(Reference::Local(id)) => state.values().get(id).copied(),
            Term::Value(reference @ Reference::Field(_, shape, field)) => state
                .fields()
                .get(reference)
                .or_else(|| {
                    self.ready_object_reads
                        .then(|| self.observed.field(&(*shape, *field)))
                        .flatten()
                })
                .copied(),
            Term::Length(reference) => {
                Some(state.lengths().get(reference).copied().unwrap_or_else(|| {
                    Range {
                        kind: IntegerKind::Number,
                        min: 0,
                        // Why the cap: no array a local holds is longer than the most the program
                        // makes it (`array_cap`), which a loop over it counts by.
                        // Why not `LONGEST_ARRAY` here as well: with it, a write guarded by a
                        // check of a sum lost its proof. The read of a length carries the limit.
                        max: match reference {
                            Reference::Local(id) => {
                                self.array_cap(id).map_or(i64::from(i32::MAX), i64::from)
                            }
                            _ => i64::from(i32::MAX),
                        },
                    }
                }))
            }
            Term::Value(_) => None,
            Term::Elem(reference) => state.elems().get(reference).copied(),
            Term::Covered(array, frontier) => {
                state
                    .coverage
                    .covered_from(*array, *frontier)
                    .map(|least| Range {
                        kind: IntegerKind::Number,
                        min: least,
                        max: 1 << 53,
                    })
            }
            Term::Moved(_) | Term::Resized(_) => Some(Range {
                kind: IntegerKind::Number,
                min: -(1 << 53),
                max: 1 << 53,
            }),
        }
    }
    /// The greatest value `form` can have. Every term is an exact integer whatever carries it, so
    /// a relation may join an Int32 local with the Number it was converted from.
    /// The fewest elements the array `local` names has in `state`, zero where nothing says more.
    pub(super) fn local_length(&self, local: BindingId, state: &State) -> i64 {
        let mut negated = Form::default();
        negated
            .add(&Form::term(Term::Length(Reference::Local(local))), -1)
            .and_then(|()| self.upper(&negated, state, DEPTH))
            .and_then(|most| i64::try_from(-most).ok())
            .map_or(0, |least| least.max(0))
    }
    pub(super) fn upper(&self, form: &Form, state: &State, depth: u8) -> Option<i128> {
        if depth == 0
            || (state.relations.linear.mutable.is_empty()
                && state.relations.linear.fixed.is_empty())
        {
            interval(&form.terms, form.constant, |term| {
                self.term_range(term, state)
            })
        } else {
            self.upper_query(state).upper(form, depth)
        }
    }
    /// Queries share only an immutable state: bounds and relations cannot go stale across a write.
    pub(super) fn upper_query<'s>(
        &'s self,
        state: &'s State,
    ) -> UpperQuery<impl Fn(&Term) -> Option<Range> + 's> {
        UpperQuery::new(
            &state.relations,
            |term| self.term_range(term, state),
            Some(&self.carriers.upper_cache),
        )
    }
    /// Narrows `range` of the value `form` with the relations in force. A form whose own interval
    /// wraps or leaves the exact range has `None` there and may still be bounded by a relation.
    /// `deep` allows the extra hop of a counter chain, which only the sites that store a new value
    /// (updates and compound assignments) ask for.
    pub(super) fn narrowed(
        &self,
        form: &Form,
        kind: IntegerKind,
        range: Option<Range>,
        state: &State,
        deep: bool,
    ) -> Option<Range> {
        if state.relations.is_empty() {
            return range;
        }
        // Why one more hop with a ghost in force: a total bounded by the ghost, the ghost by
        // the distance to a limit, and the distance by the guard are three relations in a chain.
        // Why only at a store: asked by every read of a local, the hop was two thirds of the range solve
        // of a loop-heavy behaviour and changed no answer there, while the chains that need it
        // end in an update or a compound assignment.
        // Why no query for one value: a bound inside the range cannot move it, and a bound
        // outside it leaves the range as it is. Why the same kind: another kind restamps the
        // value, which only the queries tell apart from a contradiction.
        let (high, low) = if range.is_some_and(|range| range.min == range.max && range.kind == kind)
        {
            (None, None)
        } else {
            let mut query = self.upper_query(state);
            let depth = if deep && query.ghost_reachable(form) {
                DEPTH + 1
            } else {
                DEPTH
            };
            (
                query.upper(form, depth),
                query.upper(&form.negated(), depth).map(|value| -value),
            )
        };
        let (min, max) = match range {
            Some(range) => (
                low.map_or(range.min.into(), |low| low.max(range.min.into())),
                high.map_or(range.max.into(), |high| high.min(range.max.into())),
            ),
            None => (low?, high?),
        };
        Range::new(min, max)
            .and_then(|narrowed| narrowed.cast(kind))
            .or(range)
    }
    /// The range of a read of `local` narrowed by the relations that mention it.
    pub(super) fn narrowed_local(
        &self,
        local: BindingId,
        range: Option<Range>,
        state: &State,
    ) -> Option<Range> {
        let reference = Reference::Local(local);
        let kind = range?.kind;
        if !state.relations.iter().any(|(key, _)| {
            key.iter()
                .any(|(term, _)| *term == Term::Value(reference.clone()))
        }) {
            return range;
        }
        let narrowed = self.narrowed(
            &Form::term(Term::Value(reference)),
            kind,
            range,
            state,
            false,
        );
        narrowed.and_then(|range| {
            state
                .stride_of(local)
                .and_then(|fact| fact.narrow(range))
                .or(Some(range))
        })
    }
    /// The range of `left op right` narrowed by relations, for `+` and `-` of linear operands.
    pub(super) fn narrowed_binary(
        &self,
        expr_operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        range: Option<Range>,
        state: &State,
    ) -> Option<Range> {
        if state.relations.is_empty()
            || !matches!(
                expr_operator,
                BinaryOperator::Addition | BinaryOperator::Subtraction
            )
        {
            return range;
        }
        let mut kind = None;
        let sign = if expr_operator == BinaryOperator::Addition {
            1
        } else {
            -1
        };
        let form = self.linear(left, &mut kind, false).and_then(|mut form| {
            form.add(&self.linear(right, &mut kind, false)?, sign)?;
            Some(form)
        });
        match (form, kind) {
            (Some(form), Some(kind)) => self.narrowed(&form, kind, range, state, false),
            _ => range,
        }
    }
    /// The range of what `write` stores into a local or a field, narrowed by the relations that
    /// bound the new value of an addition or a subtraction: `x += y`, `x = x - y` and `x++`
    /// alike.
    pub(super) fn narrowed_write(
        &self,
        write: &Expr,
        range: Option<Range>,
        state: &State,
    ) -> Option<Range> {
        if state.relations.is_empty() {
            return range;
        }
        let Some(written) = write.write() else {
            return range;
        };
        let reference = match written.target {
            Place::Local(id) => Some(Reference::Local(*id)),
            Place::Field { target, receiver } => field_values::key(*target, receiver.as_deref()),
            Place::Module(_) | Place::Index { .. } => None,
        };
        let Some(reference) = reference else {
            return range;
        };
        let sign = match written.combined() {
            Some((BinaryOperator::Addition, _)) => 1,
            Some((BinaryOperator::Subtraction, _)) => -1,
            _ => return range,
        };
        let mut form = Form::term(Term::Value(reference));
        let kind = match self_update(write) {
            Some((sign, value)) => {
                let mut kind = None;
                let Some(operand) = self.linear(value, &mut kind, false) else {
                    return range;
                };
                if form.add(&operand, sign).is_none() {
                    return range;
                }
                kind.or_else(|| range.map(|range| range.kind))
            }
            None => {
                form.constant = sign;
                range.map(|range| range.kind)
            }
        };
        match kind {
            Some(kind) => self.narrowed(&form, kind, range, state, true),
            None => range,
        }
    }
    /// Whether `sum`, one side of a comparison, may be related to the other side although its own
    /// range is unknown. `sum` adds or subtracts two terms with exact Number ranges, so the
    /// computed value differs from the exact one only past 2^53 in magnitude, and the other side
    /// is a safe integer. Rounding is monotone and moves a value past 2^53 no nearer than 2^53, so
    /// the comparison decides the same way on the computed and the exact value. Why only one
    /// operation: with a second one a partial sum past 2^53 can round and the next step bring it
    /// back, and the error would no longer be one-sided.
    fn rounds_past_the_bound(&self, sum: &Expr, other: &Expr) -> bool {
        use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;
        let Some((left, right, _)) = flow::additive_operands(sum) else {
            return false;
        };
        let exact = |expr: &Expr| {
            self.analysis.raw(expr.id).is_some_and(|range| {
                range.kind == IntegerKind::Number && range.min >= -SAFE && range.max <= SAFE
            })
        };
        let term = |expr: &Expr| {
            matches!(
                expr.kind,
                ExprKind::Local(_) | ExprKind::Literal(Literal::Number(_) | Literal::Int32(_))
            ) || matches!(
                expr.kind,
                ExprKind::Get {
                    target: FieldTarget::ArrayLength | FieldTarget::StringLength,
                    ..
                }
            )
        };
        term(left) && term(right) && exact(left) && exact(right) && exact(other)
    }
    /// Records that `left op right` holds on the branch where the comparison is `truth`.
    pub(super) fn relate_comparison(
        &self,
        left: &Expr,
        operator: BinaryOperator,
        right: &Expr,
        yes: &mut State,
        no: &mut State,
    ) {
        use BinaryOperator as Op;
        let (mut kind, mut other) = (None, None);
        let (a, b) = (
            self.linear(left, &mut kind, self.rounds_past_the_bound(left, right))
                .or_else(|| whole_numbers::term(left, yes, &mut kind)),
            self.linear(right, &mut other, self.rounds_past_the_bound(right, left))
                .or_else(|| whole_numbers::term(right, yes, &mut other)),
        );
        // A side that is no linear form can still be the larger one of an order, as the form that
        // it never exceeds.
        let (a_most, b_most) = (
            a.clone().or_else(|| self.never_above(left, &mut kind)),
            b.clone().or_else(|| self.never_above(right, &mut other)),
        );
        // A `UdonInt` and a `bigint` are both a JavaScript bigint, compared as exact integers.
        let bigint = |kind| matches!(kind, IntegerKind::Int32 | IntegerKind::BigInt);
        if let (Some(kind), Some(other)) = (kind, other)
            && kind != other
            && !(bigint(kind) && bigint(other))
        {
            return;
        }
        // `below <= above` as `below - above <= 0`, strictness shifting the constant by one.
        let ordered = |state: &mut State, small: &Form, large: &Form, strict: bool| {
            let mut form = small.clone();
            if form.add(large, -1).is_some() {
                form.constant += i64::from(strict);
                state.relations.at_most_zero(&form);
            }
        };
        match operator {
            Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan => {
                let Some(Ordering {
                    lower,
                    upper,
                    strict,
                }) = flow::ordering(operator, (&a, &a_most), (&b, &b_most))
                else {
                    return;
                };
                if let (Some(small), Some(large)) = (lower.0, upper.1) {
                    ordered(yes, small, large, strict);
                }
                if let (Some(small), Some(large)) = (upper.0, lower.1) {
                    ordered(no, small, large, !strict);
                }
            }
            Op::Equality | Op::StrictEquality | Op::Inequality | Op::StrictInequality => {
                let (Some(a), Some(b)) = (a, b) else {
                    return;
                };
                let mut difference = a;
                if difference.add(&b, -1).is_none() {
                    return;
                }
                let (equal, unequal) = match operator {
                    Op::Equality | Op::StrictEquality => (yes, no),
                    _ => (no, yes),
                };
                equal.relations.equal(&difference);
                // Why both ways round: a value that differs from the greatest the difference can
                // be is below it, and the same for the least. Elsewhere it leaves two
                // intervals, which no relation holds.
                let negated = difference.negated();
                for mut side in [difference, negated] {
                    if self.upper(&side, unequal, DEPTH) == Some(0) {
                        side.constant += 1;
                        unequal.relations.at_most_zero(&side);
                    }
                }
            }
            _ => {}
        }
    }
    /// Records that `expr` lies in `range`, for an expression that is no local the range could
    /// narrow: `expr <= max` and `min <= expr` as relations of the terms it is a sum of.
    pub(super) fn relate_range(&self, expr: &Expr, range: Range, state: &mut State) {
        let mut kind = None;
        let Some(form) = self.linear(expr, &mut kind, false) else {
            return;
        };
        if kind.is_some_and(|kind| kind != range.kind) {
            return;
        }
        let mut upper = form.clone();
        let Some(constant) = upper.constant.checked_sub(range.max) else {
            return;
        };
        upper.constant = constant;
        state.relations.at_most_zero(&upper);
        let mut lower = Form::constant(range.min);
        if lower.add(&form, -1).is_some() {
            state.relations.at_most_zero(&lower);
        }
    }
    /// Records `local = value` when `value` is linear in terms that do not include `local`.
    /// Records that the store `array[index] = value` left the array longer than `index`, for an
    /// array field that a cursor invariant bounds: a growable array makes room for an element
    /// stored at a whole index from zero, so the cursor `index + 1` that follows keeps `cursor <=
    /// array.length`. Why only a field that is no typed array: a store past the end of a typed
    /// array is dropped, and an array that something shrinks may be shorter again afterwards.
    pub(super) fn relate_store_room(&self, array: &Expr, index: &Expr, state: &mut State) {
        if matches!(index.kind, ExprKind::Update { .. })
            || !self
                .analysis
                .get(index.id)
                .is_some_and(|range| range.min >= 0 && range.max < i64::from(u32::MAX) - 1)
        {
            return;
        }
        let Some(reference @ Reference::Field(_, shape, field)) = Reference::array(array) else {
            return;
        };
        let bounded = self.observed.relations(shape).any(|invariant| {
            invariant.shape == shape
                && matches!(invariant.bound, field_relations::Bound::Length(array) if array == field)
        });
        if !bounded || self.carriers.write_effects.fixed_field(shape, field) {
            return;
        }
        // Why only variables and fields: the index was taken before the store, another name may
        // reach the stored array, and the store grows what a length reads (`a[a.length + k]`).
        if let Some(form) = self.linear(index, &mut None, true).filter(|form| {
            form.terms()
                .iter()
                .all(|(term, _)| matches!(term, Term::Value(_)))
        }) {
            state
                .relations
                .ordered(&form, &Form::term(Term::Length(reference)), true);
        }
    }
    pub(super) fn relate_alias(&mut self, local: BindingId, value: &Expr, state: &mut State) {
        self.relate_found_index(local, value, state);
        let mut kind = None;
        let Some(mut form) = self.linear(value, &mut kind, true) else {
            self.relate_never_above(local, value, state);
            return;
        };
        if form.terms.iter().any(|(term, _)| term.uses_binding(local)) {
            return;
        }
        let sum = form.clone();
        if form
            .add(&Form::term(Term::Value(Reference::Local(local))), -1)
            .is_some()
        {
            state.relations.equal(&form);
            state
                .relations
                .gather(&Form::term(Term::Value(Reference::Local(local))), &sum);
        }
    }

    /// `local <= form` for a `local` set to a value that never exceeds `form`.
    fn relate_never_above(&self, local: BindingId, value: &Expr, state: &mut State) {
        let Some(most) = self.never_above(value, &mut None) else {
            return;
        };
        if most.terms.iter().any(|(term, _)| term.uses_binding(local)) {
            return;
        }
        let mut form = Form::term(Term::Value(Reference::Local(local)));
        if form.add(&most, -1).is_some() {
            state.relations.at_most_zero(&form);
        }
    }

    /// The linear form that the value of `expr` never exceeds, by what its operators mean, where
    /// `expr` itself is no linear form: the operand of [`Self::shrunk`], followed inwards. None
    /// where evaluating `expr` does more than read, so the operand still holds what it held.
    fn never_above(&self, expr: &Expr, kind: &mut Option<IntegerKind>) -> Option<Form> {
        let (mut operand, mut most) = self.shrunk(expr)?;
        if !crate::effects::reads_only(expr) {
            return None;
        }
        while let Some((inner, limit)) = self.shrunk(operand) {
            operand = inner;
            most = most.min(limit);
        }
        // The innermost operand's range covers every value between it and `expr`.
        self.analysis
            .raw(operand.id)
            .filter(|range| range.min >= 0 && range.max <= most)?;
        self.linear(operand, kind, false)
    }

    /// The operand `y` that the operator of `expr` never exceeds, with the most that `y` may be:
    /// `0 <= expr <= y` for every `y` in `0..=most`.
    fn shrunk<'e>(&self, expr: &'e Expr) -> Option<(&'e Expr, i64)> {
        use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;
        let at_least = |operand: &Expr, least: i64| {
            self.analysis
                .raw(operand.id)
                .is_some_and(|range| range.min >= least)
        };
        match &expr.kind {
            ExprKind::Binary {
                operator,
                left,
                right,
            } => match operator {
                // Why the count of a `bigint` shift: a negative one shifts to the left, where a
                // Number masks its count.
                BinaryOperator::ShiftRight => self
                    .analysis
                    .raw(right.id)
                    .is_some_and(|count| count.kind == IntegerKind::Number || count.min >= 0)
                    .then_some((&**left, i64::from(i32::MAX))),
                BinaryOperator::ShiftRightZeroFill => Some((&**left, i64::from(u32::MAX))),
                BinaryOperator::Division => at_least(right, 1).then_some((&**left, SAFE)),
                BinaryOperator::BitwiseOR => [(left, right), (right, left)]
                    .into_iter()
                    .find(|(_, zero)| self.constant_operand(zero) == Some(0))
                    .map(|(operand, _)| (&**operand, i64::from(i32::MAX))),
                _ => None,
            },
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Math(MathIntrinsic::Floor | MathIntrinsic::Trunc)),
                arguments,
                ..
            } => match arguments.as_slice() {
                [argument] => Some((argument, SAFE)),
                _ => None,
            },
            _ => None,
        }
    }

    /// `field = local` leaves the field equal to the local until either is written again, so a
    /// bound the walk proved of the local (`count >= n` after the loop that raised it) bounds the
    /// field read that follows. Why a local only: a stored expression that is not a name has no
    /// term the relations can keep after the store.
    pub(super) fn relate_field_store(&self, field: &Reference, value: &Expr, state: &mut State) {
        if !matches!(value.kind, ExprKind::Local(_)) {
            return;
        }
        let mut kind = None;
        let Some(mut form) = self.linear(value, &mut kind, true) else {
            return;
        };
        let term = Term::Value(field.clone());
        if form.terms.iter().any(|(other, _)| *other == term) {
            return;
        }
        if form.add(&Form::term(term), -1).is_some() {
            state.relations.equal(&form);
        }
    }

    /// Records that `local = array.indexOf(x)` (or `lastIndexOf`) is below the length of the
    /// array: the result is `-1` or the position of an element. A later shrink of the array drops
    /// the relation like any other over its length. Why only pure arguments: one that assigns the
    /// receiver would leave the relation naming another array than the one searched.
    fn relate_found_index(&self, local: BindingId, value: &Expr, state: &mut State) {
        let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayIndexOf | HostCall::ArrayLastIndexOf),
            receiver: Some(array),
            arguments,
        } = &value.kind
        else {
            return;
        };
        if !arguments.iter().all(crate::effects::reads_only) {
            return;
        }
        let Some(array) = Reference::array(array) else {
            return;
        };
        if array.uses_binding(local) {
            return;
        }
        state.relations.ordered(
            &Form::term(Term::Value(Reference::Local(local))),
            &Form::term(Term::Length(array)),
            true,
        );
    }

    /// Records that `local`, a copy of a cursor field of some object, stays at or below the
    /// length of the array field it is bounded by. The copy goes stale when the cursor moves, but
    /// the length only grows, so the relation holds as long as the array is the same one.
    /// Remembers that `local` now holds the indexed read `array[index]`, when the index
    /// is a linear form of terms with a proved range and neither side names `local`.
    pub(super) fn relate_read(&self, local: BindingId, value: &Expr, state: &mut State) {
        let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &value.kind else {
            return;
        };
        let typed = self.carriers.typed_elements.contains_key(&array.id);
        // Why an array of references qualifies too: it holds no property, so a read that finds a
        // value there found an element, which the stores into it keep (an index store at a key that
        // is not an index is refused). An array of scalars may hold a property at a non-index key:
        // the read demonstrates an element only where the shared range says its key is an index.
        let references = self.carriers.reference_arrays.contains(&array.id);
        let indexed_array = self.carriers.ordinary_arrays.contains(&array.id)
            && self.analysis.raw(index.id).is_some_and(Range::array_index);
        if !typed && !references && !indexed_array {
            return;
        }
        let (Some(array), Some(index)) =
            (Reference::array(array), self.linear(index, &mut None, true))
        else {
            return;
        };
        if array.uses_binding(local) || index.terms.iter().any(|(term, _)| term.uses_binding(local))
        {
            return;
        }
        state.relations.add_read(Read {
            local,
            array,
            index,
        });
    }
    /// A test of a local that holds an indexed element read: where `refine` says the local is defined
    /// the read found an element, so the index is not negative and below the length of the array.
    /// A read outside the array, or at a fractional index, answers undefined.
    pub(super) fn narrow_read(
        &self,
        left: &Expr,
        operator: BinaryOperator,
        right: &Expr,
        yes: &mut State,
        no: &mut State,
    ) {
        let Some((local, branches)) = undefined_test(left, operator, right) else {
            return;
        };
        for (left_undefined, state) in branches.into_iter().zip([yes, no]) {
            if left_undefined == LeftUndefined::Never {
                Self::narrow_defined_read(local, state);
            }
        }
    }
    /// A test that a local holding an element read is truthy: `undefined` is falsy, so the read
    /// found an element in the branch where it held.
    pub(super) fn narrow_truthy_read(&self, test: &Expr, yes: &mut State) {
        if let ExprKind::Local(local) = test.kind {
            Self::narrow_defined_read(local, yes);
        }
    }
    fn narrow_defined_read(local: BindingId, defined: &mut State) {
        let Some(read) = defined
            .relations
            .reads()
            .iter()
            .find(|read| read.local == local)
            .cloned()
        else {
            return;
        };
        let mut above = read.index.clone();
        if above
            .add(&Form::term(Term::Length(read.array.clone())), -1)
            .is_some()
        {
            above.constant += 1;
            defined.relations.at_most_zero(&above);
        }
        defined.relations.at_most_zero(&read.index.negated());
        // The solve reads a local's own range, which a relation does not change: an index that is
        // one local, plus a constant, is not below zero where the read found an element.
        if let [(Term::Value(Reference::Local(index)), 1)] = read.index.terms()
            && let Some(old) = defined.values().get(index).copied()
        {
            let least = -read.index.addend();
            if least > old.min {
                if least > old.max {
                    defined.live = false;
                } else {
                    defined
                        .values_mut()
                        .insert(*index, Range { min: least, ..old });
                }
            }
        }
    }
    /// A comparison of a typed array read with a Number: `undefined` converts to `NaN` and
    /// compares unequal to every Number, so in the branch where the comparison held the read found
    /// an element, and the index is not negative and below the length of the array.
    pub(super) fn narrow_compared_read(
        &self,
        element: &Expr,
        operator: BinaryOperator,
        other: Option<Range>,
        yes: &mut State,
        no: &mut State,
    ) {
        use BinaryOperator as Op;
        if other.is_none_or(|range| range.kind != IntegerKind::Number) {
            return;
        }
        let defined = match operator {
            Op::StrictEquality
            | Op::Equality
            | Op::LessThan
            | Op::LessEqualThan
            | Op::GreaterThan
            | Op::GreaterEqualThan => yes,
            Op::StrictInequality | Op::Inequality => no,
            _ => return,
        };
        let ExprKind::Index(typeudon_hir::IndexRead {
            array,
            index: index_expr,
            ..
        }) = &element.kind
        else {
            return;
        };
        let index = index_expr;
        let typed = self.carriers.typed_elements.contains_key(&array.id);
        if !typed {
            return;
        }
        let (Some(array), Some(index)) =
            (Reference::array(array), self.linear(index, &mut None, true))
        else {
            return;
        };
        let mut above = index.clone();
        if above
            .add(&Form::term(Term::Length(array.clone())), -1)
            .is_some()
        {
            above.constant += 1;
            defined.relations.at_most_zero(&above);
        }
        defined.relations.at_most_zero(&index.negated());
        // Why the range as well: a relation narrows a read of the local, but the old value of an
        // update such as `len++` is the range the state holds.
        if let ExprKind::Local(local) = index_expr.kind {
            let Some(old) = defined.values().get(&local).copied() else {
                return;
            };
            let longest = i64::from(LONGEST_ARRAY);
            let length = defined
                .lengths()
                .get(&array)
                .map_or(longest, |range| range.max.min(longest));
            let narrowed = Range {
                min: old.min.max(0),
                max: old.max.min(length.saturating_sub(1)),
                ..old
            };
            if narrowed.min > narrowed.max {
                defined.live = false;
            } else {
                defined.values_mut().insert(local, narrowed);
            }
        }
    }
    pub(super) fn relate_cursor(&self, local: BindingId, value: &Expr, state: &mut State) {
        let (shape, field, receiver) = match &value.kind {
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver: Some(receiver),
            } => (*shape, *field, receiver),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: Some(receiver),
                ..
            } => match self.carriers.getters.get(function) {
                Some((shape, field)) => (*shape, *field, receiver),
                None => return,
            },
            _ => return,
        };
        let Some(root) = Reference::array(receiver) else {
            return;
        };
        if root.uses_binding(local) || !state.values().contains_key(&local) {
            return;
        }
        for invariant in self.observed.relations(shape) {
            if let Some(array) = invariant.cursor_of(shape, field) {
                let length = Reference::Field(Box::new(root.clone()), shape, array);
                if invariant.appended {
                    state.relations.add_cursor(Cursor::Copy {
                        local,
                        array: length.clone(),
                    });
                }
                let mut gap = Form::term(Term::Value(Reference::Local(local)));
                if gap.add(&Form::term(Term::Length(length)), -1).is_some() {
                    state.relations.at_most_zero(&gap);
                }
            }
        }
    }
}

/// The most nodes a test may have to be kept as a predicate: a replay walks it again.
const PREDICATE_NODES: usize = 24;

impl Walk<'_> {
    /// Remembers that `local` holds the value of `value`, when `value` is a test over numbers,
    /// locals, fields and lengths and nothing else.
    pub(super) fn note_predicate(&mut self, local: BindingId, value: &Expr, state: &mut State) {
        let test = match &value.kind {
            ExprKind::Logical {
                operator: LogicalOperator::And | LogicalOperator::Or,
                ..
            }
            | ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                ..
            } => true,
            ExprKind::Binary { operator, .. } => operator.mirrored().is_some(),
            _ => false,
        };
        if !test {
            return;
        }
        let (mut terms, mut nodes) = (Vec::new(), PREDICATE_NODES);
        if !self.predicate_terms(value, &mut terms, &mut nodes) {
            return;
        }
        // Why a binding that the test reads is no flag: the flag would be dropped by its own write.
        if terms.iter().any(|term| term.uses_binding(local)) {
            return;
        }
        terms.sort();
        terms.dedup();
        self.tests.insert(value.id, value.clone());
        state.relations.add_predicate(Predicate {
            local,
            test: Some(value.id),
            terms,
            outcome: None,
        });
    }
    /// Remembers that `local` holds the result of the call whose movement of a field the last
    /// call of the walk recorded, when `value` is that call.
    pub(super) fn note_outcome(&mut self, local: BindingId, value: &Expr, state: &mut State) {
        if let Some((call, outcome)) = self.call_outcome.take()
            && call == value.id
        {
            state.relations.add_outcome(local, outcome);
        }
    }
    /// Lists the terms `expr` reads, or says that it reads something a predicate cannot track.
    fn predicate_terms(&self, expr: &Expr, terms: &mut Vec<Term>, nodes: &mut usize) -> bool {
        let Some(left) = nodes.checked_sub(1) else {
            return false;
        };
        *nodes = left;
        match &expr.kind {
            ExprKind::Literal(
                Literal::Number(_) | Literal::Int32(_) | Literal::BigInt(_) | Literal::Boolean(_),
            ) => true,
            // A module constant never changes.
            ExprKind::Module(id) => self.carriers.constants.contains_key(id),
            ExprKind::Local(id) => {
                terms.push(Term::Value(Reference::Local(*id)));
                true
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => self.predicate_terms(argument, terms, nodes),
            ExprKind::Logical {
                operator: LogicalOperator::And | LogicalOperator::Or,
                left,
                right,
            } => {
                self.predicate_terms(left, terms, nodes)
                    && self.predicate_terms(right, terms, nodes)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if operator.mirrored().is_some()
                || matches!(
                    operator,
                    BinaryOperator::Addition | BinaryOperator::Subtraction
                ) =>
            {
                self.predicate_terms(left, terms, nodes)
                    && self.predicate_terms(right, terms, nodes)
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength | FieldTarget::StringLength,
                ..
            } => match Reference::length_operand(expr) {
                Some(reference) => {
                    terms.push(Term::Length(reference));
                    true
                }
                None => false,
            },
            ExprKind::Get {
                target: FieldTarget::Object { .. },
                ..
            } => match Reference::array(expr) {
                Some(reference) => {
                    terms.push(Term::Value(reference));
                    true
                }
                None => false,
            },
            _ => false,
        }
    }
    /// The test a Boolean local stands for where it is read, if no operand moved since.
    pub(super) fn predicate_test(&self, local: BindingId, state: &State) -> Option<Expr> {
        let predicate = state.relations.predicate(local)?;
        self.tests.get(&predicate.test?).cloned()
    }
}

/// The range of what the store `expr` writes, where `value` is that of its result. Why not
/// `value` for every store: the result of a postfix update is the value from before it, which
/// would pass a decrement from zero for a store that stays at zero.
fn stored_range(expr: &Expr, value: Option<Range>) -> Option<Range> {
    let Some((operator, _)) = expr
        .write()
        .filter(|write| write.yields_old)
        .and_then(|write| write.combined())
    else {
        return value;
    };
    let old = value?;
    let one = Range {
        min: 1,
        max: 1,
        kind: old.kind,
    };
    old.binary(operator, one)
}

/// The sign and the amount of an addition or subtraction to the place `write` stores into,
/// where the amount is an expression.
pub(super) fn self_update(write: &Expr) -> Option<(i64, &Expr)> {
    let (operator, operand) = write.write()?.combined()?;
    let sign = match operator {
        BinaryOperator::Addition => 1,
        BinaryOperator::Subtraction => -1,
        _ => return None,
    };
    Some((sign, operand.value()?))
}

/// The branches of a test of a local that holds a call result with an outcome: each branch where
/// `refine` says whether the local is defined takes the movement of the field of that outcome.
pub(super) fn resolve_outcome(
    left: &Expr,
    operator: BinaryOperator,
    right: &Expr,
    yes: &mut State,
    no: &mut State,
) {
    let Some((local, branches)) = undefined_test(left, operator, right) else {
        return;
    };
    for (left_undefined, state) in branches.into_iter().zip([yes, no]) {
        match left_undefined {
            LeftUndefined::Never => state.relations.apply_outcome(local, true),
            LeftUndefined::Always => state.relations.apply_outcome(local, false),
            LeftUndefined::Maybe => {}
        }
    }
}
