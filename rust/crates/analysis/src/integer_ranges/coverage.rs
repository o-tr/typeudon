//! The present-element coverage of an array, as the range walk follows it.
//!
//! A `new Array(n)` starts with no position present and a loop, `fill` or consecutive
//! stores that write every position below a limit extend that covered prefix. Exact stores can
//! also remember a bounded number of present intervals beyond the prefix, without assuming
//! their gaps are filled. The facts are flow-sensitive: a store that can leave a gap, a
//! clearing call or a suspension ends the fact, and a read uses the
//! coverage only where it was proved.
//!
//! A loop is not matched here. How long the covered prefix of an array is, is a term of the
//! relations (`Term::Covered`): a store with no gap below it raises it, and the search of a loop
//! assumes at the head what the entry brings of it, relations to the counters included, and keeps
//! what every edge back proves (`loop_invariants`).
use super::lengths::Reference;
use super::overwrites::Slot;
use super::relations::{DEPTH, Form, Term};
use super::*;

/// The array an expression names, for the arrays this fact follows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) enum ArrayId {
    /// The array allocated by a `new Array` expression.
    Allocation(ExprId),
    /// The array a `for...of` binding receives from a complete array of complete arrays.
    Element(BindingId),
    /// A uniquely seeded scalar array parameter. It may alias an untraced holder.
    Parameter(BindingId),
    /// The positions of the array a place names that the loop being searched has replaced
    /// (`overwrites`), which says nothing of the elements present before it. No expression has
    /// it for its origin.
    Overwritten(Slot),
}

/// A monotone frontier of present elements. A tail is measured from a proven,
/// unchanged extent, so both directions use the same increasing term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) enum Frontier {
    Prefix,
    Tail(i64),
}

/// Compact interprocedural view of the same interval domain. Only the exact length
/// and the envelope of positions not proved present cross a call boundary; interior
/// covered islands remain local. A fill covering this entire envelope proves completion.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum Presence {
    #[default]
    Pending,
    Unknown,
    Known {
        length: u32,
        start: u32,
        end: u32,
    },
}

impl Presence {
    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Pending, value) | (value, Self::Pending) => value,
            (
                Self::Known { length, start, end },
                Self::Known {
                    length: other_len,
                    start: other_start,
                    end: other_end,
                },
            ) if length == other_len => {
                let (start, end) = if start == end {
                    (other_start, other_end)
                } else if other_start == other_end {
                    (start, end)
                } else {
                    (start.min(other_start), end.max(other_end))
                };
                Self::Known { length, start, end }
            }
            _ => Self::Unknown,
        }
    }
}

/// The existing covered prefix, with optional exact present intervals beyond it. The latter
/// only improve the prefix when the gap has been written; no consumer reads them directly.
#[derive(Clone, Default, PartialEq)]
struct Covered {
    prefix: Form,
    /// Sorted, disjoint and nonadjacent half-open intervals, strictly beyond a constant prefix.
    pending: Vec<(i64, i64)>,
}

// Bound the number of separated intervals, rather than positions or the array's length.
// A long adjacent run needs one interval; if the description becomes too fragmented, retain
// only the nearest intervals where future stores can advance the prefix.
const MAX_PENDING_INTERVALS: usize = 16;

impl Covered {
    fn from_prefix(prefix: Form) -> Self {
        Self {
            prefix,
            pending: Vec::new(),
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        if !self.prefix.terms().is_empty() || !other.prefix.terms().is_empty() {
            if self.prefix == other.prefix {
                // Symbolic prefixes carry no exact intervals.
                self.pending.clear();
                return true;
            }
            return false;
        }
        // Intersection of the already bounded, sorted interval sets. In particular,
        // one path's longer trailing interval may contain the other path's common
        // suffix; exact interval equality alone would unnecessarily lose that fact.
        let mut left = std::iter::once((0, self.prefix.addend()))
            .chain(self.pending.iter().copied())
            .peekable();
        let mut right = std::iter::once((0, other.prefix.addend()))
            .chain(other.pending.iter().copied())
            .peekable();
        let mut common = Covered::default();
        while let (Some(&(a, b)), Some(&(c, d))) = (left.peek(), right.peek()) {
            common.record_interval(a.max(c), b.min(d));
            if b <= d {
                left.next();
            }
            if d <= b {
                right.next();
            }
        }
        *self = common;
        true
    }

    /// The caller proved presence for the entire half-open interval and that it
    /// lies inside the allocation. Never allocate an entry per array position.
    fn record_interval(&mut self, start: i64, end: i64) {
        let prefix = self.prefix.addend();
        if end <= prefix || start >= end {
            return;
        }
        if start <= prefix {
            let mut next = end;
            let mut consumed = 0;
            while let Some(&(left, right)) = self.pending.get(consumed)
                && left <= next
            {
                next = next.max(right);
                consumed += 1;
            }
            self.pending.drain(..consumed);
            self.prefix = Form::default().with_constant(next);
            return;
        }
        let first = self.pending.partition_point(|&(_, right)| right < start);
        let mut start = start;
        let mut end = end;
        let mut last = first;
        while let Some(&(left, right)) = self.pending.get(last)
            && left <= end
        {
            start = start.min(left);
            end = end.max(right);
            last += 1;
        }
        self.pending.splice(first..last, [(start, end)]);
        self.pending.truncate(MAX_PENDING_INTERVALS);
    }

    fn record_constant(&mut self, index: i64) {
        self.record_interval(index, index + 1);
    }
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Coverage {
    /// Each local's current array, through aliases.
    origins: HashMap<BindingId, ArrayId>,
    /// The locals among them that no later statement names.
    finished: HashSet<BindingId>,
    /// The covered prefix and bounded auxiliary intervals of each tracked array (physical presence).
    bounds: HashMap<ArrayId, Covered>,
    /// The same for semantic element coverage (`null` fills, never-`undefined` operands).
    semantic_bounds: HashMap<ArrayId, Covered>,
    /// The length forms of arrays created with a known length argument.
    lengths: HashMap<ArrayId, Form>,
    /// Arrays all of whose present elements are themselves complete arrays.
    elements_full: HashSet<ArrayId>,
    /// Provisional call observations are not coverage proofs.
    pending_exits: HashSet<ArrayId>,
    /// The tracked allocations that are arrays of arrays or objects.
    references: HashSet<ArrayId>,
    /// The positions from zero already replaced where the loop being searched was entered, by the
    /// place whose array it replaces the elements of. No write takes a replaced position back.
    overwritten: HashMap<Slot, i64>,
}

/// The array a write goes to, by the name it is written through.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Target {
    origin: Option<ArrayId>,
    /// The name's type holds scalars, so the array is no array of arrays or objects.
    scalar: bool,
}

impl Target {
    /// Whether the write can change `other`, which is an array of arrays or objects where
    /// `references`. An array allocated in this activation is a different object from every other
    /// allocation and from a parameter's array. A name with no origin, and a row handed out by a
    /// container, can be any array of their kind.
    fn reaches(self, other: ArrayId, references: bool) -> bool {
        if self.scalar && references {
            return false;
        }
        match self.origin {
            None | Some(ArrayId::Element(_) | ArrayId::Overwritten(_)) => true,
            Some(written @ (ArrayId::Allocation(_) | ArrayId::Parameter(_))) => {
                written == other || matches!(other, ArrayId::Element(_))
            }
        }
    }
}

impl Coverage {
    pub(super) fn is_empty(&self) -> bool {
        self.origins.is_empty()
            && self.bounds.is_empty()
            && self.semantic_bounds.is_empty()
            && self.lengths.is_empty()
            && self.elements_full.is_empty()
            && self.pending_exits.is_empty()
            && self.overwritten.is_empty()
    }

    pub(super) fn follow_overwritten(&mut self, slot: Slot, start: i64) {
        self.overwritten.insert(slot, start);
    }

    pub(super) fn forget_overwritten(&mut self, slot: Slot) {
        self.overwritten.remove(&slot);
    }

    pub(super) fn clear(&mut self) {
        *self = Self::default();
    }

    /// Drops coverage facts, keeping which local names which array: a suspension may mutate the
    /// contents, but it does not rebind the local.
    pub(super) fn forget_bounds(&mut self) {
        self.bounds.clear();
        self.semantic_bounds.clear();
        self.lengths.clear();
        self.elements_full.clear();
        self.pending_exits.clear();
    }

    pub(super) fn join(&mut self, other: &Self) {
        self.origins
            .retain(|binding, origin| other.origins.get(binding) == Some(origin));
        self.finished
            .retain(|binding| other.finished.contains(binding));
        self.bounds.retain(|origin, bound| {
            other
                .bounds
                .get(origin)
                .is_some_and(|other| bound.join(other))
        });
        self.semantic_bounds.retain(|origin, bound| {
            other
                .semantic_bounds
                .get(origin)
                .is_some_and(|other| bound.join(other))
        });
        self.lengths
            .retain(|origin, length| other.lengths.get(origin) == Some(length));
        self.elements_full
            .retain(|origin| other.elements_full.contains(origin));
        self.pending_exits
            .retain(|origin| other.pending_exits.contains(origin));
        self.references
            .retain(|origin| other.references.contains(origin));
        self.overwritten
            .retain(|slot, start| other.overwritten.get(slot) == Some(start));
    }

    /// The least length each array is covered to, `None` for one that is not followed.
    pub(super) fn covered_from(&self, array: ArrayId, frontier: Frontier) -> Option<i64> {
        if let ArrayId::Overwritten(slot) = array {
            return match frontier {
                Frontier::Prefix => self.overwritten.get(&slot).copied(),
                Frontier::Tail(_) => None,
            };
        }
        let bound = self.bounds.get(&array)?;
        match frontier {
            Frontier::Prefix => Some(if bound.prefix.terms().is_empty() {
                bound.prefix.addend().max(0)
            } else {
                0
            }),
            Frontier::Tail(end) => {
                if self.exact_extent(array) != Some(end) {
                    return None;
                }
                Some(
                    if bound.prefix.terms().is_empty() && bound.prefix.addend() >= end {
                        end
                    } else {
                        bound
                            .pending
                            .last()
                            .filter(|(_, right)| *right == end)
                            .map_or(0, |(left, _)| end - left)
                    },
                )
            }
        }
    }

    fn exact_extent(&self, array: ArrayId) -> Option<i64> {
        let length = self.lengths.get(&array)?;
        (length.terms().is_empty() && (0..=i64::from(u32::MAX)).contains(&length.addend()))
            .then_some(length.addend())
    }

    /// The exact extent at this evaluation, through the current array origin.
    pub(super) fn evaluated_exact_extent(&self, array: &Expr) -> Option<i64> {
        self.exact_extent(self.origin_of(array)?)
    }

    /// The extent of the current authenticated array origin, including aliases.
    pub(super) fn evaluated_length(&self, array: &Expr) -> Option<&Form> {
        let origin = self.origin_of(array)?;
        self.lengths.get(&origin)
    }

    pub(super) fn follows_frontier(&self, array: ArrayId, frontier: Frontier) -> bool {
        self.covered_from(array, frontier).is_some()
    }

    /// Whether the present prefix of the array is followed.
    pub(super) fn follows(&self, array: ArrayId) -> bool {
        self.bounds.contains_key(&array)
    }

    pub(super) fn forget_binding(&mut self, binding: BindingId) {
        self.origins.remove(&binding);
        self.finished.remove(&binding);
        self.bounds.retain(|_, bound| {
            !bound
                .prefix
                .terms()
                .iter()
                .any(|(term, _)| term.uses_binding(binding))
        });
        self.semantic_bounds.retain(|_, bound| {
            !bound
                .prefix
                .terms()
                .iter()
                .any(|(term, _)| term.uses_binding(binding))
        });
        self.lengths.retain(|_, length| {
            !length
                .terms()
                .iter()
                .any(|(term, _)| term.uses_binding(binding))
        });
    }

    fn bind(&mut self, binding: BindingId, origin: Option<ArrayId>) {
        self.origins.remove(&binding);
        self.finished.remove(&binding);
        if let Some(origin) = origin {
            self.origins.insert(binding, origin);
            self.bounds.entry(origin).or_default();
            self.semantic_bounds.entry(origin).or_default();
        }
    }

    pub(super) fn origin_of(&self, expr: &Expr) -> Option<ArrayId> {
        if let Some((ArrayElementKind::Scalar(_), _)) = expr.direct_array_literal() {
            return Some(ArrayId::Allocation(expr.id));
        }
        match &expr.kind {
            ExprKind::New {
                target: NewTarget::Array(_),
                ..
            } => Some(ArrayId::Allocation(expr.id)),
            ExprKind::Local(binding) => self.origins.get(binding).copied(),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArraySplice),
                ..
            } => {
                let origin = ArrayId::Allocation(expr.id);
                self.lengths.contains_key(&origin).then_some(origin)
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayFill),
                receiver: Some(receiver),
                ..
            } => self.origin_of(receiver),
            // A logical assignment may yield the array that was there before.
            ExprKind::Assign { .. } => self.origin_of(expr.write()?.stored?),
            ExprKind::Conditional { yes, no, .. } => {
                let yes = self.origin_of(yes)?;
                (self.origin_of(no) == Some(yes)).then_some(yes)
            }
            ExprKind::Logical { left, right, .. } => {
                let left = self.origin_of(left)?;
                (self.origin_of(right) == Some(left)).then_some(left)
            }
            _ => None,
        }
    }

    /// A freshly evaluated origin may name a different object than the prior
    /// execution of that site/binding. Forget old aliases before establishing it.
    fn fresh_origin(&mut self, origin: ArrayId, may_repeat: bool) {
        if may_repeat {
            self.origins.retain(|_, old| *old != origin);
        }
        self.pending_exits.remove(&origin);
        self.bounds.insert(origin, Covered::default());
        self.semantic_bounds.insert(origin, Covered::default());
        self.lengths.remove(&origin);
        self.elements_full.remove(&origin);
    }

    fn seed_exact(&mut self, origin: ArrayId, presence: Presence) {
        self.pending_exits.remove(&origin);
        if presence == Presence::Pending {
            self.bounds.remove(&origin);
            self.semantic_bounds.remove(&origin);
            self.lengths.remove(&origin);
            self.elements_full.remove(&origin);
            self.pending_exits.insert(origin);
        }
        if let Presence::Known { length, start, end } = presence {
            let mut bound = Covered::from_prefix(Form::default().with_constant(i64::from(start)));
            bound.record_interval(i64::from(end), i64::from(length));
            self.bounds.insert(origin, bound.clone());
            self.semantic_bounds.insert(origin, bound);
            self.lengths
                .insert(origin, Form::default().with_constant(i64::from(length)));
        }
    }

    /// The least of the locals that hold the array.
    pub(super) fn binding_of(&self, origin: ArrayId) -> Option<BindingId> {
        if let ArrayId::Overwritten(Slot::Local(binding)) = origin {
            return Some(binding);
        }
        self.origins
            .iter()
            .filter_map(|(&binding, &array)| (array == origin).then_some(binding))
            .min()
    }

    /// Forgets the array of `binding`, which no later statement names, once that holds of every
    /// local that names it, and tells whether it did. Why not the one name before: the covered
    /// prefix may be stated in its length.
    pub(super) fn finish(&mut self, binding: BindingId) -> bool {
        let Some(&origin) = self.origins.get(&binding) else {
            return false;
        };
        self.finished.insert(binding);
        let mut names = self.origins.iter().filter(|(_, array)| **array == origin);
        if !names.all(|(name, _)| self.finished.contains(name)) {
            return false;
        }
        self.origins.retain(|_, array| *array != origin);
        self.finished.retain(|name| self.origins.contains_key(name));
        self.forget_array(origin);
        self.references.remove(&origin);
        true
    }

    /// Forgets what is known of the elements and the length of one array.
    fn forget_array(&mut self, origin: ArrayId) {
        self.pending_exits.remove(&origin);
        self.bounds.remove(&origin);
        self.semantic_bounds.remove(&origin);
        self.lengths.remove(&origin);
        self.elements_full.remove(&origin);
    }

    /// The length term of the array an expression names as a local, if any.
    fn length_of_expr(&self, expr: &Expr) -> Option<Form> {
        Reference::array(expr).map(|reference| Form::term(Term::Length(reference)))
    }

    /// Forgets what a write to `target` can end: elements may be missing afterwards, or the length
    /// may differ. A container may hold a written array, so no container is known to hold only
    /// complete arrays any more.
    fn drop_written(&mut self, target: Target) {
        let references = &self.references;
        let kept = |other: &ArrayId| !target.reaches(*other, references.contains(other));
        self.pending_exits.retain(kept);
        self.semantic_bounds.retain(|other, _| kept(other));
        self.lengths.retain(|other, _| kept(other));
        self.drop_present(target);
    }

    /// Forgets what is known of one array. Its aliases are the caller's to name.
    fn drop_origin_fact(&mut self, origin: ArrayId) {
        self.forget_array(origin);
        self.elements_full.clear();
    }

    /// Forgets the elements a fill with a possible `null` can end: the positions stay occupied and
    /// the length stays, but no payload is known to be there.
    fn drop_present(&mut self, target: Target) {
        self.bounds
            .retain(|other, _| !target.reaches(*other, self.references.contains(other)));
        self.elements_full.clear();
    }

    /// `target` may have grown, and the other names of its array still have the earlier length.
    fn drop_other_lengths(&mut self, target: Target) {
        self.lengths.retain(|other, _| {
            Some(*other) == target.origin
                || !target.reaches(*other, self.references.contains(other))
        });
    }

    /// `target` was given an element that is not known to be a complete array.
    fn drop_full_elements(&mut self, target: Target) {
        self.elements_full
            .retain(|other| !target.reaches(*other, self.references.contains(other)));
    }

    /// A store into a row of `container` leaves the container's own elements in place. Any other
    /// array may be that row.
    fn drop_row_of(&mut self, container: ArrayId) {
        self.bounds.retain(|id, _| *id == container);
        self.semantic_bounds.retain(|id, _| *id == container);
        self.lengths.clear();
        self.pending_exits.clear();
        self.elements_full.clear();
    }

    fn drop_touched(&mut self, assigned: Option<BindingId>, effects: &write_effects::Effects) {
        let before = self.bounds.len();
        let before_semantic = self.semantic_bounds.len();
        self.bounds.retain(|_, bound| {
            !bound.prefix.terms().iter().any(|(term, _)| {
                term.touched(effects) || assigned.is_some_and(|binding| term.uses_binding(binding))
            })
        });
        self.semantic_bounds.retain(|_, bound| {
            !bound.prefix.terms().iter().any(|(term, _)| {
                term.touched(effects) || assigned.is_some_and(|binding| term.uses_binding(binding))
            })
        });
        if self.bounds.len() != before || self.semantic_bounds.len() != before_semantic {
            self.elements_full.clear();
        }
        self.lengths.retain(|_, form| {
            !form.terms().iter().any(|(term, _)| {
                term.touched(effects) || assigned.is_some_and(|binding| term.uses_binding(binding))
            })
        });
    }

    fn mark_complete(&mut self, origin: ArrayId, binding: BindingId) {
        let length = Form::term(Term::Length(Reference::Local(binding)));
        let full = Covered::from_prefix(length);
        self.bounds.insert(origin, full.clone());
        self.semantic_bounds.insert(origin, full);
    }

    pub(super) fn drop_all_bounds(&mut self) {
        self.pending_exits.clear();
        self.bounds.clear();
        self.semantic_bounds.clear();
        self.lengths.clear();
        self.elements_full.clear();
    }
}

/// Whether the `fill` with these arguments stores to every position.
pub(super) fn fills_whole(arguments: &[Expr]) -> bool {
    arguments.len() == 1
}

impl Walk<'_> {
    /// A linear form of a Number expression for the coverage proof, also for a parameter or
    /// other binding the range solve has no interval for yet.
    pub(super) fn coverage_linear(&self, expr: &Expr) -> Option<Form> {
        let mut kind = None;
        if let Some(form) = self.linear(expr, &mut kind, false)
            && kind != Some(IntegerKind::BigInt)
        {
            return Some(form);
        }
        // A symbolic reference is usable without an observed range. Arithmetic
        // is different: every intermediate Number operation must have an exact
        // range, or cancellation of rounded products/sums can name an index the
        // program never stored. The canonical linear walk above owns that proof.
        match &expr.kind {
            ExprKind::Local(id) if self.carriers.number_payloads.contains(&expr.id) => {
                Some(Form::term(Term::Value(Reference::Local(*id))))
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => Some(Form::term(Term::Length(Reference::array(receiver)?))),
            _ => None,
        }
    }

    pub(super) fn form_le(&self, left: &Form, right: &Form, state: &State) -> bool {
        let mut diff = left.clone();
        if diff.add(right, -1).is_none() {
            return false;
        }
        self.upper(&diff, state, DEPTH)
            .is_some_and(|bound| bound <= 0)
    }

    fn origin_prefix_covers_length(
        &self,
        origin: ArrayId,
        prefix: &Form,
        facts: &Coverage,
        state: &State,
    ) -> bool {
        if let Some(length) = facts.lengths.get(&origin)
            && self.form_le(length, prefix, state)
        {
            return true;
        }
        facts
            .origins
            .iter()
            .filter_map(|(&binding, &array)| (array == origin).then_some(binding))
            .any(|binding| {
                let length = Form::term(Term::Length(Reference::Local(binding)));
                self.form_le(&length, prefix, state)
            })
    }

    fn origin_is_full_on(
        &self,
        origin: ArrayId,
        bounds: &HashMap<ArrayId, Covered>,
        facts: &Coverage,
        state: &State,
    ) -> bool {
        bounds.get(&origin).is_some_and(|bound| {
            self.origin_prefix_covers_length(origin, &bound.prefix, facts, state)
        })
    }

    fn origin_is_full(&self, origin: ArrayId, facts: &Coverage, state: &State) -> bool {
        self.origin_is_full_on(origin, &facts.bounds, facts, state)
            || (facts.bounds.contains_key(&origin)
                && self.origin_prefix_covers_length(
                    origin,
                    &Form::term(Term::Covered(origin, Frontier::Prefix)),
                    facts,
                    state,
                ))
            || facts.exact_extent(origin).is_some_and(|end| {
                let tail = Term::Covered(origin, Frontier::Tail(end));
                if !state.relations.mentions(&tail)
                    || !facts.follows_frontier(origin, Frontier::Tail(end))
                {
                    return false;
                }
                let mut covered = Form::term(Term::Covered(origin, Frontier::Prefix));
                covered.add(&Form::term(tail), 1).is_some()
                    && self.form_le(&Form::default().with_constant(end), &covered, state)
            })
    }

    fn origin_is_semantically_full(
        &self,
        origin: ArrayId,
        facts: &Coverage,
        state: &State,
    ) -> bool {
        self.origin_is_full(origin, facts, state)
            || self.origin_is_full_on(origin, &facts.semantic_bounds, facts, state)
    }

    /// A call can carry an exact length and a conservative envelope of missing
    /// positions, not a second independent proof of the element domain.
    pub(super) fn array_presence_at(&self, expr: &Expr, state: &State) -> Presence {
        if !self.carriers.ordinary_arrays.contains(&expr.id)
            || self.carriers.reference_arrays.contains(&expr.id)
        {
            return Presence::Unknown;
        }
        if let Some(function) = typeudon_hir::actions::explicit_project_call(expr) {
            return self
                .observed
                .summary(&function)
                .map_or(Presence::Pending, |summary| summary.result_presence());
        }
        if let Some((ArrayElementKind::Scalar(_), items)) = expr.direct_array_literal() {
            // A spread can change both the length and the index of every later item.
            let Some(length) = crate::array_arguments::fresh_length(expr) else {
                return Presence::Unknown;
            };
            let present = |item: &ArrayItem| match item {
                ArrayItem::Element(value) => self.extents.value_present(value),
                ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => false,
            };
            let first = items.iter().position(|item| !present(item));
            let last = items.iter().rposition(|item| !present(item));
            return Presence::Known {
                length,
                start: first.map_or(length, |index| index as u32),
                end: last.map_or(length, |index| index as u32 + 1),
            };
        }
        state
            .coverage
            .origin_of(expr)
            .map_or(Presence::Unknown, |origin| {
                self.presence_of_origin(origin, state)
            })
    }

    fn presence_of_origin(&self, origin: ArrayId, state: &State) -> Presence {
        if state.coverage.pending_exits.contains(&origin) {
            return Presence::Pending;
        }
        let known = || {
            let length = state.coverage.lengths.get(&origin)?;
            let bound = state.coverage.bounds.get(&origin)?;
            if !length.terms().is_empty() {
                return None;
            }
            let length = u32::try_from(length.addend()).ok()?;
            if self.origin_is_full(origin, &state.coverage, state) {
                return Some(Presence::Known {
                    length,
                    start: length,
                    end: length,
                });
            }
            if !bound.prefix.terms().is_empty() {
                return None;
            }
            let covered = Form::term(Term::Covered(origin, Frontier::Prefix)).negated();
            let covered = self
                .upper(&covered, state, DEPTH)
                .and_then(|most| i64::try_from(-most).ok())
                .unwrap_or(0);
            let start = u32::try_from(bound.prefix.addend().max(covered))
                .ok()?
                .min(length);
            let end = bound
                .pending
                .last()
                .filter(|(_, right)| *right == i64::from(length))
                .and_then(|(left, _)| u32::try_from(*left).ok())
                .unwrap_or(length);
            (start <= end).then_some(Presence::Known { length, start, end })
        };
        known().unwrap_or(Presence::Unknown)
    }

    /// All proved group members name one physical scalar array, not independent origins.
    pub(super) fn seed_parameter_coverage(
        group: &[(usize, BindingId)],
        presence: Presence,
        state: &mut State,
    ) {
        if let Some(&(_, representative)) = group.first()
            && presence != Presence::Unknown
        {
            let origin = ArrayId::Parameter(representative);
            for &(_, binding) in group {
                state.coverage.bind(binding, Some(origin));
            }
            state.coverage.seed_exact(origin, presence);
        }
    }

    /// The caller guarantees no evaluation after the representative writes.
    /// Require actual local reads of the same binding or existing shared origin.
    pub(super) fn same_array_arguments(
        &self,
        arguments: &[Expr],
        group: &[(usize, BindingId)],
        state: &State,
    ) -> bool {
        let Some(first) = group.first().and_then(|(index, _)| arguments.get(*index)) else {
            return false;
        };
        let Some(first_binding) = first.direct_local() else {
            return false;
        };
        let origin = state
            .coverage
            .origin_of(first)
            .filter(|origin| matches!(origin, ArrayId::Allocation(_) | ArrayId::Parameter(_)));
        group.iter().all(|(index, _)| {
            arguments.get(*index).is_some_and(|actual| {
                actual.direct_local().is_some_and(|binding| {
                    binding == first_binding
                        || origin
                            .is_some_and(|origin| state.coverage.origin_of(actual) == Some(origin))
                })
            })
        })
    }

    pub(super) fn coverage_full_at(&self, expr: &Expr, state: &State) -> bool {
        if let Some(function) = typeudon_hir::actions::explicit_project_call(expr)
            && self
                .observed
                .summary(&function)
                .is_some_and(|summary| summary.full_result())
        {
            return true;
        }
        // The established length can be expressed through any binding that
        // names this same origin, not necessarily the spelling of the read.
        state
            .coverage
            .origin_of(expr)
            .is_some_and(|origin| self.origin_is_full(origin, &state.coverage, state))
    }

    fn semantic_coverage_full_at(&self, expr: &Expr, state: &State) -> bool {
        state
            .coverage
            .origin_of(expr)
            .is_some_and(|origin| self.origin_is_semantically_full(origin, &state.coverage, state))
    }

    pub(super) fn record_parameter_coverage(&mut self, state: &State) {
        if let (Some(binding), Some(old)) = (
            self.coverage_parameter,
            self.return_facts.parameter_presence,
        ) {
            let next = self.presence_of_origin(ArrayId::Parameter(binding), state);
            self.return_facts.parameter_presence = Some(old.join(next));
        }
    }

    pub(super) fn record_return_coverage(&mut self, value: Option<&Expr>, state: &State) {
        // A finalizer runs after the return value is chosen and may clear or shorten an array.
        let under_finalizer = self
            .frames
            .iter()
            .any(|frame| matches!(frame, loop_invariants::Frame::Finalized));
        let full =
            !under_finalizer && value.is_some_and(|value| self.coverage_full_at(value, state));
        self.return_facts.full_result = Some(self.return_facts.full_result.unwrap_or(true) && full);
        if let Some(old) = self.return_facts.presence {
            let presence = if under_finalizer {
                Presence::Unknown
            } else {
                value.map_or(Presence::Unknown, |value| {
                    self.array_presence_at(value, state)
                })
            };
            self.return_facts.presence = Some(old.join(presence));
        }
    }

    fn forget_covered_read(&mut self, read: ExprId) {
        self.analysis.full_covered.record(read, None);
        self.analysis.semantic_covered.record(read, None);
    }

    /// Joins what holds of the array where it is read with what earlier visits of the read found.
    pub(super) fn record_array_read(&mut self, expr: &Expr, state: &State) {
        if !(self.carriers.ordinary_arrays.contains(&expr.id)
            || self.carriers.reference_arrays.contains(&expr.id))
        {
            return;
        }
        let physical = self.coverage_full_at(expr, state);
        let semantic = physical || self.semantic_coverage_full_at(expr, state);
        self.analysis
            .full_covered
            .record(expr.id, physical.then_some(0));
        self.analysis
            .semantic_covered
            .record(expr.id, semantic.then_some(0));
    }

    /// The read of the iterable that each step of a `for...of` makes, where `body` is what an
    /// iteration does.
    ///
    /// Why not always the read above: a call's summary tells what its result holds when the call
    /// returns, and the steps read the array after that.
    pub(super) fn record_step_read(
        &mut self,
        iterable: &Expr,
        body: &write_effects::Effects,
        state: &State,
    ) {
        if typeudon_hir::actions::explicit_project_call(iterable).is_some() && body.writes_arrays()
        {
            self.forget_covered_read(iterable.id);
        } else {
            self.record_array_read(iterable, state);
        }
    }

    /// `index_inside_length` for a store that leaves the length as it is.
    fn index_below_length(&self, array: &Expr, index: &Expr, state: &State) -> bool {
        let next = self.coverage_linear(index).and_then(|mut index| {
            index.add(&Form::default().with_constant(1), 1)?;
            Some(index)
        });
        next.is_some_and(|next| self.form_inside_length(array, &next, state))
    }

    fn index_inside_length(&self, array: &Expr, index: &Expr, state: &State) -> bool {
        self.coverage_linear(index)
            .is_some_and(|index| self.form_inside_length(array, &index, state))
    }

    fn form_inside_length(&self, array: &Expr, index: &Form, state: &State) -> bool {
        // No more elements are present than the array is long.
        let covered = state
            .coverage
            .origin_of(array)
            .filter(|&origin| state.coverage.follows(origin))
            .is_some_and(|origin| {
                self.form_le(
                    index,
                    &Form::term(Term::Covered(origin, Frontier::Prefix)),
                    state,
                )
            });
        covered
            || Reference::array(array).is_some_and(|reference| {
                self.form_le(index, &Form::term(Term::Length(reference)), state)
            })
            || state
                .coverage
                .evaluated_length(array)
                .is_some_and(|length| self.form_le(index, length, state))
    }

    /// A direct element store keeps the old exact extent when strictly inside it.
    /// An exact next-index store instead grows it by one; no gap is inferred.
    fn store_exact_extent(&self, origin: ArrayId, index: &Expr, state: &State) -> Option<Form> {
        let length = state.coverage.lengths.get(&origin)?;
        let mut next = self.coverage_linear(index)?;
        next.add(&Form::default().with_constant(1), 1)?;
        if self.form_le(&next, length, state) {
            return Some(length.clone());
        }
        let range = literal_range(index)?;
        if range.kind == IntegerKind::BigInt || !range.array_index() || range.min != range.max {
            return None;
        }
        let index = Form::default().with_constant(range.min);
        (self.form_le(&index, length, state) && self.form_le(length, &index, state)).then_some(next)
    }

    /// The exact index a direct present store may add to coverage, provided the
    /// store is inside or exactly appends to the known extent and the existing prefix is constant.
    fn constant_present_index(
        &self,
        origin: ArrayId,
        bound: &Form,
        index: &Expr,
        state: &State,
    ) -> Option<i64> {
        let range = literal_range(index)?;
        if !bound.terms().is_empty()
            || range.kind == IntegerKind::BigInt
            || !range.array_index()
            || range.min != range.max
        {
            return None;
        }
        let index = Form::default().with_constant(range.min);
        let length = state.coverage.lengths.get(&origin)?;
        self.form_le(&index, length, state).then_some(range.min)
    }

    fn covered_after_store(
        &self,
        origin: ArrayId,
        index: &Expr,
        value: Option<&Expr>,
        plain: bool,
        state: &State,
    ) -> Option<Covered> {
        let mut bound = state.coverage.bounds.get(&origin)?.clone();
        if plain
            && value.is_some_and(crate::effects::reads_only)
            && let Some(index) = self.constant_present_index(origin, &bound.prefix, index, state)
        {
            bound.record_constant(index);
        } else {
            // A store beyond the exact direct-write proof must not carry
            // auxiliary intervals into a later completion.
            bound.pending.clear();
        }
        Some(bound)
    }

    fn root_origin_state(&self, expr: &Expr, state: &State) -> Option<ArrayId> {
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                self.root_origin_state(array, state)
            }
            _ => state.coverage.origin_of(expr),
        }
    }

    pub(super) fn bind_array_coverage(&self, binding: BindingId, value: &Expr, state: &mut State) {
        let origin = state.coverage.origin_of(value);
        // A private list may grow while remaining completely covered. Express
        // the full prefix by its actual current length, not the literal's
        // initial constant: a proved present non-gap store preserves it.
        let complete = origin.filter(|&origin| {
            self.carriers.list_arrays.contains(&binding)
                && self.origin_is_full(origin, &state.coverage, state)
        });
        state.coverage.bind(binding, origin);
        if let Some(origin) = complete {
            state.coverage.mark_complete(origin, binding);
        }
    }

    fn fresh_coverage_origin(&mut self, origin: ArrayId, state: &mut State) {
        let may_repeat = !self.coverage_seen_origins.insert(origin);
        state.coverage.fresh_origin(origin, may_repeat);
        // What was covered of the array this site or binding named before is not of this one.
        state.relations.retain_covered(|array, _| array != origin);
        if self.holds_references(origin) {
            state.coverage.references.insert(origin);
        }
    }

    /// Whether the array is known to be one of arrays or objects.
    fn holds_references(&self, origin: ArrayId) -> bool {
        match origin {
            ArrayId::Allocation(made) => self.carriers.reference_arrays.contains(&made),
            ArrayId::Element(_) | ArrayId::Parameter(_) | ArrayId::Overwritten(_) => false,
        }
    }

    fn coverage_target(&self, array: &Expr, state: &State) -> Target {
        Target {
            origin: state.coverage.origin_of(array),
            scalar: self.carriers.scalar_arrays.contains(&array.id),
        }
    }

    pub(super) fn seed_for_of_coverage(
        &mut self,
        binding: BindingId,
        iterable: &Expr,
        state: &mut State,
    ) {
        let Some(origin) = state.coverage.origin_of(iterable) else {
            return;
        };
        if !self.coverage_full_at(iterable, state)
            || !state.coverage.elements_full.contains(&origin)
        {
            return;
        }
        let element = ArrayId::Element(binding);
        // The next loop iteration may receive a different row; old aliases of
        // the loop binding are not identities of this row.
        self.fresh_coverage_origin(element, state);
        state.coverage.origins.insert(binding, element);
        state.coverage.bounds.insert(
            element,
            Covered::from_prefix(Form::term(Term::Length(Reference::Local(binding)))),
        );
    }

    /// An exact Number, either a closed constant or a singleton integer range.
    pub(super) fn exact_number(&self, expr: &Expr, state: &State) -> Option<f64> {
        if let Some(typeudon_hir::constant::Constant::Number(number)) =
            typeudon_hir::constant::closed(expr)
        {
            return Some(number);
        }
        let form = self.coverage_linear(expr)?;
        let high = self.upper(&form, state, DEPTH)?;
        let low = self.upper(&form.scaled(-1)?, state, DEPTH)?.checked_neg()?;
        (low == high).then_some(i64::try_from(high).ok()? as f64)
    }

    /// Exact Number bounds clamped by the shared ECMAScript relative-index evaluator.
    fn fill_interval(
        &self,
        origin: ArrayId,
        arguments: &[Expr],
        state: &State,
    ) -> Option<(i64, i64)> {
        if !arguments.iter().all(crate::effects::reads_only) {
            return None;
        }
        let length = state.coverage.lengths.get(&origin)?;
        if !length.terms().is_empty() {
            return None;
        }
        let length = length.addend();
        if !(0..=i64::from(i32::MAX)).contains(&length) {
            return None;
        }
        let clamp = |offset: Option<&Expr>, default| {
            let Some(offset) = offset else {
                return Some(default);
            };
            let relative = |number| {
                i64::try_from(typeudon_hir::constant::relative_index(
                    number,
                    length as usize,
                ))
                .ok()
            };
            if matches!(
                typeudon_hir::constant::closed(offset),
                Some(typeudon_hir::constant::Constant::Undefined)
            ) {
                return Some(default);
            }
            relative(self.exact_number(offset, state)?)
        };
        Some((
            clamp(arguments.get(1), 0)?,
            clamp(arguments.get(2), length)?,
        ))
    }

    fn apply_fill_coverage(
        &mut self,
        receiver: &Expr,
        arguments: &[Expr],
        state: &mut State,
        effects: &write_effects::Effects,
        assigned: Option<BindingId>,
    ) {
        self.replace_all(receiver, arguments, state);
        let target = self.coverage_target(receiver, state);
        let origin = target.origin;
        let value = arguments.first();
        let value_full = value.is_some_and(|value| self.coverage_full_at(value, state));
        let physically_present =
            value.is_some_and(|value| self.extents.value_present(value) || value_full);
        let defines_elements = physically_present
            || value.is_some_and(|value| self.extents.value_never_undefined(value));
        let kept_physical = origin.and_then(|origin| {
            let bound = state.coverage.bounds.get(&origin)?.clone();
            let complete = self.origin_is_full(origin, &state.coverage, state);
            Some((origin, bound, complete))
        });
        let kept_semantic = origin.and_then(|origin| {
            let bound = state.coverage.semantic_bounds.get(&origin)?.clone();
            let complete = self.origin_is_semantically_full(origin, &state.coverage, state);
            Some((origin, bound, complete))
        });
        let physical_complete = kept_physical.as_ref().is_some_and(|(_, _, full)| *full);
        let semantic_complete = kept_semantic.as_ref().is_some_and(|(_, _, full)| *full);
        let interval = origin.and_then(|origin| self.fill_interval(origin, arguments, state));
        state.coverage.drop_touched(assigned, effects);
        if let Some(origin) = origin {
            if defines_elements {
                if !physically_present {
                    state.coverage.drop_present(target);
                    self.analysis.full_covered.record(receiver.id, None);
                }
                if fills_whole(arguments) {
                    let length = state
                        .coverage
                        .length_of_expr(receiver)
                        .or_else(|| {
                            state
                                .coverage
                                .binding_of(origin)
                                .map(|binding| Form::term(Term::Length(Reference::Local(binding))))
                        })
                        .or_else(|| state.coverage.lengths.get(&origin).cloned());
                    if let Some(length) = length {
                        if physically_present {
                            state
                                .coverage
                                .bounds
                                .insert(origin, Covered::from_prefix(length.clone()));
                        }
                        state
                            .coverage
                            .semantic_bounds
                            .insert(origin, Covered::from_prefix(length));
                        if physically_present && value_full {
                            state.coverage.elements_full.insert(origin);
                        } else {
                            state.coverage.elements_full.remove(&origin);
                        }
                    } else if physically_present {
                        state.coverage.drop_written(target);
                    } else {
                        state.coverage.semantic_bounds.remove(&origin);
                    }
                } else if physically_present && !physical_complete {
                    if let Some((_, mut bound, _)) = kept_physical
                        && let Some((start, end)) = interval
                        && bound.prefix.terms().is_empty()
                    {
                        bound.record_interval(start, end);
                        state.coverage.bounds.insert(origin, bound.clone());
                        state.coverage.semantic_bounds.insert(origin, bound);
                        state.coverage.elements_full.remove(&origin);
                    } else {
                        state.coverage.drop_written(target);
                        self.forget_covered_read(receiver.id);
                    }
                } else if defines_elements && !physically_present && !semantic_complete {
                    if let Some((_, mut bound, _)) = kept_semantic
                        && let Some((start, end)) = interval
                        && bound.prefix.terms().is_empty()
                    {
                        bound.record_interval(start, end);
                        state.coverage.semantic_bounds.insert(origin, bound);
                    } else {
                        state.coverage.semantic_bounds.remove(&origin);
                    }
                }
                if physically_present && !value_full {
                    state.coverage.drop_full_elements(target);
                }
            } else {
                state.coverage.drop_written(target);
                self.forget_covered_read(receiver.id);
            }
        } else if receiver_is_new_array(receiver) {
            // A direct `new Array(n).fill(v)` has no local name; its value is complete
            // and its length is recorded on the allocation.
        } else {
            state.coverage.drop_written(target);
        }
    }

    /// A dense scalar splice preserves every retained position and creates a fresh
    /// dense deleted array. Only the exact captured origin and extent can be
    /// re-established after the shared write-effect invalidation.
    fn splice_receipt(
        &self,
        receiver: &Expr,
        arguments: &[Expr],
        state: &State,
    ) -> Option<(ArrayId, u32, u32)> {
        let inserted = crate::host_effects::host_effect(&HostCall::ArraySplice)
            .receiver_elements
            .operands(arguments);
        if !self.carriers.ordinary_arrays.contains(&receiver.id)
            || self.carriers.reference_arrays.contains(&receiver.id)
            || !arguments.iter().all(crate::effects::reads_only)
            || inserted
                .clone()
                .any(|value| !self.extents.value_present(value))
        {
            return None;
        }
        let origin = state.coverage.origin_of(receiver)?;
        if !matches!(origin, ArrayId::Allocation(_) | ArrayId::Parameter(_))
            || !self.origin_is_full(origin, &state.coverage, state)
        {
            return None;
        }
        let length = state.coverage.lengths.get(&origin)?;
        if !length.terms().is_empty() {
            return None;
        }
        let length = usize::try_from(length.addend()).ok()?;
        if length > i32::MAX as usize {
            return None;
        }
        let number = |value: &Expr| {
            if matches!(
                typeudon_hir::constant::closed(value),
                Some(typeudon_hir::constant::Constant::Undefined)
            ) {
                Some(0.0)
            } else {
                self.exact_number(value, state)
            }
        };
        let start = arguments.first().map_or(Some(0), |value| {
            Some(typeudon_hir::constant::relative_index(
                number(value)?,
                length,
            ))
        })?;
        let remaining = length - start;
        let deleted = match arguments.len() {
            0 => 0,
            1 => remaining,
            _ => typeudon_hir::constant::clamped_count(number(&arguments[1])?, remaining),
        };
        let retained = (length - deleted).checked_add(inserted.count())?;
        if retained > i32::MAX as usize {
            return None;
        }
        Some((
            origin,
            u32::try_from(retained).ok()?,
            u32::try_from(deleted).ok()?,
        ))
    }

    fn apply_splice_coverage(
        &mut self,
        expr: &Expr,
        receiver: &Expr,
        arguments: &[Expr],
        state: &mut State,
        effects: &write_effects::Effects,
        assigned: Option<BindingId>,
    ) {
        let target = self.coverage_target(receiver, state);
        let receipt = self.splice_receipt(receiver, arguments, state);
        state.coverage.drop_touched(assigned, effects);
        let result = ArrayId::Allocation(expr.id);
        if let Some((origin, retained, deleted)) = receipt {
            state.coverage.drop_written(target);
            state.end_uncovered();
            self.fresh_coverage_origin(result, state);
            // On a repeated site the old receiver can be the previous result.
            // Its aliases have just been forgotten; only the new result can
            // use that abstract allocation identity.
            if origin != result {
                state.coverage.seed_exact(
                    origin,
                    Presence::Known {
                        length: retained,
                        start: retained,
                        end: retained,
                    },
                );
            }
            state.coverage.seed_exact(
                result,
                Presence::Known {
                    length: deleted,
                    start: deleted,
                    end: deleted,
                },
            );
        } else {
            state.coverage.drop_all_bounds();
            self.fresh_coverage_origin(result, state);
            state.coverage.drop_origin_fact(result);
            self.forget_covered_read(receiver.id);
            for argument in arguments {
                self.forget_covered_read(argument.id);
            }
        }
    }

    fn project_exit_coverage(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        state: &State,
    ) -> Option<(ArrayId, Presence)> {
        let shape = self.carriers.shapes.get(&function)?;
        if !shape.coverage_exit {
            return None;
        }
        let group = &shape.coverage_parameters;
        let &(index, _) = group.first()?;
        if !arguments
            .iter()
            .skip(index + 1)
            .all(crate::effects::reads_only)
            || (group.len() > 1 && !self.same_array_arguments(arguments, group, state))
        {
            return None;
        }
        let actual = arguments.get(index)?;
        let origin = state.coverage.origin_of(actual)?;
        if !matches!(origin, ArrayId::Allocation(_) | ArrayId::Parameter(_)) {
            return None;
        }
        let input = self.array_presence_at(actual, state);
        let exit = self.observed.summary(&function)?.parameter_presence();
        match (input, exit) {
            (Presence::Unknown, _) | (_, Presence::Unknown) => None,
            (Presence::Pending, _) | (_, Presence::Pending) => Some((origin, Presence::Pending)),
            (_, known) => Some((origin, known)),
        }
    }

    /// Indexed assignment evaluates its receiver, then index, then RHS before the store.
    /// A proof about the post-evaluation name must still describe the captured reference.
    fn coverage_store_operands_survive(
        &self,
        array: &Expr,
        index: &Expr,
        value: Option<&Expr>,
        state: &State,
    ) -> bool {
        let stable = |operand: &Expr| {
            crate::effects::reads_only(operand)
                || Reference::array(array)
                    .is_some_and(|reference| self.leaves_name(&reference, operand))
        };
        stable(index)
            && value.is_none_or(|value| {
                crate::effects::reads_only(value)
                    || (stable(value) && self.room_survives(array, index, value, state))
            })
    }

    /// Moves the coverage along the write `expr` of the element at `index` of `array`.
    fn store_coverage(
        &mut self,
        expr: &Expr,
        (array, index): (&Expr, &Expr),
        write: typeudon_hir::write::Write<'_>,
        state: &mut State,
        effects: &write_effects::Effects,
    ) {
        let value = write.operand();
        let plain = write.stored.is_some();
        let fills = write.stores_into_absent();
        // The operands and RHS have already been walked. The store of a
        // numeric own property changes neither element presence nor length.
        if self.analysis.numeric_property_key(index) {
            return;
        }
        self.replace_position(array, index, value, state);
        if !self.coverage_store_operands_survive(array, index, value, state) {
            state.coverage.drop_touched(None, effects);
            state.coverage.drop_all_bounds();
            self.forget_covered_read(array.id);
            return;
        }
        let target = self.coverage_target(array, state);
        let origin = target.origin;
        let value_full = value.is_some_and(|value| self.coverage_full_at(value, state));
        let present = value.is_none_or(|value| self.extents.value_present(value)) || value_full;
        // A compound store whose target holds a defined element replaces it.
        let replaces = self.extents.target_defined(expr);
        let below = replaces || self.index_below_length(array, index, state);
        let inside = below || (fills && self.index_inside_length(array, index, state));
        let exact_extent = origin.and_then(|origin| {
            if replaces {
                state.coverage.lengths.get(&origin).cloned()
            } else {
                self.store_exact_extent(origin, index, state)
            }
        });
        let value_present_number = self.carriers.number_payloads.contains(&expr.id);
        let preserve = present && inside && (plain || value_present_number);
        let kept_bound = origin
            .filter(|_| preserve)
            .and_then(|origin| self.covered_after_store(origin, index, value, plain, state));
        let kept_values = origin
            .filter(|_| preserve)
            .is_some_and(|origin| state.coverage.elements_full.contains(&origin));
        state.coverage.drop_touched(None, effects);
        if let Some(origin) = origin {
            if let Some(extent) =
                exact_extent.filter(|_| preserve && state.coverage.lengths.contains_key(&origin))
            {
                state.coverage.lengths.insert(origin, extent);
            } else {
                state.coverage.lengths.remove(&origin);
            }
        }
        if !preserve {
            self.forget_covered_read(array.id);
        }
        match origin {
            Some(origin) if preserve => {
                if let Some(bound) = kept_bound {
                    state.coverage.bounds.insert(origin, bound);
                    if fills {
                        self.cover_store(origin, index, state);
                    }
                }
                if !below {
                    state.coverage.drop_other_lengths(target);
                }
                if !value_full {
                    state.coverage.drop_full_elements(target);
                } else if kept_values {
                    state.coverage.elements_full.insert(origin);
                } else {
                    state.coverage.elements_full.remove(&origin);
                }
            }
            Some(_) => state.coverage.drop_written(target),
            None => match self.root_origin_state(array, state) {
                Some(container) => state.coverage.drop_row_of(container),
                None => state.coverage.drop_written(target),
            },
        }
    }

    /// Moves the coverage along the write or call just walked.
    pub(super) fn apply_coverage(
        &mut self,
        expr: &Expr,
        state: &mut State,
        effects: &write_effects::Effects,
        assigned: Option<BindingId>,
    ) {
        let before: Vec<_> = state
            .coverage
            .bounds
            .keys()
            .map(|&array| (array, state.coverage.exact_extent(array)))
            .collect();
        self.transfer_coverage(expr, state, effects, assigned);
        if before.iter().any(|&(array, end)| {
            !state.coverage.bounds.contains_key(&array)
                || end.is_some() && state.coverage.exact_extent(array) != end
        }) {
            state.end_uncovered();
        }
    }

    fn transfer_coverage(
        &mut self,
        expr: &Expr,
        state: &mut State,
        effects: &write_effects::Effects,
        assigned: Option<BindingId>,
    ) {
        if let Some((ArrayElementKind::Scalar(_), _)) = expr.direct_array_literal() {
            let origin = ArrayId::Allocation(expr.id);
            let presence = self.array_presence_at(expr, state);
            self.fresh_coverage_origin(origin, state);
            state.coverage.seed_exact(origin, presence);
            state.coverage.drop_touched(assigned, effects);
            if effects.writes_arrays() {
                state.coverage.drop_all_bounds();
            }
            return;
        }
        if let Some(write) = expr.write()
            && let Some(operands) = write.target.index_operands()
        {
            self.store_coverage(expr, operands, write, state, effects);
            return;
        }
        match &expr.kind {
            ExprKind::Array { items, .. } => {
                let origin = ArrayId::Allocation(expr.id);
                if let [ArrayItem::Spread(source)] = items.as_slice()
                    && self.coverage_full_at(source, state)
                {
                    self.fresh_coverage_origin(origin, state);
                    if let Some(src_origin) = state.coverage.origin_of(source) {
                        if state.coverage.elements_full.contains(&src_origin) {
                            state.coverage.elements_full.insert(origin);
                        }
                        if let Some(length) = state.coverage.lengths.get(&src_origin).cloned() {
                            state.coverage.lengths.insert(origin, length);
                        }
                        if let Some(bound) = state.coverage.bounds.get(&src_origin).cloned() {
                            state.coverage.bounds.insert(origin, bound.clone());
                            state.coverage.semantic_bounds.insert(origin, bound);
                        } else if let Some(bound) =
                            state.coverage.semantic_bounds.get(&src_origin).cloned()
                        {
                            state.coverage.semantic_bounds.insert(origin, bound);
                        }
                        state
                            .coverage
                            .seed_exact(origin, self.presence_of_origin(src_origin, state));
                    }
                }
                state.coverage.drop_touched(assigned, effects);
                if effects.writes_arrays() {
                    state.coverage.drop_all_bounds();
                }
            }
            ExprKind::New {
                target: NewTarget::Array(_),
                arguments,
            } => {
                let origin = ArrayId::Allocation(expr.id);
                self.fresh_coverage_origin(origin, state);
                if let [length] = arguments.as_slice()
                    && let Some(form) = self.coverage_linear(length)
                {
                    state.coverage.lengths.insert(origin, form);
                }
                state.coverage.elements_full.insert(origin);
                state.coverage.drop_touched(assigned, effects);
                if effects.writes_arrays() {
                    state.coverage.drop_all_bounds();
                }
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => match target {
                Place::Local(binding) => {
                    if *operator == AssignmentOperator::Assign {
                        self.bind_array_coverage(*binding, value, state);
                    }
                    state.coverage.drop_touched(assigned, effects);
                    if effects.writes_arrays() {
                        state.coverage.drop_all_bounds();
                    }
                }
                Place::Index { .. } | Place::Field { .. } | Place::Module(_) => {
                    state.coverage.drop_touched(assigned, effects);
                    if effects.writes_arrays() {
                        state.coverage.drop_all_bounds();
                    }
                }
            },
            ExprKind::Update { .. } => {
                state.coverage.drop_touched(assigned, effects);
                if effects.writes_arrays() {
                    state.coverage.drop_all_bounds();
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayFill),
                receiver: Some(receiver),
                arguments,
            } => self.apply_fill_coverage(receiver, arguments, state, effects, assigned),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArraySplice),
                receiver: Some(receiver),
                arguments,
            } => self.apply_splice_coverage(expr, receiver, arguments, state, effects, assigned),
            ExprKind::Await(_) | ExprKind::PromiseThen { .. } => {
                state.coverage.forget_bounds();
            }
            _ => {
                let exit = if let ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    arguments,
                    ..
                } = &expr.kind
                    && effects.writes_arrays()
                {
                    self.project_exit_coverage(*function, arguments, state)
                } else {
                    None
                };
                if let ExprKind::Call {
                    receiver,
                    arguments,
                    ..
                } = &expr.kind
                    && effects.writes_arrays()
                {
                    if let Some(receiver) = receiver {
                        self.forget_covered_read(receiver.id);
                    }
                    for argument in arguments {
                        self.forget_covered_read(argument.id);
                    }
                }
                // A complete private allocation that this evaluation cannot name remains
                // complete. The same unreachable-name proof already keeps its length relations.
                let mut complete: Vec<_> = if effects.writes_arrays() {
                    state
                        .coverage
                        .origins
                        .iter()
                        .filter_map(|(&binding, &origin)| {
                            (assigned != Some(binding)
                                && self.carriers.private_arrays.contains(&binding)
                                && self.origin_is_full(origin, &state.coverage, state))
                            .then_some((origin, binding))
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                if !complete.is_empty() && self.mentions_unreached_array(expr) {
                    complete.clear();
                }
                state.coverage.drop_touched(assigned, effects);
                if effects.writes_arrays() {
                    state.coverage.drop_all_bounds();
                    for (origin, binding) in complete {
                        state.coverage.mark_complete(origin, binding);
                    }
                    state.end_uncovered();
                    if let Some((origin, presence)) = exit {
                        state.coverage.seed_exact(origin, presence);
                    }
                }
            }
        }
    }

    /// Raises the covered length of `array` past a present store at `index` that leaves no gap
    /// below it. Why not one the exact intervals already hold: a relation would only repeat them.
    fn cover_store(&self, array: ArrayId, index: &Expr, state: &mut State) {
        let covered = Form::term(Term::Covered(array, Frontier::Prefix));
        let Some(index) = self.coverage_linear(index) else {
            return;
        };
        let held = index.terms().is_empty()
            && state
                .coverage
                .covered_from(array, Frontier::Prefix)
                .is_some_and(|least| index.addend() < least);
        if !held && self.form_le(&index, &covered, state) {
            state.relations.cover(array, Frontier::Prefix, &index);
        }
        let Some(end) = state.coverage.exact_extent(array) else {
            return;
        };
        let tail = Term::Covered(array, Frontier::Tail(end));
        if !state.relations.mentions(&tail) {
            return;
        }
        // Reflect a proved in-bounds index in the fixed extent. Both ends
        // use the same gap-free store rule.
        let mut reflected = Form::default().with_constant(end - 1);
        if reflected.add(&index, -1).is_some()
            && self.form_le(&Form::default(), &index, state)
            && self.form_le(&Form::default(), &reflected, state)
            && self.form_le(&reflected, &Form::term(tail.clone()), state)
        {
            state
                .relations
                .cover(array, Frontier::Tail(end), &reflected);
        }
    }

    /// How far each written local, at its exact entry value, is from the covered length of each
    /// array that is not complete where a loop is entered. The loop's search assumes them at the
    /// head and keeps those that every edge back proves, as any relation.
    pub(super) fn uncovered_relations(
        &self,
        initial: &State,
        entries: &[(BindingId, Range)],
    ) -> Vec<(Form, i64)> {
        let mut found = Vec::new();
        let overwritten = initial.coverage.overwritten.keys();
        let mut arrays: Vec<ArrayId> = initial.coverage.bounds.keys().copied().collect();
        arrays.extend(overwritten.copied().map(ArrayId::Overwritten));
        arrays.sort_unstable();
        for array in arrays {
            if self.origin_is_full(array, &initial.coverage, initial) {
                continue;
            }
            for (local, range) in entries.iter().filter(|(_, range)| range.min == range.max) {
                let form = Form::difference(
                    &Term::Value(Reference::Local(*local)),
                    &Term::Covered(array, Frontier::Prefix),
                );
                if let Some(bound) = self
                    .upper(&form, initial, DEPTH)
                    .and_then(|bound| i64::try_from(bound).ok())
                {
                    found.push((form, bound));
                }
                if let Some(end) = initial.coverage.exact_extent(array)
                    && let Some(tail) = initial.coverage.covered_from(array, Frontier::Tail(end))
                    && range.min >= 0
                    && range.min < end
                    && range.min == end - 1 - tail
                {
                    let mut form = Form::term(Term::Value(Reference::Local(*local))).negated();
                    let term = Term::Covered(array, Frontier::Tail(end));
                    if form.add(&Form::term(term), -1).is_some() {
                        // The entry is just before a present tail. Every actual
                        // back edge must independently preserve this relation.
                        found.push((form, 1 - end));
                    }
                }
            }
        }
        found
    }

    /// Takes from what a loop head assumes of the arrays whatever an edge back to it does not
    /// bring, and tells whether that was anything.
    pub(super) fn weaken_coverage(&self, head: &mut Coverage, edges: &[State]) -> bool {
        let before = head.clone();
        for edge in edges {
            // An edge may state a prefix in another form that is no shorter.
            let no_shorter = |held: &HashMap<ArrayId, Covered>,
                              back: &HashMap<ArrayId, Covered>|
             -> Vec<(ArrayId, Covered)> {
                held.iter()
                    .filter_map(|(&array, held)| {
                        let back = &back.get(&array)?.prefix;
                        ((!held.prefix.terms().is_empty() || !back.terms().is_empty())
                            && self.form_le(&held.prefix, back, edge))
                        .then(|| (array, Covered::from_prefix(held.prefix.clone())))
                    })
                    .collect()
            };
            let physical = no_shorter(&head.bounds, &edge.coverage.bounds);
            let semantic = no_shorter(&head.semantic_bounds, &edge.coverage.semantic_bounds);
            head.join(&edge.coverage);
            head.bounds.extend(physical);
            head.semantic_bounds.extend(semantic);
        }
        *head != before
    }

    /// What holds of the arrays where a loop is left: what every edge out of it brings.
    pub(super) fn coverage_after(edges: &[State]) -> Coverage {
        let mut edges = edges.iter().filter(|edge| edge.live);
        let Some(first) = edges.next() else {
            return Coverage::default();
        };
        edges.fold(first.coverage.clone(), |mut all, edge| {
            all.join(&edge.coverage);
            all
        })
    }

    /// The coverage after a `switch`, whose bodies are walked on their own: what none of them
    /// may have written.
    pub(super) fn settle_switch_coverage(
        writes: &super::Writes,
        effects: &write_effects::Effects,
        state: &mut State,
    ) {
        if effects.writes_arrays() {
            state.coverage.clear();
        } else {
            for binding in &writes.0 {
                state.coverage.forget_binding(*binding);
            }
            state.coverage.drop_touched(None, effects);
        }
        state.end_uncovered();
    }
}

fn receiver_is_new_array(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::New {
            target: NewTarget::Array(_),
            ..
        }
    )
}
