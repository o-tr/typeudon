//! Facts a `while` loop keeps: hypotheses taken from the state that enters the loop, assumed at
//! the loop head and kept only when every path back to the head proves them again.
//!
//! A range hypothesis says a local the loop writes never falls below its least entry value and
//! never wraps. A relation hypothesis is a relation that held on entry, restated over each local
//! the loop writes. The body is walked under the hypotheses; one that fails at the end of the
//! body or at a `continue` is dropped and the body is walked again, so the facts of the final
//! walk rest only on hypotheses that are inductive.
use super::bitwise;
use super::envelopes::{Envelope, Envelopes, Subject};
use super::relations::{Form, Term};
use super::*;

/// What a `break` or `continue` leaves from. A `switch` takes the `break` inside it and passes a
/// `continue` on to the loop around it; a jump out of a `try` runs its finalizer on the way.
pub(super) enum Frame {
    Switch,
    Loop,
    Finalized,
    Checked {
        breaks: Vec<State>,
        continues: Vec<State>,
    },
}

/// The tables a walk writes, so that a walk under a hypothesis that failed leaves nothing behind.
/// Function-wide expression tables hold journal marks instead of snapshots. A retry restores
/// the marks without releasing them; a successful walk releases them without undoing its writes.
#[derive(Clone)]
pub(super) struct Tables {
    pub(super) ranges: usize,
    pub(super) unknown: usize,
    pub(super) stores: StoreMark,
    pub(super) old_stores: StoreMark,
    pub(super) pushes: StoreMark,
    pub(super) dead_statements: usize,
    pub(super) dead_branches: usize,
    pub(super) live_branches: usize,
    pub(super) room: (usize, usize),
    pub(super) when_defined: usize,
    pub(super) parameter_forms: usize,
    pub(super) set_room: (usize, usize),
    pub(super) bound_room: (usize, usize),
    pub(super) range_room: (usize, usize),
    pub(super) view_room: (usize, usize),
    pub(super) local_length: (usize, usize),
    pub(super) store_room: (usize, usize),
    pub(super) read_present: (usize, usize),
    pub(super) full_covered: (usize, usize),
    pub(super) semantic_covered: (usize, usize),
    pub(super) index_from_zero: (usize, usize),
    pub(super) below_cursor: (usize, usize),
    pub(super) nonempty_removals: (usize, usize),
    pub(super) trips: (usize, usize),
    pub(super) invariants: (usize, usize),
    pub(super) calls: usize,
    pub(super) return_facts: ReturnFacts,
    pub(super) defined_expressions: usize,
}

/// Per local a search started with: the range it started with and the head range it ended with.
pub(super) type SearchHeads = HashMap<BindingId, SearchHead>;
/// What a search of a loop started with for a local and what its head ended with: `None` where
/// the search gave that up.
#[derive(Clone, Copy)]
pub(super) struct SearchHead {
    entry: Range,
    head: Option<Range>,
    entry_fact: Option<stride::Congruence>,
    fact: Option<stride::Congruence>,
}

pub(super) type Relation = (Vec<(Term, i64)>, i64);
#[derive(Clone, Default, PartialEq)]
pub(super) struct Hypotheses {
    pub(super) progress: Option<one_way::Advance>,
    ranges: Vec<(BindingId, Range)>,
    // Candidates in the same domain as the state's Entry. A failed edge widens
    // the residue by GCD, or loses it if exact integrality itself is not proved.
    congruences: Vec<(BindingId, stride::Congruence)>,
    /// `(counter, amount)`: the counter is a multiple of the immutable amount where the loop is
    /// entered and is assumed to be one at its head again, as the edges back are checked for.
    multiples: Vec<(BindingId, BindingId)>,
    /// The range each written local has where the loop is entered.
    entries: HashMap<BindingId, Range>,
    relations: Vec<Relation>,
    /// Bounds of accumulating locals by a counter of the loop, proposed once their ranges widen.
    envelopes: Envelopes,
    /// What the loop's tests and guards compare each local with, which its head range may stop at.
    guards: Guards,
    /// The head ranges the search proved, which a search that ends keeps for its caller.
    heads: Vec<(BindingId, Range)>,
    head_congruences: Vec<(BindingId, stride::Congruence)>,
    /// The hulls of arrays (`Term::Elem`) that the loop did not keep: an edge out of the body
    /// holds a wider one, or none.
    lost: Vec<lengths::Reference>,
    /// The hulls the head was verified to hold, which the state after the loop takes back.
    hulls: Vec<(lengths::Reference, Range)>,
    /// What the head assumes of the arrays' coverage, and after the search what holds of it where
    /// the loop is left.
    coverage: coverage::Coverage,
}
/// The integer literals and the other locals each local is compared with.
#[derive(Clone, Default, PartialEq)]
struct Guards {
    literals: HashMap<BindingId, Vec<i64>>,
    peers: HashMap<BindingId, Vec<BindingId>>,
    /// The other operands of those comparisons that are no local and no literal (an array length,
    /// a field): their ranges are read once the loop has been walked.
    operands: HashMap<BindingId, Vec<ExprId>>,
    /// The same, for an operand whose range is what its representation allows: an element count
    /// of a collection.
    counts: HashMap<BindingId, Vec<Range>>,
    /// The operands each local is combined with by `|` or `^`, which set no bit above the
    /// highest bit of either side, so that a head of one stops at a run of one bits.
    masks: HashMap<BindingId, Vec<ExprId>>,
    /// Literal divisors of a remainder: a local that is assigned `x % c` stops at `c - 1`, but no
    /// comparison names it, so the head range could only jump to the end of its kind.
    divisors: Vec<i64>,
    /// The locals whose value each local is given as it is (`x = y`), which holds `x` wherever
    /// it lets `y` be although no comparison names `x`.
    copies: HashMap<BindingId, Vec<BindingId>>,
    /// The pairs of a value or an array's length, by what each is read from, that the loop
    /// calculates with or compares in one expression, and those of an array and what indexes it.
    together: HashSet<(lengths::Reference, lengths::Reference)>,
    /// The operators inside an expression `note_together` has walked.
    inner: HashSet<ExprId>,
}
/// What `term` is read from. Guard relevance groups both covered frontiers by the array name;
/// the actual relation still carries its direction and, for a tail, its exact extent.
fn reference(term: &Term, coverage: Option<&coverage::Coverage>) -> Option<lengths::Reference> {
    match term {
        Term::Value(named)
        | Term::Length(named)
        | Term::Elem(named)
        | Term::Moved(named)
        | Term::Resized(named) => Some(named.clone()),
        Term::Covered(array, coverage::Frontier::Prefix | coverage::Frontier::Tail(_)) => {
            coverage?.binding_of(*array).map(lengths::Reference::Local)
        }
    }
}
impl Guards {
    /// What the test and the body compare each local with.
    fn of(test: Option<&Expr>, body: &Stmt) -> Self {
        let mut guards = Self::default();
        if let Some(test) = test {
            guards.expr(test);
        }
        guards.stmt(body);
        guards
    }
    /// Notes what `expr` calculates with or compares, and returns it unless it is more than a
    /// relation holds terms. Why not a walk of each operator's operands: an operator inside
    /// another would be walked once for each around it.
    fn note_together(&mut self, expr: &Expr) -> Option<Vec<lengths::Reference>> {
        if let Some(term) = Term::of(expr) {
            return Some(reference(&term, None).into_iter().collect());
        }
        let ExprKind::Binary { left, right, .. } = &expr.kind else {
            return Some(Vec::new());
        };
        self.inner.insert(expr.id);
        let (left, right) = (self.note_together(left), self.note_together(right));
        let (mut named, right) = (left?, right?);
        for b in &right {
            for a in &named {
                self.pair(a, b);
            }
        }
        named.extend(right);
        named.sort_unstable();
        named.dedup();
        (named.len() <= relations::WIDTH).then_some(named)
    }
    fn note_index(&mut self, array: &Expr, index: &Expr) {
        if let Some(array) = lengths::Reference::array(array) {
            for named in self.note_together(index).into_iter().flatten() {
                self.pair(&array, &named);
            }
        }
    }
    fn pair(&mut self, a: &lengths::Reference, b: &lengths::Reference) {
        self.together.insert((a.min(b).clone(), a.max(b).clone()));
    }
    /// Whether the loop names each two terms of `key` together. Why not the forms that `linear`
    /// makes: they need the ranges of the body, which the first guess is made to find.
    fn names_together(&self, key: &[(Term, i64)], coverage: &coverage::Coverage) -> bool {
        let named: Option<Vec<lengths::Reference>> = key
            .iter()
            .map(|(term, _)| reference(term, Some(coverage)))
            .collect();
        named.is_some_and(|named| {
            named.iter().enumerate().all(|(at, a)| {
                named[at + 1..].iter().all(|b| {
                    a == b
                        || self
                            .together
                            .contains(&(a.min(b).clone(), a.max(b).clone()))
                })
            })
        })
    }
    /// Whether `local` is compared with one of `others`.
    fn compares_with(&self, local: BindingId, others: &HashSet<BindingId>) -> bool {
        self.peers
            .get(&local)
            .is_some_and(|peers| peers.iter().any(|peer| others.contains(peer)))
    }
    fn copy(&mut self, local: BindingId, value: &Expr) {
        if let Some(source) = value.direct_local() {
            self.copies.entry(local).or_default().push(source);
        }
    }
    /// Gives each local of `bounds` the thresholds of the locals it is copied from, directly or
    /// through others.
    fn copy_bounds(&self, bounds: &mut HashMap<BindingId, Vec<i64>>) {
        let copied: Vec<(BindingId, Vec<i64>)> = bounds
            .keys()
            .filter(|local| self.copies.contains_key(local))
            .map(|local| {
                let mut seen = vec![*local];
                let mut next = 0;
                while let Some(local) = seen.get(next).copied() {
                    for source in self.copies.get(&local).into_iter().flatten() {
                        if !seen.contains(source) {
                            seen.push(*source);
                        }
                    }
                    next += 1;
                }
                let sources = seen.iter().skip(1).filter_map(|source| bounds.get(source));
                (*local, sources.flatten().copied().collect())
            })
            .collect();
        for (local, more) in copied {
            if let Some(found) = bounds.get_mut(&local) {
                found.extend(more);
            }
        }
    }

    /// Notes the operand `other` a local is compared with.
    fn other(&mut self, local: BindingId, other: &Expr) {
        if native_collection_count_read(other) {
            self.counts
                .entry(local)
                .or_default()
                .push(native_collection_count_range());
        } else {
            self.operands.entry(local).or_default().push(other.id);
        }
    }
}
impl Visit for Guards {
    fn place(&mut self, place: &Place) {
        if let Some((array, index)) = place.index_operands() {
            self.note_index(array, index);
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        for (local, value) in typeudon_hir::actions::declared_values(stmt) {
            if let Some(value) = value {
                self.copy(local, value);
            }
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        let write = expr.write();
        if let Some(write) = write
            && let Some((BinaryOperator::BitwiseOR | BinaryOperator::BitwiseXor, operand)) =
                write.combined()
            && let Some(operand) = operand.value()
            && let Some(local) = write.target.direct_local()
        {
            self.masks.entry(local).or_default().push(operand.id);
        }
        if let Some((_, right)) = expr.binary_operands(BinaryOperator::Remainder)
            && let Some(divisor) = literal_range(right).filter(|range| range.min == range.max)
        {
            self.divisors.push(divisor.min);
        }
        // Why a literal the loop assigns is a threshold too: a local that is reset to it (`if (n === 0)
        // n = 8; n--`) stops there, and without it the head could only jump to the end of its kind.
        if let Some(write) = write
            && let Some(value) = write.stored
            && let Some(local) = write.target.direct_local()
        {
            if let Some(range) = literal_range(value).filter(|range| range.min == range.max) {
                self.literals.entry(local).or_default().push(range.min);
            }
            self.copy(local, value);
        }
        if let Some((array, index)) = expr.index_operands() {
            self.note_index(array, index);
        } else if !self.inner.contains(&expr.id) {
            self.note_together(expr);
        }
        if let Some((left, right)) = flow::comparison_operands(expr) {
            let literal = |side: &Expr| literal_range(side).filter(|range| range.min == range.max);
            match (left.direct_local(), right.direct_local()) {
                (Some(a), Some(b)) => {
                    self.peers.entry(a).or_default().push(b);
                    self.peers.entry(b).or_default().push(a);
                }
                (Some(a), None) => match literal(right) {
                    Some(value) => self.literals.entry(a).or_default().push(value.min),
                    None => self.other(a, right),
                },
                (None, Some(b)) => match literal(left) {
                    Some(value) => self.literals.entry(b).or_default().push(value.min),
                    None => self.other(b, left),
                },
                (None, None) => {}
            }
        }
        visit::walk_expr(self, expr);
    }
}
/// The edges one walk of a loop body ends in.
struct Trip {
    guard_periods: Vec<(BindingId, (i64, i64))>,
    progress: Option<one_way::Advance>,
    ended: State,
    breaks: Vec<State>,
    continues: Vec<State>,
}
/// The expressions that run around a loop body: the test at the head, the update of a `for` that
/// runs on every edge back to it, and the test of a `do` loop that the body ends with.
#[derive(Clone, Copy, Default)]
pub(super) struct LoopEnds<'a> {
    pub(super) test: Option<&'a Expr>,
    pub(super) advance: Option<&'a Expr>,
    pub(super) closing: Option<&'a Expr>,
    pub(super) position: Option<Position>,
}
/// The position of a `for…of` as a counter no source writes: it starts at zero, the body runs
/// with it below `length`, and every edge back to the head steps it by one.
#[derive(Clone, Copy)]
pub(super) struct Position {
    pub(super) local: BindingId,
    /// What the length of the iterated array stays at or below, when the loop cannot change it.
    pub(super) length: Option<i64>,
    /// The least number of visits on normal exhaustion, where the evaluated
    /// collection's length survives the body.
    pub(super) minimum: Option<i64>,
}
/// The hulls a search assumes at the head of its loop.
struct Hulls {
    /// The head with the hulls that the walks of the body have shown not to survive a trip
    /// taken out.
    base: State,
    dropped: Vec<lengths::Reference>,
    widenings: HashMap<lengths::Reference, u8>,
}
/// A local that enters the loop with one known value.
#[derive(Clone, Copy)]
struct Anchor {
    id: BindingId,
    start: i64,
}

impl Anchor {
    /// Restates the entry relation `key <= bound` against this local. A relation can shift
    /// either way.
    fn restate(self, key: &[(Term, i64)], bound: i64, weight: i64, found: &mut Vec<Relation>) {
        let own = Term::Value(lengths::Reference::Local(self.id));
        if key.iter().any(|(term, _)| term == &own) {
            return;
        }
        for sign in [1, -1] {
            if let Some((form, shifted)) =
                Form::anchored_entry(key, bound, own.clone(), sign, self.start, weight)
            {
                found.push((form.terms().to_vec(), shifted));
            }
        }
    }
}

/// The local whose passes the envelopes of a search count. Selecting it precedes excluding the
/// subject itself: a second-best counter is never substituted.
#[derive(Clone, Copy)]
struct Counter {
    id: BindingId,
    step: i64,
}

impl Counter {
    /// Proposes an envelope of `subject` on each side it `moved` on, above and below. Returns
    /// whether it did.
    fn bound(self, subject: &Subject, moved: [bool; 2], envelopes: &mut Envelopes) -> bool {
        if *subject == Subject::Local(self.id) {
            return false;
        }
        let mut proposed = false;
        for (sign, moved) in [1, -1].into_iter().zip(moved) {
            // Reserve before materializing the checked difference. A raise
            // must rebuild it against the current element hull.
            proposed |= moved && envelopes.reserve(subject.clone(), sign, (self.id, self.step));
        }
        proposed
    }
}

impl Hypotheses {
    fn anchors(&self) -> impl Iterator<Item = Anchor> + '_ {
        self.entries.iter().filter_map(|(&id, range)| {
            (range.min == range.max).then_some(Anchor {
                id,
                start: range.min,
            })
        })
    }

    /// Why a counter need not enter with one value: an envelope starts from the end of the entry
    /// range that the counter moves away from. Among counters the loop compares, or among the
    /// others, one that does is preferred, because the bound loses the width of the entry range.
    fn counter(&self, one_way: &HashMap<BindingId, i64>) -> Option<Counter> {
        self.entries
            .iter()
            .filter_map(|(&id, entry)| {
                let step = *one_way.get(&id)?;
                Some((Counter { id, step }, entry.min == entry.max))
            })
            .min_by_key(|(Counter { id, .. }, exact)| {
                let compared = self.guards.literals.contains_key(id)
                    || self.guards.peers.contains_key(id)
                    || self.guards.operands.contains_key(id);
                (!compared, !exact, *id)
            })
            .map(|(counter, _)| counter)
    }

    pub(super) fn propose_entry_relations(
        &mut self,
        initial: &State,
        moved: &dyn Fn(&Term) -> bool,
        advance: Option<(BindingId, Option<i64>)>,
    ) {
        let weighted = advance
            .and_then(|(id, step)| Some((id, step?.checked_abs()?)))
            .filter(|(_, weight)| *weight > 1);
        let mut anchors: Vec<_> = self.anchors().collect();
        anchors.sort_unstable_by_key(|anchor| anchor.id);
        let mut found = Vec::new();
        let mut weighted_found = Vec::new();
        for anchor in anchors {
            for (key, bound) in initial.relations.own_iter() {
                // Stationary relations already hold. A call's ghost distance
                // does not step with a local, and relations solely among locals
                // without entries would spend room on bounds of the anchor alone.
                if !key.iter().any(|(term, _)| moved(term))
                    || key.iter().any(|(term, _)| matches!(term, Term::Moved(_)))
                    || key.iter().all(|(term, _)| {
                        matches!(term, Term::Value(lengths::Reference::Local(id))
                            if !self.entries.contains_key(id))
                    })
                {
                    continue;
                }
                anchor.restate(key, bound, 1, &mut found);
                // A nonunit written step supplies only a scale for the same
                // anchored-entry relation. Neither the update nor the length
                // proves progress: the existing search checks every edge.
                if let Some((_, weight)) = weighted.filter(|(id, _)| *id == anchor.id)
                    && matches!(key, [(Term::Length(_), -1 | 1)])
                {
                    anchor.restate(key, bound, weight, &mut weighted_found);
                }
            }
        }
        // Why the tightest bound per key: a repeat would use a slot of the room twice.
        found.sort();
        found.dedup_by(|later, first| later.0 == first.0);
        found.retain(|(key, _)| !self.relations.iter().any(|(held, _)| held == key));
        let mut held = 0;
        let mut named = relations::Named::default();
        let mut note = |key: &[(Term, i64)]| {
            if initial.relations.about_positions(key) {
                named.note(key);
            }
        };
        for (key, _) in initial.relations.own_iter() {
            held += 1;
            note(key);
        }
        for (key, _) in &self.relations {
            if !initial
                .relations
                .iter()
                .any(|(held, _)| held == key.as_slice())
            {
                held += 1;
                note(key);
            }
        }
        // Why relations between loop-written locals are taken first: their terms all move in
        // the loop, so the entry ranges keep none of them and the body cannot rebuild them.
        let written = |key: &[(Term, i64)]| {
            key.iter().all(|(term, _)| {
                matches!(term, Term::Value(lengths::Reference::Local(id))
                    if self.entries.contains_key(id))
            })
        };
        found.sort_by_key(|(key, _)| !written(key));
        // Every pair of locals is a guess, so their number is the square of the locals and only
        // guesses are rationed. A relation the loop itself names the locals of, or one that says
        // where a local is in an array, is taken whatever the loop does beside it, as long as each
        // of its terms has room.
        let limit = relations::FACTS - BODY_ROOM;
        let mut room = limit.saturating_sub(held);
        let mut take = |key: &[(Term, i64)]| {
            let taken = room > 0
                || initial.relations.about_positions(key)
                    && self.guards.names_together(key, &initial.coverage)
                    && !named.crowded(key, limit);
            if taken {
                room = room.saturating_sub(1);
                named.note(key);
            }
            taken
        };
        found.retain(|(key, _)| {
            let taken = take(key);
            // The budget reports a drop only among the relations ranked first, those
            // whose terms all move from a known entry. Dropping others can lose
            // precision too, but they are dropped in ordinary loops and each keeps
            // a term the ranges may still bound.
            if !taken && written(key) {
                crate::budget::hit(crate::budget::Budget::LoopRelations);
            }
            taken
        });
        // The additional candidates never displace an existing unit candidate
        // or spend the body/guard room. Keep the same deterministic tightest key.
        weighted_found.sort();
        weighted_found.dedup_by(|later, first| later.0 == first.0);
        weighted_found.retain(|(key, _)| {
            !self
                .relations
                .iter()
                .chain(&found)
                .any(|(held, _)| held == key)
        });
        weighted_found.retain(|(key, _)| take(key));
        self.relations.extend(found);
        self.relations.extend(weighted_found);
        self.relations.sort_unstable();
    }

    /// Keep only exact differences already admitted by the entry search. The
    /// enclosing walk can transfer a private allocation's length through the
    /// inner walk, without searching the full set of outer relations. Neither
    /// the entry equality nor the update promises a step on a continuing edge.
    fn retain_entry_lengths(
        &mut self,
        advance: Option<&Expr>,
        position: Option<Position>,
        lists: &HashSet<BindingId>,
    ) {
        let proposed = std::mem::take(&mut self.relations);
        // Why these at any effort: they are few, and only they say what the loop fills.
        self.relations.extend(
            proposed
                .iter()
                .filter(|(key, _)| {
                    key.iter()
                        .any(|(term, _)| matches!(term, Term::Covered(..)))
                })
                .cloned(),
        );
        let Some((id, Some(1))) = advance
            .and_then(crate::loop_summary::local_step)
            .or_else(|| {
                position
                    .filter(|position| position.minimum.is_some())
                    .map(|position| (position.local, Some(1)))
            })
            .filter(|(id, _)| self.anchors().any(|anchor| anchor.id == *id))
        else {
            return;
        };
        for (key, bound) in &proposed {
            if let [
                (Term::Value(lengths::Reference::Local(counter)), 1),
                (Term::Length(lengths::Reference::Local(array)), -1),
            ] = key.as_slice()
                && *counter == id
                && lists.contains(array)
                && let Some(reverse) = bound.checked_neg()
            {
                let opposite = Form::difference(&key[1].0, &key[0].0);
                let other = (opposite.terms().to_vec(), reverse);
                if proposed.binary_search(&other).is_ok() {
                    self.relations.push((key.clone(), *bound));
                    self.relations.push(other);
                }
            }
        }
        self.relations.sort_unstable();
    }

    /// Enters `position` as a counter of the loop, whose head range may stop at the length.
    pub(super) fn count(&mut self, position: Position, array: Option<&lengths::Reference>) {
        if let Some(array) = array {
            self.guards
                .pair(array, &lengths::Reference::Local(position.local));
        }
        let start = Range {
            kind: IntegerKind::Int32,
            min: 0,
            max: 0,
        };
        self.entries.insert(position.local, start);
        // Why its whole run at once where the length is known: the position counts from zero
        // and stops there by construction, and widening up to it only costs walks.
        let run = Range {
            max: position.length.unwrap_or(0),
            ..start
        };
        self.ranges.push((position.local, run));
        let literals = self.guards.literals.entry(position.local).or_default();
        literals.extend(position.length);
    }
    /// Use constraints established by the actual selected test edge, not its
    /// spelling or bits merely implied by its narrower integer interval.
    fn word_periods(&self, before: &State, after: &State) -> Vec<(BindingId, (i64, i64))> {
        self.ranges
            .iter()
            .filter_map(|(id, _)| {
                after
                    .values()
                    .explicit_bits(id)
                    .branch_period(before.bits(*id), *self.entries.get(id)?)
                    .map(|period| (*id, period))
            })
            .collect()
    }

    /// The values the head range of each local may stop at when it keeps growing, from the
    /// smallest to the largest: where it entered, zero, what the loop compares it with (and one
    /// either side of it), and last the ends of its kind.
    fn thresholds(
        &self,
        head: &State,
        read: &dyn Fn(ExprId) -> Option<Range>,
    ) -> HashMap<BindingId, Vec<i64>> {
        let mut found = HashMap::default();
        for (id, range) in &self.ranges {
            let Some(entry) = self.entries.get(id).copied() else {
                continue;
            };
            let (floor, ceiling) = Self::threshold_limits(range.kind, entry);
            let mut bounds = vec![entry.min, entry.max, 0, floor, ceiling];
            let mut around = |value: i64| {
                bounds.extend([value.saturating_sub(1), value, value.saturating_add(1)]);
            };
            for value in self.guards.literals.get(id).into_iter().flatten() {
                around(*value);
            }
            for peer in self.guards.peers.get(id).into_iter().flatten() {
                let known = self
                    .entries
                    .get(peer)
                    .copied()
                    .or_else(|| head.values().get(peer).copied());
                if let Some(known) = known {
                    around(known.min);
                    around(known.max);
                }
            }
            for count in self.guards.counts.get(id).into_iter().flatten() {
                around(count.min);
                around(count.max);
            }
            for operand in self.guards.operands.get(id).into_iter().flatten() {
                if let Some(known) = read(*operand) {
                    around(known.min);
                    around(known.max);
                }
            }
            for divisor in &self.guards.divisors {
                let limit = divisor.saturating_abs();
                around(limit);
                around(limit.saturating_neg());
            }
            found.insert(*id, bounds);
        }
        self.guards.copy_bounds(&mut found);
        for (id, range) in &self.ranges {
            let Some(bounds) = found.get_mut(id) else {
                continue;
            };
            let (floor, ceiling) = Self::threshold_limits(range.kind, self.entries[id]);
            bounds.retain(|bound| (floor..=ceiling).contains(bound));
            bounds.sort_unstable();
            bounds.dedup();
        }
        found
    }
    /// The ends of `kind` that the thresholds of a local entering with `entry` stay within.
    fn threshold_limits(kind: IntegerKind, entry: Range) -> (i64, i64) {
        match kind {
            IntegerKind::Int32 => (i64::from(i32::MIN), i64::from(i32::MAX)),
            _ => (-((1_i64 << 53) - 1), (1_i64 << 52).max(entry.max)),
        }
    }
    /// The members of the congruence class `id` holds on either side of each value the loop
    /// compares it with. Why: a test that excludes a value leaves the next member of the class as
    /// the end of the head, and no constant of the program names it.
    fn class_thresholds(&self, id: BindingId) -> Vec<i64> {
        let Some(fact) = self
            .congruences
            .iter()
            .find_map(|(local, fact)| (*local == id).then_some(*fact))
            .filter(|fact| fact.modulus > 1)
        else {
            return Vec::new();
        };
        self.guards
            .literals
            .get(&id)
            .into_iter()
            .flatten()
            .flat_map(|value| fact.strict_neighbors(*value))
            .flatten()
            .collect()
    }
    /// Whether the join rounds before a jump tell nothing about where the head of `id`, which
    /// the loop steps one way, stops: no threshold holds `back` short of the last one. Each
    /// round is then a walk of the body, and of its callees under one more range, thrown away.
    ///
    /// Why not when it is compared with a local the loop writes: the value that local entered
    /// with names no threshold at which the comparison stops the head.
    fn only_jumps(
        &self,
        id: BindingId,
        range: Range,
        back: Range,
        bounds: &mut Vec<i64>,
        body_writes: &Writes,
    ) -> bool {
        !self.guards.compares_with(id, &body_writes.0)
            && one_way::only_the_last_holds(
                range,
                back,
                self.widening_bounds(id, range.kind, bounds),
            )
    }
    /// Completes `bounds`, the thresholds a widening of `id` may stop at, with those of its
    /// congruence class, sorted and held to what its kind can say.
    fn widening_bounds<'a>(
        &self,
        id: BindingId,
        kind: IntegerKind,
        bounds: &'a mut Vec<i64>,
    ) -> &'a [i64] {
        let (floor, ceiling) = match kind {
            IntegerKind::Int32 => (i64::from(i32::MIN), i64::from(i32::MAX)),
            _ => (-((1_i64 << 53) - 1), 1_i64 << 53),
        };
        bounds.extend(self.class_thresholds(id));
        bounds.retain(|bound| (floor..=ceiling).contains(bound));
        bounds.sort_unstable();
        bounds.dedup();
        bounds
    }
    pub(super) fn propose_multiple(&mut self, counter: BindingId, amount: BindingId) {
        if !self.multiples.contains(&(counter, amount)) {
            self.multiples.push((counter, amount));
        }
    }
    /// Drops the multiples an edge back does not keep, which a head holds only while every
    /// edge does. Returns whether any went.
    fn keep_multiples(&mut self, edges: &[State]) -> bool {
        let before = self.multiples.len();
        self.multiples.retain(|(counter, amount)| {
            edges
                .iter()
                .all(|edge| edge.divisor_of(*counter) == Some(*amount))
        });
        self.multiples.len() != before
    }
    fn record_multiples(&self, state: &mut State) {
        for (counter, amount) in &self.multiples {
            state.record_divisor(*counter, *amount);
        }
    }
    /// Narrows `state` to the head ranges the search proved and the relations it kept.
    pub(super) fn restrict_to_heads(&self, state: &mut State) {
        for (id, range) in &self.heads {
            Walk::restrict(state, *id, *range);
        }
        for (id, fact) in &self.head_congruences {
            state.record_stride(*id, *fact);
        }
        for (key, bound) in &self.relations {
            state.relations.at_most(key, *bound);
        }
    }
    /// Drops the relations over an array length. Why a loop whose test is not pure needs it: the
    /// test runs between the edge back to the head, where they are checked, and the body.
    pub(super) fn forget_length_relations(&mut self) {
        self.relations
            .retain(|(key, _)| !key.iter().any(|(term, _)| matches!(term, Term::Length(_))));
    }
    pub(super) fn is_empty(&self) -> bool {
        self.ranges.is_empty()
            && self.relations.is_empty()
            && self.congruences.is_empty()
            && self.envelopes.held.is_empty()
            && self.coverage.is_empty()
    }
}

/// The most rounds a loop head is searched for, the rounds that join before an end that still
/// moves jumps to a threshold, and the narrowings tried once a head is inductive.
const ROUNDS: usize = 16;
const JOIN_ROUNDS: usize = 2;
const ENVELOPE_ROUNDS: usize = 10;
const NARROWINGS: usize = 2;
/// The facts of a loop head left for what the body proves.
const BODY_ROOM: usize = 12;
/// Deriving a relation between a written local and a term it was never compared with goes
/// through the aliases that join them: the local to the value it was read from, that value to
/// the other one, and the other one to its own alias.
const ALIAS_DEPTH: u8 = 3;

/// One local whose head an edge back has left, and how to widen it.
struct Widening {
    id: BindingId,
    range: Range,
    back: Range,
    jump: bool,
    /// Whether `jump` comes before the join rounds, on the thresholds just taken.
    early: bool,
}
impl Walk<'_> {
    pub(super) fn tables(&mut self) -> Tables {
        Tables {
            ranges: self.analysis.ranges.mark(),
            unknown: self.analysis.unknown.mark(),
            stores: self.analysis.stores.mark(),
            old_stores: self.analysis.old_stores.mark(),
            pushes: self.analysis.pushes.mark(),
            dead_statements: self.analysis.dead_statements.mark(),
            dead_branches: self.analysis.dead_branches.mark(),
            live_branches: self.analysis.live_branches.mark(),
            room: self.analysis.room.mark(),
            when_defined: self.analysis.when_defined.mark(),
            parameter_forms: self.analysis.parameter_forms.mark(),
            set_room: self.analysis.set_room.mark(),
            bound_room: self.analysis.bound_room.mark(),
            range_room: self.analysis.range_room.mark(),
            view_room: self.analysis.view_room.mark(),
            local_length: self.analysis.local_length.mark(),
            store_room: self.analysis.store_room.mark(),
            read_present: self.analysis.read_present.mark(),
            full_covered: self.analysis.full_covered.mark(),
            semantic_covered: self.analysis.semantic_covered.mark(),
            index_from_zero: self.analysis.index_from_zero.mark(),
            below_cursor: self.analysis.below_cursor.mark(),
            nonempty_removals: self.analysis.nonempty_removals.mark(),
            trips: self.analysis.trips.mark(),
            invariants: self.analysis.invariants.mark(),
            calls: self.calls.mark(),
            return_facts: self.return_facts.clone(),
            defined_expressions: self.defined_expressions.mark(),
        }
    }
    pub(super) fn restore(&mut self, tables: Tables) {
        self.analysis.ranges.rollback(tables.ranges);
        self.analysis.ranges.release();
        self.analysis.unknown.rollback(tables.unknown);
        self.analysis.unknown.release();
        self.analysis.stores.rollback(tables.stores);
        self.analysis.stores.release();
        self.analysis.old_stores.rollback(tables.old_stores);
        self.analysis.old_stores.release();
        self.analysis.pushes.rollback(tables.pushes);
        self.analysis.pushes.release();
        self.analysis
            .dead_statements
            .rollback(tables.dead_statements);
        self.analysis.dead_statements.release();
        self.analysis.dead_branches.rollback(tables.dead_branches);
        self.analysis.dead_branches.release();
        self.analysis.live_branches.rollback(tables.live_branches);
        self.analysis.live_branches.release();
        self.analysis.room.rollback(tables.room);
        self.analysis.room.release();
        self.analysis.when_defined.rollback(tables.when_defined);
        self.analysis
            .parameter_forms
            .rollback(tables.parameter_forms);
        self.analysis.when_defined.release();
        self.analysis.parameter_forms.release();
        self.analysis.set_room.rollback(tables.set_room);
        self.analysis.bound_room.rollback(tables.bound_room);
        self.analysis.range_room.rollback(tables.range_room);
        self.analysis.set_room.release();
        self.analysis.bound_room.release();
        self.analysis.range_room.release();
        self.analysis.view_room.rollback(tables.view_room);
        self.analysis.view_room.release();
        self.analysis.local_length.rollback(tables.local_length);
        self.analysis.local_length.release();
        self.analysis.store_room.rollback(tables.store_room);
        self.analysis.store_room.release();
        self.analysis.read_present.rollback(tables.read_present);
        self.analysis.read_present.release();
        self.analysis.full_covered.rollback(tables.full_covered);
        self.analysis.full_covered.release();
        self.analysis
            .semantic_covered
            .rollback(tables.semantic_covered);
        self.analysis.semantic_covered.release();
        self.analysis
            .index_from_zero
            .rollback(tables.index_from_zero);
        self.analysis.index_from_zero.release();
        self.analysis.below_cursor.rollback(tables.below_cursor);
        self.analysis.below_cursor.release();
        self.analysis
            .nonempty_removals
            .rollback(tables.nonempty_removals);
        self.analysis.nonempty_removals.release();
        self.analysis.trips.rollback(tables.trips);
        self.analysis.trips.release();
        self.analysis.invariants.rollback(tables.invariants);
        self.analysis.invariants.release();
        self.calls.rollback(tables.calls);
        self.calls.release();
        self.return_facts = tables.return_facts;
        self.defined_expressions
            .rollback(tables.defined_expressions);
        self.defined_expressions.release();
    }
    /// Restores like `restore`, and keeps the saved point for the next attempt of the loop, which
    /// gives it up with `forget` when it ends.
    pub(super) fn restore_from(&mut self, tables: &Tables) {
        self.analysis.ranges.rollback(tables.ranges);
        self.analysis.unknown.rollback(tables.unknown);
        self.analysis.stores.rollback(tables.stores);
        self.analysis.old_stores.rollback(tables.old_stores);
        self.analysis.pushes.rollback(tables.pushes);
        self.analysis
            .dead_statements
            .rollback(tables.dead_statements);
        self.analysis.dead_branches.rollback(tables.dead_branches);
        self.analysis.live_branches.rollback(tables.live_branches);
        self.analysis.room.rollback(tables.room);
        self.analysis.invariants.rollback(tables.invariants);
        self.analysis.store_room.rollback(tables.store_room);
        self.analysis.read_present.rollback(tables.read_present);
        self.analysis.full_covered.rollback(tables.full_covered);
        self.analysis
            .semantic_covered
            .rollback(tables.semantic_covered);
        self.analysis
            .index_from_zero
            .rollback(tables.index_from_zero);
        self.analysis.below_cursor.rollback(tables.below_cursor);
        self.analysis
            .nonempty_removals
            .rollback(tables.nonempty_removals);
        self.analysis.when_defined.rollback(tables.when_defined);
        self.analysis
            .parameter_forms
            .rollback(tables.parameter_forms);
        self.analysis.set_room.rollback(tables.set_room);
        self.analysis.bound_room.rollback(tables.bound_room);
        self.analysis.range_room.rollback(tables.range_room);
        self.analysis.view_room.rollback(tables.view_room);
        self.analysis.local_length.rollback(tables.local_length);
        self.analysis.trips.rollback(tables.trips);
        self.calls.rollback(tables.calls);
        self.return_facts.clone_from(&tables.return_facts);
        self.defined_expressions
            .rollback(tables.defined_expressions);
    }
    /// Gives up the saved point of tables that were not restored.
    pub(super) fn forget(&mut self) {
        self.analysis.stores.release();
        self.analysis.old_stores.release();
        self.analysis.pushes.release();
        self.analysis.dead_statements.release();
        self.analysis.dead_branches.release();
        self.analysis.live_branches.release();
        self.analysis.invariants.release();
        self.calls.release();
        self.analysis.ranges.release();
        self.analysis.unknown.release();
        self.analysis.room.release();
        self.analysis.set_room.release();
        self.analysis.bound_room.release();
        self.analysis.range_room.release();
        self.analysis.view_room.release();
        self.analysis.local_length.release();
        self.analysis.store_room.release();
        self.analysis.read_present.release();
        self.analysis.full_covered.release();
        self.analysis.semantic_covered.release();
        self.analysis.index_from_zero.release();
        self.analysis.below_cursor.release();
        self.analysis.nonempty_removals.release();
        self.analysis.trips.release();
        self.analysis.when_defined.release();
        self.analysis.parameter_forms.release();
        self.defined_expressions.release();
    }
    pub(super) fn leave(&mut self, stmt: &Stmt, state: &State) {
        let leaves = matches!(stmt.kind, StmtKind::Break);
        let target = self.frames.iter().rposition(|frame| match frame {
            Frame::Finalized => false,
            Frame::Switch => leaves,
            Frame::Loop | Frame::Checked { .. } => true,
        });
        let Some(target) = target else {
            return;
        };
        // The finalizer runs after this state and may write anything, so the edge proves nothing.
        let finalized = self.frames[target..]
            .iter()
            .any(|frame| matches!(frame, Frame::Finalized));
        if let Frame::Checked { breaks, continues } = &mut self.frames[target] {
            let edge = if finalized {
                State::default()
            } else {
                state.clone()
            };
            if leaves {
                breaks.push(edge);
            } else {
                continues.push(edge);
            }
        }
    }
    pub(super) fn loop_hypotheses(
        &self,
        initial: &State,
        writes: &Writes,
        test: Option<&Expr>,
        body: &Stmt,
    ) -> Hypotheses {
        let mut hypotheses = Hypotheses {
            coverage: initial.coverage.clone(),
            guards: Guards::of(test, body),
            ..Hypotheses::default()
        };
        let mut written: Vec<_> = writes.0.iter().copied().collect();
        written.sort_unstable();
        for id in &written {
            let Some(start) = initial.values().get(id) else {
                continue;
            };
            if start.kind == IntegerKind::BigInt {
                continue;
            }
            hypotheses.entries.insert(*id, *start);
            hypotheses.ranges.push((*id, *start));
            if let Some(fact) = initial.stride_of(*id).filter(|fact| fact.modulus != 1) {
                hypotheses.congruences.push((*id, fact));
            }
        }
        let mut found = initial.relations.emptied();
        // Why a full table takes only what the loop names together: there is a guess for each two
        // terms, and one for each local and each array.
        let guards = &hypotheses.guards;
        let guess = |found: &relations::Facts, form: &Form| {
            !found.full() || guards.names_together(form.terms(), &initial.coverage)
        };
        for (form, bound) in self.uncovered_relations(initial, &hypotheses.ranges) {
            // Why not about an idle local: an array is filled at positions, and that local is none.
            if found.about_positions(form.terms()) && guess(&found, &form) {
                found.at_most(form.terms(), bound);
            }
        }
        let mut terms: Vec<&Term> = Vec::new();
        for (key, bound) in initial.relations.own_iter() {
            found.at_most(key, bound);
            terms.extend(key.iter().map(|(term, _)| term));
        }
        terms.sort_unstable();
        terms.dedup();
        let mut query = self.upper_query(initial);
        for id in written {
            let own = Term::Value(lengths::Reference::Local(id));
            let named = terms.contains(&&own);
            let component = if named {
                query.component_of(&own)
            } else {
                relations::Component::default()
            };
            for other in terms.iter().filter(|other| ***other != own) {
                // Why a length is paired with a counter no relation names: a loop that pushes
                // once per step keeps the length level with the counter, and the ranges of both
                // widen, so nothing else holds the two together.
                let length = matches!(other, Term::Length(_));
                if !named && !length {
                    continue;
                }
                // Why no query for a counter and a term no chain of facts joins: the bound would
                // pair what the facts of each side give separately, which a head hypothesis
                // proposes to hold through the loop only when a fact states the two together.
                // It costs a query per pair, and the pairs of a large state are most of the
                // queries of a walk.
                if !length && !query.in_component(&component, other) {
                    continue;
                }
                for form in [Form::difference(&own, other), Form::difference(other, &own)] {
                    if !guess(&found, &form) {
                        continue;
                    }
                    let Some(bound) = query.upper(&form, ALIAS_DEPTH) else {
                        continue;
                    };
                    // A bound the two ranges give alone is not a relation.
                    if !length
                        && query
                            .upper(&form, 0)
                            .is_some_and(|interval| interval <= bound)
                    {
                        continue;
                    }
                    // Why not a bound this close to the top of the Int32 range: no length is
                    // larger, so no index proof follows, and the fact would take room.
                    if length && bound >= i128::from(i32::MAX) - 1 {
                        continue;
                    }
                    if let Ok(bound) = i64::try_from(bound) {
                        found.at_most(form.terms(), bound);
                    }
                }
            }
        }
        hypotheses.relations = found
            .iter()
            .map(|(key, bound)| (key.to_vec(), bound))
            .collect();
        hypotheses.relations.sort_unstable();
        hypotheses
    }
    /// Walks the body of `while (test) body` from `head`, the state at the loop head without the
    /// hypotheses, and returns the facts that hold when the loop ends. `prepare` finishes the
    /// state the body starts in, after the test passed. `advance` is the update of a `for`, which
    /// runs between the end of the body (or a `continue`) and the next test.
    pub(super) fn checked_loop(
        &mut self,
        ends: LoopEnds<'_>,
        body: &Stmt,
        head: &State,
        mut hypotheses: Hypotheses,
        mut prepare: impl FnMut(&mut Self, &mut State),
    ) -> Hypotheses {
        let ordinal = {
            let seen = self.search_ordinals.entry(body.id).or_insert(0);
            *seen = seen.saturating_add(1);
            *seen - 1
        };
        // Candidates excluded by effort must not enter the cache of failed proofs.
        if !self.observed.searches_relations(body) {
            hypotheses.retain_entry_lengths(
                ends.advance,
                ends.position,
                &self.carriers.list_arrays,
            );
        }
        let proposed = hypotheses.relations.clone();
        // Why the relations an earlier search of this loop gave up are left out: nearly every
        // search is of a loop walked before (by each round of an enclosing loop), and the walk that finds such a relation does not hold costs the
        // whole body. Why this is a heuristic and not exact: a relation that holds only when it
        // is assumed (`j <= i` for two cursors stepped together) is not seen to hold on edges
        // walked without it, so one that the earlier context dropped and this one would keep can
        // be lost. That only weakens a hypothesis, never makes a result unsound; the search starts
        // again with all of them when one holds on the edges without help.
        if let Some(dropped) = self.dropped_relations.get(&body.id)
            && proposed.iter().any(|relation| dropped.contains(relation))
        {
            let skipped: Vec<Relation> = proposed
                .iter()
                .filter(|relation| dropped.contains(relation))
                .cloned()
                .collect();
            let mut narrower = hypotheses.clone();
            narrower
                .relations
                .retain(|relation| !skipped.contains(relation));
            let outer = self.tables();
            let found =
                self.search_loop(ends, body, head, narrower, &mut prepare, &skipped, ordinal);
            if let Some((kept, survivors)) = found {
                self.forget();
                self.remember_dropped(body, proposed, survivors);
                return kept;
            }
            self.restore(outer);
        }
        let found = self.search_loop(ends, body, head, hypotheses, &mut prepare, &[], ordinal);
        let (kept, survivors) = found.expect("a search that skipped nothing ends");
        self.remember_dropped(body, proposed, survivors);
        kept
    }
    fn remember_dropped(&mut self, body: &Stmt, proposed: Vec<Relation>, survivors: Vec<Relation>) {
        let dropped: Vec<Relation> = proposed
            .into_iter()
            .filter(|relation| !survivors.contains(relation))
            .collect();
        if dropped.is_empty() {
            self.dropped_relations.remove(&body.id);
        } else {
            self.dropped_relations.insert(body.id, dropped);
        }
    }
    /// Checks the hull of each array against every edge back to the head, widening or giving up
    /// those a trip does not keep, and reports whether the head changed.
    fn check_hulls(
        hulls: &mut Hulls,
        continues: &[State],
        hypotheses: &mut Hypotheses,
        counter: Option<Counter>,
    ) -> bool {
        let Hulls {
            base,
            dropped,
            widenings,
        } = hulls;
        let mut changed = false;
        let bounded = hypotheses.envelopes.arrays();
        for reference in Self::widened_hulls(base, continues) {
            let related = bounded.contains(&reference);
            // The relation bounds how large an element is, and was checked on every edge. It
            // says nothing of how small one is, which only the head's hull does.
            let lowered = related
                .then(|| Self::fallen_hull(base, &reference, continues))
                .flatten();
            if related && lowered.is_none() {
                continue;
            }
            let seen = widenings.entry(reference.clone()).or_insert(0_u8);
            *seen += 1;
            // Why twice: a hull that no store of the body depends on settles after one
            // widening, and one that does (`a[i] = a[i - 1] + 1`) grows by a step a round.
            let wider = lowered
                .unwrap_or_else(|| {
                    continues.iter().try_fold(
                        base.elems().get(&reference).copied()?,
                        |joined, edge| {
                            let held = edge.elems().get(&reference).copied()?;
                            (held.kind == joined.kind).then(|| joined.join(held))
                        },
                    )
                })
                .filter(|_| *seen <= 2);
            if let Some(wider) = wider {
                base.elems_mut().insert(reference, wider);
            } else {
                // Why a relation only after the widenings: a hull that settles by itself is
                // tighter than any. One that does not is built on by the loop, a pass at a
                // time, which only a relation to how often it ran bounds.
                let proposed = !related
                    && base.elems().get(&reference).is_some_and(|held| {
                        continues.iter().all(|edge| {
                            edge.elems()
                                .get(&reference)
                                .is_some_and(|back| back.kind == held.kind)
                        })
                    })
                    && counter.is_some_and(|counter| {
                        // A hull bounds only the largest element, even if its minimum fell.
                        counter.bound(
                            &Subject::Elements(reference.clone()),
                            [true, false],
                            &mut hypotheses.envelopes,
                        )
                    });
                if !proposed {
                    base.drop_hulls(|held| *held == reference);
                    dropped.push(reference);
                }
            }
            changed = true;
        }
        changed
    }
    /// The search of `checked_loop` with the relations of `skipped` not assumed, which gives up
    /// (`None`) when one of them holds on the edges of its last walk. Besides what the loop
    /// keeps it returns the relations the search ended with.
    #[allow(clippy::too_many_arguments)]
    fn search_loop(
        &mut self,
        ends: LoopEnds<'_>,
        body: &Stmt,
        head: &State,
        mut hypotheses: Hypotheses,
        mut prepare: impl FnMut(&mut Self, &mut State),
        skipped: &[Relation],
        ordinal: u8,
    ) -> Option<(Hypotheses, Vec<Relation>)> {
        let LoopEnds {
            test,
            advance,
            closing,
            ..
        } = ends;
        let saved = self.tables();
        let mut body_writes = Writes::default();
        body_writes.stmt(body);
        let mut hulls = Hulls {
            base: head.clone(),
            dropped: Vec::new(),
            widenings: HashMap::default(),
        };
        let mut rounds = 0;
        let mut joined: HashSet<BindingId> = HashSet::default();
        let mut thresholds_of_first_walk: Option<HashMap<BindingId, Vec<i64>>> = None;
        let mut reread: HashSet<BindingId> = HashSet::default();
        let mut narrowings = 0;
        // Why only the search of the same ordinal in the walk of the loop: searches of different
        // ordinals are of different enclosing contexts, and one must not start from what another
        // gave up.
        let started = hypotheses.clone();
        self.start_from_earlier(&mut hypotheses, (body.id, ordinal));
        let (mut one_way, proposed_advance) =
            one_way::stepped_one_way(test, advance, body, &body_writes);
        one_way.extend(ends.position.map(|position| (position.local, 1)));
        // The hypotheses a walk proved inductive, to return to when a narrower candidate is not.
        let mut verified: Option<Hypotheses> = None;
        // Whether the walk under way is a narrower candidate rather than a widening round.
        let mut candidate = false;
        // Whether `verified` is walked again only to publish what that walk proves.
        let mut settled = false;
        loop {
            if rounds == ROUNDS {
                hypotheses = Hypotheses::default();
            }
            // Why they are given up in the later rounds: the rounds they ask for must not be the
            // ones the ranges need to settle. Why before the walk: one it assumes must be checked.
            if rounds >= ENVELOPE_ROUNDS {
                hypotheses.envelopes.held.clear();
            }
            let Trip {
                guard_periods,
                progress,
                ended,
                mut breaks,
                continues,
            } = self.walk_trip(
                ends,
                body,
                head,
                &hulls.base,
                &hypotheses,
                &body_writes,
                proposed_advance,
                thresholds_of_first_walk.is_none(),
                &mut prepare,
            );
            let relations = hypotheses.relations.len();
            hypotheses
                .relations
                .retain(|(key, bound)| continues.iter().all(|edge| self.holds(key, *bound, edge)));
            let mut changed = hypotheses.relations.len() != relations;
            changed |= self.weaken_coverage(&mut hypotheses.coverage, &continues);
            // What every edge back to the head holds of each local, and the head that would hold it.
            let jump = rounds >= JOIN_ROUNDS;
            // Why the thresholds are taken after the walk: the operands of a comparison have the
            // range of this walk only once it is done.
            // Why the first walk's operand ranges are kept: a later walk reads them through the
            // head that was assumed, so thresholds taken from it would move with the head.
            let thresholds = thresholds_of_first_walk
                .get_or_insert_with(|| {
                    let mut bounds = hypotheses.thresholds(head, &|id| self.analysis.raw(id));
                    for (id, (lower, upper)) in guard_periods {
                        bounds.entry(id).or_default().extend([lower, upper]);
                    }
                    bounds
                })
                .clone();
            let mut backs = Vec::with_capacity(hypotheses.ranges.len());
            let mut grown = Vec::with_capacity(hypotheses.ranges.len());
            for (id, range) in &hypotheses.ranges {
                let back = Self::back_edge(*id, range.kind, &continues);
                match back {
                    // An edge that does not say, or says another kind, leaves no range to assume.
                    None => changed = true,
                    Some(back) => {
                        let inside = back.is_none_or(|b| b.min >= range.min && b.max <= range.max);
                        if inside {
                            grown.push((*id, *range));
                        } else if let Some(wider) = back.and_then(|back| {
                            let mut bounds = thresholds.get(id).cloned().unwrap_or_default();
                            let early = !jump
                                && one_way.contains_key(id)
                                && hypotheses.only_jumps(
                                    *id,
                                    *range,
                                    back,
                                    &mut bounds,
                                    &body_writes,
                                );
                            let widening = Widening {
                                id: *id,
                                range: *range,
                                back,
                                jump: jump || early,
                                early,
                            };
                            self.wider_head(
                                &hypotheses,
                                head,
                                widening,
                                bounds,
                                &mut joined,
                                &mut reread,
                            )
                        }) {
                            changed = true;
                            grown.push((*id, wider));
                        } else {
                            changed = true;
                        }
                    }
                }
                backs.push(back);
            }
            // Joining the residue of the entry with every back edge makes each
            // change a weakening. A candidate whose range failed cannot certify
            // integrality even if a residue survived on another edge.
            hypotheses.congruences.retain_mut(|(id, fact)| {
                let joined = grown
                    .iter()
                    .any(|(local, _)| *local == *id)
                    .then(|| {
                        let backs = continues.iter().map(|edge| edge.stride_of(*id));
                        stride::Congruence::join_all(std::iter::once(Some(*fact)).chain(backs))
                    })
                    .flatten();
                match joined {
                    Some(joined) => {
                        changed |= *fact != joined;
                        *fact = joined;
                        true
                    }
                    None => {
                        changed = true;
                        false
                    }
                }
            });
            changed |= hypotheses.keep_multiples(&continues);
            changed |= self.check_envelopes(&mut hypotheses, &hulls.base, &continues);
            // Why only once a range has moved: a local whose range settles needs no envelope.
            let counter = (!candidate
                && !settled
                && rounds < ENVELOPE_ROUNDS
                && self.observed.searches_relations(body))
            .then(|| hypotheses.counter(&one_way))
            .flatten();
            if let Some(counter) = counter {
                for ((id, range), back) in hypotheses.ranges.iter().zip(&backs) {
                    // A head of bits stops at a run of ones, which the thresholds name.
                    let Some(Some(back)) = back else { continue };
                    if hypotheses.guards.masks.contains_key(id) {
                        continue;
                    }
                    counter.bound(
                        &Subject::Local(*id),
                        [back.max > range.max, back.min < range.min],
                        &mut hypotheses.envelopes,
                    );
                }
            }
            // Why a hull is checked only when the rest has settled: an early round assumes a
            // wider head than the loop has, and a store that is no raise there (an index that
            // may leave the array) would end the hull for rounds that do not store it.
            if !changed {
                changed = Self::check_hulls(&mut hulls, &continues, &mut hypotheses, counter);
            }
            if candidate {
                if changed {
                    // The candidate is not inductive: the walk of what was proved before publishes.
                    hypotheses = verified
                        .clone()
                        .expect("a candidate follows a verified walk");
                    candidate = false;
                    settled = true;
                    self.restore_from(&saved);
                    rounds += 1;
                    continue;
                }
                verified = Some(hypotheses.clone());
            } else if changed {
                hypotheses.ranges = grown;
                self.restore_from(&saved);
                rounds += 1;
                continue;
            } else {
                verified = Some(hypotheses.clone());
            }
            // Why a narrowing from the entry: the head widened past what the body reaches, and
            // the entry joined with what every edge holds is inductive when each stays inside it.
            if !settled && narrowings < NARROWINGS {
                let mut narrower = Self::head_ranges(&hypotheses, &backs);
                if narrower == hypotheses.ranges {
                    narrower = Self::head_ranges_of_writes(&hypotheses, &continues);
                }
                if narrower != hypotheses.ranges {
                    narrowings += 1;
                    candidate = true;
                    hypotheses.ranges = narrower;
                    self.restore_from(&saved);
                    continue;
                }
            }
            if skipped
                .iter()
                .any(|(key, bound)| continues.iter().all(|edge| self.holds(key, *bound, edge)))
            {
                self.forget();
                return None;
            }
            // A `break` leaves from the middle of the body, where a hypothesis may not hold,
            // and the test that ends the loop may have written what one is about.
            if ended.live && closing.is_none() {
                breaks.push(ended);
            }
            let found: Vec<Relation> = hypotheses
                .envelopes
                .held
                .iter()
                .filter_map(|envelope| Self::envelope_relation(&hypotheses, &hulls.base, envelope))
                .map(|(form, bound)| (form.terms().to_vec(), bound))
                .collect();
            for edge in &mut breaks {
                self.narrow_by_envelopes(&hypotheses, edge);
            }
            // Where the loop is left, an array that an envelope bounds holds what the edges out
            // hold, not what the head was assumed to.
            for array in hypotheses.envelopes.arrays() {
                let left = breaks
                    .iter()
                    .map(|edge| edge.elems().get(&array).copied())
                    .reduce(|all, one| Some(all?.join(one?)))
                    .flatten();
                match left {
                    Some(range) => {
                        hulls.base.elems_mut().insert(array, range);
                    }
                    None => {
                        hulls.base.elems_mut().remove(&array);
                        hulls.dropped.push(array);
                    }
                }
            }
            for relation in found {
                if !hypotheses.relations.contains(&relation) {
                    hypotheses.relations.push(relation);
                }
            }
            hypotheses.relations.sort_unstable();
            // Failed widenings and speculative narrower walks publish no edge facts.
            let (mut kept, survivors) = self.exit_hypotheses(
                hypotheses,
                hulls.dropped,
                &hulls.base,
                &breaks,
                ends,
                &started,
                (body.id, ordinal),
            )?;
            kept.progress = progress;
            return Some((kept, survivors));
        }
    }
    /// The head range a local grows to from `range` when an edge brings it `back`, or `None`
    /// when no range is left to assume.
    fn wider_head(
        &self,
        hypotheses: &Hypotheses,
        head: &State,
        widening: Widening,
        mut bounds: Vec<i64>,
        joined: &mut HashSet<BindingId>,
        reread: &mut HashSet<BindingId>,
    ) -> Option<Range> {
        let Widening {
            id,
            range,
            back,
            jump,
            early,
        } = widening;
        // Why the run of ones above the operand and not above `back`: a head that another step
        // also grows would climb one bit a round, and run out of rounds.
        for operand in hypotheses.guards.masks.get(&id).into_iter().flatten() {
            if let Some(known) = self.analysis.raw(*operand)
                && (0..=i64::from(i32::MAX)).contains(&known.max)
            {
                bounds.push(bitwise::bit_mask(known.max));
            }
        }
        let mut once = joined.contains(&id);
        let mut wider = Self::widen(
            range,
            back,
            hypotheses.widening_bounds(id, range.kind, &mut bounds),
            jump,
            &mut once,
        );
        // Why once more: an operand that grows with an enclosing counter was
        // narrower on the first walk, and no other bound stops this head.
        if wider.is_none_or(|wider| {
            (wider.max > range.max && Some(&wider.max) == bounds.last())
                || (wider.min < range.min && Some(&wider.min) == bounds.first())
        }) && !early
            && reread.insert(id)
        {
            let now = hypotheses.thresholds(head, &|id| self.analysis.raw(id));
            bounds.extend(now.get(&id).into_iter().flatten());
            once = false;
            wider = Self::widen(
                range,
                back,
                hypotheses.widening_bounds(id, range.kind, &mut bounds),
                jump,
                &mut once,
            );
        }
        if once {
            joined.insert(id);
        }
        wider
    }
    /// Walks the body once from the head `base` under `hypotheses`, and returns the edges that
    /// leave it: where the loop ends, the `break`s and the edges back to the head.
    #[allow(clippy::too_many_arguments)]
    fn walk_trip(
        &mut self,
        ends: LoopEnds<'_>,
        body: &Stmt,
        head: &State,
        base: &State,
        hypotheses: &Hypotheses,
        body_writes: &Writes,
        mut progress: Option<one_way::Advance>,
        first_threshold_walk: bool,
        prepare: &mut impl FnMut(&mut Self, &mut State),
    ) -> Trip {
        let LoopEnds {
            test,
            advance,
            closing,
            position,
        } = ends;
        let mut start = base.clone();
        // Why inserted and not only narrowed: no write of the source gives it a value.
        if let Some(position) = position
            && let Some(&(_, range)) = hypotheses
                .ranges
                .iter()
                .find(|(id, _)| *id == position.local)
        {
            start.values_mut().insert(position.local, range);
        }
        for (id, range) in &hypotheses.ranges {
            Self::restrict(&mut start, *id, *range);
        }
        for (id, fact) in &hypotheses.congruences {
            start.record_stride(*id, *fact);
        }
        hypotheses.record_multiples(&mut start);
        start.coverage.clone_from(&hypotheses.coverage);
        for (key, bound) in &hypotheses.relations {
            start.relations.at_most(key, *bound);
        }
        for envelope in &hypotheses.envelopes.held {
            if let Some((form, bound)) = Self::envelope_relation(hypotheses, base, envelope) {
                start.relations.at_most(form.terms(), bound);
            }
        }
        // A relation over an array whose coverage an edge back did not keep says nothing here.
        start.end_uncovered();
        self.widen_to_envelopes(hypotheses, &mut start);
        // Without a test the loop ends at its head, in the state that every iteration starts in.
        let (mut state, mut ended) = match test {
            Some(test) => self.condition(test, start.clone()),
            None => (start.clone(), start.clone()),
        };
        if let Some(position) = position
            && let Some(minimum) = position.minimum
            && let Some(range) = ended.values().get(&position.local).copied()
            && range.max >= minimum
        {
            Self::restrict(
                &mut ended,
                position.local,
                Range {
                    min: minimum,
                    ..range
                },
            );
        }
        let guard_periods =
            if first_threshold_walk && state.live && test.is_some_and(crate::effects::reads_only) {
                hypotheses.word_periods(&start, &state)
            } else {
                Vec::new()
            };
        prepare(self, &mut state);
        if let Some(position) = position
            && let Some(length) = position.length
        {
            let last = Range {
                kind: IntegerKind::Int32,
                min: 0,
                max: (length - 1).max(0),
            };
            Self::restrict(&mut state, position.local, last);
        }
        self.narrow_by_envelopes(hypotheses, &mut state);
        self.record_branch(body, &state);
        if !state.live {
            // Why a body that cannot run is walked once more: what the walk records is what
            // the code of the body is compiled from, and an instance where the loop does not
            // run still has it, with the facts of the head and none of the test's.
            self.frames.push(Frame::Checked {
                breaks: Vec::new(),
                continues: Vec::new(),
            });
            // The locals the test and the update write have no range there: the code of the
            // body must not be taken for what it does in an iteration that never starts.
            let mut ghost = start.clone();
            let mut head_writes = Writes::default();
            test.iter().for_each(|test| head_writes.expr(test));
            advance.iter().for_each(|advance| head_writes.expr(advance));
            for id in &head_writes.0 {
                ghost.values_mut().remove(id);
            }
            prepare(self, &mut ghost);
            self.stmt(body, &mut ghost);
            self.frames.pop();
            state.live = false;
        }
        // What the body leaves alone keeps the range it has where the body begins.
        let entry = advance.is_some().then(|| state.clone());
        // A proved trailing step is the only write of its counter in this
        // body. Every continuing edge executes it, so its exact arithmetic
        // can be checked against the range where the body starts.
        let tail_before = if advance.is_none() {
            progress.and_then(|step| step.range(&state))
        } else {
            None
        };
        self.frames.push(Frame::Checked {
            breaks: Vec::new(),
            continues: Vec::new(),
        });
        self.stmt(body, &mut state);
        let Some(Frame::Checked {
            mut breaks,
            mut continues,
        }) = self.frames.pop()
        else {
            unreachable!("the frame pushed above is the one popped")
        };
        if state.live {
            continues.push(state);
        }
        // The update of a `for` runs on every edge back to the head, so what the hypotheses
        // are checked against is the state after it, not the state at the end of the body.
        if let Some(advance) = advance {
            if continues.is_empty() {
                self.skip_dead(advance);
            }
            for edge in &mut continues {
                // Why the entry's ranges: a path that ends a `try` has lost the locals the
                // body never writes, which are what they were where the body began.
                if let Some(entry) = &entry {
                    for (id, range) in entry.values().iter() {
                        if !body_writes.0.contains(&id) {
                            Self::restrict(edge, id, *range);
                        }
                    }
                }
                let mut stepped = Writes::default();
                stepped.expr(advance);
                self.counters_from_relations(&stepped.0, head, edge);
                let before = progress.and_then(|step| step.range(edge));
                self.expr(advance, edge);
                progress = progress.and_then(|step| step.across(before?, edge));
            }
        } else {
            for edge in &continues {
                progress = progress.and_then(|step| step.across(tail_before?, edge));
            }
        }
        if let Some(position) = position {
            for edge in &mut continues {
                self.step_position(position.local, edge);
            }
        }
        // A `do` loop tests after the body: the edge back to the head is the one the test
        // passes, and the one it fails leaves the loop.
        if let Some(closing) = closing {
            let ends = std::mem::take(&mut continues);
            for edge in ends {
                let (passed, failed) = self.condition(closing, edge);
                if passed.live {
                    continues.push(passed);
                }
                if failed.live {
                    breaks.push(failed);
                }
            }
        }
        Trip {
            guard_periods,
            progress,
            ended,
            breaks,
            continues,
        }
    }
    /// `position += 1` on an edge back.
    fn step_position(&self, position: BindingId, edge: &mut State) {
        if let Some(facts) = self.moved_local(position, 1, None, edge) {
            edge.relations = facts;
        }
        if let Some(range) = edge.values_mut().remove(&position)
            && let Some(next) = range.displaced(1)
        {
            edge.values_mut().insert(position, next);
        }
    }
    /// The relation of `envelope` in this search.
    fn envelope_relation(
        hypotheses: &Hypotheses,
        head: &State,
        envelope: &Envelope,
    ) -> Option<(Form, i64)> {
        let entry = match &envelope.subject {
            Subject::Local(id) => *hypotheses.entries.get(id)?,
            Subject::Elements(array) => *head.elems().get(array)?,
        };
        let counter = hypotheses.entries.get(&envelope.counter)?;
        envelope.relation(entry, *counter)
    }
    /// The hull each array an envelope bounds has at the head: up to what the relation allows at
    /// the counter's head range. One it says nothing of has no hull there.
    fn widen_to_envelopes(&self, hypotheses: &Hypotheses, state: &mut State) {
        for array in hypotheses.envelopes.arrays() {
            let Some(entry) = state.elems().get(&array).copied() else {
                continue;
            };
            // Why the hull is taken out first: the bound asked for is the relation's alone.
            state.elems_mut().remove(&array);
            let term = Form::term(Term::Elem(array.clone()));
            let most = self
                .upper(&term, state, relations::DEPTH)
                .and_then(|most| i64::try_from(most).ok())
                .and_then(|most| {
                    Range::new(entry.min.into(), most.max(entry.max).into())?.cast(entry.kind)
                });
            match most {
                Some(range) => {
                    state.elems_mut().insert(array, range);
                }
                None => state.drop_hulls(|held| *held == array),
            }
        }
    }
    /// Raises the slope of each envelope an edge back passed, and drops those it cannot.
    fn check_envelopes(
        &self,
        hypotheses: &mut Hypotheses,
        head: &State,
        continues: &[State],
    ) -> bool {
        let mut changed = false;
        let held = std::mem::take(&mut hypotheses.envelopes.held);
        for envelope in held {
            let Some((form, bound)) = Self::envelope_relation(hypotheses, head, &envelope) else {
                changed = true;
                continue;
            };
            let excess = continues.iter().try_fold(0_i128, |excess, edge| {
                Some(excess.max(self.relation_excess(form.terms(), bound, edge)?))
            });
            match excess {
                Some(0) => hypotheses.envelopes.held.push(envelope),
                Some(excess) => {
                    changed = true;
                    hypotheses.envelopes.held.extend(envelope.raised(excess));
                }
                None => changed = true,
            }
        }
        changed
    }
    /// Gives each local an envelope bounds the range that its relations imply in `state`.
    fn narrow_by_envelopes(&self, hypotheses: &Hypotheses, state: &mut State) {
        if !state.live {
            return;
        }
        for array in hypotheses.envelopes.arrays() {
            self.narrow_hull(&array, state);
        }
        let mut locals: Vec<_> = hypotheses.envelopes.locals().into_iter().collect();
        locals.sort_unstable();
        for id in locals {
            let Some(entry) = hypotheses.entries.get(&id) else {
                continue;
            };
            let current = state.values().get(&id).copied();
            let form = Form::term(Term::Value(lengths::Reference::Local(id)));
            if let Some(range) = self.narrowed(&form, entry.kind, current, state, true) {
                Self::restrict(state, id, range);
                if current.is_none() {
                    state.values_mut().insert(id, range);
                }
            }
        }
    }
    /// What a search that has settled keeps of its hypotheses at the places the loop is left,
    /// and the relations that survived the walks.
    #[allow(clippy::too_many_arguments)]
    fn exit_hypotheses(
        &mut self,
        hypotheses: Hypotheses,
        dropped: Vec<lengths::Reference>,
        base: &State,
        breaks: &[State],
        ends: LoopEnds<'_>,
        started: &Hypotheses,
        key: (StmtId, u8),
    ) -> Option<(Hypotheses, Vec<Relation>)> {
        let LoopEnds {
            test,
            closing,
            position,
            ..
        } = ends;
        let mut kept = Hypotheses {
            heads: hypotheses.ranges.clone(),
            head_congruences: hypotheses.congruences.clone(),
            lost: dropped
                .into_iter()
                .chain(Self::widened_hulls(base, breaks))
                .collect(),
            hulls: base
                .elems()
                .iter()
                .map(|(reference, hull)| (reference.clone(), *hull))
                .collect(),
            coverage: Self::coverage_after(breaks),
            ..Hypotheses::default()
        };
        for (id, range) in hypotheses.ranges {
            // Why the hypothesis is not part of the join: the loop is left only by these
            // edges, so what they hold is all there is to know where it ends, and a head
            // range wider than the exit test lets through would hide that test.
            // Why a loop without a test keeps the hypothesis: its exit edge is the head
            // state, which the caller narrowed to where the body begins, not where the
            // loop ends.
            let seed = (test.is_none() && closing.is_none()).then_some(range);
            let joined = breaks.iter().try_fold(seed, |joined, edge| {
                let value = *edge.values().get(&id)?;
                match joined {
                    Some(joined) => joined.typed_join(value).map(Some),
                    None => Some(Some(value)),
                }
            });
            let joined = match joined {
                Some(Some(joined)) if joined.kind == range.kind => Some(joined),
                Some(Some(_)) => None,
                Some(None) => Some(range),
                None => None,
            };
            if let Some(joined) = joined {
                kept.ranges.push((id, joined));
                // Why no seed for a loop without a test: its head is one of these edges.
                if let Some(fact) =
                    stride::Congruence::join_all(breaks.iter().map(|edge| edge.stride_of(id)))
                {
                    kept.congruences.push((id, fact));
                }
            }
        }
        let fact = |facts: &[(BindingId, stride::Congruence)], id| {
            facts
                .iter()
                .find_map(|&(local, fact)| (local == id).then_some(fact))
        };
        let earlier = started
            .ranges
            .iter()
            .map(|&(id, entry)| {
                let head = kept
                    .heads
                    .iter()
                    .find_map(|&(local, range)| (local == id).then_some(range));
                let earlier = SearchHead {
                    entry,
                    head,
                    entry_fact: fact(&started.congruences, id),
                    fact: fact(&kept.head_congruences, id),
                };
                (id, earlier)
            })
            .collect();
        self.loop_heads.insert(key, earlier);
        let survivors = hypotheses.relations.clone();
        kept.relations = hypotheses
            .relations
            .into_iter()
            .filter(|(key, bound)| breaks.iter().all(|edge| self.holds(key, *bound, edge)))
            .collect();
        // Eliminate the synthetic position using the actual exit-edge length
        // facts. A break before the write contributes its own (possibly zero)
        // bound; a natural exhaustion edge has the proved trip minimum.
        if let Some(position) = position
            && position.minimum.is_some()
            && !breaks.is_empty()
        {
            let floors: Vec<Relation> = kept
                .relations
                .iter()
                .filter_map(|(terms, _)| {
                    let [
                        (Term::Value(lengths::Reference::Local(counter)), 1),
                        (Term::Length(array), -1),
                    ] = terms.as_slice()
                    else {
                        return None;
                    };
                    if *counter != position.local {
                        return None;
                    }
                    let mut negated = Form::default();
                    negated.add(&Form::term(Term::Length(array.clone())), -1)?;
                    let bound = breaks.iter().try_fold(i64::MIN, |bound, edge| {
                        let upper =
                            i64::try_from(self.upper(&negated, edge, relations::DEPTH)?).ok()?;
                        Some(bound.max(upper))
                    })?;
                    (bound < 0).then(|| (negated.terms().to_vec(), bound))
                })
                .collect();
            kept.relations.extend(floors);
        }
        self.forget();
        Some((kept, survivors))
    }
    /// Starts `hypotheses` from what an earlier search of the loop under `key` ended with.
    fn start_from_earlier(&self, hypotheses: &mut Hypotheses, key: (StmtId, u8)) {
        // Why the head ranges an earlier search of this loop ended with start the search: an
        // enclosing search walks this loop again each round with a head that moved little, and a
        // cold start climbs the same chain of joins and thresholds every time, which costs
        // rounds per nesting level multiplied through the nest. A range is joined with the entry,
        // which the head must contain, and the walk checks it like any other candidate, so a range
        // that no longer holds only costs the rounds it widens. A local the earlier search found
        // no range for, from an entry no wider than this one, starts without one: a head with
        // fewer assumptions is only weaker. This is a heuristic, not exact: whether a search finds
        // a range can also depend on facts other than the entry of that local.
        if let Some(earlier) = self.loop_heads.get(&key) {
            hypotheses
                .ranges
                .retain_mut(|(id, range)| match earlier.get(id) {
                    Some(&SearchHead {
                        head: Some(old), ..
                    }) if old.kind == range.kind => {
                        *range = range.join(old);
                        true
                    }
                    // Why only an entry at least as wide: a narrower one may give the head a
                    // range that the wider one could not.
                    Some(&SearchHead {
                        entry, head: None, ..
                    }) => {
                        !(entry.kind == range.kind
                            && range.min <= entry.min
                            && entry.max <= range.max)
                    }
                    _ => true,
                });
            // Why the residue classes start as the ranges do: a class that an earlier search
            // gave up is assumed again, and the walk that finds that out is thrown away, at
            // every level of a nest.
            hypotheses.congruences.retain_mut(|(id, fact)| {
                let Some(&SearchHead {
                    entry_fact: Some(entry),
                    fact: old,
                    ..
                }) = earlier.get(id)
                else {
                    return true;
                };
                match old {
                    Some(old) => fact
                        .join(old)
                        .filter(|joined| joined.modulus != 1)
                        .map(|joined| *fact = joined)
                        .is_some(),
                    None => fact.join(entry) != Some(*fact),
                }
            });
        }
        // Why only beside a range: a walk gives up the class of a local whose range it does not
        // assume.
        let ranges = &hypotheses.ranges;
        hypotheses
            .congruences
            .retain(|(id, _)| ranges.iter().any(|(local, _)| local == id));
    }
    /// The hulls of `head` that an edge holds wider, or does not hold.
    fn widened_hulls(head: &State, edges: &[State]) -> Vec<lengths::Reference> {
        head.elems()
            .iter()
            .filter(|(reference, hull)| {
                edges.iter().any(|edge| {
                    edge.elems()
                        .get(reference)
                        .is_none_or(|held| held.min < hull.min || held.max > hull.max)
                })
            })
            .map(|(reference, _)| reference)
            .collect()
    }
    /// `None` while no edge holds an element of `array` below the least the head's hull allows.
    /// Otherwise the head's hull lowered to what the edges hold, where all of them say.
    fn fallen_hull(
        head: &State,
        array: &lengths::Reference,
        edges: &[State],
    ) -> Option<Option<Range>> {
        let held = head.elems().get(array).copied()?;
        let lowest = edges.iter().try_fold(held.min, |lowest, edge| {
            let back = edge.elems().get(array)?;
            (back.kind == held.kind).then(|| lowest.min(back.min))
        });
        match lowest {
            Some(min) if min >= held.min => None,
            min => Some(min.map(|min| Range { min, ..held })),
        }
    }
    /// The join of what every edge back to the head holds of `id`: `None` when an edge does not
    /// say or holds another kind, `Some(None)` when no edge returns to the head.
    fn back_edge(id: BindingId, kind: IntegerKind, continues: &[State]) -> Option<Option<Range>> {
        continues
            .iter()
            .try_fold(None, |joined: Option<Range>, edge| {
                let value = *edge.values().get(&id)?;
                if value.kind != kind {
                    return None;
                }
                Some(Some(joined.map_or(value, |joined| joined.join(value))))
            })
    }
    /// The head range after `range` met an edge holding `back` outside it. The first rounds join,
    /// which is exact for a bounded number of steps; later an end that still moves jumps to the
    /// next threshold, so the search ends. `None` when no threshold reaches `back`.
    fn widen(
        range: Range,
        back: Range,
        thresholds: &[i64],
        jump: bool,
        joined: &mut bool,
    ) -> Option<Range> {
        let mut wider = range;
        let once = jump && !*joined;
        // Why an end that rests on a threshold joins with the edge once per local: the test caps
        // what the head holds at the threshold, and the step past it is the end the edge reaches,
        // which no threshold names; a head that moves again after that jumps as before.
        if back.max > range.max {
            wider.max = if once
                && thresholds.contains(&range.max)
                && thresholds.last() != Some(&range.max)
                && range.max > range.min
            {
                *joined = true;
                back.max
            } else if jump {
                *thresholds.iter().find(|bound| **bound >= back.max)?
            } else {
                back.max
            };
        }
        if back.min < range.min {
            wider.min = if once
                && thresholds.contains(&range.min)
                && thresholds.first() != Some(&range.min)
                && range.max > range.min
            {
                *joined = true;
                back.min
            } else if jump {
                *thresholds.iter().rev().find(|bound| **bound <= back.min)?
            } else {
                back.min
            };
        }
        Some(wider)
    }
    /// The hypotheses a loop head can be narrowed to: the join of the entry and of every edge back
    /// to the head, which the walk reached under the hypotheses that were assumed. It is only a
    /// candidate; the caller walks the body again under it and keeps it when every edge stays
    /// inside it, which together with the entry lying inside makes it inductive.
    fn head_ranges(
        hypotheses: &Hypotheses,
        backs: &[Option<Option<Range>>],
    ) -> Vec<(BindingId, Range)> {
        hypotheses
            .ranges
            .iter()
            .zip(backs)
            .map(|((id, range), back)| {
                let entry = hypotheses.entries[id];
                let joined = match back {
                    Some(Some(back)) => entry.typed_join(*back),
                    Some(None) => Some(entry),
                    None => None,
                };
                (*id, joined.unwrap_or(*range))
            })
            .collect()
    }
    /// A second candidate, for where the first gives nothing: the entry joined with the edges
    /// that bring back something other than the head. A path that does not write a local
    /// brings the head back, and with it a widened end would stay for ever.
    /// Why not tried first: a local it narrows too far fails the candidate for every local.
    /// Why a local that only the head comes back to keeps its range: the entry alone is not
    /// what such a loop holds, and the walk would be thrown away.
    fn head_ranges_of_writes(
        hypotheses: &Hypotheses,
        continues: &[State],
    ) -> Vec<(BindingId, Range)> {
        hypotheses
            .ranges
            .iter()
            .map(|(id, range)| {
                let mut writes = continues
                    .iter()
                    .filter_map(|edge| edge.values().get(id).copied())
                    .filter(|value| value != range)
                    .peekable();
                let written = match writes.peek() {
                    Some(_) => writes.try_fold(hypotheses.entries[id], Range::typed_join),
                    None => None,
                };
                (*id, written.unwrap_or(*range))
            })
            .collect()
    }
    /// Gives each of `counters` that has no range the range its relations bound it to. Why a
    /// counter has none: the test and the update of a `for` run outside the body walk, so no range
    /// is assumed for it. Why it is sound: the relations are hypotheses the loop checks again on
    /// every edge back to the head, and the range is only what they imply.
    pub(super) fn counters_from_relations(
        &self,
        counters: &HashSet<BindingId>,
        entry: &State,
        state: &mut State,
    ) {
        for id in counters {
            let Some(kind) = entry.values().get(id).map(|range| range.kind) else {
                continue;
            };
            if state.values().get(id).is_some() {
                continue;
            }
            let term = Form::term(Term::Value(lengths::Reference::Local(*id)));
            if let Some(range) = self.narrowed(&term, kind, None, state, false) {
                state.values_mut().insert(*id, range);
            }
        }
    }
    /// Records `range` for `id`, inside what the state already knows of it: both hold, and a loop
    /// envelope grown from a hypothesis can overshoot the ceiling that the guards keep it under.
    pub(super) fn restrict(state: &mut State, id: BindingId, range: Range) {
        state.narrow_keeping_stride(id, range);
    }
    pub(super) fn keep(&self, kept: Hypotheses, state: &mut State) {
        state.drop_hulls(|reference| kept.lost.contains(reference));
        for (reference, hull) in kept.hulls {
            if !kept.lost.contains(&reference) && state.elems().get(&reference).is_none() {
                state.elems_mut().insert(reference, hull);
            }
        }
        for (id, range) in kept.ranges {
            Self::restrict(state, id, range);
        }
        for (id, fact) in kept.congruences {
            state.record_stride(id, fact);
        }
        for (key, bound) in kept.relations {
            state.relations.at_most(&key, bound);
        }
        state.coverage = kept.coverage;
        state.end_uncovered();
    }
}
