//! The statement and loop cases of the integer range walk.
use super::dead_locals::Finished;
use super::lengths::LONGEST_ARRAY;
use super::loop_invariants::{Frame, LoopEnds};
use super::relations::{Form, Term};
use super::*;
use crate::completion_flow::{SwitchWalk, breaks_out, switch_paths};
use crate::effects::reads_only;

/// The deepest nesting, counting the loop itself, at which a loop is searched at all.
/// Why bounded: a search walks the body, and so every loop inside it, several times, so a nest
/// that does this at every level costs a power of its depth. Past `SEARCHED` a loop assumes
/// nothing about its head and is walked once, which is weaker and never unsound.
const SEARCHED: usize = 6;
/// How many fields of the receiver a walk follows the distance of; each costs two relations.
const MOVED_FIELDS: usize = 3;

/// Records the range a freshly bound local has where it is defined, when it has no range.
fn bind_defined(state: &mut State, id: BindingId, value: Option<Range>, defined: Option<Range>) {
    if value.is_none()
        && let Some(range) = defined
    {
        state.defined.insert(id, calls::ResultRange::Known(range));
    }
}
/// A `switch` walked from a state that no test changes: what a test may write is forgotten in it.
struct Cases<'w, 'a, 'c> {
    walk: &'w mut Walk<'a>,
    discriminant: &'c Expr,
    discriminant_range: Option<Range>,
    cases: &'c [SwitchCase],
    /// The cases whose comparison says what the operands hold in their body.
    selecting: Vec<bool>,
}
impl SwitchWalk for Cases<'_, '_, '_> {
    type State = State;
    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }
    fn test(&mut self, case: usize, state: Option<State>) -> Option<State> {
        if !self.selecting[case]
            && let Some((test, state)) = self.cases[case].test.as_ref().zip(state.as_ref())
        {
            self.walk.expr(test, &mut state.clone());
        }
        state
    }
    fn select(&mut self, matched: &mut [Option<State>], _missed: &mut Option<State>) {
        for (index, case) in self.cases.iter().enumerate() {
            if !self.selecting[index] {
                continue;
            }
            if let Some((test, state)) = case.test.as_ref().zip(matched[index].as_mut()) {
                let (equal, _) = self.walk.comparison(
                    BinaryOperator::StrictEquality,
                    self.discriminant,
                    test,
                    state.clone(),
                    Some(self.discriminant_range),
                );
                // Why a case no value reaches is still walked from the state before the
                // test: a loop that adds in such a body bounds its sums by what the body
                // adds, which a walk that skipped it would not have seen.
                if equal.live {
                    *state = equal;
                }
            }
        }
    }
    fn body(&mut self, case: usize, state: Option<State>) -> Option<State> {
        let mut state = state?;
        for stmt in &self.cases[case].body {
            self.walk.stmt(stmt, &mut state);
        }
        state.live.then_some(state)
    }
    fn join(&self, left: Option<State>, right: Option<State>) -> Option<State> {
        match (left, right) {
            (Some(left), Some(right)) => Some(join(left, &right)),
            (state, None) | (None, state) => state,
        }
    }
}
impl Walk<'_> {
    pub(super) fn stmt(&mut self, stmt: &Stmt, state: &mut State) {
        if !state.live {
            self.mark_dead(stmt);
            return;
        }
        if let StmtKind::For { body, .. }
        | StmtKind::ForOf { body, .. }
        | StmtKind::While { body, .. }
        | StmtKind::DoWhile { body, .. } = &stmt.kind
        {
            self.search_ordinals.remove(&body.id);
        }
        let frame = match stmt.kind {
            StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. } => Some(Frame::Loop),
            StmtKind::Switch { .. } => Some(Frame::Switch),
            _ => None,
        };
        let framed = frame.is_some();
        self.frames.extend(frame);
        // Why the statements inside one start from nothing but which arrays were allocated here:
        // a loop runs them again after the state they leave, and a branch runs one of them, so
        // what held of the elements before it is not what they find.
        self.statement(stmt, state);
        if framed {
            self.frames.pop();
        }
    }
    fn statement(&mut self, stmt: &Stmt, state: &mut State) {
        match &stmt.kind {
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                // Catch/finally may observe a partial mutation before an abrupt exit.
                // Independent fresh states still prove local literal ranges, and the returns
                // they make are joined into the function's result as usual. A fresh state knows
                // less than the real one, so a block it finishes may be one the real state
                // never finishes, never the reverse.
                let completes = |walk: &mut Self, block: &Block, mut branch: State| {
                    for statement in &block.statements {
                        walk.stmt(statement, &mut branch);
                    }
                    branch.live
                };
                // A jump out of the body or the catch runs the finalizer first.
                self.frames
                    .extend(finalizer.as_ref().map(|_| Frame::Finalized));
                // Why the body starts from the state at the `try`: nothing has run in it yet, so what
                // held before holds, and each statement then updates it as in any block. The catch
                // and the finalizer cannot say how far the body got.
                let body_completes = completes(self, body, state.clone());
                let catch_completes = catch
                    .as_ref()
                    .map(|catch| completes(self, catch, state.forgotten()));
                if finalizer.is_some() {
                    self.frames.pop();
                }
                let finalizer_completes = finalizer
                    .as_ref()
                    .map(|block| completes(self, block, state.forgotten()));
                // The code after the statement runs only when the finalizer finishes and the body
                // finished, or threw into a catch that finished.
                state.live = (body_completes || catch_completes == Some(true))
                    && finalizer_completes != Some(false);
                state.clear();
            }
            StmtKind::Throw(value) => {
                self.expr(value, state);
                state.live = false;
            }
            StmtKind::Block(block) => {
                self.statements(&block.statements, state);
                // Why the bindings are forgotten: a peeled loop leaves one block of its own
                // for each iteration, and the facts of every one of them would be copied with
                // the state at each statement after it.
                for binding in &block.bindings {
                    state.relations.substitute_local(binding.id);
                    bind(state, binding.id, None);
                }
            }
            StmtKind::Declare(declarations) => self.declarations(declarations, state),
            StmtKind::Eval(expr) => {
                self.expr(expr, state);
            }
            StmtKind::Return(value) => {
                // Why the state before the value: a condition with effects (`x++ > 0 || a > x`)
                // must be split from where it starts, not from what its evaluation left.
                let before = state.clone();
                let range = value.as_ref().and_then(|value| self.expr(value, state));
                if state.live {
                    bits::join_return(
                        &mut self.return_facts.bits,
                        Some(if value.is_some() {
                            self.last_bits
                        } else {
                            bits::Bits::default()
                        }),
                    );
                    self.return_facts.defined.join(
                        value.as_ref().map_or(calls::ResultRange::Bottom, |value| {
                            self.defined_expression(value)
                        }),
                        None,
                    );
                    self.return_facts
                        .numeric
                        .join(calls::ResultRange::from(range), None);
                    let returned = match value {
                        Some(value) => {
                            points::argument_pieces(value, range, state, &self.piece_results())
                        }
                        None => points::PieceSet::Top,
                    };
                    self.return_facts.pieces.join(&returned);
                    self.record_return_facts(value.as_ref(), range, state);
                    self.record_return_coverage(value.as_ref(), state);
                    match value {
                        Some(value)
                            if matches!(value.kind, ExprKind::Literal(Literal::Boolean(false))) =>
                        {
                            self.record_false_return(state);
                        }
                        Some(value)
                            if matches!(value.kind, ExprKind::Literal(Literal::Boolean(true))) =>
                        {
                            self.record_true_return(state);
                        }
                        // `return a >= 0 && a < n`: the parameters are bounded where it answers
                        // `true`, as in `if (a >= 0 && a < n) return true`, and where it answers
                        // `false` by the other side of the test.
                        Some(value) if is_condition(value) => {
                            let saved = self.tables();
                            let (yes, no) = self.condition(value, before);
                            self.restore(saved);
                            if yes.live {
                                self.record_true_return(&yes);
                            }
                            if no.live {
                                self.record_false_return(&no);
                            }
                        }
                        _ => {
                            self.record_true_return(state);
                            self.record_false_return(state);
                        }
                    }
                }
                state.live = false;
            }
            // Why each disjunct walks the branch on its own: `if (to - from === 32 || from - to === 32)`
            // bounds the operands differently in each, and the join of the two states forgets
            // what either proves about a sum or difference the branch computes.
            StmtKind::If { test, yes, no }
                if matches!(
                    &test.kind,
                    ExprKind::Logical {
                        operator: LogicalOperator::Or,
                        ..
                    }
                ) && straight_line(yes) =>
            {
                let ExprKind::Logical { left, right, .. } = &test.kind else {
                    unreachable!("matched above");
                };
                let (first, remaining) = self.condition(left, state.clone());
                let (second, mut no_state) = self.condition(right, remaining);
                self.record_branch(yes, &join(first.clone(), &second));
                // Why only the live disjuncts: a walk of a dead state marks the branch unreachable
                // for good, though the other disjunct reaches it.
                let yes_state = match (first.live, second.live) {
                    (true, true) => {
                        let (mut first, mut second) = (first, second);
                        self.stmt(yes, &mut first);
                        self.stmt(yes, &mut second);
                        join(first, &second)
                    }
                    (_, true) => {
                        let mut second = second;
                        self.stmt(yes, &mut second);
                        second
                    }
                    _ => {
                        let mut first = first;
                        self.stmt(yes, &mut first);
                        first
                    }
                };
                if let Some(no) = no {
                    self.record_branch(no, &no_state);
                    self.stmt(no, &mut no_state);
                }
                *state = join(yes_state, &no_state);
            }
            StmtKind::If { test, yes, no } => {
                let (mut yes_state, mut no_state) = self.condition(test, state.clone());
                self.record_branch(yes, &yes_state);
                self.stmt(yes, &mut yes_state);
                if let Some(no) = no {
                    self.record_branch(no, &no_state);
                    self.stmt(no, &mut no_state);
                }
                *state = join(yes_state, &no_state);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => self.for_loop(stmt, init, test, update, body, state),
            StmtKind::DoWhile { test, body } => {
                // As for `while`, a binding the loop never writes keeps its fact on every
                // iteration, so only the written ones are forgotten. The test runs after the
                // body with the facts of the loop head, which only the written bindings differ in.
                let initial = state.clone();
                let mut writes = Writes::default();
                writes.stmt(stmt);
                let effects = self
                    .carriers
                    .write_effects
                    .of(|collector| collector.stmt(stmt));
                kill_keeping(
                    state,
                    &writes,
                    Some(&effects),
                    self.extents,
                    &self.carriers.read_only,
                );
                // Why all of it: only what the search below proves of the arrays holds past the head.
                state.coverage.clear();
                state.end_uncovered();
                let mut head = state.clone();
                // Only the loop's own check carries the hull of a stored array past it.
                drop_stored_hulls(state, &writes);
                let mut test_writes = Writes::default();
                test_writes.expr(test);
                // The hypotheses are checked where the body ends, before the test: a call in the
                // test could still change what a relation between a cursor and an array length says.
                // As `while` does, hypothesize a range for each written local and keep those that
                // the end of the body proves again, so a cursor bounded by a guard in the body keeps
                // its range across iterations.
                let hypotheses =
                    if self.may_search() && test_writes.0.is_empty() && reads_only(test) {
                        let mut hypotheses =
                            self.loop_hypotheses(&initial, &writes, Some(test), body);
                        self.propose_multiples(&mut hypotheses, &initial, &writes, body);
                        hypotheses
                    } else {
                        Default::default()
                    };
                let kept = if hypotheses.is_empty() {
                    drop_stored_hulls(&mut head, &writes);
                    self.stmt(body, &mut head);
                    None
                } else {
                    let edges = LoopEnds {
                        closing: Some(test),
                        ..LoopEnds::default()
                    };
                    let kept = self.checked_loop(edges, body, &head, hypotheses, |_, _| {});
                    Some(kept)
                };
                match kept {
                    // The search walked the test on every edge that reaches it.
                    Some(kept) => self.keep(kept, state),
                    None => {
                        self.expr(test, &mut state.clone());
                    }
                }
            }
            StmtKind::While { test, body } => {
                self.while_loop(stmt, test, body, state);
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.for_of_loop(binding, iterable, body, state);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.switch(stmt, discriminant, cases, state);
            }
            StmtKind::Break | StmtKind::Continue => {
                self.leave(stmt, state);
                state.live = false;
            }
            StmtKind::Empty => {}
        }
    }
    /// A run of statements.
    pub(super) fn statements(&mut self, statements: &[Stmt], state: &mut State) {
        let mut finished = None;
        for (index, stmt) in statements.iter().enumerate() {
            self.stmt(stmt, state);
            if index + 1 < statements.len() {
                for binding in finished
                    .get_or_insert_with(|| Finished::of(statements))
                    .after(index)
                {
                    state.forget_finished(*binding);
                }
            }
        }
    }
    fn for_loop(
        &mut self,
        stmt: &Stmt,
        init: &Option<ForInit>,
        test: &Option<Expr>,
        update: &Option<Expr>,
        body: &Stmt,
        state: &mut State,
    ) {
        if let Some(init) = init {
            match init {
                ForInit::Declarations(ds) => self.declarations(ds, state),
                ForInit::Expression(expr) => {
                    self.expr(expr, state);
                }
            }
        }
        let mut initial = state.clone();
        let mut writes = Writes::default();
        if let Some(test) = test {
            writes.expr(test);
        }
        if let Some(update) = update {
            writes.expr(update);
        }
        writes.stmt(body);
        let effects = self.carriers.write_effects.of(|collector| {
            test.iter().for_each(|test| collector.expr(test));
            update.iter().for_each(|update| collector.expr(update));
            collector.stmt(body);
        });
        kill_keeping(
            state,
            &writes,
            Some(&effects),
            self.extents,
            &self.carriers.read_only,
        );
        // Why all of it: only what the search below proves of the arrays holds past the head.
        state.coverage.clear();
        state.end_uncovered();
        // A write in the test or update is not part of the body's interval map.
        let mut head_writes = Writes::default();
        if let Some(test) = test {
            head_writes.expr(test);
        }
        if let Some(update) = update {
            head_writes.expr(update);
        }
        let replacing = self.follow_replacing(
            &[test.as_ref(), update.as_ref()],
            body,
            &writes,
            &mut initial,
        );
        let mut hypotheses = self.loop_hypotheses(&initial, &writes, test.as_ref(), body);
        if !test.as_ref().is_none_or(reads_only) {
            hypotheses.forget_length_relations();
        }
        self.propose_multiples(&mut hypotheses, &initial, &writes, body);
        // Why only a test without effects: a test that writes the counter or shortens an array
        // runs between the head and the body, which the relation is not shifted across.
        if test.as_ref().is_none_or(reads_only) {
            hypotheses.propose_entry_relations(
                &initial,
                &|term: &Term| {
                    term.ghost()
                        || writes.0.iter().any(|id| term.uses_binding(*id))
                        || term.touched(&effects)
                },
                update.as_ref().and_then(crate::loop_summary::local_step),
            );
        }
        let mut skip_body = false;
        let mut dead_exit = None;
        // A test that fails where the loop is entered keeps the body from ever running. Why the
        // body is still walked, from the state without the loop's writes: what the walk records
        // is what its code is compiled from, and the hypotheses would assume a head it never has.
        if let Some(test) = test {
            let saved = self.tables();
            let (entered, left) = self.condition(test, initial.clone());
            self.restore(saved);
            if !entered.live {
                dead_exit = Some(left);
                self.mark_dead(body);
                hypotheses = loop_invariants::Hypotheses::default();
                skip_body = true;
            }
        }
        let searched = self.may_search();
        if !searched {
            hypotheses = loop_invariants::Hypotheses::default();
        }
        // Why the tables are restored before the search: a walk of the test without the
        // hypotheses records the ranges of its operands from the state the loop was entered in,
        // which would hide what the hypotheses prove.
        let tables = (!hypotheses.is_empty()).then(|| self.tables());
        if tables.is_none() {
            drop_stored_hulls(state, &writes);
        }
        if let Some(test) = test {
            if skip_body {
                // Why the test is walked from the entry state: the ranges it records decide the
                // comparison, and the state with the loop's writes removed would widen them.
                self.expr(test, &mut initial.clone());
            } else {
                self.expr(test, state);
            }
        }
        let exit = state.clone();
        let mut bound = None;
        let kept = match tables {
            None => {
                if let Some(test) = test {
                    self.assume_test_relation(test, state);
                }
                if skip_body {
                    // Why from the state that enters the loop, with the test assumed: no state
                    // satisfies both, so the walk proves whatever the code of the body asks.
                    let mut vacuous = initial.clone();
                    if let Some(test) = test {
                        self.assume_test_relation(test, &mut vacuous);
                    }
                    self.stmt(body, &mut vacuous);
                } else {
                    self.stmt(body, state);
                }
                if let Some(update) = update {
                    // A continue can bypass any later assignment in the body.
                    // Do not use its final lexical state to certify the update.
                    let mut body_writes = Writes::default();
                    body_writes.stmt(body);
                    let mut update_state = exit.clone();
                    kill(
                        &mut update_state,
                        &body_writes,
                        self.extents,
                        &self.carriers.read_only,
                    );
                    self.expr(update, &mut update_state);
                }
                None
            }
            Some(tables) => {
                self.restore(tables);
                let head = exit.clone();
                let edges = LoopEnds {
                    test: test.as_ref(),
                    advance: update.as_ref(),
                    ..LoopEnds::default()
                };
                let mut prepare = |walk: &mut Self, body_state: &mut State| {
                    walk.counters_from_relations(&head_writes.0, &initial, body_state);
                    if let Some(test) = test {
                        walk.assume_test_relation(test, body_state);
                    }
                };
                let kept = self.checked_loop(edges, body, &head, hypotheses, &mut prepare);
                bound = self.settled_trip_bound(&initial, &head, test.as_ref(), &kept);
                Some(kept)
            }
        };
        self.record_trips(stmt, bound);
        state.live = exit.live;
        // Zero trips and abrupt exits cannot inherit body-only narrowing.
        *state = exit;
        kill_after(
            state,
            &writes,
            &effects,
            self.extents,
            &self.carriers.read_only,
        );
        // The loop leaves the state it was entered in, past its test.
        if let Some(left) = dead_exit {
            *state = left;
        }
        let proved = kept.is_some();
        if let Some(kept) = kept {
            self.keep(kept, state);
        }
        if state.live
            && let Some(test) = test
            && !breaks_out(body)
            && reads_only(test)
        {
            let calls = self.calls.mark();
            let (_, left) = self.condition(test, state.clone());
            self.calls.rollback(calls);
            self.calls.release();
            if left.live {
                state.relations = left.relations;
            }
        }
        self.settle_replacing(replacing, proved, state);
        self.forget_declared(init, state);
    }
    /// Drops what a `for` header declared once the loop is over.
    fn forget_declared(&mut self, init: &Option<ForInit>, state: &mut State) {
        // What the loop declared is out of scope after it. Why it is forgotten here: the state is
        // copied at every statement and loop of the function, so the counters of all the loops
        // before this one would make each copy longer.
        // Only the failing test leaves a loop without a `break` (a labelled jump is lowered to
        // plain ones, `frontend/labeled.rs`), so its negation holds here with the relations of
        // the head. The declared locals are eliminated below for the reason given there.
        if let Some(ForInit::Declarations(declarations)) = init {
            for declaration in declarations {
                if let Some(range) = state.values().get(&declaration.binding.id) {
                    state
                        .relations
                        .bound_lengths_by(declaration.binding.id, *range);
                }
                state.relations.eliminate(declaration.binding.id, |array| {
                    matches!(array, lengths::Reference::Local(id) if self.carriers.list_arrays.contains(id))
                        || matches!(array, lengths::Reference::Entry(_))
                });
            }
            for declaration in declarations {
                bind(state, declaration.binding.id, None);
            }
        }
    }
    fn while_loop(&mut self, stmt: &Stmt, test: &Expr, body: &Stmt, state: &mut State) {
        let mut initial = state.clone();
        let mut writes = Writes::default();
        writes.stmt(stmt);
        let effects = self
            .carriers
            .write_effects
            .of(|collector| collector.stmt(stmt));
        kill_keeping(
            state,
            &writes,
            Some(&effects),
            self.extents,
            &self.carriers.read_only,
        );
        // Why all of it: only what the search below proves of the arrays holds past the head.
        state.coverage.clear();
        state.end_uncovered();
        let replacing = self.follow_replacing(&[Some(test)], body, &writes, &mut initial);
        let mut hypotheses = self.loop_hypotheses(&initial, &writes, Some(test), body);
        self.propose_multiples(&mut hypotheses, &initial, &writes, body);
        // A test that fails where the loop is entered keeps the body from ever running.
        // Why only a test without calls: walking it from the entry state would record the
        // arguments of its call sites before the loop's writes are removed.
        let mut dead_exit = None;
        if reads_only(test) {
            let saved = self.tables();
            let (entered, left) = self.condition(test, initial.clone());
            self.restore(saved);
            if !entered.live {
                self.mark_dead(body);
                hypotheses = loop_invariants::Hypotheses::default();
                dead_exit = Some(left);
            }
        }
        let searched = self.may_search();
        if !searched {
            hypotheses = loop_invariants::Hypotheses::default();
        }
        // A walk of the test without the hypotheses records the ranges of its operands from the
        // state the loop was entered in. Those records would hide what the hypotheses prove, so
        // they are discarded.
        let tables = (!hypotheses.is_empty()).then(|| self.tables());
        let head = state.clone();
        self.expr(test, state);
        let prepare = |_: &mut Self, _: &mut State| {};
        let kept = match tables {
            Some(tables) => {
                self.restore(tables);
                let edges = LoopEnds {
                    test: Some(test),
                    ..LoopEnds::default()
                };
                let kept = self.checked_loop(edges, body, &head, hypotheses, &prepare);
                Some(kept)
            }
            None => {
                drop_stored_hulls(state, &writes);
                let (mut body_state, _) = self.condition(test, state.clone());
                prepare(self, &mut body_state);
                self.stmt(body, &mut body_state);
                None
            }
        };
        let bound = kept
            .as_ref()
            .and_then(|kept| self.settled_trip_bound(&initial, &head, Some(test), kept));
        self.record_trips(stmt, bound);
        kill_after(
            state,
            &writes,
            &effects,
            self.extents,
            &self.carriers.read_only,
        );
        // A test that fails where the loop is entered leaves the state it was entered in.
        if let Some(left) = dead_exit {
            *state = left;
        }
        let proved = kept.is_some();
        if let Some(kept) = kept {
            self.keep(kept, state);
        }
        // Only the failing test leaves a loop without a `break`, so what the test read of a field and
        // the relations it gave hold negated there, whatever the body did to the field before.
        if state.live && !breaks_out(body) {
            // Why the call sites it walks are not kept: the state here has the written locals
            // killed, so a call in the test would hand its callee unknown arguments, while the
            // evaluation that ends the loop is the one the head walk already recorded.
            let calls = self.calls.mark();
            let (_, exit) = self.condition(test, state.clone());
            self.calls.rollback(calls);
            self.calls.release();
            if exit.live {
                state.fields_mut().replace_with(exit.fields());
                state.relations = exit.relations;
            }
        }
        self.settle_replacing(replacing, proved, state);
        // Nothing leaves `while (true)` but a `break`, so without one the statement after the loop
        // is dead and a function ending in it returns only what its `return`s return.
        if matches!(test.kind, ExprKind::Literal(Literal::Boolean(true))) && !breaks_out(body) {
            state.live = false;
        }
    }
    /// Minimum visits on the normal exhaustion edge, from the same length
    /// facts used by an ordinary array read. A live iterator or another
    /// expression returning an unproved alias makes no promise of exhaustion.
    fn iteration_minimum(
        &self,
        iterable: &Expr,
        kept: Option<&lengths::Reference>,
        initial: &State,
    ) -> Option<i64> {
        let least = if let Some(array) = kept {
            // A string's length counts UTF-16 code units, not visits.
            if !matches!(
                self.carriers.kinds.expr(iterable),
                crate::array_kinds::Kind::Array(_)
            ) && !self.carriers.typed_elements.contains_key(&iterable.id)
            {
                return None;
            }
            let mut negated = Form::default();
            negated.add(&Form::term(Term::Length(array.clone())), -1)?;
            let relation = self
                .upper(&negated, initial, relations::DEPTH)
                .and_then(|most| i64::try_from(-most).ok())
                .unwrap_or(0);
            relation.max(i64::from(
                self.extents.minimum(iterable.id, |_| 0).unwrap_or(0),
            ))
        } else if collection_sizes::snapshot_call(iterable).is_some() {
            // The checked materialization is a new array; the previous
            // collection's subsequent size is not the snapshot's length.
            self.analysis.local_length.get(iterable.id)?.checked_neg()?
        } else {
            i64::from(
                crate::array_arguments::fresh_length(iterable)
                    .or_else(|| self.extents.fixed_allocation_minimum(iterable.id))?,
            )
        };
        (least > 0 && least <= i64::from(LONGEST_ARRAY)).then_some(least)
    }
    fn for_of_loop(&mut self, binding: &Binding, iterable: &Expr, body: &Stmt, state: &mut State) {
        self.expr(iterable, state);
        state.values_mut().remove(&binding.id);
        state.defined.remove(&binding.id);
        let initial = state.clone();
        let mut writes = Writes::default();
        writes.stmt(body);
        let effects = self
            .carriers
            .write_effects
            .of(|collector| collector.stmt(body));
        kill_keeping(
            state,
            &writes,
            Some(&effects),
            self.extents,
            &self.carriers.read_only,
        );
        // Why all of it: only what the search below proves of the arrays holds past the head.
        state.coverage.clear();
        state.end_uncovered();
        // Why the presence question before the range of the elements: a walk also visits the holes,
        // and a hole is `undefined`, which no range describes.
        let literal = match iterable.kind {
            ExprKind::Local(array) => self.observed.array_numbers(array),
            _ => None,
        };
        let element = literal.or_else(|| {
            self.every_element_present(iterable)
                .then(|| self.array_elements(iterable))
                .flatten()
        });
        // Why the range the family assumes also when no position is known present: an element
        // that is absent is `undefined`, which has no range, so the binding has this range
        // wherever it is defined, as an element read has.
        // Where it is defined, a `UdonInt` binding holds an Int32 whatever the array is, so a
        // test that shows it defined has a range to narrow.
        let defined = self.observed.element(iterable.id).or_else(|| {
            // An optional `UdonInt` binding still holds an Int32 wherever it is
            // defined: the absence tag is outside the present value domain.
            (binding.declared.payload == Some(PayloadKind::Scalar(ScalarKind::UdonInt))
                && !binding.declared.null)
                .then_some(Range {
                    kind: IntegerKind::Int32,
                    min: i64::from(i32::MIN),
                    max: i64::from(i32::MAX),
                })
        });
        let mut hypotheses = self.loop_hypotheses(&initial, &writes, None, body);
        // Why only a loop with something to prove: the position is there to bound it.
        let stores_followed = writes
            .3
            .iter()
            .any(|array| state.elems().get(array).is_some());
        let array = lengths::Reference::array(iterable);
        let kept = array
            .as_ref()
            .filter(|array| length_survives(array, Some(&effects), &writes));
        // The evaluated collection, rather than another read of its source,
        // supplies the minimum number of visits if no body effect can shorten it.
        let length_moves =
            |term: &Term| matches!(term, Term::Length(array) if writes.2.contains(array));
        let has_candidate = !writes.2.is_empty()
            && initial
                .relations
                .own_iter()
                .any(|(key, _)| key.iter().any(|(term, _)| length_moves(term)));
        let minimum = has_candidate
            .then(|| self.iteration_minimum(iterable, kept, &initial))
            .flatten();
        let position =
            (!hypotheses.is_empty() || stores_followed || minimum.is_some()).then(|| {
                let length = kept
                    .map(|array| {
                        let length = Form::term(Term::Length(array.clone()));
                        let longest = i64::from(LONGEST_ARRAY);
                        let known = self.upper(&length, &initial, relations::DEPTH);
                        let known = known.and_then(|value| i64::try_from(value).ok());
                        known.map_or(longest, |value| value.min(longest))
                    })
                    // Why the cap still where the loop may change the length: it bounds every
                    // array the local holds, at any point of the program.
                    .or_else(|| match &array {
                        Some(lengths::Reference::Local(id)) => self.array_cap(id).map(i64::from),
                        _ => None,
                    })
                    .or_else(|| minimum.map(|_| i64::from(LONGEST_ARRAY)));
                loop_invariants::Position {
                    // Why counted down from the end: the ids of the program's bindings count up.
                    local: BindingId(u32::MAX - body.id.0),
                    length,
                    minimum,
                }
            });
        if let Some(position) = position {
            hypotheses.count(position, array.as_ref());
            if position.minimum.is_some() {
                // The existing anchored-entry relation search supplies the
                // length/counter candidates; every continuing body edge must
                // preserve them, including a continue that skipped the write.
                hypotheses.propose_entry_relations(&initial, &length_moves, None);
            }
        }
        if !self.may_search() {
            hypotheses = loop_invariants::Hypotheses::default();
        }
        let exit = state.clone();
        let kept = if hypotheses.is_empty() {
            drop_stored_hulls(state, &writes);
            bind(state, binding.id, element);
            bind_defined(state, binding.id, element, defined);
            self.record_step_read(iterable, &effects, state);
            self.stmt(body, state);
            None
        } else {
            let head = state.clone();
            let id = binding.id;
            let edges = LoopEnds {
                position,
                ..LoopEnds::default()
            };
            Some(
                self.checked_loop(edges, body, &head, hypotheses, |walk, body_state| {
                    bind(body_state, id, element);
                    bind_defined(body_state, id, element, defined);
                    walk.record_step_read(iterable, &effects, body_state);
                    walk.seed_for_of_coverage(id, iterable, body_state);
                }),
            )
        };
        *state = exit;
        kill(state, &writes, self.extents, &self.carriers.read_only);
        // Why again: the head state keeps the hull of an array the body stores into, which only
        // the loop's own check carries past it.
        drop_stored_hulls(state, &writes);
        state.values_mut().remove(&binding.id);
        state.defined.remove(&binding.id);
        if let Some(kept) = kept {
            self.keep(kept, state);
        }
        // No code after the loop names the position.
        if let Some(position) = position {
            state.values_mut().remove(&position.local);
            state.relations.binding(position.local);
        }
    }
    fn switch(
        &mut self,
        stmt: &Stmt,
        discriminant: &Expr,
        cases: &[SwitchCase],
        state: &mut State,
    ) {
        let discriminant_range = self.expr(discriminant, state);
        // Why kept: a body entered by its own test, and not by falling through, starts from the
        // state before the switch, which the kill below would widen for every local a body
        // writes (a counter the loop in a body steps from zero).
        // Why only when no test runs code: a test runs before the body it selects and may write a
        // local or shorten an array, which `before` has not seen.
        let tests_pure = cases.iter().all(|case| {
            case.test.as_ref().is_none_or(|test| {
                let mut written = Writes::default();
                written.expr(test);
                reads_only(test) && written.0.is_empty()
            })
        });
        let before = state.clone();
        let mut writes = Writes::default();
        writes.stmt(stmt);
        kill(state, &writes, self.extents, &self.carriers.read_only);
        let effects = self
            .carriers
            .write_effects
            .of(|collector| collector.stmt(stmt));
        Self::settle_switch_coverage(&writes, &effects, state);
        // Why only a discriminant that reads no local a body writes: a case then compares the value
        // the switch evaluated once, and its range from before the bodies still holds.
        let unwritten = |expr: &Expr| {
            let mut read = Writes::default();
            read.expr(expr);
            let mut locals = Locals::default();
            locals.expr(expr);
            reads_only(expr)
                && read.0.is_empty()
                && !locals.1
                && locals.0.iter().all(|id| !writes.0.contains(id))
        };
        let narrowing = unwritten(discriminant);
        let selecting: Vec<bool> = cases
            .iter()
            .map(|case| narrowing && case.test.as_ref().is_some_and(unwritten))
            .collect();
        let entry = if tests_pure { before } else { state.clone() };
        let mut cases = Cases {
            walk: self,
            discriminant,
            discriminant_range,
            cases,
            selecting,
        };
        // Why the state it answers is not kept: the switch leaves with everything it writes
        // forgotten, which holds however it is left.
        switch_paths(&mut cases, Some(entry));
    }
    // `do { ... counter--; ... } while (counter >= limit)` (or `>`): the body runs once with the
    // start, and every later run follows a test the counter passed, so the counter at the top of
    // the body lies between the smaller of the start and the lowest value the test passes, and the
    // start. It only decreases, so the start is also the greatest.
    pub(super) fn record_branch(&mut self, branch: &Stmt, state: &State) {
        let seen = if state.live {
            &mut self.analysis.live_branches
        } else {
            &mut self.analysis.dead_branches
        };
        seen.insert(branch.id, ());
    }

    /// Marks the body of a loop whose test fails where the loop is entered.
    fn mark_dead(&mut self, body: &Stmt) {
        struct Dead<'a>(&'a mut journal::Journal<StmtId, ()>);
        impl Visit for Dead<'_> {
            fn stmt(&mut self, stmt: &Stmt) {
                self.0.insert(stmt.id, ());
                visit::walk_stmt(self, stmt);
            }
        }
        Dead(&mut self.analysis.dead_statements).stmt(body);
    }

    /// Whether the loop being walked, the innermost `Frame::Loop`, is shallow enough to search.
    fn may_search(&self) -> bool {
        self.loop_depth() <= SEARCHED
    }
    fn loop_depth(&self) -> usize {
        self.frames
            .iter()
            .filter(|frame| matches!(frame, Frame::Loop))
            .count()
    }
    /// Records how often the body of the loop runs in one entry, `None` where the walk does not
    /// count its trips or the relations leave the count open.
    fn settled_trip_bound(
        &mut self,
        initial: &State,
        head: &State,
        test: Option<&Expr>,
        kept: &loop_invariants::Hypotheses,
    ) -> Option<i128> {
        let progress = kept.progress?;
        let test = test?;
        if !progress.bounded_by(test) {
            return None;
        }
        let entry = self.body_entry(Some(test), head, kept);
        progress.visits(initial, &entry)
    }

    fn record_trips(&mut self, stmt: &Stmt, trips: Option<i128>) {
        let trips = trips.and_then(|trips| i64::try_from(trips).ok());
        self.analysis.trips.record(stmt.id, trips);
    }
    /// The state the body of a loop is entered in under the head ranges its search proved: the
    /// head with those ranges, past the test. The tables the walk of the test writes are given back.
    fn body_entry(
        &mut self,
        test: Option<&Expr>,
        head: &State,
        kept: &loop_invariants::Hypotheses,
    ) -> State {
        let saved = self.tables();
        let mut start = head.clone();
        kept.restrict_to_heads(&mut start);
        let entry = match test {
            Some(test) => self.condition(test, start).0,
            None => start,
        };
        self.restore(saved);
        entry
    }
}

/// Both lists follow the strictly increasing parameter indices of the original signature.
/// Keep a link only where the returns agree on the parameter and still bound at least one end.
pub(super) fn join_result_links(
    joined: &mut Option<Vec<calls::ResultLink>>,
    links: Vec<calls::ResultLink>,
) {
    let Some(retained) = joined else {
        *joined = Some(links);
        return;
    };
    let mut remaining = links.as_slice();
    retained.retain_mut(|link| {
        while let Some((other, rest)) = remaining.split_first() {
            match (other.base, other.parameter).cmp(&(link.base, link.parameter)) {
                std::cmp::Ordering::Less => remaining = rest,
                std::cmp::Ordering::Equal => {
                    remaining = rest;
                    link.least = link.least.zip(other.least).map(|(a, b)| a.min(b));
                    link.most = link.most.zip(other.most).map(|(a, b)| a.max(b));
                    return link.least.is_some() || link.most.is_some();
                }
                std::cmp::Ordering::Greater => break,
            }
        }
        false
    });
}

impl Walk<'_> {
    /// A return that may answer `true`: the range each parameter holds there, or none when the
    /// function assigns it, so that the range is not the one the caller passed.
    /// Bounds the returned value by the length of each array parameter, by the relations and
    /// ranges in force at this return.
    fn record_result_bounds(&mut self, value: Option<&Expr>, state: &State) {
        let form = value.and_then(|value| self.linear(value, &mut None, true));
        let bounds: Vec<(usize, i64)> = self
            .array_parameters
            .iter()
            .filter_map(|(index, id)| {
                let mut difference = form.clone()?;
                difference.add(
                    &Form::term(Term::Length(lengths::Reference::Local(*id))),
                    -1,
                )?;
                let bound = self.upper(&difference, state, relations::DEPTH)?;
                Some((*index, i64::try_from(bound).ok()?))
            })
            .collect();
        match &mut self.return_facts.bounds {
            Some(old) => old.retain_mut(|(index, bound)| {
                match bounds.iter().find(|(other, _)| other == index) {
                    Some((_, other)) => {
                        *bound = (*bound).max(*other);
                        true
                    }
                    None => false,
                }
            }),
            none => *none = Some(bounds),
        }
    }
    /// What the relations in force say, at a return of an array, of its length against the length
    /// of each array parameter the function never assigns. A return of anything the walk cannot
    /// state a length for leaves no link.
    fn record_result_links(&mut self, value: Option<&Expr>, state: &State) {
        let form = value.and_then(|value| self.array_length_form(value, None));
        let mut links = Vec::new();
        for (base, parameters) in [
            (calls::ResultBase::AtReturn, &self.array_parameters),
            (calls::ResultBase::AtEntry, &self.entry_parameters),
        ] {
            for (index, id) in parameters {
                let Some(own) = form.clone() else {
                    continue;
                };
                let other = match base {
                    calls::ResultBase::AtReturn => Term::Length(lengths::Reference::Local(*id)),
                    calls::ResultBase::AtEntry => Term::Length(lengths::Reference::Entry(*index)),
                };
                let end = |sign: i64| {
                    let mut difference = own.clone().scaled(sign)?;
                    difference.add(&Form::term(other.clone()), -sign)?;
                    i64::try_from(self.upper(&difference, state, relations::DEPTH)?).ok()
                };
                let (most, least) = (end(1), end(-1).and_then(i64::checked_neg));
                if most.is_some() || least.is_some() {
                    links.push(calls::ResultLink {
                        base,
                        parameter: *index,
                        least,
                        most,
                    });
                }
            }
        }
        links.sort_unstable_by_key(|link| (link.base, link.parameter));
        join_result_links(&mut self.return_facts.result_links, links);
    }
    /// At a return of `new C(args)` made from the lengths of array fields of `this`: how long each
    /// array field of the object is against those. A return of anything else leaves no link.
    fn record_object_links(&mut self, value: Option<&Expr>) {
        let mut links = Vec::new();
        for store_lengths::ConstructedLength {
            field,
            form,
            least,
            most,
        } in value
            .map(|value| self.constructed_forms(value, None))
            .unwrap_or_default()
        {
            let [(Term::Length(lengths::Reference::Field(root, shape, source)), 1)] = form.terms()
            else {
                continue;
            };
            if **root != lengths::Reference::This {
                continue;
            }
            let shift = form.addend();
            let moved = |bound: Option<i64>| bound.and_then(|bound| bound.checked_add(shift));
            links.push(calls::ObjectLink {
                field,
                source: (*shape, *source),
                least: moved(least),
                most: moved(most),
            });
        }
        match &mut self.return_facts.object_links {
            Some(old) => old.retain_mut(|link| {
                let Some(other) = links
                    .iter()
                    .find(|other| (other.field, other.source) == (link.field, link.source))
                else {
                    return false;
                };
                link.least = link.least.zip(other.least).map(|(a, b)| a.min(b));
                link.most = link.most.zip(other.most).map(|(a, b)| a.max(b));
                link.least.is_some() || link.most.is_some()
            }),
            none => *none = Some(links),
        }
    }
    /// The range each parameter holds at a return, or none when the function assigns it, so that
    /// the range is not the one the caller passed.
    fn parameter_ranges(&self, state: &State) -> Vec<calls::ResultRange> {
        self.parameters
            .iter()
            .map(|id| {
                match state
                    .values()
                    .get(id)
                    .filter(|_| self.unassigned.contains(id))
                {
                    Some(range) => calls::ResultRange::Known(*range),
                    None => calls::ResultRange::Top,
                }
            })
            .collect()
    }
    /// What a caller learns from a return that has a value or none: the fields
    /// and the bounds of the result.
    fn record_return_facts(&mut self, value: Option<&Expr>, range: Option<Range>, state: &State) {
        self.record_returned_delta(state, value, range);
        self.record_exit(state);
        self.record_result_bounds(value, state);
        self.record_result_links(value, state);
        self.record_object_links(value);
    }
    /// The ranges the fields of `this` have where the function returns, which a caller on `this`
    /// knows after the call.
    pub(super) fn record_exit(&mut self, state: &State) {
        self.record_parameter_coverage(state);
        self.record_links(state);
        self.record_effects(state);
        let snapshot = this_fields(state);
        match &mut self.return_facts.exit_fields {
            Some(old) => {
                calls::join_fields(old, &snapshot, None, 0);
            }
            none => *none = Some(snapshot),
        }
    }
    /// What the relations of the walk say, where the function returns, of the length of an array
    /// field of `this` against the length of each array parameter the function never assigns.
    /// Why only a bound the relations give beyond the two ranges: a link between lengths that
    /// each range already fixes tells a caller nothing it does not know.
    fn record_links(&mut self, state: &State) {
        let mut fields = Vec::new();
        for (key, _) in state.relations.iter() {
            for (term, _) in key {
                if let Term::Length(lengths::Reference::Field(root, shape, field)) = term
                    && **root == lengths::Reference::This
                {
                    fields.push((*shape, *field));
                }
            }
        }
        fields.sort_unstable_by_key(|(shape, field)| (shape.0, field.0));
        fields.dedup();
        let mut links = Vec::new();
        for &(shape, field) in &fields {
            let own = Term::Length(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                shape,
                field,
            ));
            for (parameter, id) in &self.array_parameters {
                let other = Term::Length(lengths::Reference::Local(*id));
                let (own_range, other_range) =
                    (self.term_range(&own, state), self.term_range(&other, state));
                let end = |sign: i64| {
                    let mut difference = Form::term(own.clone()).scaled(sign)?;
                    difference.add(&Form::term(other.clone()), -sign)?;
                    let bound =
                        i64::try_from(self.upper(&difference, state, relations::DEPTH)?).ok()?;
                    // Why no filter without a range: a field of an object under construction
                    // has no entry range, and the bound is then all that is known of it.
                    let by_ranges = match (&own_range, &other_range) {
                        (Some(own), Some(other)) if sign > 0 => own.max - other.min,
                        (Some(own), Some(other)) => other.max - own.min,
                        _ => i64::MAX,
                    };
                    (bound < by_ranges).then_some(bound)
                };
                let (most, least) = (end(1), end(-1).and_then(i64::checked_neg));
                if most.is_some() || least.is_some() {
                    links.push(calls::LengthLink {
                        field: (shape, field),
                        parameter: *parameter,
                        least,
                        most,
                    });
                }
            }
        }
        match &mut self.return_facts.links {
            Some(old) => old.retain_mut(|link| {
                let Some(other) = links
                    .iter()
                    .find(|other| (other.field, other.parameter) == (link.field, link.parameter))
                else {
                    return false;
                };
                link.least = link.least.zip(other.least).map(|(a, b)| a.min(b));
                link.most = link.most.zip(other.most).map(|(a, b)| a.max(b));
                link.least.is_some() || link.most.is_some()
            }),
            none => *none = Some(links),
        }
    }
    /// Starts the distance of the length of each array field of `this` from its entry length at
    /// zero, for a method whose footprint may resize arrays: its pushes and insertions move it,
    /// and every exit states how far it got. Why only a method: a constructor makes its object,
    /// whose arrays have no entry length.
    pub(super) fn seed_resized(&mut self, function: &Function, state: &mut State) {
        if !matches!(
            function.kind,
            CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) || function.is_async
        {
            return;
        }
        let (Some(program), Some(shape)) = (self.program, function.object_shape) else {
            return;
        };
        let Some(effect) = self.carriers.write_effects.get(function.id) else {
            return;
        };
        if effect.unknown || !effect.resizes.any() {
            return;
        }
        let Some(fields) = program.objects.shapes.get(&shape) else {
            return;
        };
        let mut keys: Vec<FieldId> = fields
            .iter()
            .filter_map(|field| match field {
                ReadyField::ConstructedValue { identity, ty, .. }
                    if matches!(ty.payload, Some(PayloadKind::Array(_))) =>
                {
                    Some(*identity)
                }
                _ => None,
            })
            .collect();
        keys.sort_unstable();
        keys.truncate(MOVED_FIELDS);
        let mut seeded = Vec::new();
        for key in keys {
            let resized = relations::Term::Resized(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                shape,
                key,
            ));
            state.relations.at_most(&[(resized.clone(), 1)], 0);
            state.relations.at_most(&[(resized, -1)], 0);
            seeded.push((shape, key));
        }
        self.resized_fields = seeded;
    }
    /// What the relations in force say, where the function returns, of how far the length of
    /// each array field it seeded is from its entry length. Why a field that lost every end is
    /// still recorded: a return must not vanish from the summary.
    fn record_effects(&mut self, state: &State) {
        if self.resized_fields.is_empty() {
            return;
        }
        let mut effects = Vec::new();
        for &(shape, field) in &self.resized_fields {
            let resized = Term::Resized(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                shape,
                field,
            ));
            let bound = |form: Form| {
                self.upper(&form, state, relations::DEPTH)
                    .and_then(|value| i64::try_from(value).ok())
            };
            effects.push(calls::LengthEffect {
                field: (shape, field),
                most: bound(Form::term(resized.clone())),
                least: bound(Form::term(resized).negated()).and_then(i64::checked_neg),
            });
        }
        match &mut self.return_facts.effects {
            Some(old) => old.retain_mut(|effect| {
                let Some(other) = effects.iter().find(|other| other.field == effect.field) else {
                    return false;
                };
                effect.least = effect.least.zip(other.least).map(|(a, b)| a.min(b));
                effect.most = effect.most.zip(other.most).map(|(a, b)| a.max(b));
                true
            }),
            none => *none = Some(effects),
        }
    }
    /// Starts the distance of each field a method moves at zero, so that its steps and the calls
    /// it makes move it and every exit states how far it got. A method that writes one field
    /// follows that one; a method that writes several follows the Number fields among them, which
    /// are the ones a counter can be.
    pub(super) fn seed_moved(&mut self, function: &Function, state: &mut State) {
        if !matches!(
            function.kind,
            CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) || function.is_async
        {
            return;
        }
        let Some(effect) = self.carriers.write_effects.get(function.id) else {
            return;
        };
        let exact = !effect.unknown;
        let mut keys: Vec<(ShapeId, FieldId)> = if effect.objects.len() == 1 {
            effect.objects.iter().copied().collect()
        } else {
            effect
                .objects
                .iter()
                .filter(|key| self.carriers.number_fields.contains(key))
                .copied()
                .collect()
        };
        keys.sort_unstable();
        keys.truncate(MOVED_FIELDS);
        for key in keys {
            let moved = relations::Term::Moved(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                key.0,
                key.1,
            ));
            state.relations.at_most(&[(moved.clone(), 1)], 0);
            state.relations.at_most(&[(moved, -1)], 0);
            self.return_facts
                .deltas
                .push(calls::FieldDelta::new(key, exact));
        }
    }
    /// `record_delta` at a `return`. Why an unranged result may be undefined: a
    /// range is only found for a value that is a defined number.
    fn record_returned_delta(&mut self, state: &State, value: Option<&Expr>, range: Option<Range>) {
        let defined =
            value.is_some_and(|value| self.defined_expression(value) != calls::ResultRange::Bottom);
        self.record_delta(state, defined, range.is_none());
    }
    /// How far the function has moved its field where it returns, from the relations in force.
    pub(super) fn record_delta(&mut self, state: &State, defined: bool, undefined: bool) {
        // Why unbounded under a finalizer: it runs after the return and its writes are not in
        // the relations at this point.
        let finalized = self
            .frames
            .iter()
            .any(|frame| matches!(frame, Frame::Finalized));
        // Why both kinds when neither is possible: a return must not vanish from the summary.
        let (defined, undefined) = if defined || undefined {
            (defined, undefined)
        } else {
            (true, true)
        };
        for index in 0..self.return_facts.deltas.len() {
            let field = self.return_facts.deltas[index].field;
            let moved = relations::Term::Moved(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                field.0,
                field.1,
            ));
            let bound = |form: relations::Form| {
                self.upper(&form, state, relations::DEPTH)
                    .and_then(|value| i64::try_from(value).ok())
            };
            let span = if finalized {
                calls::Span {
                    least: None,
                    most: None,
                }
            } else {
                calls::Span {
                    most: bound(relations::Form::term(moved.clone())),
                    least: bound(relations::Form::term(moved).negated()).and_then(i64::checked_neg),
                }
            };
            self.return_facts.deltas[index].record(span, defined, undefined);
        }
    }
    /// A return that may answer `false`, as `record_true_return` for `true`.
    pub(super) fn record_false_return(&mut self, state: &State) {
        let ranges = self.parameter_ranges(state);
        match &mut self.return_facts.false_ranges {
            Some(old) => {
                for (old, next) in old.iter_mut().zip(ranges) {
                    old.join(next, None);
                }
            }
            none => *none = Some(ranges),
        }
    }
    pub(super) fn record_true_return(&mut self, state: &State) {
        let ranges = self.parameter_ranges(state);
        let facts = self.true_facts_at(state);
        match &mut self.return_facts.if_true {
            Some(old) => {
                old.retain_mut(
                    |fact| match facts.iter().find(|other| other.same_subject(fact)) {
                        Some(other) => {
                            fact.bound = fact.bound.max(other.bound);
                            true
                        }
                        None => false,
                    },
                )
            }
            none => *none = Some(facts),
        }
        match &mut self.return_facts.true_ranges {
            Some(old) => {
                for (old, next) in old.iter_mut().zip(ranges) {
                    old.join(next, None);
                }
            }
            none => *none = Some(ranges),
        }
    }
    /// `parameter + this.field <= bound` at a return that may answer `true`, for each parameter
    /// the function never assigns and each field of `this` that a relation in force names. Why
    /// only the fields a relation names: the guard that makes the call answer `true` is what
    /// relates the field to the parameter, and any other pair has only the sum of its ranges.
    /// Why `this` fields only: they are the ones the caller can name through its receiver.
    fn true_facts_at(&self, state: &State) -> Vec<calls::TrueFact> {
        let mut fields = Vec::new();
        for (key, _) in state.relations.iter() {
            for (term, _) in key {
                if let Term::Value(lengths::Reference::Field(root, shape, field)) = term
                    && **root == lengths::Reference::This
                    && !fields.contains(&(*shape, *field))
                {
                    fields.push((*shape, *field));
                }
            }
        }
        let mut facts = Vec::new();
        for (shape, field) in fields {
            let field_term = Term::Value(lengths::Reference::Field(
                Box::new(lengths::Reference::This),
                shape,
                field,
            ));
            for (parameter, id) in self.parameters.iter().enumerate() {
                if !self.unassigned.contains(id) {
                    continue;
                }
                let terms = [
                    (field_term.clone(), 1),
                    (Term::Value(lengths::Reference::Local(*id)), 1),
                ];
                let Some(form) = Form::of(&terms) else {
                    continue;
                };
                let Some(bound) = self
                    .upper(&form, state, relations::DEPTH)
                    .and_then(|bound| i64::try_from(bound).ok())
                    .filter(|bound| *bound <= i64::from(i32::MAX))
                else {
                    continue;
                };
                facts.push(calls::TrueFact {
                    parameter,
                    shape,
                    field,
                    capacity: None,
                    bound,
                });
            }
        }
        facts.extend(self.capacity_facts_at(state));
        facts
    }
}

/// An expression whose value is the answer of a test: a comparison, `!`, `&&` or `||` of tests, or a
/// call of a project function (which narrows only where it returns a Boolean).
fn is_condition(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary { operator, .. } => matches!(
            operator,
            BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::Equality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictEquality
                | BinaryOperator::StrictInequality
        ),
        ExprKind::Unary {
            operator: UnaryOperator::LogicalNot,
            ..
        } => true,
        ExprKind::Logical {
            operator: LogicalOperator::And | LogicalOperator::Or,
            left,
            right,
        } => is_condition(left) && is_condition(right),
        ExprKind::Call {
            target: CallTarget::Project { .. },
            ..
        } => true,
        _ => false,
    }
}

/// A branch of at most four evaluations and declarations, so that walking it once per disjunct
/// of its condition costs a constant.
fn straight_line(branch: &Stmt) -> bool {
    match &branch.kind {
        StmtKind::Eval(_) | StmtKind::Declare(_) | StmtKind::Empty => true,
        StmtKind::Block(block) => {
            block.statements.len() <= 4
                && block.statements.iter().all(|statement| {
                    matches!(
                        statement.kind,
                        StmtKind::Eval(_) | StmtKind::Declare(_) | StmtKind::Empty
                    )
                })
        }
        _ => false,
    }
}

/// The most field facts a call site or a return carries.
const MAX_FIELD_FACTS: usize = 16;
/// The ranges the state knows for the fields of `this`, in a fixed order.
pub(super) fn this_fields(state: &State) -> Vec<(lengths::Reference, calls::Argument)> {
    let mut fields: Vec<_> = state
        .fields()
        .facts()
        .filter(|(key, range, bits)| {
            matches!(key, lengths::Reference::Field(root, ..) if **root == lengths::Reference::This)
                && (range.is_some() || *bits != bits::Bits::default())
        })
        .map(|(key, range, bits)| (key, calls::Argument::from(range).with_bits(bits)))
        .collect();
    fields.sort_by(|a, b| a.0.cmp(&b.0));
    fields.truncate(MAX_FIELD_FACTS);
    fields
}

/// The locals an expression reads, and whether it reads anything but locals and literals.
#[derive(Default)]
struct Locals(HashSet<BindingId>, bool);
impl Visit for Locals {
    fn expr(&mut self, expr: &Expr) {
        match expr.kind {
            ExprKind::Local(id) => {
                self.0.insert(id);
            }
            ExprKind::Literal(_) | ExprKind::Unary { .. } | ExprKind::Binary { .. } => {}
            // Why anything else poisons the set: a field, a length or an element is state that a
            // body may write without naming a local, so the value the switch compared may no longer
            // be what the expression reads.
            _ => self.1 = true,
        }
        visit::walk_expr(self, expr);
    }
}
