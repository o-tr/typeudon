//! A counter that stays a multiple of an immutable local, whichever value that local holds.
//!
//! A `(modulus, residue)` class cannot say it for a countdown by a variable amount: the
//! counter is a multiple of the amount this time and of another amount the next, and no fixed
//! modulus holds for both. The fact is recorded as a divisor beside the class (`stride`), set
//! where a loop starts from facts the entry state already has, kept by the steps `c -= a`,
//! `c += a` and `c = c - a`, and read where a test leaves out zero (the next multiple is the
//! amount) and where the amount is subtracted (a positive multiple is at least the amount).
use super::relations::{Form, Term};
use super::*;

/// The direct local and the local amount its canonical write adds or subtracts:
/// `counter += amount`, `counter -= amount` or `counter = counter ± amount`.
fn local_step_by(expr: &Expr) -> Option<(BindingId, BindingId)> {
    let write = expr.write()?;
    let counter = write.target.direct_local()?;
    let (operator, operand) = write.combined()?;
    match (operator, &operand.value()?.kind) {
        (BinaryOperator::Addition | BinaryOperator::Subtraction, ExprKind::Local(amount)) => {
            Some((counter, *amount))
        }
        _ => None,
    }
}

/// The ordinary local write retains its divisor only when it steps by the same local amount.
pub(super) fn stepped_by(expr: &Expr) -> Option<BindingId> {
    local_step_by(expr).map(|(_, amount)| amount)
}

#[derive(Default)]
struct Steps {
    pairs: Vec<(BindingId, BindingId)>,
    declared: HashSet<BindingId>,
}
impl Visit for Steps {
    fn stmt(&mut self, stmt: &Stmt) {
        self.declared.extend(declared_by(stmt));
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        self.pairs.extend(local_step_by(expr));
        visit::walk_expr(self, expr);
    }
}

impl Walk<'_> {
    /// Whether `counter` is a positive multiple of `amount` in `state`: an established fact,
    /// or one the entry facets give. The amount is an immutable local, so the fact cannot go
    /// stale by a write to it.
    pub(super) fn is_multiple(&self, state: &State, counter: BindingId, amount: BindingId) -> bool {
        if counter == amount || !self.constants.contains(&amount) {
            return false;
        }
        let (Some(start), Some(step)) = (
            state.values().get(&counter).copied(),
            state.values().get(&amount).copied(),
        ) else {
            return false;
        };
        let positive = |range: Range| {
            range.kind == IntegerKind::Number && range.min > 0 && range.max <= i64::from(i32::MAX)
        };
        if !positive(start) || !positive(step) {
            return false;
        }
        if state.divisor_of(counter) == Some(amount) {
            return true;
        }
        // Every known value of the counter is a multiple of every known value of the amount.
        if let Some((counters, amounts)) =
            state.point_values(counter).zip(state.point_values(amount))
            && amounts.iter().all(|amount| *amount > 0)
            && counters
                .iter()
                .all(|counter| amounts.iter().all(|amount| counter % amount == 0))
        {
            return true;
        }
        // A counter held to a class the exact amount divides.
        if step.min == step.max
            && state
                .stride_of(counter)
                .is_some_and(|class| class.divisible_by(step.min))
        {
            return true;
        }
        // Powers of two divide each other when ordered: the amount is at most the counter, by
        // the ranges or by a relation the state keeps.
        state.single_bit(counter)
            && state.single_bit(amount)
            && (start.min >= step.max || {
                let term = |id| Term::Value(lengths::Reference::Local(id));
                self.upper(
                    &Form::difference(&term(amount), &term(counter)),
                    state,
                    relations::DEPTH,
                )
                .is_some_and(|bound| bound <= 0)
            })
    }

    /// The pairs `counter`, `amount` the body steps by an immutable local the entry state
    /// already makes a multiple of, as candidates a loop search verifies on every edge back.
    pub(super) fn propose_multiples(
        &self,
        hypotheses: &mut loop_invariants::Hypotheses,
        initial: &State,
        writes: &Writes,
        body: &Stmt,
    ) {
        let mut steps = Steps::default();
        steps.stmt(body);
        for (counter, amount) in steps.pairs {
            // Why not a counter the body declares: where the loop is entered it has no value yet,
            // whatever an earlier walk left in the state.
            if writes.0.contains(&counter)
                && !steps.declared.contains(&counter)
                && !writes.0.contains(&amount)
                && self.is_multiple(initial, counter, amount)
            {
                hypotheses.propose_multiple(counter, amount);
            }
        }
    }

    /// The range of `counter - amount` once the counter is known to be a positive multiple of
    /// the amount: the difference is a multiple too, and not below zero.
    pub(super) fn multiple_difference(
        state: &State,
        counter: BindingId,
        amount: BindingId,
        result: Option<Range>,
    ) -> Option<Range> {
        let result = result?;
        let positive = state
            .values()
            .get(&counter)
            .is_some_and(|range| range.kind == IntegerKind::Number && range.min > 0);
        if result.kind == IntegerKind::Number
            && positive
            && state.divisor_of(counter) == Some(amount)
            && result.max >= 0
        {
            return Some(Range {
                min: result.min.max(0),
                ..result
            });
        }
        Some(result)
    }
}
