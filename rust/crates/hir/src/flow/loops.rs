//! Loop facts available both before HIR rewrites and to downstream analyses.
use super::{Event, Events, Site, WriteKind};
use crate::visit::{Child, for_each_stmt_child};
use crate::{BindingId, Expr, ExprId, ExprKind, Place, Stmt, StmtId, StmtKind, UpdateOperator};

/// The local place named by a written prefix or postfix increment. This is a
/// structural observation only: it says nothing about step reachability,
/// numeric exactness, other writes, or the value of the update expression.
pub fn local_increment(expression: &Expr) -> Option<(BindingId, &Place)> {
    match &expression.kind {
        ExprKind::Update {
            operator: UpdateOperator::Increment,
            target: place @ Place::Local(binding),
            ..
        } => Some((*binding, place)),
        _ => None,
    }
}

/// Jumps targeting the enclosing loop, including syntactically dead branches.
/// A continue skips a trailing body step but not a for-header update.
#[derive(Default, Debug, PartialEq, Eq)]
pub struct LoopJumps {
    pub may_break_early: bool,
    pub may_continue: bool,
}

/// Scan the body, not the loop itself. HIR jumps are unlabelled: nested loops
/// own both jumps, switches only own breaks. Expression children (including
/// deferred handler bodies) cannot jump to the enclosing statement.
pub fn loop_jumps(body: &[Stmt]) -> LoopJumps {
    fn scan(stmt: &Stmt, in_switch: bool, jumps: &mut LoopJumps) {
        match stmt.kind {
            StmtKind::Break => jumps.may_break_early |= !in_switch,
            StmtKind::Continue => jumps.may_continue = true,
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. } => {}
            _ => {
                let in_switch = in_switch || matches!(stmt.kind, StmtKind::Switch { .. });
                for_each_stmt_child(stmt, |child| {
                    if let Child::Stmt(child) = child {
                        scan(child, in_switch, jumps);
                    }
                });
            }
        }
    }
    let mut jumps = LoopJumps::default();
    for stmt in body {
        scan(stmt, false, &mut jumps);
    }
    jumps
}

/// Whether a loop's events prove the counter changes only at its step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CounterWrites {
    StepOnly,
    Elsewhere,
    Unknown,
}

impl Events {
    /// Only a declaration at this loop and the specified step may write the
    /// counter. Require positive evidence of the step, never an empty span.
    /// Callers with a borrowed Index separately reject ambiguous statement IDs.
    pub fn counter_writes(
        &self,
        stmt: StmtId,
        counter: BindingId,
        step: Option<ExprId>,
    ) -> CounterWrites {
        self.counter_writes_after(stmt, counter, None, step)
    }

    /// `counter_writes` of a loop whose header may also assign the counter its start, at `start`.
    pub fn counter_writes_after(
        &self,
        stmt: StmtId,
        counter: BindingId,
        start: Option<ExprId>,
        step: Option<ExprId>,
    ) -> CounterWrites {
        let mut step_seen = false;
        for event in self.within(stmt) {
            match event {
                Event::Capture { binding, .. } if *binding == counter => {
                    return CounterWrites::Elsewhere;
                }
                Event::Write { binding, write } if *binding == counter => match write.kind {
                    WriteKind::Initialiser if write.site == Site::Stmt(stmt) => {}
                    WriteKind::Assign(_)
                        if start.is_some_and(|id| write.site == Site::Expr(id)) => {}
                    WriteKind::Assign(_) | WriteKind::Update(_)
                        if step.is_some_and(|id| write.site == Site::Expr(id)) =>
                    {
                        step_seen = true;
                    }
                    _ => return CounterWrites::Elsewhere,
                },
                _ => {}
            }
        }
        if step_seen {
            CounterWrites::StepOnly
        } else {
            CounterWrites::Unknown
        }
    }
}
