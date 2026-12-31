//! A loop that compares and steps one counter, together with the value the counter has when the
//! loop is entered, wherever that value was set: the `for` header, or an earlier statement of the
//! same block.
use super::{LoopForm, LoopSummary};
use crate::hir::visit::{self, Visit};
use crate::hir::*;

pub struct EnteredLoop<'a> {
    pub counter: BindingId,
    pub start: &'a Expr,
    pub test: &'a Expr,
    pub step: &'a Expr,
    /// The body without the step.
    pub body: &'a [Stmt],
    /// The statements before the loop, without the trailing ones that only give the counter a
    /// literal. Every other statement in front of the loop is here: it runs before the loop, and
    /// may leave the block or read what the loop is about to fill.
    pub before: &'a [Stmt],
}

/// `looped`, which follows `preceding` in one block, as a loop entered with a known start. `None`
/// when a `continue` would skip the step of a `while`, or when a statement between the one that
/// set the counter and the loop names the counter: it may have set another value.
pub fn entered<'a>(preceding: &'a [Stmt], looped: &'a Stmt) -> Option<EnteredLoop<'a>> {
    let summary = LoopSummary::from_stmt(looped)?;
    if !matches!(summary.form, LoopForm::For | LoopForm::While) || summary.continue_skips_step {
        return None;
    }
    let (counter, test, step) = (summary.counter?, summary.test?, summary.step_expr?);
    let start = match summary.start {
        Some(start) => start,
        None => {
            if let StmtKind::For {
                init: Some(init), ..
            } = &looped.kind
            {
                let mut mention = Mention::of(counter);
                match init {
                    ForInit::Declarations(declarations) => declarations
                        .iter()
                        .for_each(|declaration| mention.expr(&declaration.initializer)),
                    ForInit::Expression(expression) => mention.expr(expression),
                }
                if mention.found {
                    return None;
                }
            }
            set_before(preceding, counter)?
        }
    };
    let mut before = preceding;
    while let Some((stmt, rest)) = before.split_last()
        && given(stmt, counter).is_some_and(|value| matches!(value.kind, ExprKind::Literal(_)))
    {
        before = rest;
    }
    Some(EnteredLoop {
        counter,
        start,
        test,
        step,
        body: summary.body,
        before,
    })
}

/// The value `stmt` gives `counter`, when that is all it does with a binding.
fn given(stmt: &Stmt, counter: BindingId) -> Option<&Expr> {
    match &stmt.kind {
        StmtKind::Declare(declarations) => match declarations.as_slice() {
            [only] if only.binding.id == counter => Some(&only.initializer),
            _ => None,
        },
        StmtKind::Eval(Expr {
            kind:
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target: Place::Local(target),
                    value,
                },
            ..
        }) if *target == counter => Some(value),
        _ => None,
    }
}

/// The value the last statement naming `counter` gave it.
fn set_before(preceding: &[Stmt], counter: BindingId) -> Option<&Expr> {
    for stmt in preceding.iter().rev() {
        if let Some(value) = given(stmt, counter) {
            return Some(value);
        }
        let mut mention = Mention::of(counter);
        mention.stmt(stmt);
        if mention.found {
            return None;
        }
    }
    None
}

struct Mention {
    binding: BindingId,
    found: bool,
}
impl Mention {
    fn of(binding: BindingId) -> Self {
        Self {
            binding,
            found: false,
        }
    }
}
impl Visit for Mention {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations) = &stmt.kind {
            self.found |= declarations
                .iter()
                .any(|declaration| declaration.binding.id == self.binding);
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        self.found |= matches!(expr.kind, ExprKind::Local(id) if id == self.binding);
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        self.found |= matches!(place, Place::Local(id) if *id == self.binding);
        visit::walk_place(self, place);
    }
}
