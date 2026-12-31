//! A caught value is an `Error` when every throw that can reach its `catch` is an `Error`, so
//! `e instanceof Error` is `true` there and the branch that handles any other thrown value
//! (`String(e)`, which cannot be compiled: a caught value's type is not kept) is dead.
use typeudon_hir::HashSet;
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

struct Fold<'a> {
    errors: &'a HashSet<CatchId>,
    /// The tests this pass decided. Why only these: other literal conditions may carry
    /// certificates keyed by the expression ids that folding would remove.
    decided: HashSet<ExprId>,
}
impl Fold<'_> {
    fn truth(&self, expr: &Expr) -> Option<bool> {
        match &expr.kind {
            ExprKind::Literal(Literal::Boolean(value)) if self.decided.contains(&expr.id) => {
                Some(*value)
            }
            _ => None,
        }
    }
}
impl VisitMut for Fold<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        match &mut expr.kind {
            ExprKind::CaughtIsError(binding) if self.errors.contains(binding) => {
                expr.kind = ExprKind::Literal(Literal::Boolean(true));
                self.decided.insert(expr.id);
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } if self.truth(argument).is_some() => {
                expr.kind = ExprKind::Literal(Literal::Boolean(self.truth(argument) != Some(true)));
                self.decided.insert(expr.id);
            }
            ExprKind::Conditional { test, yes, no } => {
                if let Some(value) = self.truth(test) {
                    let chosen = if value { yes } else { no };
                    let chosen = std::mem::replace(&mut **chosen, expr_placeholder());
                    *expr = chosen;
                }
            }
            _ => {}
        }
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        visit_mut::walk_stmt(self, stmt);
        if let StmtKind::If { test, yes, no } = &mut stmt.kind
            && let Some(value) = self.truth(test)
        {
            let chosen = if value { Some(yes) } else { no.as_mut() };
            let replacement = match chosen {
                Some(chosen) => {
                    let empty = Stmt {
                        id: chosen.id,
                        origin: chosen.origin,
                        kind: StmtKind::Empty,
                    };
                    std::mem::replace(&mut **chosen, empty)
                }
                None => Stmt {
                    id: stmt.id,
                    origin: stmt.origin,
                    kind: StmtKind::Empty,
                },
            };
            *stmt = replacement;
        }
    }
}
fn expr_placeholder() -> Expr {
    Expr {
        id: ExprId(0),
        origin: Origin::default(),
        kind: ExprKind::Literal(Literal::Null),
    }
}

/// Folds the tests of the catch bindings in `errors`, which hold nothing but an `Error`. The
/// caller asks the exception analysis for them, which lives above this crate.
pub fn fold(program: &mut Program, errors: &HashSet<CatchId>) {
    if errors.is_empty() {
        return;
    }
    visit_mut::program(
        &mut Fold {
            errors,
            decided: HashSet::default(),
        },
        program,
    );
}
