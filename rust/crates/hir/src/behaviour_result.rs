//! Exact scalar result transport observations of the generated Behaviour codec.
use super::*;

pub struct PublishedScalarArrayPair<'p> {
    pub receipt: ScalarArrayResultPair,
    pub statements: (&'p Stmt, &'p Stmt),
}

/// Only consecutive actual paired copies appear in this semantic receipt.
pub fn published_scalar_pairs(statements: &[Stmt]) -> Vec<PublishedScalarArrayPair<'_>> {
    let mut result = Vec::new();
    result_pairs_in(statements, &mut result);
    result
}

/// An actual fixed-array publication copy, not the spelling of its slot.
fn published_copy(statement: &Stmt) -> Option<((FieldId, ExprId), &NewTarget)> {
    let expression = statement.direct_eval()?;
    let value = expression.stored_value()?;
    let field = expression.written_place()?.implicit_behaviour_field()?;
    let (target, _) = value.direct_construction()?;
    Some(((field, value.id), target))
}

/// Actual neighbouring publish statements in the serializer suffix, across its
/// record-presence branches but never across loop bodies or sibling branches.
fn result_pairs_in<'p>(statements: &'p [Stmt], pairs: &mut Vec<PublishedScalarArrayPair<'p>>) {
    for pair in statements.windows(2) {
        if let [first, next] = pair
            && let (Some((positions, target)), Some((presence, flag))) =
                (published_copy(first), published_copy(next))
            && *flag == NewTarget::NativeArrayOfPresence
            && target.scalar_wire_positions_kind().is_some()
        {
            pairs.push(PublishedScalarArrayPair {
                receipt: ScalarArrayResultPair {
                    positions,
                    presence,
                },
                statements: (first, next),
            });
        }
    }
    for statement in statements {
        result_pairs_stmt(statement, pairs);
    }
}

fn result_pairs_stmt<'p>(stmt: &'p Stmt, pairs: &mut Vec<PublishedScalarArrayPair<'p>>) {
    match &stmt.kind {
        StmtKind::Block(block) => result_pairs_in(&block.statements, pairs),
        StmtKind::If { yes, no, .. } => {
            result_pairs_stmt(yes, pairs);
            if let Some(no) = no {
                result_pairs_stmt(no, pairs);
            }
        }
        StmtKind::Declare(_)
        | StmtKind::Eval(_)
        | StmtKind::Empty
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::ForOf { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Return(_)
        | StmtKind::Try { .. }
        | StmtKind::Throw(_) => {}
    }
}

/// The exact reconstruction in a generated peer-call helper. An unrelated
/// local, stale pair, or other construction is not a received scalar array.
pub fn scalar_decoders(function: &Function) -> Vec<ScalarArrayRead> {
    struct Copies(Vec<ScalarArrayRead>);
    impl visit::Visit for Copies {
        fn expr(&mut self, expr: &Expr) {
            if let Some((target, [positions, presence])) = expr.direct_construction()
                && target.scalar_array_transfer() == Some(ScalarArrayTransfer::Received)
            {
                self.0.push(ScalarArrayRead {
                    allocation: expr.id,
                    positions: positions.id,
                    presence: presence.id,
                });
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut copies = Copies(Vec::new());
    visit::function(&mut copies, function);
    copies.0
}
