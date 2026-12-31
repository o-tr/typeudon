use super::*;
use crate::hir::visit::{self, Visit};
use typeudon_hir::HashSet;

/// The `parameter === "literal"` and `!==` tests in a loop of the function, with the parameter
/// and the literal.
#[derive(Default)]
struct LoopTests {
    depth: usize,
    found: Vec<(BindingId, BinaryOperator, String)>,
}

impl Visit for LoopTests {
    fn stmt(&mut self, stmt: &Stmt) {
        let looping = matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        self.depth += usize::from(looping);
        visit::walk_stmt(self, stmt);
        self.depth -= usize::from(looping);
    }
    fn expr(&mut self, expr: &Expr) {
        if self.depth > 0
            && let ExprKind::Binary {
                operator:
                    operator @ (BinaryOperator::StrictEquality | BinaryOperator::StrictInequality),
                left,
                right,
            } = &expr.kind
            && let Some((binding, text)) = local_and_literal(left, right)
            && !self
                .found
                .iter()
                .any(|(seen, op, lit)| *seen == binding && op == operator && *lit == text)
        {
            self.found.push((binding, *operator, text));
        }
        visit::walk_expr(self, expr);
    }
}

pub(super) fn local_and_literal(left: &Expr, right: &Expr) -> Option<(BindingId, String)> {
    match (&left.kind, &right.kind) {
        (ExprKind::Local(binding), ExprKind::Literal(Literal::String(text)))
        | (ExprKind::Literal(Literal::String(text)), ExprKind::Local(binding)) => {
            Some((*binding, text.to_string()))
        }
        _ => None,
    }
}

impl Emitter<'_> {
    /// Evaluates once, on entry, the tests of an unwritten String parameter against a literal that
    /// a loop of the function repeats, so each pass reads a cell instead of calling the comparison.
    /// Why only tests inside a loop: on entry the comparison runs whether or not the test is
    /// reached, which a test outside a loop would pay for nothing.
    pub(super) fn string_parameter_tests(&mut self, method: &Function) -> Result<Vec<BindingId>> {
        if !self.optimize_number_inputs || self.sliced() {
            return Ok(Vec::new());
        }
        let mut tests = LoopTests::default();
        for statement in &method.body.statements {
            tests.stmt(statement);
        }
        let mut taken = HashSet::default();
        for (binding, operator, text) in tests.found {
            if !method
                .parameters
                .iter()
                .any(|parameter| parameter.binding == binding)
                || self.facts.assigned_locals.contains(&binding)
            {
                continue;
            }
            let Ok(place) = self.lookup(binding) else {
                continue;
            };
            if place.value.ty != ValueType::plain(ScalarKind::String) {
                continue;
            }
            let Ok(parameter) = place.value.plain() else {
                continue;
            };
            let literal = self.literal(ScalarKind::String, text.clone());
            let result = self.equality(operator, parameter.into(), literal.into())?;
            // Held in a cell no temporary reuse can overwrite.
            let cell = self.allocate(ValueType::plain(ScalarKind::Boolean));
            self.copy(result.slot, cell.slot());
            self.slots.declared_local_slots.extend(cell.payload);
            self.string_tests.insert(
                (binding, operator == BinaryOperator::StrictInequality, text),
                cell.plain()?,
            );
            taken.insert(binding);
        }
        Ok(taken.into_iter().collect())
    }

    /// The cell of a test that `string_parameter_tests` evaluated on entry.
    pub(super) fn string_parameter_test(
        &self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Option<ScalarValue> {
        if !matches!(
            operator,
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
        ) {
            return None;
        }
        let (binding, text) = local_and_literal(left, right)?;
        self.string_tests
            .get(&(binding, operator == BinaryOperator::StrictInequality, text))
            .copied()
    }
}
