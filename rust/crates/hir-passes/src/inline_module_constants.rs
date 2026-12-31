//! A module `const` that holds a number literal is that literal wherever it is read, so the
//! analyses that match a literal (array sizes, loop bounds, shift counts) see through the name.
//!
//! A `const` whose initializer is an operator over literals and earlier such constants holds
//! that number too. Why nothing else: the value of any other initializer is computed when the
//! module starts, and reading it as a constant would need effects this pass does not follow.
//! The binding keeps its declaration; a read before the declaration, which JavaScript refuses
//! with a ReferenceError, is not distinguished (the range analysis made the same choice).
use typeudon_hir::HashMap;
use typeudon_hir::constant::{Constant, basic_number_arithmetic};
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

struct Inline {
    constants: HashMap<BindingId, f64>,
    /// How many reads were replaced, so an expression knows whether a constant reached it.
    replaced: usize,
}
impl VisitMut for Inline {
    fn expr(&mut self, expr: &mut Expr) {
        let before = self.replaced;
        visit_mut::walk_expr(self, expr);
        if let ExprKind::Module(binding) = expr.kind
            && let Some(value) = self.constants.get(&binding)
        {
            expr.kind = ExprKind::Literal(Literal::Number(*value));
            self.replaced += 1;
        } else if self.replaced != before
            && let ExprKind::Binary {
                operator,
                left,
                right,
            } = &expr.kind
            && let (ExprKind::Literal(Literal::Number(a)), ExprKind::Literal(Literal::Number(b))) =
                (&left.kind, &right.kind)
        {
            // The size `MAX_BITS + 1` has to be the literal `16` for the analyses that match one.
            if let Some(value) = basic_number_arithmetic(*operator, *a, *b) {
                expr.kind = ExprKind::Literal(Literal::Number(value));
            }
        }
    }
}

pub fn inline(program: &mut Program) {
    let definitions = Definitions::of(program);
    // Why in declaration order: a `const` computed from earlier ones is the number that
    // evaluating them gives.
    let numbers: HashMap<BindingId, f64> = definitions.derive(|declaration, found| {
        if declaration.binding.declared != ValueType::plain(ScalarKind::Number) {
            return None;
        }
        typeudon_hir::constant::evaluate(&definitions.root(declaration).initializer, &mut |leaf| {
            match leaf.kind {
                ExprKind::Module(binding) => found.get(&binding).copied().map(Constant::Number),
                _ => None,
            }
        })?
        .number()
    });
    let constants: HashMap<BindingId, f64> = program
        .modules
        .iter()
        .filter_map(|declaration| {
            let id = declaration.binding.id;
            Some((id, *numbers.get(&id)?))
        })
        .collect();
    if !constants.is_empty() {
        visit_mut::program(
            &mut Inline {
                constants,
                replaced: 0,
            },
            program,
        );
    }
}
