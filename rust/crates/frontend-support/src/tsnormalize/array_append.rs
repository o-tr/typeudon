use crate::check::CheckedSource;
use oxc_allocator::{Allocator, Vec};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::{SPAN, Span};

/// `xs[xs.length] = v;` (the checker recorded it) becomes `xs.push(v);`. Returns whether anything
/// was rewritten.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    if checked.references.array_appends.is_empty() {
        return false;
    }
    let mut rewrite = Rewrite {
        builder: AstBuilder::new(allocator),
        checked,
        rewritten: false,
    };
    rewrite.visit_program(program);
    rewrite.rewritten
}

struct Rewrite<'a, 'c> {
    builder: AstBuilder<'a>,
    checked: &'c CheckedSource,
    rewritten: bool,
}
impl<'a> VisitMut<'a> for Rewrite<'a, '_> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        if let Statement::ExpressionStatement(expression) = &mut *statement
            && let Expression::AssignmentExpression(assignment) = &mut expression.expression
            && let Some(&name) = self.checked.references.array_appends.get(
                &typeudon_frontend_registration::site::Site::of_oxc_span(assignment.span),
            )
            && let AssignmentTarget::ComputedMemberExpression(target) = &mut assignment.left
        {
            let object = std::mem::replace(
                &mut target.object,
                Expression::new_null_literal(SPAN, &self.builder),
            );
            let value = std::mem::replace(
                &mut assignment.right,
                Expression::new_null_literal(SPAN, &self.builder),
            );
            let callee = Expression::new_static_member_expression(
                SPAN,
                object,
                IdentifierName::new(Span::new(name.start(), name.end()), "push", &self.builder),
                false,
                &self.builder,
            );
            let arguments = Vec::from_array_in([Argument::from(value)], &self.builder);
            expression.expression = Expression::new_call_expression(
                expression.span,
                callee,
                None,
                arguments,
                false,
                &self.builder,
            );
            self.rewritten = true;
        }
        walk_mut::walk_statement(self, statement);
    }
}
