//! `new Date().getTime()`, `new Date().valueOf()` and `+new Date()` as `Date.now()`.
//!
//! The checker records which of these name the library's `Date` (a `Date` the program declares
//! is not the global one) and where each starts; the `Date.now` property written here starts at
//! that offset, which is the key the lowering reads the host call by. Why only those three
//! forms: a date built from an argument, held as a value or read by another member needs a date
//! object the target does not have, so it keeps its diagnostic.
use crate::check::{CheckedSource, SourceOffset};
use oxc_allocator::{Allocator, Vec};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::{SPAN, Span};
use oxc_syntax::operator::UnaryOperator;
use typeudon_frontend_registration::site::Site;

/// Returns the offsets of the `now` properties written, which no recorded fact names.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> typeudon_hir::HashSet<SourceOffset> {
    if checked.host_calls.date_now_time_calls.is_empty()
        && checked.host_calls.date_now_plus.is_empty()
    {
        return Default::default();
    }
    let mut rewrite = Rewrite {
        builder: AstBuilder::new(allocator),
        checked,
        rewritten: Default::default(),
    };
    rewrite.visit_program(program);
    rewrite.rewritten
}

struct Rewrite<'a, 'c> {
    builder: AstBuilder<'a>,
    checked: &'c CheckedSource,
    rewritten: typeudon_hir::HashSet<SourceOffset>,
}

fn without_parentheses<'b, 'a>(mut expression: &'b mut Expression<'a>) -> &'b mut Expression<'a> {
    while let Expression::ParenthesizedExpression(inner) = expression {
        expression = &mut inner.expression;
    }
    expression
}

impl<'a> Rewrite<'a, '_> {
    /// The global `Date` of the `new Date()` the expression is, taken out of it.
    fn take_date(&self, expression: &mut Expression<'a>) -> Option<Expression<'a>> {
        let Expression::NewExpression(new) = without_parentheses(expression) else {
            return None;
        };
        let callee = std::mem::replace(
            &mut new.callee,
            Expression::new_null_literal(SPAN, &self.builder),
        );
        matches!(callee, Expression::Identifier(_)).then_some(callee)
    }

    fn now(&self, span: Span, date: Expression<'a>) -> Expression<'a> {
        let callee = Expression::new_static_member_expression(
            SPAN,
            date,
            IdentifierName::new(Span::new(span.start, span.start), "now", &self.builder),
            false,
            &self.builder,
        );
        Expression::new_call_expression(
            span,
            callee,
            None,
            Vec::new_in(&self.builder),
            false,
            &self.builder,
        )
    }
}

impl<'a> VisitMut<'a> for Rewrite<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        let replacement = match expression {
            Expression::CallExpression(call)
                if self
                    .checked
                    .host_calls
                    .date_now_time_calls
                    .contains(&Site::of_oxc_call(call)) =>
            {
                let span = call.span;
                match &mut call.callee {
                    Expression::StaticMemberExpression(member) => self
                        .take_date(&mut member.object)
                        .map(|date| (span.start, self.now(span, date))),
                    _ => None,
                }
            }
            Expression::UnaryExpression(unary)
                if unary.operator == UnaryOperator::UnaryPlus
                    && self
                        .checked
                        .host_calls
                        .date_now_plus
                        .contains(&Site::of_oxc_unary(unary)) =>
            {
                let span = unary.span;
                self.take_date(&mut unary.argument)
                    .map(|date| (span.start, self.now(span, date)))
            }
            _ => None,
        };
        if let Some((start, replacement)) = replacement {
            *expression = replacement;
            self.rewritten.insert(SourceOffset(start));
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
}
