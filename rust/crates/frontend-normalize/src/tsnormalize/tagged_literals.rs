//! Select a literal's checked record shape before initializing the remaining fields.
use super::*;
use crate::check::variants::TaggedArm;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_str::JSStrBuilder;
use oxc_syntax::operator::BinaryOperator;
use typeudon_frontend_registration::site::Site;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &mut CheckedSource,
) -> bool {
    if checked.object_facts.tagged_literals.is_empty() {
        return false;
    }
    Select { allocator, checked }.visit_program(program);
    true
}

struct Select<'a, 's> {
    allocator: &'a Allocator,
    checked: &'s mut CheckedSource,
}

impl<'a> Select<'a, '_> {
    fn fresh(&mut self) -> Span {
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        Span::new(at, at + 1)
    }

    fn arm(&mut self, literal: &ObjectExpression<'a>, arm: &TaggedArm) -> Expression<'a> {
        let mut made = literal.clone_in(self.allocator);
        let ObjectPropertyKind::ObjectProperty(first) = &mut made.properties[0] else {
            unreachable!("a checked tag is a data property")
        };
        // A shorthand becomes an explicit key when the branch supplies its value.
        first.shorthand = false;
        first.value = self.text(&arm.value);
        made.span = self.fresh();
        self.checked
            .object_facts
            .record_literals
            .insert(Site::of_oxc_span(made.span), arm.shape);
        Expression::ObjectExpression(oxc_allocator::Box::new_in(made, &self.allocator))
    }

    fn text(&self, units: &[u16]) -> Expression<'a> {
        let mut value = JSStrBuilder::new_in(&self.allocator);
        value.push_utf16(units);
        Expression::new_string_literal(
            SPAN,
            value.into_js_str(),
            None,
            &AstBuilder::new(self.allocator),
        )
    }
}

impl<'a> VisitMut<'a> for Select<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        let Expression::ObjectExpression(literal) = expression else {
            return;
        };
        let site = Site::of_oxc_span(literal.span);
        let Some(arms) = self.checked.object_facts.tagged_literals.remove(&site) else {
            return;
        };
        let ObjectPropertyKind::ObjectProperty(first) = &literal.properties[0] else {
            unreachable!("a checked tag is a data property")
        };
        let (last, tests) = arms.split_last().expect("a tag has at least two values");
        let mut result = self.arm(literal, last);
        let builder = AstBuilder::new(self.allocator);
        for (index, arm) in tests.iter().enumerate().rev() {
            let test = Expression::new_binary_expression(
                SPAN,
                first.value.clone_in(self.allocator),
                BinaryOperator::StrictEquality,
                self.text(&arm.value),
                &builder,
            );
            result = Expression::new_conditional_expression(
                if index == 0 {
                    literal.span
                } else {
                    self.fresh()
                },
                test,
                self.arm(literal, arm),
                result,
                &builder,
            );
        }
        *expression = result;
    }
}
