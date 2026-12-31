//! `f(((x) => x))` and `f(((x) => x) satisfies F)` pass the same function as `f((x) => x)`. The
//! wrappers are removed from arguments before any pass, so none of them has to look through them
//! to find the function written there. Why not an `as` assertion: it is refused or retypes the
//! function, and is left for the stages that decide that.
use oxc_allocator::{Allocator, ArenaVec};
use oxc_ast::ast::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::SPAN;

pub fn normalize<'a>(allocator: &'a Allocator, program: &mut Program<'a>) {
    Unwrap {
        builder: AstBuilder::new(allocator),
    }
    .visit_program(program);
}

struct Unwrap<'a> {
    builder: AstBuilder<'a>,
}

fn wraps_a_function(expression: &Expression<'_>) -> bool {
    match expression {
        Expression::ParenthesizedExpression(wrapper) => wraps_a_function(&wrapper.expression),
        Expression::TSSatisfiesExpression(wrapper) => wraps_a_function(&wrapper.expression),
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
        _ => false,
    }
}

impl<'a> VisitMut<'a> for Unwrap<'a> {
    fn visit_arguments(&mut self, arguments: &mut ArenaVec<'a, Argument<'a>>) {
        walk_mut::walk_arguments(self, arguments);
        for expression in arguments.iter_mut().filter_map(Argument::as_expression_mut) {
            if wraps_a_function(expression) {
                self.unwrap(expression);
            }
        }
    }
}

impl<'a> Unwrap<'a> {
    fn unwrap(&self, expression: &mut Expression<'a>) {
        let placeholder = Expression::new_null_literal(SPAN, &self.builder);
        *expression = match std::mem::replace(expression, placeholder) {
            Expression::ParenthesizedExpression(wrapper) => wrapper.unbox().expression,
            Expression::TSSatisfiesExpression(wrapper) => wrapper.unbox().expression,
            function => {
                *expression = function;
                return;
            }
        };
        self.unwrap(expression);
    }
}
