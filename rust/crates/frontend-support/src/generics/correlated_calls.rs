//! The conditional a split call runs, written into the printed views. The typed lowering emits the
//! same tests from the checked facts, which a synthesized node has none of.
use super::*;
use oxc_allocator::CloneIn;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::SPAN;
use oxc_syntax::number::NumberBase;
use typeudon_frontend_registration::check::correlated_key_calls::CorrelatedCall;

/// Writes each call split into one instance per key as a test of the key that calls the copy of
/// that key with the fields it names.
pub fn dispatch_correlated_calls<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    copies: &ProgramCopies,
) {
    if copies.correlated_uses.is_empty() {
        return;
    }
    Dispatch {
        allocator,
        uses: &copies.correlated_uses,
    }
    .visit_program(program);
}

struct Dispatch<'c, 'a> {
    allocator: &'a Allocator,
    uses: &'c HashMap<SourceOffset, CorrelatedCall<String>>,
}

impl<'a> VisitMut<'a> for Dispatch<'_, 'a> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        if let Some(conditional) = self.conditional(expression) {
            *expression = conditional;
        }
    }
}

impl<'a> Dispatch<'_, 'a> {
    fn conditional(&self, expression: &Expression<'a>) -> Option<Expression<'a>> {
        let Expression::CallExpression(call) = expression else {
            return None;
        };
        // The copy step has renamed the member to the first instance, at the same place.
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let split = self.uses.get(&SourceOffset(member.property.span.start))?;
        let key = call.arguments.get(split.key)?.as_expression()?;
        let builder = AstBuilder::new(self.allocator);
        let mut result: Option<Expression<'a>> = None;
        for (value, copy) in split.arms.iter().rev() {
            let value: &str = self.allocator.alloc_str(value);
            let number = if split.numeric {
                Some(value.parse::<f64>().ok()?)
            } else {
                None
            };
            let literal = || match number {
                Some(number) => Expression::new_numeric_literal(
                    SPAN,
                    number,
                    None,
                    NumberBase::Decimal,
                    &builder,
                ),
                None => Expression::new_string_literal(SPAN, value, None, &builder),
            };
            let mut invocation = call.clone_in(self.allocator);
            if let Expression::StaticMemberExpression(member) = &mut invocation.callee {
                member.property.name = self.allocator.alloc_str(copy).into();
            }
            for &read in &split.reads {
                if let Some(Expression::ComputedMemberExpression(read)) = invocation
                    .arguments
                    .get_mut(read)
                    .and_then(|a| a.as_expression_mut())
                {
                    read.expression = literal();
                }
            }
            let invocation = Expression::CallExpression(invocation);
            result = Some(match result {
                None => invocation,
                Some(otherwise) => Expression::new_conditional_expression(
                    SPAN,
                    Expression::new_binary_expression(
                        SPAN,
                        key.clone_in(self.allocator),
                        oxc_syntax::operator::BinaryOperator::StrictEquality,
                        literal(),
                        &builder,
                    ),
                    invocation,
                    otherwise,
                    &builder,
                ),
            });
        }
        result
    }
}
