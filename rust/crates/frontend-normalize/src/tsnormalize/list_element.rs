//! `list[i] += v;` and `list[i]++;` as the plain store `list[i] = list[i] + v;` that the lowering
//! of a `UdonList` element write admits.
//!
//! Why only a list of Numbers: the other element kinds are bigints or floats whose operators the
//! spelled-out form would meet a number `1` or lose the guard of (division by zero).
//! Why only a receiver and an index that read and write nothing: the store evaluates both again
//! for its read, which is the same pair of values only when neither can change in between, and
//! the value operand runs after that read in both spellings. Value-used expressions use the shared
//! ordered operand transaction instead, keeping the actual target and old/new value once.
use super::*;
use oxc_syntax::operator::{BinaryOperator, UpdateOperator};

pub(super) fn update_binary(operator: UpdateOperator) -> BinaryOperator {
    match operator {
        UpdateOperator::Increment => BinaryOperator::Addition,
        UpdateOperator::Decrement => BinaryOperator::Subtraction,
    }
}

impl ClassNormalization<'_, '_> {
    /// The same plain Set receipt serves every normalized list write. A
    /// speculative ordered pass never issues source-keyed store evidence.
    pub(super) fn record_list_store(&mut self, span: Span) {
        self.bindings.record_list_store(Site::of_oxc_span(span));
    }

    pub(super) fn number_list_element(&self, member: &ComputedMemberExpression<'_>) -> bool {
        !member.optional
            && self
                .checked
                .arrays
                .list_indexes
                .get(&Site::of_oxc_span(member.span))
                .is_some_and(|kind| *kind == crate::hir::NativeArrayKind::Number)
    }

    fn list_element_target(&self, member: &ComputedMemberExpression<'_>) -> bool {
        self.number_list_element(member)
            && operand_order::only_reads(&member.object, self.checked, &self.bindings)
            && operand_order::only_reads(&member.expression, self.checked, &self.bindings)
    }

    pub(super) fn list_compound_statement<'a>(
        &mut self,
        statement: &mut Statement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Statement::ExpressionStatement(expression_statement) = statement else {
            return;
        };
        let span = expression_statement.span;
        match &mut expression_statement.expression {
            Expression::AssignmentExpression(assign) => {
                let Some(operator) = assign.operator.to_binary_operator() else {
                    return;
                };
                let AssignmentTarget::ComputedMemberExpression(member) = &assign.left else {
                    return;
                };
                if !self.list_element_target(member) {
                    return;
                }
                let read = Expression::ComputedMemberExpression(member.clone_in(ctx.allocator()));
                let value =
                    std::mem::replace(&mut assign.right, Expression::new_null_literal(SPAN, ctx));
                assign.right = Expression::new_binary_expression(span, read, operator, value, ctx);
                assign.operator = AssignmentOperator::Assign;
            }
            Expression::UpdateExpression(update) => {
                let SimpleAssignmentTarget::ComputedMemberExpression(member) = &update.argument
                else {
                    return;
                };
                if !self.list_element_target(member) {
                    return;
                }
                let operator = update_binary(update.operator);
                let read = Expression::ComputedMemberExpression(member.clone_in(ctx.allocator()));
                let target =
                    AssignmentTarget::ComputedMemberExpression(member.clone_in(ctx.allocator()));
                let one = Expression::new_numeric_literal(
                    SPAN,
                    1.0,
                    None,
                    oxc_syntax::number::NumberBase::Decimal,
                    ctx,
                );
                let value = Expression::new_binary_expression(span, read, operator, one, ctx);
                expression_statement.expression = Expression::new_assignment_expression(
                    span,
                    AssignmentOperator::Assign,
                    target,
                    value,
                    ctx,
                );
            }
            _ => return,
        }
        let Expression::AssignmentExpression(assign) = &expression_statement.expression else {
            unreachable!("the statement became a store")
        };
        self.record_list_store(assign.span);
    }
}
