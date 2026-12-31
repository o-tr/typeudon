//! Shared source syntax facts for Oxc expressions before checking or lowering. The checked-tree
//! counterpart in `frontend-check::syntax_effects` is tested against these same spellings.
use oxc_ast::ast::*;
use oxc_syntax::operator::UnaryOperator;
use typeudon_semantics::constant::{Constant, evaluate_ordinary_effect_source};
mod module_values;
pub(crate) use module_values::ModuleValues;

/// Whether evaluating `expression` can have no effect and cannot throw, and reads nothing: a
/// literal, a closed ordinary scalar operation, or an aggregate built only from such values. An
/// identifier can be read before it is initialized and a call or `new` can do anything.
pub fn is_constant(expression: &Expression<'_>) -> bool {
    evaluates_to_value(expression, Evaluation::Closed, &mut |_| None)
}

/// `is_constant`, where names and `this` may also be read. Only for a place where reading them
/// cannot precede their initialization.
pub fn reads_only(expression: &Expression<'_>) -> bool {
    evaluates_to_value(expression, Evaluation::ReadNames, &mut |_| None)
}

/// The same effect proof with exact ordinary scalar leaves supplied by a caller's
/// occurrence and execution-time authority. The caller does not own the operation rules.
fn is_constant_with(
    expression: &Expression<'_>,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> bool {
    evaluates_to_value(expression, Evaluation::Closed, leaf)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Evaluation {
    Closed,
    ReadNames,
    Discard,
}

/// Function creation reads no captures until invocation. Substitution and
/// repetition must still preserve the fresh identity of the function.
pub(crate) fn discardable(expression: &Expression<'_>) -> bool {
    evaluates_to_value(expression, Evaluation::Discard, &mut |_| None)
}

fn evaluates_to_value(
    expression: &Expression<'_>,
    mode: Evaluation,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> bool {
    let mut value = |expression: &Expression<'_>| evaluates_to_value(expression, mode, leaf);
    let names = mode == Evaluation::ReadNames;
    // The wrappers are erased from the program and change nothing Node computes.
    let expression = expression.get_inner_expression();
    if mode == Evaluation::Discard && expression.is_function() {
        return true;
    }
    match expression {
        Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_) => true,
        Expression::Identifier(_) => names || closed_operation(expression, leaf),
        Expression::ThisExpression(_) => names,
        Expression::CallExpression(_) => closed_operation(expression, leaf),
        Expression::TemplateLiteral(template) => {
            template.expressions.is_empty() || closed_operation(expression, leaf)
        }
        // `-`, `~` and `+` convert their operand to a number, which runs `valueOf` and `toString`
        // of an object and can throw, so only a primitive operand is pure, and `+1n` throws a
        // TypeError. `!`, `typeof` and `void` cannot throw.
        Expression::UnaryExpression(unary) => match unary.operator {
            UnaryOperator::LogicalNot | UnaryOperator::Typeof | UnaryOperator::Void => {
                value(&unary.argument)
            }
            UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot => {
                is_primitive_literal(&unary.argument) || closed_operation(expression, leaf)
            }
            // `+1n` throws.
            UnaryOperator::UnaryPlus => {
                let operand = unary.argument.get_inner_expression();
                !matches!(
                    operand,
                    Expression::BigIntLiteral(_) | Expression::UnaryExpression(_)
                ) && is_primitive_literal(operand)
                    || closed_operation(expression, leaf)
            }
            UnaryOperator::Delete => false,
        },
        Expression::BinaryExpression(_)
        | Expression::LogicalExpression(_)
        | Expression::ConditionalExpression(_) => closed_operation(expression, leaf),
        Expression::ArrayExpression(array) => array
            .elements
            .iter()
            .all(|element| element.as_expression().is_some_and(&mut value)),
        Expression::ObjectExpression(object) => object.properties.iter().all(|property| {
            matches!(
                property,
                ObjectPropertyKind::ObjectProperty(property)
                    if property.kind == PropertyKind::Init
                        && !property.computed
                        && !property.method
                        && value(&property.value)
            )
        }),
        _ => false,
    }
}

fn closed_operation(
    expression: &Expression<'_>,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> bool {
    ordinary_value(expression, leaf).is_some()
}

fn ordinary_value(
    expression: &Expression<'_>,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> Option<Constant> {
    evaluate_ordinary_effect_source(expression, &mut |_| true, leaf)
}

/// Whether `expression` is written as a literal that also names a type: a string, a number with or
/// without a sign, a boolean, or a template without a hole.
pub fn writes_a_literal_type(expression: &Expression<'_>) -> bool {
    match expression {
        Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_) => true,
        Expression::TemplateLiteral(template) => template.expressions.is_empty(),
        Expression::UnaryExpression(unary) => {
            matches!(
                unary.operator,
                UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus
            ) && matches!(unary.argument, Expression::NumericLiteral(_))
        }
        _ => false,
    }
}

/// Whether `expression` is a literal primitive value, through the wrappers that are erased from the
/// program, so a conversion of it to a number cannot run user code.
pub fn is_primitive_literal(expression: &Expression<'_>) -> bool {
    match expression {
        Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_) => true,
        Expression::TemplateLiteral(template) => template.expressions.is_empty(),
        Expression::ParenthesizedExpression(inner) => is_primitive_literal(&inner.expression),
        Expression::TSAsExpression(inner) => is_primitive_literal(&inner.expression),
        Expression::TSSatisfiesExpression(inner) => is_primitive_literal(&inner.expression),
        Expression::TSNonNullExpression(inner) => is_primitive_literal(&inner.expression),
        Expression::TSTypeAssertion(inner) => is_primitive_literal(&inner.expression),
        Expression::UnaryExpression(unary) => {
            matches!(
                unary.operator,
                UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot
            ) && is_primitive_literal(&unary.argument)
        }
        _ => false,
    }
}
