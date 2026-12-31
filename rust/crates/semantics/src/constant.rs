//! The constant evaluator over the parsed source: [`typeudon_hir::constant`] applied to Oxc's
//! expressions and the checked source tree, for the stages before typed IR exists.

mod checked_source;
mod numeric_literal;
pub use checked_source::{evaluate_closed_ordinary_checked_source, js_string_units};
pub use numeric_literal::numeric_literal_value;

use oxc_ast::ast::Expression;
use oxc_syntax::operator as syntax;
pub use typeudon_hir::constant::*;
use typeudon_hir::{BinaryOperator, LogicalOperator, UnaryOperator};

/// [`evaluate`] of the parsed source, for the stages that run before the typed IR exists. The
/// TypeScript wrappers are erased from the program, so they are looked through.
pub fn evaluate_source(
    expression: &Expression<'_>,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> Option<Constant> {
    evaluate_source_when(expression, &mut |_| true, leaf)
}

/// Whether a condition always ends truthy (`true`) or always falsy, also where an operand has no
/// known value: `f() && false` is falsy whatever `f()` gives. This is the outcome alone, so the
/// operands still have to run.
pub fn source_truth(condition: &Expression<'_>) -> Option<bool> {
    match condition.get_inner_expression() {
        Expression::UnaryExpression(source)
            if source.operator == syntax::UnaryOperator::LogicalNot =>
        {
            source_truth(&source.argument).map(|truth| !truth)
        }
        Expression::LogicalExpression(source)
            if source.operator != syntax::LogicalOperator::Coalesce =>
        {
            // The operand that decides the operator decides the outcome from either side.
            let decides = source.operator == syntax::LogicalOperator::Or;
            match (source_truth(&source.left), source_truth(&source.right)) {
                (Some(left), _) if left == decides => Some(decides),
                (_, Some(right)) if right == decides => Some(decides),
                (Some(_), Some(_)) => Some(!decides),
                (None, _) | (_, None) => None,
            }
        }
        // Why not the operand without its assertions: `(a as UdonInt) * b` is computed in 32 bits,
        // which the evaluation of a Number does not follow.
        _ => evaluate_closed_ordinary_source(condition, &mut |_| true).map(|value| value.truthy()),
    }
}

/// Closed Number, Boolean and String source operations, before typed IR exists.
/// A consumer supplies the checked proof that the evaluated node is in that
/// ordinary JS domain. No named value, call, typed assertion, BigInt or null
/// is read by this query; unevaluated branches remain unevaluated.
pub fn evaluate_closed_ordinary_source(
    expression: &Expression<'_>,
    admitted: &mut dyn FnMut(&Expression<'_>) -> bool,
) -> Option<Constant> {
    evaluate_ordinary_source(expression, admitted, &mut |_| None)
}

/// The same ordinary domain, with scalar leaves authenticated by the caller. An
/// unknown read remains unknown, and a typed assertion still cannot be erased.
pub fn evaluate_ordinary_source(
    expression: &Expression<'_>,
    admitted: &mut dyn FnMut(&Expression<'_>) -> bool,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> Option<Constant> {
    evaluate_ordinary_source_domain(expression, admitted, leaf, false)
}

/// Source effect evaluation may consume an authenticated undefined singleton (or an
/// exact initialized frame value). This supplies no ordinary scalar substitution receipt.
pub fn evaluate_ordinary_effect_source(
    expression: &Expression<'_>,
    admitted: &mut dyn FnMut(&Expression<'_>) -> bool,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> Option<Constant> {
    evaluate_ordinary_source_domain(expression, admitted, leaf, true)
}

fn evaluate_ordinary_source_domain(
    expression: &Expression<'_>,
    admitted: &mut dyn FnMut(&Expression<'_>) -> bool,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
    undefined: bool,
) -> Option<Constant> {
    evaluate_source_when(
        expression,
        &mut |node| {
            !matches!(
                node,
                Expression::BigIntLiteral(_)
                    | Expression::NullLiteral(_)
                    | Expression::TSAsExpression(_)
                    | Expression::TSSatisfiesExpression(_)
                    | Expression::TSTypeAssertion(_)
                    | Expression::TSNonNullExpression(_)
            ) && admitted(node)
        },
        &mut |node| {
            leaf(node).filter(|value| {
                matches!(
                    value,
                    Constant::Number(_) | Constant::Boolean(_) | Constant::String(_)
                ) || (undefined && matches!(value, Constant::Undefined))
            })
        },
    )
}

/// The same evaluation with a caller's proof of the source value domain. Every
/// evaluated node must be admitted before its constant operation is attempted.
/// Unevaluated branches are still skipped, exactly as in `evaluate`.
fn evaluate_source_when(
    expression: &Expression<'_>,
    admitted: &mut dyn FnMut(&Expression<'_>) -> bool,
    leaf: &mut dyn FnMut(&Expression<'_>) -> Option<Constant>,
) -> Option<Constant> {
    if !admitted(expression) {
        return None;
    }
    use Expression as E;
    match expression {
        E::NumericLiteral(literal) => Some(Constant::Number(literal.value)),
        E::BooleanLiteral(literal) => Some(Constant::Boolean(literal.value)),
        E::NullLiteral(_) => Some(Constant::Null),
        E::StringLiteral(literal) => Some(Constant::String(literal.value.encode_utf16().collect())),
        E::BigIntLiteral(literal) => Some(Constant::BigInt(literal.value.parse().ok()?)),
        E::TemplateLiteral(template) => {
            let (head, tails) = template.quasis.split_first()?;
            if tails.len() != template.expressions.len() {
                return None;
            }
            evaluate_template(
                cooked_units(head)?,
                template
                    .expressions
                    .iter()
                    .zip(tails)
                    .map(|(part, tail)| (part, cooked_units(tail))),
                |part| evaluate_source_when(part, admitted, leaf),
            )
        }
        E::ParenthesizedExpression(inner) => {
            evaluate_source_when(&inner.expression, admitted, leaf)
        }
        E::TSAsExpression(inner) => evaluate_source_when(&inner.expression, admitted, leaf),
        E::TSSatisfiesExpression(inner) => evaluate_source_when(&inner.expression, admitted, leaf),
        E::TSTypeAssertion(inner) => evaluate_source_when(&inner.expression, admitted, leaf),
        E::TSNonNullExpression(inner) => evaluate_source_when(&inner.expression, admitted, leaf),
        E::UnaryExpression(source) => evaluate_operation(
            Operation::Unary(unary_operator(source.operator)?, &source.argument),
            |node| evaluate_source_when(node, admitted, leaf),
        ),
        E::BinaryExpression(source) => evaluate_operation(
            Operation::Binary(
                binary_operator(source.operator)?,
                &source.left,
                &source.right,
            ),
            |node| evaluate_source_when(node, admitted, leaf),
        ),
        E::LogicalExpression(source) => evaluate_operation(
            Operation::Logical(
                match source.operator {
                    syntax::LogicalOperator::And => LogicalOperator::And,
                    syntax::LogicalOperator::Or => LogicalOperator::Or,
                    syntax::LogicalOperator::Coalesce => LogicalOperator::Coalesce,
                },
                &source.left,
                &source.right,
            ),
            |node| evaluate_source_when(node, admitted, leaf),
        ),
        E::ConditionalExpression(source) => evaluate_operation(
            Operation::Conditional(&source.test, &source.consequent, &source.alternate),
            |node| evaluate_source_when(node, admitted, leaf),
        ),
        _ => leaf(expression),
    }
}

// Both source trees project exact cooked code units, not raw source text.
fn cooked_units(quasi: &oxc_ast::ast::TemplateElement<'_>) -> Option<Vec<u16>> {
    Some(quasi.value.cooked.as_ref()?.encode_utf16().collect())
}

/// Evaluate each interpolation exactly once in source order and append the
/// already-cooked following segment. Primitive ToString is the HIR authority.
fn evaluate_template<N>(
    mut units: Vec<u16>,
    spans: impl IntoIterator<Item = (N, Option<Vec<u16>>)>,
    mut value: impl FnMut(N) -> Option<Constant>,
) -> Option<Constant> {
    for (operand, tail) in spans {
        units.extend(value(operand)?.units());
        units.extend(tail?);
    }
    Some(Constant::String(units))
}

/// AST-independent operation over authored source operands. The caller must prove each
/// evaluated operand; an unexecuted branch is not queried. This is also used over the checker
/// tree, so a no-effect proof never needs its own arithmetic or short-circuit semantics.
enum Operation<N> {
    Unary(UnaryOperator, N),
    Binary(BinaryOperator, N, N),
    Logical(LogicalOperator, N, N),
    Conditional(N, N, N),
}

fn evaluate_operation<N>(
    operation: Operation<N>,
    mut value: impl FnMut(N) -> Option<Constant>,
) -> Option<Constant> {
    match operation {
        Operation::Unary(operator, operand) => unary(operator, &value(operand)?),
        Operation::Binary(operator, left, right) => binary(operator, &value(left)?, &value(right)?),
        Operation::Logical(operator, left, right) => {
            let left = value(left)?;
            let decided = match operator {
                LogicalOperator::And => !left.truthy(),
                LogicalOperator::Or => left.truthy(),
                LogicalOperator::Coalesce => !matches!(left, Constant::Undefined | Constant::Null),
            };
            if decided { Some(left) } else { value(right) }
        }
        Operation::Conditional(test, consequent, alternate) => {
            if value(test)?.truthy() {
                value(consequent)
            } else {
                value(alternate)
            }
        }
    }
}

/// `delete` is no value of its operand.
fn unary_operator(operator: syntax::UnaryOperator) -> Option<UnaryOperator> {
    use syntax::UnaryOperator as Source;
    Some(match operator {
        Source::UnaryPlus => UnaryOperator::UnaryPlus,
        Source::UnaryNegation => UnaryOperator::UnaryNegation,
        Source::LogicalNot => UnaryOperator::LogicalNot,
        Source::BitwiseNot => UnaryOperator::BitwiseNot,
        Source::Typeof => UnaryOperator::Typeof,
        Source::Void => UnaryOperator::Void,
        Source::Delete => return None,
    })
}

/// `in` and `instanceof` read objects, which are no constants.
fn binary_operator(operator: syntax::BinaryOperator) -> Option<BinaryOperator> {
    use BinaryOperator as Op;
    use syntax::BinaryOperator as Source;
    Some(match operator {
        Source::Addition => Op::Addition,
        Source::Subtraction => Op::Subtraction,
        Source::Multiplication => Op::Multiplication,
        Source::Division => Op::Division,
        Source::Remainder => Op::Remainder,
        Source::Exponential => Op::Exponential,
        Source::LessThan => Op::LessThan,
        Source::LessEqualThan => Op::LessEqualThan,
        Source::GreaterThan => Op::GreaterThan,
        Source::GreaterEqualThan => Op::GreaterEqualThan,
        Source::Equality => Op::Equality,
        Source::Inequality => Op::Inequality,
        Source::StrictEquality => Op::StrictEquality,
        Source::StrictInequality => Op::StrictInequality,
        Source::BitwiseAnd => Op::BitwiseAnd,
        Source::BitwiseOR => Op::BitwiseOR,
        Source::BitwiseXOR => Op::BitwiseXor,
        Source::ShiftLeft => Op::ShiftLeft,
        Source::ShiftRight => Op::ShiftRight,
        Source::ShiftRightZeroFill => Op::ShiftRightZeroFill,
        Source::In | Source::Instanceof => return None,
    })
}
