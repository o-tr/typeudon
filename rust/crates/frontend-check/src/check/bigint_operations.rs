use super::*;

/// Whether the program has an arithmetic, bitwise or shift operation, an increment or a unary
/// minus or complement whose operands are bigints, which the emitter computes by calling the
/// compiler's bigint helpers.
/// Why both operands of a binary operation: JavaScript refuses to mix a bigint with another type.
/// A branded `UdonInt` is not a `bigint` to the checker: two of them are the native operation,
/// which needs no helper, and one beside a `bigint` is computed as a bigint, which does.
/// Why not a mention of `bigint` or `BigInt`: the declarations of the host types and a conversion
/// that never operates on its value spell them in programs that need no helper.
pub(super) fn collect(checker: &mut Checker, nodes: &[P<Node>], checked: &mut CheckedSource) {
    let bigint = |checker: &mut Checker, node: P<Node>| {
        checker
            .get_type_at_location(node)
            .flags()
            .intersects(TypeFlags::BigIntLike)
    };
    checked.has_bigint_operations = nodes.iter().any(|&node| match node.kind() {
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let (left, right) = (binary.left(), binary.right());
            // A branded operand beside a bigint is computed as a bigint, unless the result is
            // cast back at once and the bigint is a literal, which the emitter computes natively.
            is_operation(binary.operator_token().kind())
                && ((bigint(checker, left) && bigint(checker, right))
                    || ((bigint(checker, left) && is_branded_bigint(checker, right))
                        || (is_branded_bigint(checker, left) && bigint(checker, right)))
                        && !(cast_at_once(node)
                            && (left.kind() == Kind::BigIntLiteral
                                || right.kind() == Kind::BigIntLiteral)))
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            // `-1n` is a literal, which the lowering writes as one.
            (unary.operator() != Kind::MinusToken || unary.operand().kind() != Kind::BigIntLiteral)
                && matches!(
                    unary.operator(),
                    Kind::MinusToken
                        | Kind::TildeToken
                        | Kind::PlusPlusToken
                        | Kind::MinusMinusToken
                )
                && bigint(checker, unary.operand())
        }
        Kind::PostfixUnaryExpression => {
            bigint(checker, node.as_postfix_unary_expression().operand())
        }
        _ => false,
    });
}

/// Whether the value of `node` is a branded integer: `bigint` intersected with a brand.
pub(super) fn is_branded_bigint(checker: &mut Checker, node: P<Node>) -> bool {
    is_branded(crate::check::element_types::type_at(checker, node))
}

pub(super) fn is_branded(ty: P<tsrs_checker::Type>) -> bool {
    ty.flags().intersects(TypeFlags::Intersection)
        && ty
            .types()
            .iter()
            .any(|member| member.flags().intersects(TypeFlags::BigIntLike))
}

/// Whether `node`, through any parentheses, is the operand of a type assertion.
fn cast_at_once(node: P<Node>) -> bool {
    let mut parent = node.parent();
    while let Some(outer) = parent {
        match outer.kind() {
            Kind::ParenthesizedExpression => parent = outer.parent(),
            kind => return matches!(kind, Kind::AsExpression | Kind::TypeAssertionExpression),
        }
    }
    false
}

/// The operators of an operation on two bigints, and their compound assignments.
fn is_operation(operator: Kind) -> bool {
    matches!(
        operator,
        Kind::PlusToken
            | Kind::MinusToken
            | Kind::AsteriskToken
            | Kind::SlashToken
            | Kind::PercentToken
            | Kind::AsteriskAsteriskToken
            | Kind::AmpersandToken
            | Kind::BarToken
            | Kind::CaretToken
            | Kind::LessThanLessThanToken
            | Kind::GreaterThanGreaterThanToken
            | Kind::PlusEqualsToken
            | Kind::MinusEqualsToken
            | Kind::AsteriskEqualsToken
            | Kind::SlashEqualsToken
            | Kind::PercentEqualsToken
            | Kind::AsteriskAsteriskEqualsToken
            | Kind::AmpersandEqualsToken
            | Kind::BarEqualsToken
            | Kind::CaretEqualsToken
            | Kind::LessThanLessThanEqualsToken
            | Kind::GreaterThanGreaterThanEqualsToken
    )
}
