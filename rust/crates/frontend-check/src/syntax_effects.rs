//! The checked-tree counterpart of the shared Oxc source effect facts. A cross-tree test
//! keeps the accepted spellings in agreement. The Oxc owner is below checking so a pre-check
//! rewrite can ask the same question as normalization without a second classifier.
use crate::wrappers;
use tsrs_ast::{Kind, Node};
use tsrs_core::P;
pub use typeudon_frontend_syntax::syntax_effects::{
    is_constant, is_primitive_literal, reads_only, writes_a_literal_type,
};
use typeudon_semantics::constant::evaluate_closed_ordinary_checked_source;

/// `is_constant` on the checker's tree.
pub fn is_constant_node(node: P<Node>) -> bool {
    is_constant_node_where(node, &mut |_| true)
}

/// `is_constant_node`, where `array` also has to accept every array literal in the value.
pub fn is_constant_node_where(node: P<Node>, array: &mut dyn FnMut(P<Node>) -> bool) -> bool {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    match node.kind() {
        Kind::NumericLiteral
        | Kind::BigIntLiteral
        | Kind::StringLiteral
        | Kind::NoSubstitutionTemplateLiteral
        | Kind::TrueKeyword
        | Kind::FalseKeyword
        | Kind::NullKeyword => true,
        Kind::TypeOfExpression | Kind::VoidExpression => node
            .expression()
            .is_some_and(|inner| is_constant_node_where(inner, array)),
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator {
                Kind::ExclamationToken => is_constant_node_where(unary.operand, array),
                Kind::MinusToken | Kind::TildeToken => {
                    is_primitive_literal_node(unary.operand)
                        || evaluate_closed_ordinary_checked_source(node).is_some()
                }
                // `+1n` throws.
                Kind::PlusToken => {
                    let operand = wrappers::skip_outer_expressions(unary.operand, wrappers::ANY);
                    operand.kind() != Kind::BigIntLiteral
                        && operand.kind() != Kind::PrefixUnaryExpression
                        && is_primitive_literal_node(operand)
                        || evaluate_closed_ordinary_checked_source(node).is_some()
                }
                _ => false,
            }
        }
        Kind::BinaryExpression | Kind::ConditionalExpression | Kind::TemplateExpression => {
            evaluate_closed_ordinary_checked_source(node).is_some()
        }
        Kind::ArrayLiteralExpression => {
            array(node)
                && node
                    .elements()
                    .iter()
                    .all(|element| is_constant_node_where(*element, array))
        }
        Kind::ObjectLiteralExpression => {
            let mut constant = true;
            node.for_each_child(&mut |property| {
                constant = constant
                    && property.kind() == Kind::PropertyAssignment
                    && property
                        .name()
                        .is_some_and(|name| name.kind() != Kind::ComputedPropertyName)
                    && property
                        .initializer()
                        .is_some_and(|value| is_constant_node_where(value, array));
                false
            });
            constant
        }
        _ => false,
    }
}

/// `is_primitive_literal` on the checker's tree.
fn is_primitive_literal_node(node: P<Node>) -> bool {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    match node.kind() {
        Kind::NumericLiteral
        | Kind::BigIntLiteral
        | Kind::StringLiteral
        | Kind::NoSubstitutionTemplateLiteral
        | Kind::TrueKeyword
        | Kind::FalseKeyword
        | Kind::NullKeyword => true,
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            matches!(unary.operator, Kind::MinusToken | Kind::TildeToken)
                && is_primitive_literal_node(unary.operand)
        }
        _ => false,
    }
}
