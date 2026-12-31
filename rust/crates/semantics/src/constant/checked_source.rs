//! Checked-tree projection into the shared source constant evaluator. Syntax is projected
//! here, but primitive conversions, arithmetic and branch selection have one owner.
use super::{Constant, Operation, evaluate_operation, evaluate_template, numeric_literal_value};
use tsrs_ast::{Kind, Node, OuterExpressionKinds, TokenFlags, skip_outer_expressions};
use tsrs_core::P;
use typeudon_hir::{BinaryOperator as Binary, LogicalOperator as Logical, UnaryOperator as Unary};

/// Closed ordinary primitive evaluation on the checker's authored tree, with no leaf read.
pub fn evaluate_closed_ordinary_checked_source(node: P<Node>) -> Option<Constant> {
    let node = skip_outer_expressions(node, OuterExpressionKinds::Parentheses);
    match node.kind() {
        Kind::NumericLiteral => Some(Constant::Number(numeric_literal_value(
            &node.text().replace('_', ""),
        ))),
        Kind::TrueKeyword => Some(Constant::Boolean(true)),
        Kind::FalseKeyword => Some(Constant::Boolean(false)),
        Kind::StringLiteral => Some(Constant::String(js_string_units(node.text().as_bytes()))),
        Kind::NoSubstitutionTemplateLiteral => Some(Constant::String(cooked_units(node)?)),
        Kind::TemplateExpression => checked_template(node),
        _ => evaluate_operation(operation(node)?, evaluate_closed_ordinary_checked_source),
    }
}

fn checked_template(node: P<Node>) -> Option<Constant> {
    let expression = node.as_template_expression();
    let spans = expression.template_spans().nodes();
    if spans.is_empty() {
        return None;
    }
    evaluate_template(
        cooked_units(expression.head())?,
        spans.iter().map(|span| {
            let span = span.as_template_span();
            (span.expression(), cooked_units(span.literal()))
        }),
        evaluate_closed_ordinary_checked_source,
    )
}

fn cooked_units(node: P<Node>) -> Option<Vec<u16>> {
    let flags = match node.kind() {
        Kind::NoSubstitutionTemplateLiteral => {
            node.as_no_substitution_template_literal().template_flags()
        }
        Kind::TemplateHead => node.as_template_head().template_flags(),
        Kind::TemplateMiddle => node.as_template_middle().template_flags(),
        Kind::TemplateTail => node.as_template_tail().template_flags(),
        _ => return None,
    };
    if flags.intersects(TokenFlags::Unterminated | TokenFlags::ContainsInvalidEscape) {
        return None;
    }
    Some(js_string_units(node.text().as_bytes()))
}

fn operation(node: P<Node>) -> Option<Operation<P<Node>>> {
    Some(match node.kind() {
        Kind::PrefixUnaryExpression => {
            let prefix = node.as_prefix_unary_expression();
            Operation::Unary(
                match prefix.operator {
                    Kind::PlusToken => Unary::UnaryPlus,
                    Kind::MinusToken => Unary::UnaryNegation,
                    Kind::ExclamationToken => Unary::LogicalNot,
                    Kind::TildeToken => Unary::BitwiseNot,
                    _ => return None,
                },
                prefix.operand,
            )
        }
        Kind::TypeOfExpression => Operation::Unary(Unary::Typeof, node.expression()?),
        Kind::VoidExpression => Operation::Unary(Unary::Void, node.expression()?),
        Kind::ConditionalExpression => {
            let choice = node.as_conditional_expression();
            Operation::Conditional(choice.condition(), choice.when_true(), choice.when_false())
        }
        Kind::BinaryExpression => {
            let expression = node.as_binary_expression();
            let left = expression.left();
            let right = expression.right();
            let token = expression.operator_token().kind();
            match token {
                Kind::AmpersandAmpersandToken => Operation::Logical(Logical::And, left, right),
                Kind::BarBarToken => Operation::Logical(Logical::Or, left, right),
                Kind::QuestionQuestionToken => Operation::Logical(Logical::Coalesce, left, right),
                _ => Operation::Binary(binary_operator(token)?, left, right),
            }
        }
        _ => return None,
    })
}

fn binary_operator(token: Kind) -> Option<Binary> {
    Some(match token {
        Kind::PlusToken => Binary::Addition,
        Kind::MinusToken => Binary::Subtraction,
        Kind::AsteriskToken => Binary::Multiplication,
        Kind::SlashToken => Binary::Division,
        Kind::PercentToken => Binary::Remainder,
        Kind::AsteriskAsteriskToken => Binary::Exponential,
        Kind::LessThanToken => Binary::LessThan,
        Kind::LessThanEqualsToken => Binary::LessEqualThan,
        Kind::GreaterThanToken => Binary::GreaterThan,
        Kind::GreaterThanEqualsToken => Binary::GreaterEqualThan,
        Kind::EqualsEqualsToken => Binary::Equality,
        Kind::ExclamationEqualsToken => Binary::Inequality,
        Kind::EqualsEqualsEqualsToken => Binary::StrictEquality,
        Kind::ExclamationEqualsEqualsToken => Binary::StrictInequality,
        Kind::AmpersandToken => Binary::BitwiseAnd,
        Kind::BarToken => Binary::BitwiseOR,
        Kind::CaretToken => Binary::BitwiseXor,
        Kind::LessThanLessThanToken => Binary::ShiftLeft,
        Kind::GreaterThanGreaterThanToken => Binary::ShiftRight,
        Kind::GreaterThanGreaterThanGreaterThanToken => Binary::ShiftRightZeroFill,
        _ => return None,
    })
}

/// UTF-16 code units of a checker string literal. Decode the checker's canonical cooked-string encoding, including
/// individual surrogate code units and its reserved-character escapes.
pub fn js_string_units(bytes: &[u8]) -> Vec<u16> {
    let mut units = Vec::with_capacity(bytes.len());
    let mut rest = bytes;
    while !rest.is_empty() {
        let (rune, width) = tsrs_core::stringutil::decode_js_string_rune_bytes(rest);
        match char::from_u32(rune) {
            Some(character) => units.extend_from_slice(character.encode_utf16(&mut [0; 2])),
            None => units.push(rune as u16),
        }
        rest = &rest[width..];
    }
    units
}
