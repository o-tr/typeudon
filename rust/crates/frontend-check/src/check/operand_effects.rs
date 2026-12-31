//! Checked operand effects: whether an operand answers the same value when evaluated again with
//! no write between the evaluations, and otherwise must be evaluated once where it stands.
//!
//! Why this is asked on the checked tree: whether `-x` or `x + y` runs `valueOf` depends on the
//! operand types, and whether a member read runs a getter or observes host state depends on the
//! declarations the checker resolved. A syntax-only list cannot tell those apart.
use super::code_free::{self, ProjectCode};
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;
use oxc_ast::ast::{
    BinaryOperator as OxcBinaryOperator, Expression as OxcExpression,
    LogicalOperator as OxcLogicalOperator, UnaryOperator as OxcUnaryOperator,
};
use oxc_span::GetSpan;
use tsrs_ast::{Kind, Node};
use tsrs_core::P;

/// How an operand may be evaluated by a consumer that needs its value more than once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandEvaluation {
    /// Evaluating it again with no write between answers the same value and runs no code.
    Repeatable,
    /// Its value must be evaluated once where it stands, before it is read again.
    SingleEvaluation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OperandOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Exponent,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
    ShiftRightUnsigned,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    LooseEqual,
    LooseNotEqual,
    StrictEqual,
    StrictNotEqual,
    And,
    Or,
    Coalesce,
    LogicalNot,
    BitNot,
    UnaryPlus,
    UnaryMinus,
    Typeof,
    Void,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OperandConstant {
    Number(u64),
    Text(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OperandForm {
    /// A name, `this` or primitive literal. A value-preserving normalization rewrite may replace
    /// a constant name with its literal at the same span.
    Value,
    EnumMember(OperandConstant),
    Unary(OperandOperator),
    Binary(OperandOperator),
    Conditional,
    Template,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OperandNode {
    span: SourceSpan,
    form: OperandForm,
    children: Vec<OperandNode>,
}

/// The checked shape of a repeatable expression, verified against the current Oxc node before a
/// consumer repeats it. Why the whole expression and not just its span: normalization rewrites
/// can keep a span while turning a name into a cell read, a member into a call or `this` into a
/// construction. Evaluating a single-evaluation operand once stays valid across such a rewrite,
/// but repeating it could repeat the new code.
#[derive(Clone, Debug, PartialEq, Eq)]
struct OperandFingerprint {
    root: OperandNode,
}

impl OperandFingerprint {
    fn matches(&self, expression: &OxcExpression<'_>) -> bool {
        Self::node_matches(&self.root, expression)
    }

    fn node_matches(node: &OperandNode, expression: &OxcExpression<'_>) -> bool {
        let expression = expression.get_inner_expression();
        let span = expression.span();
        if node.span
            != (SourceSpan {
                start: span.start,
                end: span.end,
            })
        {
            return false;
        }
        let children = &node.children;
        match (&node.form, expression) {
            (
                OperandForm::Value,
                OxcExpression::NumericLiteral(_)
                | OxcExpression::StringLiteral(_)
                | OxcExpression::BooleanLiteral(_)
                | OxcExpression::NullLiteral(_)
                | OxcExpression::BigIntLiteral(_)
                | OxcExpression::Identifier(_)
                | OxcExpression::ThisExpression(_),
            ) => children.is_empty(),
            (OperandForm::Value, OxcExpression::TemplateLiteral(template))
                if template.expressions.is_empty() =>
            {
                children.is_empty()
            }
            (OperandForm::EnumMember(_), OxcExpression::StaticMemberExpression(member))
                if !member.optional =>
            {
                children.len() == 1 && Self::node_matches(&children[0], &member.object)
            }
            (OperandForm::EnumMember(constant), expression) => {
                Self::constant_matches(constant, expression)
            }
            (OperandForm::Unary(expected), OxcExpression::UnaryExpression(unary))
                if oxc_unary_operator(unary.operator) == Some(*expected) =>
            {
                children.len() == 1 && Self::node_matches(&children[0], &unary.argument)
            }
            (OperandForm::Binary(expected), OxcExpression::BinaryExpression(binary))
                if oxc_binary_operator(binary.operator) == Some(*expected) =>
            {
                children.len() == 2
                    && Self::node_matches(&children[0], &binary.left)
                    && Self::node_matches(&children[1], &binary.right)
            }
            (OperandForm::Binary(expected), OxcExpression::LogicalExpression(logical))
                if oxc_logical_operator(logical.operator) == Some(*expected) =>
            {
                children.len() == 2
                    && Self::node_matches(&children[0], &logical.left)
                    && Self::node_matches(&children[1], &logical.right)
            }
            (OperandForm::Conditional, OxcExpression::ConditionalExpression(conditional)) => {
                children.len() == 3
                    && Self::node_matches(&children[0], &conditional.test)
                    && Self::node_matches(&children[1], &conditional.consequent)
                    && Self::node_matches(&children[2], &conditional.alternate)
            }
            (OperandForm::Template, OxcExpression::TemplateLiteral(template)) => {
                children.len() == template.expressions.len()
                    && children
                        .iter()
                        .zip(&template.expressions)
                        .all(|(node, expression)| Self::node_matches(node, expression))
            }
            _ => false,
        }
    }

    fn constant_matches(constant: &OperandConstant, expression: &OxcExpression<'_>) -> bool {
        match (constant, expression) {
            (OperandConstant::Number(expected), OxcExpression::NumericLiteral(literal)) => {
                literal.value.to_bits() == *expected
            }
            (OperandConstant::Number(expected), OxcExpression::UnaryExpression(unary))
                if unary.operator == OxcUnaryOperator::UnaryNegation =>
            {
                match unary.argument.get_inner_expression() {
                    OxcExpression::NumericLiteral(literal) => {
                        (-literal.value).to_bits() == *expected
                    }
                    _ => false,
                }
            }
            (OperandConstant::Text(expected), OxcExpression::StringLiteral(literal)) => {
                literal.value.as_str() == Some(expected.as_str())
            }
            _ => false,
        }
    }
}

/// The checked evaluation of one operand occurrence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperandEffect {
    evaluation: OperandEvaluation,
    fingerprint: Option<OperandFingerprint>,
}

impl OperandEffect {
    /// Whether repeating this occurrence must be done from a saved value.
    pub fn is_single_evaluation(&self) -> bool {
        self.evaluation == OperandEvaluation::SingleEvaluation
    }

    /// Whether the current expression is still the checked repeatable expression.
    fn is_repeatable(&self, expression: &OxcExpression<'_>) -> bool {
        self.evaluation == OperandEvaluation::Repeatable
            && self
                .fingerprint
                .as_ref()
                .is_some_and(|fingerprint| fingerprint.matches(expression))
    }
}

/// Classify evaluating a checked operand at its source point.
pub fn classify(
    checker: &mut Checker,
    code: &ProjectCode,
    node: P<Node>,
    source: &str,
    array_targets: arrays::Targets,
    library: &host_registry::LibraryDeclarations,
) -> OperandEffect {
    if code.runs_none(checker, node, array_targets, library)
        && let Some(fingerprint) = repeatable_fingerprint(checker, node, source)
    {
        return OperandEffect {
            evaluation: OperandEvaluation::Repeatable,
            fingerprint: Some(fingerprint),
        };
    }
    OperandEffect {
        evaluation: OperandEvaluation::SingleEvaluation,
        fingerprint: None,
    }
}

/// Whether evaluating `node` again answers the same value without running code. The checked
/// effect proof already excludes calls, getters, conversions that can run project code, and
/// writes; this walk also excludes reads that can vary without a write (host or member reads),
/// allocations with fresh identity, and conversions of non-primitive operands.
fn repeatable_fingerprint(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
) -> Option<OperandFingerprint> {
    Some(OperandFingerprint {
        root: repeatable_node(checker, node, source)?,
    })
}

fn repeatable_node(checker: &mut Checker, node: P<Node>, source: &str) -> Option<OperandNode> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    let span = tsrs_source_span(source, node)?;
    match node.kind() {
        Kind::NumericLiteral
        | Kind::BigIntLiteral
        | Kind::StringLiteral
        | Kind::NoSubstitutionTemplateLiteral
        | Kind::TrueKeyword
        | Kind::FalseKeyword
        | Kind::NullKeyword
        | Kind::Identifier
        | Kind::ThisKeyword => Some(OperandNode {
            span,
            form: OperandForm::Value,
            children: Vec::new(),
        }),
        Kind::TypeOfExpression | Kind::VoidExpression => {
            let operator = if node.kind() == Kind::TypeOfExpression {
                OperandOperator::Typeof
            } else {
                OperandOperator::Void
            };
            Some(OperandNode {
                span,
                form: OperandForm::Unary(operator),
                children: vec![repeatable_node(checker, node.expression()?, source)?],
            })
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            let operator = tsrs_unary_operator(unary.operator)?;
            if matches!(
                unary.operator,
                Kind::PlusToken | Kind::MinusToken | Kind::TildeToken
            ) && !code_free::is_primitive(checker, unary.operand)
            {
                return None;
            }
            Some(OperandNode {
                span,
                form: OperandForm::Unary(operator),
                children: vec![repeatable_node(checker, unary.operand, source)?],
            })
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let operator = tsrs_binary_operator(binary.operator_token().kind())?;
            let left = binary.left();
            let right = binary.right();
            if binary_needs_primitive(operator)
                && !(code_free::is_primitive(checker, left)
                    && code_free::is_primitive(checker, right))
            {
                return None;
            }
            Some(OperandNode {
                span,
                form: OperandForm::Binary(operator),
                children: vec![
                    repeatable_node(checker, left, source)?,
                    repeatable_node(checker, right, source)?,
                ],
            })
        }
        Kind::ConditionalExpression => {
            let conditional = node.as_conditional_expression();
            Some(OperandNode {
                span,
                form: OperandForm::Conditional,
                children: vec![
                    repeatable_node(checker, conditional.condition(), source)?,
                    repeatable_node(checker, conditional.when_true(), source)?,
                    repeatable_node(checker, conditional.when_false(), source)?,
                ],
            })
        }
        Kind::TemplateExpression => {
            let template = node.as_template_expression();
            let mut children = Vec::new();
            for template_span in template.template_spans().nodes() {
                let value = template_span.expression()?;
                if !code_free::is_primitive(checker, value) {
                    return None;
                }
                children.push(repeatable_node(checker, value, source)?);
            }
            Some(OperandNode {
                span,
                form: OperandForm::Template,
                children,
            })
        }
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            if access.question_dot_token().is_some() {
                return None;
            }
            let constant = enum_member_constant(checker, node)?;
            Some(OperandNode {
                span,
                form: OperandForm::EnumMember(constant),
                children: vec![repeatable_node(checker, access.expression(), source)?],
            })
        }
        // A member or element read may run a getter or observe host state; an allocation has a
        // fresh identity; any other construct has its own effects. Each is evaluated once if its
        // checked carrier can be saved, and otherwise refused.
        _ => None,
    }
}

pub fn tsrs_source_span(source: &str, node: P<Node>) -> Option<SourceSpan> {
    Some(SourceSpan {
        start: tsrs_scanner::skip_trivia(source, node.global_pos()?),
        end: node.global_end()?,
    })
}

fn canonical_expression_span(expression: &OxcExpression<'_>) -> SourceSpan {
    let span = expression.get_inner_expression().span();
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

fn tsrs_unary_operator(operator: Kind) -> Option<OperandOperator> {
    match operator {
        Kind::ExclamationToken => Some(OperandOperator::LogicalNot),
        Kind::TildeToken => Some(OperandOperator::BitNot),
        Kind::PlusToken => Some(OperandOperator::UnaryPlus),
        Kind::MinusToken => Some(OperandOperator::UnaryMinus),
        _ => None,
    }
}

fn oxc_unary_operator(operator: OxcUnaryOperator) -> Option<OperandOperator> {
    match operator {
        OxcUnaryOperator::LogicalNot => Some(OperandOperator::LogicalNot),
        OxcUnaryOperator::BitwiseNot => Some(OperandOperator::BitNot),
        OxcUnaryOperator::UnaryPlus => Some(OperandOperator::UnaryPlus),
        OxcUnaryOperator::UnaryNegation => Some(OperandOperator::UnaryMinus),
        OxcUnaryOperator::Typeof => Some(OperandOperator::Typeof),
        OxcUnaryOperator::Void => Some(OperandOperator::Void),
        OxcUnaryOperator::Delete => None,
    }
}

/// The ordering of two evaluated operands, using the same token mapping
/// as the source operand proof.
pub(super) fn ordering(operator: Kind) -> Option<typeudon_hir::BinaryOperator> {
    use typeudon_hir::BinaryOperator as Op;
    Some(match tsrs_binary_operator(operator)? {
        OperandOperator::Less => Op::LessThan,
        OperandOperator::LessEqual => Op::LessEqualThan,
        OperandOperator::Greater => Op::GreaterThan,
        OperandOperator::GreaterEqual => Op::GreaterEqualThan,
        _ => return None,
    })
}

fn tsrs_binary_operator(operator: Kind) -> Option<OperandOperator> {
    match operator {
        Kind::PlusToken => Some(OperandOperator::Add),
        Kind::MinusToken => Some(OperandOperator::Subtract),
        Kind::AsteriskToken => Some(OperandOperator::Multiply),
        Kind::SlashToken => Some(OperandOperator::Divide),
        Kind::PercentToken => Some(OperandOperator::Remainder),
        Kind::AsteriskAsteriskToken => Some(OperandOperator::Exponent),
        Kind::AmpersandToken => Some(OperandOperator::BitAnd),
        Kind::BarToken => Some(OperandOperator::BitOr),
        Kind::CaretToken => Some(OperandOperator::BitXor),
        Kind::LessThanLessThanToken => Some(OperandOperator::ShiftLeft),
        Kind::GreaterThanGreaterThanToken => Some(OperandOperator::ShiftRight),
        Kind::GreaterThanGreaterThanGreaterThanToken => Some(OperandOperator::ShiftRightUnsigned),
        Kind::LessThanToken => Some(OperandOperator::Less),
        Kind::LessThanEqualsToken => Some(OperandOperator::LessEqual),
        Kind::GreaterThanToken => Some(OperandOperator::Greater),
        Kind::GreaterThanEqualsToken => Some(OperandOperator::GreaterEqual),
        Kind::EqualsEqualsToken => Some(OperandOperator::LooseEqual),
        Kind::ExclamationEqualsToken => Some(OperandOperator::LooseNotEqual),
        Kind::EqualsEqualsEqualsToken => Some(OperandOperator::StrictEqual),
        Kind::ExclamationEqualsEqualsToken => Some(OperandOperator::StrictNotEqual),
        Kind::AmpersandAmpersandToken => Some(OperandOperator::And),
        Kind::BarBarToken => Some(OperandOperator::Or),
        Kind::QuestionQuestionToken => Some(OperandOperator::Coalesce),
        _ => None,
    }
}

fn oxc_binary_operator(operator: OxcBinaryOperator) -> Option<OperandOperator> {
    match operator {
        OxcBinaryOperator::Addition => Some(OperandOperator::Add),
        OxcBinaryOperator::Subtraction => Some(OperandOperator::Subtract),
        OxcBinaryOperator::Multiplication => Some(OperandOperator::Multiply),
        OxcBinaryOperator::Division => Some(OperandOperator::Divide),
        OxcBinaryOperator::Remainder => Some(OperandOperator::Remainder),
        OxcBinaryOperator::Exponential => Some(OperandOperator::Exponent),
        OxcBinaryOperator::BitwiseAnd => Some(OperandOperator::BitAnd),
        OxcBinaryOperator::BitwiseOR => Some(OperandOperator::BitOr),
        OxcBinaryOperator::BitwiseXOR => Some(OperandOperator::BitXor),
        OxcBinaryOperator::ShiftLeft => Some(OperandOperator::ShiftLeft),
        OxcBinaryOperator::ShiftRight => Some(OperandOperator::ShiftRight),
        OxcBinaryOperator::ShiftRightZeroFill => Some(OperandOperator::ShiftRightUnsigned),
        OxcBinaryOperator::LessThan => Some(OperandOperator::Less),
        OxcBinaryOperator::LessEqualThan => Some(OperandOperator::LessEqual),
        OxcBinaryOperator::GreaterThan => Some(OperandOperator::Greater),
        OxcBinaryOperator::GreaterEqualThan => Some(OperandOperator::GreaterEqual),
        OxcBinaryOperator::Equality => Some(OperandOperator::LooseEqual),
        OxcBinaryOperator::Inequality => Some(OperandOperator::LooseNotEqual),
        OxcBinaryOperator::StrictEquality => Some(OperandOperator::StrictEqual),
        OxcBinaryOperator::StrictInequality => Some(OperandOperator::StrictNotEqual),
        OxcBinaryOperator::In | OxcBinaryOperator::Instanceof => None,
    }
}

fn oxc_logical_operator(operator: OxcLogicalOperator) -> Option<OperandOperator> {
    match operator {
        OxcLogicalOperator::And => Some(OperandOperator::And),
        OxcLogicalOperator::Or => Some(OperandOperator::Or),
        OxcLogicalOperator::Coalesce => Some(OperandOperator::Coalesce),
    }
}

fn binary_needs_primitive(operator: OperandOperator) -> bool {
    !matches!(
        operator,
        OperandOperator::And
            | OperandOperator::Or
            | OperandOperator::Coalesce
            | OperandOperator::StrictEqual
            | OperandOperator::StrictNotEqual
    )
}

fn enum_member_constant(checker: &mut Checker, node: P<Node>) -> Option<OperandConstant> {
    let name = node.as_property_access_expression().name();
    let symbol = checker.get_symbol_at_location_exported(name)?;
    let declarations = symbol.declarations();
    let [declaration] = declarations else {
        return None;
    };
    let declaration = *declaration;
    if declaration.kind() != Kind::EnumMember {
        return None;
    }
    match checker.get_constant_value(declaration)? {
        tsrs_checker::LiteralValue::Number(value) => {
            Some(OperandConstant::Number(value.0.to_bits()))
        }
        tsrs_checker::LiteralValue::String(text) => Some(OperandConstant::Text(text.to_owned())),
        _ => None,
    }
}

impl CheckedSource {
    /// Whether the checked occurrence at `expression` must be evaluated once at its source point.
    pub fn operand_needs_single_evaluation(&self, expression: &OxcExpression<'_>) -> bool {
        let span = canonical_expression_span(expression);
        self.erased
            .operand_effects
            .get(&span)
            .is_some_and(OperandEffect::is_single_evaluation)
    }

    /// Whether the current expression can be read again for the same value: a plain binding read
    /// runs no code, and a checked repeatable occurrence must still match its checked shape.
    pub fn operand_is_repeatable(&self, expression: &OxcExpression<'_>) -> bool {
        let expression = expression.get_inner_expression();
        if matches!(expression, OxcExpression::Identifier(_)) {
            return true;
        }
        let span = canonical_expression_span(expression);
        self.erased
            .operand_effects
            .get(&span)
            .is_some_and(|effect| effect.is_repeatable(expression))
    }
}
