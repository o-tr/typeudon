//! Validate contextual branded integer literals without leaking checker handles.
use super::initialized::initialized_before;
use super::registration::SymbolAt;
use super::types::is_int_literal_union;
use super::*;
use crate::files::GlobalPosition as _;
use crate::site::{Expr, Site};
use crate::wrappers;
pub(super) use typeudon_semantics::constant::numeric_literal_value;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ZeroKind {
    Number,
    BigInt,
}

/// Pure zero expressions whose evaluation can be omitted. A literal's value comes from the
/// checker; a literal *type* on some other expression proves neither its value nor its effects.
pub(super) fn positive_zero(checker: &mut Checker, expression: P<Node>) -> Option<ZeroKind> {
    let expression = wrappers::skip_outer_expressions(expression, wrappers::ANY);
    let literal = if expression.kind() == Kind::Identifier {
        let declaration = checker.symbol_at(expression)?.value_declaration()?;
        if declaration.kind() != Kind::VariableDeclaration
            || declaration.name()?.kind() != Kind::Identifier
        {
            return None;
        }
        if !declaration
            .parent()
            .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const))
            || !initialized_before(declaration, expression)
        {
            return None;
        }
        wrappers::skip_outer_expressions(declaration.initializer()?, wrappers::ANY)
    } else {
        expression
    };
    let flag = if literal.kind() == Kind::NumericLiteral {
        TypeFlags::NumberLiteral
    } else if signed_bigint_literal(literal).is_some() {
        // The checker also gives a direct negated BigInt literal its mathematical value.
        // BigInt has no negative zero. Keep Number unary minus excluded: the checker may
        // collapse -0 to type 0, but a Number array can observe its sign.
        TypeFlags::BigIntLiteral
    } else {
        return None;
    };
    let ty = crate::check::element_types::type_at(checker, literal);
    if !ty.flags().intersects(flag) {
        return None;
    }
    match ty.as_literal_type().value()? {
        LiteralValue::Number(value) if value.0.to_bits() == 0 => Some(ZeroKind::Number),
        LiteralValue::BigInt(value)
            if !value.negative && value.sign() == tsrs_core::jsnum::BigIntSign::Zero =>
        {
            Some(ZeroKind::BigInt)
        }
        _ => None,
    }
}

/// Results of `contextual_int32` per operator node, so that nested expressions are visited once.
#[derive(Default)]
pub struct ContextualInt32Memo(HashMap<SourceSpan, bool>);

// Context follows actual Int32-producing expressions, never an enclosing cast.
pub fn contextual_int32(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, i32>,
    memo: &mut ContextualInt32Memo,
) -> Result<bool> {
    if udon_int.is_none() {
        return Ok(false);
    }
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    // Only operator and conditional nodes are memoized: a literal's result changes once a sibling records it.
    let key = match (node.kind(), node.global_pos(), node.global_end()) {
        (Kind::BinaryExpression | Kind::ConditionalExpression, Some(start), Some(end)) => {
            Some(SourceSpan { start, end })
        }
        _ => None,
    };
    if let Some(known) = key.and_then(|key| memo.0.get(&key)) {
        return Ok(*known);
    }
    let result = contextual_int32_uncached(checker, node, udon_int, source, literals, memo)?;
    if let Some(key) = key {
        memo.0.insert(key, result);
    }
    Ok(result)
}

fn contextual_int32_uncached(
    checker: &mut Checker,
    node: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, i32>,
    memo: &mut ContextualInt32Memo,
) -> Result<bool> {
    let recorded =
        Site::of_tsrs_expr(source, node).is_some_and(|site| literals.contains_key(&site));
    match node.kind() {
        Kind::BigIntLiteral => Ok(recorded),
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            if unary.operator == Kind::MinusToken && unary.operand.kind() == Kind::BigIntLiteral {
                return Ok(recorded);
            }
            if matches!(unary.operator, Kind::MinusToken | Kind::TildeToken) {
                contextual_int32(checker, unary.operand, udon_int, source, literals, memo)
            } else {
                Ok(false)
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let operator = binary.operator_token().kind();
            let produces_int = matches!(
                operator,
                Kind::PlusToken
                    | Kind::MinusToken
                    | Kind::AsteriskToken
                    | Kind::SlashToken
                    | Kind::PercentToken
                    | Kind::AmpersandToken
                    | Kind::BarToken
                    | Kind::CaretToken
                    | Kind::LessThanLessThanToken
                    | Kind::GreaterThanGreaterThanToken
            );
            let comparison = matches!(
                operator,
                Kind::LessThanToken
                    | Kind::LessThanEqualsToken
                    | Kind::GreaterThanToken
                    | Kind::GreaterThanEqualsToken
                    | Kind::EqualsEqualsEqualsToken
                    | Kind::ExclamationEqualsEqualsToken
            );
            if !produces_int && !comparison {
                return Ok(false);
            }
            let mut left =
                contextual_int32(checker, binary.left(), udon_int, source, literals, memo)?;
            let mut right =
                contextual_int32(checker, binary.right(), udon_int, source, literals, memo)?;
            if left && !right {
                let candidate = wrappers::skip_outer_expressions(binary.right(), wrappers::ANY);
                record_int_literal(candidate, source, literals)?;
                right = contextual_int32(checker, candidate, udon_int, source, literals, memo)?;
            }
            if right && !left {
                let candidate = wrappers::skip_outer_expressions(binary.left(), wrappers::ANY);
                record_int_literal(candidate, source, literals)?;
                left = contextual_int32(checker, candidate, udon_int, source, literals, memo)?;
            }
            Ok(produces_int && left && right)
        }
        Kind::ConditionalExpression => {
            let conditional = node.as_conditional_expression();
            let mut when_true = contextual_int32(
                checker,
                conditional.when_true(),
                udon_int,
                source,
                literals,
                memo,
            )?;
            let mut when_false = contextual_int32(
                checker,
                conditional.when_false(),
                udon_int,
                source,
                literals,
                memo,
            )?;
            if when_true && !when_false {
                let candidate =
                    wrappers::skip_outer_expressions(conditional.when_false(), wrappers::ANY);
                record_arm_literals(candidate, source, literals)?;
                when_false =
                    contextual_int32(checker, candidate, udon_int, source, literals, memo)?;
            }
            if when_false && !when_true {
                let candidate =
                    wrappers::skip_outer_expressions(conditional.when_true(), wrappers::ANY);
                record_arm_literals(candidate, source, literals)?;
                when_true = contextual_int32(checker, candidate, udon_int, source, literals, memo)?;
            }
            Ok(when_true && when_false)
        }
        Kind::Identifier
        | Kind::PropertyAccessExpression
        | Kind::ElementAccessExpression
        | Kind::CallExpression => {
            // Why not the type at the reference: the brand is an intersection, which no variable
            // declared with primitive types only holds, and the type walks the control flow back.
            if tuple_rows::is_primitive_reference(checker, node) {
                return Ok(false);
            }
            let ty = crate::check::element_types::type_at(checker, node);
            Ok(is_udon_int(ty, udon_int)
                || node.kind() == Kind::Identifier
                    && is_int_literal_union(ty, udon_int)
                    && holds_branded_integer(checker, node))
        }
        _ => Ok(false),
    }
}

/// A local declared without an annotation, whose union of `UdonInt` and literals is held as a
/// `UdonInt` (`types.rs` `stored_type`, `Position::Local`). Why not any name of that type: an annotated one keeps the carrier of
/// its initializer, which is a bigint.
fn holds_branded_integer(checker: &mut Checker, name: P<Node>) -> bool {
    checker
        .get_symbol_at_location_exported(name)
        .and_then(|symbol| symbol.value_declaration())
        .is_some_and(|declaration| {
            declaration.kind() == Kind::VariableDeclaration && declaration.type_node().is_none()
        })
}

/// The literals of a conditional arm that is itself a conditional of literals (`a ? 0n : 1n`).
fn record_arm_literals(
    arm: P<Node>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, i32>,
) -> Result<()> {
    if arm.kind() == Kind::ConditionalExpression {
        let nested = arm.as_conditional_expression();
        record_arm_literals(
            wrappers::skip_outer_expressions(nested.when_true(), wrappers::ANY),
            source,
            literals,
        )?;
        return record_arm_literals(
            wrappers::skip_outer_expressions(nested.when_false(), wrappers::ANY),
            source,
            literals,
        );
    }
    record_int_literal(arm, source, literals)
}

pub fn record_int_literal(
    node: P<Node>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, i32>,
) -> Result<()> {
    record_integer_literal(
        node,
        source,
        literals,
        "UdonInt literal exceeds Int32 range",
    )
}

/// A bare BigInt literal or its direct negation, with no intervening evaluation.
/// Callers peel their already-established outer wrappers before using this shape.
fn signed_bigint_literal(node: P<Node>) -> Option<(bool, P<Node>)> {
    let (negative, literal) = if node.kind() == Kind::PrefixUnaryExpression {
        let unary = node.as_prefix_unary_expression();
        if unary.operator != Kind::MinusToken {
            return None;
        }
        (true, unary.operand)
    } else {
        (false, node)
    };
    (literal.kind() == Kind::BigIntLiteral).then_some((negative, literal))
}

pub fn record_integer_literal<T: TryFrom<i128>>(
    mut node: P<Node>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, T>,
    range_error: &str,
) -> Result<()> {
    node = wrappers::skip_outer_expressions(node, wrappers::PARENTHESES);
    let Some((negative, literal)) = signed_bigint_literal(node) else {
        return Ok(());
    };
    let text = literal.text().replace('_', "");
    let text = text.strip_suffix('n').unwrap_or(&text);
    let (radix, digits) = if text.starts_with("0x") || text.starts_with("0X") {
        (16, &text[2..])
    } else if text.starts_with("0b") || text.starts_with("0B") {
        (2, &text[2..])
    } else if text.starts_with("0o") || text.starts_with("0O") {
        (8, &text[2..])
    } else {
        (10, text)
    };
    let magnitude = i128::from_str_radix(digits, radix)
        .map_err(|_| typeudon_hir::Unsupported::reject(range_error.to_string()))?;
    let value = T::try_from(if negative { -magnitude } else { magnitude })
        .map_err(|_| typeudon_hir::Unsupported::reject(range_error.to_string()))?;
    if let Some(site) = Site::of_tsrs_expr(source, node) {
        literals.insert(site, value);
    }
    Ok(())
}

// Unary minus must not turn JS negative zero into a native zero literal.
pub fn record_byte_literal(
    mut node: P<Node>,
    source: &str,
    literals: &mut HashMap<Site<Expr>, u8>,
) -> Result<()> {
    node = wrappers::skip_outer_expressions(node, wrappers::PARENTHESES);
    if node.kind() == Kind::PrefixUnaryExpression
        && node.as_prefix_unary_expression().operator == Kind::MinusToken
    {
        // No byte is negative, and the range is what the author has to fix, so a negated literal is
        // named as the wider integers name it. `-0` is not a range error and is not recorded: a
        // negative zero must not become a native zero.
        let mut operand = node.as_prefix_unary_expression().operand;
        operand = wrappers::skip_outer_expressions(operand, wrappers::PARENTHESES);
        if operand.kind() == Kind::NumericLiteral {
            typeudon_hir::ensure_supported!(
                numeric_literal_value(&operand.text().replace('_', "")) == 0.0,
                "UdonByte literal exceeds Byte range"
            );
        }
        return Ok(());
    }
    if node.kind() != Kind::NumericLiteral {
        return Ok(());
    }
    let value = numeric_literal_value(&node.text().replace('_', ""));
    typeudon_hir::ensure_supported!(
        value.is_finite() && value.fract() == 0.0 && (0.0..=255.0).contains(&value),
        "UdonByte literal exceeds Byte range"
    );
    if let Some(site) = Site::of_tsrs_expr(source, node) {
        literals.insert(site, value as u8);
    }
    Ok(())
}

/// The literal an entry of a constant table holds: a number (possibly negated), a string or a
/// boolean. Anything else, such as a BigInt or an expression, is not a table entry to fold.
pub fn const_table_entry(node: P<Node>) -> Option<crate::check::ConstTableEntry> {
    literal_entry(node, wrappers::ANY)
}

/// A narrowed literal type can outlive a write, and a nested assertion can
/// change the carrier. Only parentheses preserve both facts unconditionally.
pub(crate) fn signed_int32_literal(node: P<Node>) -> Option<i32> {
    use typeudon_hir::literals::{NegativeZero, int32_value};
    let ConstTableEntry::Number(value) = literal_entry(node, wrappers::PARENTHESES)? else {
        return None;
    };
    int32_value(value, NegativeZero::Refused)
}

fn literal_entry(node: P<Node>, kinds: tsrs_ast::OuterExpressionKinds) -> Option<ConstTableEntry> {
    use crate::check::ConstTableEntry;
    // The reader of a numeric literal gives infinity for a prefixed literal wider than 64 bits,
    // which Node reads as a finite number, so a non-finite result is refused, not folded.
    let number = |node: P<Node>| {
        let value = numeric_literal_value(&node.text().replace('_', ""));
        value.is_finite().then_some(value)
    };
    let node = wrappers::skip_outer_expressions(node, kinds);
    match node.kind() {
        Kind::NumericLiteral => number(node).map(ConstTableEntry::Number),
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            let operand = wrappers::skip_outer_expressions(unary.operand, kinds);
            (unary.operator == Kind::MinusToken && operand.kind() == Kind::NumericLiteral)
                .then(|| number(operand))
                .flatten()
                .map(|value| ConstTableEntry::Number(-value))
        }
        Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral => {
            Some(ConstTableEntry::String(node.text().to_owned()))
        }
        Kind::TrueKeyword => Some(ConstTableEntry::Boolean(true)),
        Kind::FalseKeyword => Some(ConstTableEntry::Boolean(false)),
        _ => None,
    }
}
