use crate::hir::{BinaryOperator, ScalarKind, UnaryOperator};
use anyhow::Result;

pub fn binary_signature(
    operator: BinaryOperator,
    left: ScalarKind,
    right: ScalarKind,
) -> Result<(String, ScalarKind)> {
    use BinaryOperator as Op;
    use ScalarKind as Kind;
    if !(left == right) {
        return Err(crate::refusals::reject(
            crate::refusals::RuleId::MixedScalarCoercionsAreUnsupported,
            format_args!("mixed scalar coercions are unsupported"),
        ));
    };
    crate::numeric_contract::require_scalar_signature_carrier(left)?;
    let (method, output) = match (operator, left) {
        (Op::Equality | Op::StrictEquality, _) => ("op_Equality", Kind::Boolean),
        (Op::Inequality | Op::StrictInequality, _) => ("op_Inequality", Kind::Boolean),
        (Op::Addition, Kind::String) => ("Concat", Kind::String),
        (Op::Addition, Kind::Number | Kind::UdonLong) => ("op_Addition", left),
        (Op::Subtraction, Kind::Number | Kind::UdonLong) => ("op_Subtraction", left),
        (Op::Multiplication, Kind::Number | Kind::UdonLong) => ("op_Multiplication", left),
        (Op::Division, Kind::Number | Kind::UdonLong) => ("op_Division", left),
        // Udon does not expose SystemInt64.op_Remainder, so UdonLong `%` stays rejected.
        (Op::Remainder, Kind::Number) => ("op_Remainder", left),
        (Op::BitwiseAnd, Kind::UdonLong) => ("op_LogicalAnd", left),
        (Op::BitwiseOR, Kind::UdonLong) => ("op_LogicalOr", left),
        (Op::BitwiseXor, Kind::UdonLong) => ("op_LogicalXor", left),
        (Op::LessThan, Kind::Number | Kind::UdonLong) => ("op_LessThan", Kind::Boolean),
        (Op::LessEqualThan, Kind::Number | Kind::UdonLong) => ("op_LessThanOrEqual", Kind::Boolean),
        (Op::GreaterThan, Kind::Number | Kind::UdonLong) => ("op_GreaterThan", Kind::Boolean),
        (Op::GreaterEqualThan, Kind::Number | Kind::UdonLong) => {
            ("op_GreaterThanOrEqual", Kind::Boolean)
        }
        _ => {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::UnsupportedScalarBinaryOperatorOrOperandKind,
                format_args!("unsupported scalar binary operator or operand kind"),
            ));
        }
    };
    let input = left.udon_type();
    Ok((
        typeudon_externs::signature(input, method, &[input, input], output.udon_type()),
        output,
    ))
}

pub fn unary_signature(operator: UnaryOperator, kind: ScalarKind) -> Result<Option<String>> {
    let method = match (operator, kind) {
        (UnaryOperator::UnaryPlus, ScalarKind::Number) => return Ok(None),
        (UnaryOperator::UnaryNegation, ScalarKind::Number | ScalarKind::UdonInt) => "op_UnaryMinus",
        (UnaryOperator::LogicalNot, ScalarKind::Boolean) => "op_UnaryNegation",
        // The expression lowering reduces `+` and `-` to a Number operand (a UdonInt for `-`) and
        // reads `!` of a Boolean, and handles `~`, `typeof` and `void` before it asks.
        _ => unreachable!("no other unary operator reaches a scalar signature"),
    };
    let ty = kind.udon_type();
    Ok(Some(typeudon_externs::signature(ty, method, &[ty], ty)))
}
