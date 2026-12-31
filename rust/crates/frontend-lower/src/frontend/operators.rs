use super::*;

pub(super) fn unary(v: oxc_syntax::operator::UnaryOperator) -> Result<h::UnaryOperator> {
    use oxc_syntax::operator::UnaryOperator as O;
    Ok(match v {
        O::UnaryPlus => h::UnaryOperator::UnaryPlus,
        O::UnaryNegation => h::UnaryOperator::UnaryNegation,
        O::LogicalNot => h::UnaryOperator::LogicalNot,
        O::BitwiseNot => h::UnaryOperator::BitwiseNot,
        O::Void => h::UnaryOperator::Void,
        O::Typeof => h::UnaryOperator::Typeof,
        _ => typeudon_hir::bail_unsupported!("unsupported unary operator `{}`", v.as_str()),
    })
}
pub(super) fn logical(v: oxc_syntax::operator::LogicalOperator) -> h::LogicalOperator {
    match v {
        oxc_syntax::operator::LogicalOperator::And => h::LogicalOperator::And,
        oxc_syntax::operator::LogicalOperator::Or => h::LogicalOperator::Or,
        oxc_syntax::operator::LogicalOperator::Coalesce => h::LogicalOperator::Coalesce,
    }
}
pub(super) fn binary(v: oxc_syntax::operator::BinaryOperator) -> Result<h::BinaryOperator> {
    use oxc_syntax::operator::BinaryOperator as O;
    Ok(match v {
        O::Addition => h::BinaryOperator::Addition,
        O::Subtraction => h::BinaryOperator::Subtraction,
        O::Multiplication => h::BinaryOperator::Multiplication,
        O::Division => h::BinaryOperator::Division,
        O::Remainder => h::BinaryOperator::Remainder,
        O::Exponential => h::BinaryOperator::Exponential,
        O::LessThan => h::BinaryOperator::LessThan,
        O::LessEqualThan => h::BinaryOperator::LessEqualThan,
        O::GreaterThan => h::BinaryOperator::GreaterThan,
        O::GreaterEqualThan => h::BinaryOperator::GreaterEqualThan,
        O::Equality => h::BinaryOperator::Equality,
        O::Inequality => h::BinaryOperator::Inequality,
        O::StrictEquality => h::BinaryOperator::StrictEquality,
        O::StrictInequality => h::BinaryOperator::StrictInequality,
        O::BitwiseAnd => h::BinaryOperator::BitwiseAnd,
        O::BitwiseOR => h::BinaryOperator::BitwiseOR,
        O::BitwiseXOR => h::BinaryOperator::BitwiseXor,
        O::ShiftLeft => h::BinaryOperator::ShiftLeft,
        O::ShiftRight => h::BinaryOperator::ShiftRight,
        O::ShiftRightZeroFill => h::BinaryOperator::ShiftRightZeroFill,
        O::In => typeudon_hir::bail_unsupported!(
            "unsupported binary operator `in`: the keys an object holds are not known at compile time, so only a test of an optional field and of the layouts of a union of records is supported"
        ),
        _ => typeudon_hir::bail_unsupported!("unsupported binary operator `{}`", v.as_str()),
    })
}
pub(super) fn assignment(
    v: oxc_syntax::operator::AssignmentOperator,
) -> Result<h::AssignmentOperator> {
    use oxc_syntax::operator::AssignmentOperator as O;
    Ok(match v {
        O::Assign => h::AssignmentOperator::Assign,
        O::Addition => h::AssignmentOperator::Addition,
        O::Subtraction => h::AssignmentOperator::Subtraction,
        O::Multiplication => h::AssignmentOperator::Multiplication,
        O::Division => h::AssignmentOperator::Division,
        O::Remainder => h::AssignmentOperator::Remainder,
        O::Exponential => h::AssignmentOperator::Exponential,
        O::BitwiseAnd => h::AssignmentOperator::BitwiseAnd,
        O::BitwiseOR => h::AssignmentOperator::BitwiseOR,
        O::BitwiseXOR => h::AssignmentOperator::BitwiseXor,
        O::ShiftLeft => h::AssignmentOperator::ShiftLeft,
        O::ShiftRight => h::AssignmentOperator::ShiftRight,
        O::ShiftRightZeroFill => h::AssignmentOperator::ShiftRightZeroFill,
        O::LogicalAnd => h::AssignmentOperator::LogicalAnd,
        O::LogicalOr => h::AssignmentOperator::LogicalOr,
        O::LogicalNullish => h::AssignmentOperator::LogicalNullish,
    })
}

/// The binary operator a compound assignment applies, for the operators that always evaluate
/// their right operand. Why not the logical ones: they skip the write.
pub(super) fn compound_operator(
    v: oxc_syntax::operator::AssignmentOperator,
) -> Result<oxc_syntax::operator::BinaryOperator> {
    use oxc_syntax::operator::{AssignmentOperator as A, BinaryOperator as B};
    Ok(match v {
        A::Addition => B::Addition,
        A::Subtraction => B::Subtraction,
        A::Multiplication => B::Multiplication,
        A::Division => B::Division,
        A::Remainder => B::Remainder,
        A::Exponential => B::Exponential,
        A::BitwiseAnd => B::BitwiseAnd,
        A::BitwiseOR => B::BitwiseOR,
        A::BitwiseXOR => B::BitwiseXOR,
        A::ShiftLeft => B::ShiftLeft,
        A::ShiftRight => B::ShiftRight,
        A::ShiftRightZeroFill => B::ShiftRightZeroFill,
        A::Assign | A::LogicalAnd | A::LogicalOr | A::LogicalNullish => {
            typeudon_hir::bail_unsupported!(
                "a logical compound assignment to `lastIndex` of a RegExp value is unsupported"
            )
        }
    })
}
