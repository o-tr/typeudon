//! Typed contracts for scalar numeric carriers, conversion operands and scalar values.
//!
//! Why one module: these refusals read the same scalar kind and payload facts that lowering
//! consumes for numeric operators, conversions, logging and external results. Keeping the
//! exact diagnostics and rule identities in one owner stops each emitter site from
//! carrying its own copy of the contract.
use super::*;
use crate::refusals::RuleId;
use typeudon_analysis::fault_contracts::Misfit;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    UdonULongOperands,
    UdonUIntOperands,
    UdonIntOperands,
    NumberConversionInput,
    NativeByteScalar,
    BigIntArithmeticOperands,
    BigIntInt64Operand,
    NumericOperands,
    RelativePositionNumberLength,
    DebugLogOperand,
    BehaviourUdonULong,
}

impl Refusal {
    fn rule(self) -> RuleId {
        match self {
            Self::UdonULongOperands => RuleId::UdonlongOperandsRequireUint64ShiftCounts,
            Self::UdonUIntOperands => RuleId::UdonuintOperandsRequireUint32ShiftCounts,
            Self::UdonIntOperands => RuleId::UdonintOperandsMustBothBePresentUdonint,
            Self::NumberConversionInput => {
                RuleId::NumberConversionRequiresUdonintUdonfloatOrAbsence
            }
            Self::NativeByteScalar => RuleId::NativeByteScalarRequiresExplicitPromotion,
            Self::BigIntArithmeticOperands => RuleId::BigintArithmeticRequiresBigintOperands,
            Self::BigIntInt64Operand => RuleId::BigintInt64OperandRequiresIntegerCarrier,
            Self::NumericOperands => RuleId::NumericOperatorsRequireNumber,
            Self::RelativePositionNumberLength => RuleId::RelativePositionRequiresNumberLength,
            Self::DebugLogOperand => RuleId::DebugLogRequiresScalarOrNullish,
            Self::BehaviourUdonULong => RuleId::BehaviourCallProducesNoUdonulong,
        }
    }

    fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}

/// The binary operand contract of one Udon integer carrier: a shift takes an Int32 count, and
/// every other operator takes both operands in the carrier's own kind.
pub(super) fn require_udon_binary_operands(
    kind: ScalarKind,
    operator: BinaryOperator,
    left: ScalarKind,
    right: ScalarKind,
) -> Result<()> {
    if left == kind && right == operators::udon_right_kind(kind, operator) {
        return Ok(());
    }
    Err(match kind {
        ScalarKind::UdonULong => Refusal::UdonULongOperands,
        ScalarKind::UdonUInt => Refusal::UdonUIntOperands,
        _ => Refusal::UdonIntOperands,
    }
    .error())
}

/// The conversion-only payload kinds `Number(value)` accepts beyond the shared
/// `ValueType::number_operand` path (ordinary Number, present Single and nullish).
/// That shared operand path preserves present identity, null to 0 and undefined to NaN;
/// this table keeps the nullable Single and branded/integer carriers with existing nullish handling.
pub(super) fn number_conversion_payload(ty: ValueType) -> Result<Option<ScalarKind>> {
    match ty.payload {
        None => Ok(None),
        Some(PayloadKind::Scalar(
            kind @ (ScalarKind::UdonInt
            | ScalarKind::Single
            | ScalarKind::BigInt
            | ScalarKind::UdonUInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonULong),
        )) => Ok(Some(kind)),
        Some(_) => Err(Refusal::NumberConversionInput.error()),
    }
}

/// A native Byte carrier is widened or converted before a scalar operation; it has no direct
/// extern operator of its own.
pub(super) fn require_scalar_signature_carrier(kind: ScalarKind) -> Result<()> {
    if kind == ScalarKind::UdonByte {
        Err(Refusal::NativeByteScalar.error())
    } else {
        Ok(())
    }
}

/// BigInt helper arithmetic accepts plain bigint text and the signed Int32 carrier; mixing a
/// wider or foreign native carrier has no common decimal helper representation.
pub(super) fn require_bigint_arithmetic_operands(operands: &[ScalarValue]) -> Result<()> {
    if operands
        .iter()
        .all(|operand| matches!(operand.kind, ScalarKind::BigInt | ScalarKind::UdonInt))
    {
        Ok(())
    } else {
        Err(Refusal::BigIntArithmeticOperands.error())
    }
}

/// The Int64 bigint carrier converts a Number or UdonInt and passes an existing UdonLong
/// through. Any other carrier reaching the direct conversion path has no exact integer
/// representation there.
pub(super) fn bigint_int64_operand_signature(kind: ScalarKind) -> Result<Option<&'static str>> {
    use typeudon_externs::KnownExtern;
    match kind {
        ScalarKind::Number => Ok(Some(KnownExtern::ConvertToInt64Double.signature())),
        ScalarKind::UdonInt => Ok(Some(KnownExtern::ToInt64.signature())),
        ScalarKind::UdonLong => Ok(None),
        _ => Err(Refusal::BigIntInt64Operand.error()),
    }
}

/// The operand plan of a numeric operator.
pub(super) fn require_number_operand(ty: ValueType) -> Result<typeudon_hir::NumberOperand> {
    ty.number_operand()
        .ok_or_else(|| Refusal::NumericOperands.error())
}

/// The second argument of the compiler-owned relative-position helper is the array length
/// Number.
pub(super) fn require_relative_position_length(kind: ScalarKind) -> Result<()> {
    if kind == ScalarKind::Number {
        Ok(())
    } else {
        Err(Refusal::RelativePositionNumberLength.error())
    }
}

/// A scalar operand that must not be nullable. The suffix keeps Node's exact diagnostic no
/// matter which absence arm the authored type names.
pub(super) fn require_non_null_scalar(ty: ValueType) -> Result<()> {
    if !ty.nullable() {
        return Ok(());
    }
    let absence = match (ty.null, ty.undefined) {
        (true, true) => " (possibly 'null' or 'undefined')",
        (true, false) => " (possibly 'null')",
        (false, true) => " (possibly 'undefined')",
        (false, false) => "",
    };
    let rule = RuleId::OperationRequiresNonNullScalar;
    Err(crate::refusals::reject(
        rule,
        format_args!("{}{absence}", rule.rule().text),
    ))
}

/// `Debug.Log` accepts a scalar, a primitive union, or a nullish-only value; references and
/// native carriers have no log representation.
pub(super) fn require_debug_log_operand(ty: ValueType) -> Result<()> {
    if ty.payload.is_none()
        || matches!(
            ty.payload,
            Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
        )
    {
        Ok(())
    } else {
        Err(Refusal::DebugLogOperand.error())
    }
}

/// The current cross-behaviour ABI has no wire conversion for an UInt64 program variable result.
pub(super) fn require_external_method_result(
    program_variable_read: bool,
    ty: ValueType,
) -> Result<()> {
    if program_variable_read && ty.payload == Some(PayloadKind::Scalar(ScalarKind::UdonULong)) {
        Err(Refusal::BehaviourUdonULong.error())
    } else {
        Ok(())
    }
}

/// The fault-contract table decides which call operands are representable. Both list operations
/// and numeric converters name that same mismatching operand in source spelling.
pub(super) fn fault_contract_misfit(call: &str, misfit: Misfit) -> anyhow::Error {
    crate::refusals::reject(
        RuleId::HostCallRequiresItsDeclaredOperands,
        format_args!("{call} {misfit}"),
    )
}
