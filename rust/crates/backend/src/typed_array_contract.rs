//! Typed contracts for typed-array capabilities, native-array lengths and System.Array carriers.
//!
//! Why one module: these decisions read the physical array carrier or its selected backing kind.
//! Their exact diagnostics and RuleIds belong with that carrier contract rather
//! than in each array lowering site.
use super::*;
use crate::refusals::RuleId;
use typeudon_hir::literals::{NegativeZero, int32_value};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    TypedArrayIndexLengthOnly,
    TypedArraySetSameClass,
    UdonArrayLength,
    SystemArrayNativeCarrier,
}

impl Refusal {
    fn rule(self) -> RuleId {
        match self {
            Self::TypedArrayIndexLengthOnly => {
                RuleId::Int32BackedUint16ArrayHasIndexingAndLengthOnly
            }
            Self::TypedArraySetSameClass => RuleId::TypedArraySetRequiresPresentSameClassSource,
            Self::UdonArrayLength => RuleId::UdonArrayLengthRequiresNonnegativeInt32Integer,
            Self::SystemArrayNativeCarrier => RuleId::SystemArrayRejectsInt64ByteNativeCarriers,
        }
    }

    fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}

/// Only indexing and length are lowered for the Int32-backed Uint16 carrier.
pub(super) fn require_typed_array_capability(kind: hir::TypedArrayKind) -> Result<()> {
    if kind == hir::TypedArrayKind::Uint16Wide {
        Err(Refusal::TypedArrayIndexLengthOnly.error())
    } else {
        Ok(())
    }
}

/// A checked `set` copies between the same present typed-array carrier class.
pub(super) fn require_same_typed_array_source(target: ValueType, source: ValueType) -> Result<()> {
    if target == source {
        Ok(())
    } else {
        Err(Refusal::TypedArraySetSameClass.error())
    }
}

/// The Int32 value of a known constant UdonArray length, or its nonnegative Int32 refusal.
pub(super) fn constant_udon_array_length(known: Option<f64>) -> Result<Option<i32>> {
    let Some(number) = known else {
        return Ok(None);
    };
    int32_value(number, NegativeZero::Zero)
        .filter(|length| *length >= 0)
        .map(Some)
        .ok_or_else(|| Refusal::UdonArrayLength.error())
}

/// System.Array's generic operations have no binding for the native Int64 and Byte carriers.
pub(super) fn require_system_array_native_carrier(ty: ValueType) -> Result<()> {
    if matches!(
        ty.payload,
        Some(PayloadKind::NativeArray(
            NativeArrayKind::Int64 | NativeArrayKind::Byte
        ))
    ) {
        Err(Refusal::SystemArrayNativeCarrier.error())
    } else {
        Ok(())
    }
}
