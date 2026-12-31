//! The present receiver, selected token slot, and materialized projection contracts of a Map.
//! The token slot reads the carrier after the emitter has applied the shared widening/mixed
//! adaptation.
use super::*;
use crate::refusals::RuleId;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    Receiver,
    Key,
    Value,
    UndefinedValue,
    Projection(hir::MapProjectionFailure),
}

impl Refusal {
    fn rule(self) -> RuleId {
        match self {
            Self::Receiver => RuleId::MapOperationRequiresItsActualPresentContract,
            Self::Key => RuleId::MapKeyRequiresAnAuthenticatedPresentKey,
            Self::Value => RuleId::MapValueRequiresItsActualPresentStorageContract,
            Self::UndefinedValue => RuleId::AMapValueThatMayBeUndefined,
            Self::Projection(hir::MapProjectionFailure::OpaqueItem) => {
                RuleId::MapUnknownProjectionRequiresOpaqueRepresentation
            }
            Self::Projection(hir::MapProjectionFailure::NullableReference) => {
                RuleId::TheKeysOfAMapOrSet
            }
            Self::Projection(hir::MapProjectionFailure::UnrepresentableNesting) => {
                RuleId::MapArrayProjectionNestingUnrepresentable
            }
        }
    }
    fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}

/// The dictionary and ordered-key cells belong to the same actual present map contract. A declared
/// Map name alone is not the refined receiver carrier.
pub(super) fn require_receiver(kind: MapType, actual: ValueType) -> Result<()> {
    if actual == ValueType::map(kind) {
        Ok(())
    } else {
        Err(Refusal::Receiver.error())
    }
}

/// The exact token contract of a selected key or value, before boxing it as a data token. Unknown
/// values have a separate opaque packer; an unknown key has no authenticated token kind.
#[derive(Clone, Copy)]
pub(super) enum MapTokenSlot {
    Key(MapValueKind),
    Value(MapValueKind),
}
impl MapTokenSlot {
    pub(super) fn require_defined(self, nullable: bool, actual: ValueType) -> Result<()> {
        if !nullable || !actual.undefined {
            return Ok(());
        }
        Err(match self {
            Self::Key(_) => Refusal::Key,
            Self::Value(_) => Refusal::UndefinedValue,
        }
        .error())
    }
    pub(super) fn require_present(self, actual: ValueType) -> Result<()> {
        let (kind, accepts_unknown, refusal) = match self {
            Self::Key(kind) => (kind, false, Refusal::Key),
            Self::Value(kind) => (kind, true, Refusal::Value),
        };
        let fits = if kind == MapValueKind::Unknown {
            accepts_unknown
        } else {
            actual == kind.value_type()
        };
        if fits { Ok(()) } else { Err(refusal.error()) }
    }
}

/// A source array can supply a hole where its declared key kind is otherwise right. Keep the
/// existing validation verdict before the width-subtyping decision for an unrelated layout.
pub(super) fn require_key_narrowing(kind: MapValueKind, actual: ValueType) -> Result<()> {
    if actual.nullable() && actual.present() == kind.value_type() {
        Err(Refusal::Key.error())
    } else {
        Ok(())
    }
}

/// The HIR kind owns this decision, including the precise reason no projection exists.
pub(super) fn projected_element(
    kind: MapType,
    projection: MapProjection,
) -> Result<ArrayElementKind> {
    kind.projected_array_element(projection)
        .map_err(|failure| Refusal::Projection(failure).error())
}
