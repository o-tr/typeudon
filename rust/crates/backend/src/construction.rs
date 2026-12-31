//! Typed refusal routing for object construction, constructor readiness and callable return shape.
//!
//! Why one module: these authored refusals read source-level construction and return contracts
//! that the emitter decides while lowering a body. Each variant names its explicit `RuleId`,
//! while checks of invariants already
//! established by lowering stay plain `ensure!`/`bail!` at their sites instead of becoming
//! authored refusals.
use super::*;
use crate::refusals::RuleId;

/// A source program the emitter refuses for object layout, constructor readiness/publication or
/// callable return shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConstructionRefusal {
    ObjectLayoutIsTooLarge,
    ConstructorNormalExitDoesNotEstablishEveryReadyField,
    ConstructorMethodPublicationRequiresTheConstructorBody,
    ConstructorMethodPublicationRequiresEveryFieldInitialized,
    ThisHasNoObjectToStandForItHere,
    ReadonlyFieldCannotBeWrittenAfterConstructorPublication,
    ReturnValueDoesNotMatchCallableReturnType,
}

impl ConstructionRefusal {
    fn rule(self) -> RuleId {
        use crate::refusals::RuleId;
        match self {
            Self::ObjectLayoutIsTooLarge => RuleId::ObjectLayoutIsTooLarge,
            Self::ConstructorNormalExitDoesNotEstablishEveryReadyField => {
                RuleId::ConstructorNormalExitDoesNotEstablishEveryReadyField
            }
            Self::ConstructorMethodPublicationRequiresTheConstructorBody => {
                RuleId::ConstructorMethodPublicationRequiresTheConstructorBody
            }
            Self::ConstructorMethodPublicationRequiresEveryFieldInitialized => {
                RuleId::ConstructorMethodPublicationRequiresEveryFieldInitialized
            }
            Self::ThisHasNoObjectToStandForItHere => RuleId::ThisHasNoObjectToStandForItHere,
            Self::ReadonlyFieldCannotBeWrittenAfterConstructorPublication => {
                RuleId::ReadonlyFieldCannotBeWrittenAfterConstructorPublication
            }
            Self::ReturnValueDoesNotMatchCallableReturnType => {
                RuleId::ReturnValueDoesNotMatchCallableReturnType
            }
        }
    }

    pub(super) fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}

/// The cells one project object descriptor holds: one shape header and a payload/tag pair per
/// field. Why here: an authored object whose cell count exceeds Int32 offsets is refused by the
/// same layout rule at every allocation site.
pub(super) fn object_layout_size(fields: usize) -> Result<i32> {
    fields
        .checked_mul(2)
        .and_then(|cells| cells.checked_add(1))
        .and_then(|cells| i32::try_from(cells).ok())
        .ok_or_else(|| ConstructionRefusal::ObjectLayoutIsTooLarge.error())
}
