//! Typed refusal routing for present carrier receivers, Error receivers and Error operands.
//!
//! Why one module: these checks read a receiver or built-in operand whose required
//! representation is already established by the surrounding HIR. Keeping the subject table here
//! gives each check its explicit `RuleId`, and exact diagnostic text instead of a
//! local refusal string in the carrier or builtin lowering.
use super::*;
use crate::refusals::RuleId;

/// A carrier receiver that must be present (neither `null` nor `undefined`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PresentCarrier {
    Array,
    ExternalArray,
    UdonList,
    UdonArray,
    TypedArray,
}

impl PresentCarrier {
    fn refusal(self) -> Refusal {
        match self {
            Self::Array | Self::TypedArray => Refusal::ArrayReceiver,
            Self::ExternalArray => Refusal::ExternalArrayReceiver,
            Self::UdonList => Refusal::UdonListReceiver,
            Self::UdonArray => Refusal::UdonArrayReceiver,
        }
    }
    pub(super) fn require_present(self, ty: ValueType) -> Result<()> {
        if ty.nullable() {
            return Err(self.refusal().error());
        }
        Ok(())
    }
}

/// The Error receiver whose member read or field write requires a present `Error` builtin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ErrorReceiver;

impl ErrorReceiver {
    pub(super) fn is_present(ty: ValueType) -> bool {
        ty == ValueType::builtin(BuiltinKind::Error)
    }
    pub(super) fn require(ty: ValueType) -> Result<()> {
        if Self::is_present(ty) {
            Ok(())
        } else {
            Err(Refusal::ErrorReceiver.error())
        }
    }
}

/// A built-in Error operand whose value must fit its declared representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ErrorOperand {
    Message,
    FieldAssignment,
}

impl ErrorOperand {
    fn refusal(self) -> Refusal {
        match self {
            Self::Message => Refusal::ErrorMessage,
            Self::FieldAssignment => Refusal::ErrorFieldAssignment,
        }
    }
    /// `new Error(message)` accepts a String or undefined only.
    pub(super) fn require_message(ty: ValueType) -> Result<()> {
        let allowed = ValueType {
            undefined: true,
            ..ValueType::plain(ScalarKind::String)
        };
        if allowed.accepts(ty) {
            Ok(())
        } else {
            Err(Self::Message.refusal().error())
        }
    }
    /// An Error subclass field stores its declared scalar kind only.
    pub(super) fn require_field_kind(expected: ScalarKind, actual: ScalarKind) -> Result<()> {
        if expected == actual {
            Ok(())
        } else {
            Err(Self::FieldAssignment.refusal().error())
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    ArrayReceiver,
    ExternalArrayReceiver,
    UdonListReceiver,
    UdonArrayReceiver,
    ErrorReceiver,
    ErrorMessage,
    ErrorFieldAssignment,
}

impl Refusal {
    fn rule(self) -> RuleId {
        use crate::refusals::RuleId;
        match self {
            Self::ArrayReceiver => RuleId::ArrayReceiverMustBePresent,
            Self::ExternalArrayReceiver => RuleId::ExternalArrayReceiverMustBePresent,
            Self::UdonListReceiver => RuleId::UdonListReceiverMustBePresent,
            Self::UdonArrayReceiver => RuleId::UdonArrayReceiverMustBePresent,
            Self::ErrorReceiver => RuleId::ErrorPropertyRequiresAnActualPresentErrorReceiver,
            Self::ErrorMessage => RuleId::ErrorMessageRequiresActualStringOrUndefined,
            Self::ErrorFieldAssignment => RuleId::ErrorPropertyAssignmentRequiresItsDeclaredType,
        }
    }
    fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}
