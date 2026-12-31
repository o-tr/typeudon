//! The proof a lifted rejection handler owes for a member it reads of the reason.
use crate::*;

/// Issued by the lifting of an authored, typed rejection read and by nothing else, though the pass
/// is in a crate above and `from_target` is therefore public.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiftedErrorMember(ErrorProjection);

/// The members of an Error packet that a program can name. Name and message are in every
/// packet; a subclass property only in the packets of the constructions that store it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ErrorProjection {
    Message,
    Name,
    Field(u8, ScalarKind),
}

impl LiftedErrorMember {
    fn from_member(member: BuiltinMember) -> Option<Self> {
        Some(Self(match member {
            BuiltinMember::ErrorMessage => ErrorProjection::Message,
            BuiltinMember::ErrorName => ErrorProjection::Name,
            BuiltinMember::ErrorField(field, scalar) => ErrorProjection::Field(field, scalar),
            _ => return None,
        }))
    }

    pub fn from_target(target: &FieldTarget) -> Option<Self> {
        match target {
            FieldTarget::Builtin(member) => Self::from_member(*member),
            FieldTarget::MapSize(_)
            | FieldTarget::Behavior(_)
            | FieldTarget::Object { .. }
            | FieldTarget::ObjectPresence { .. }
            | FieldTarget::Native(_)
            | FieldTarget::ArrayLength
            | FieldTarget::StringLength => None,
        }
    }

    /// Restores the exact projection carried by this obligation, after the
    /// analysis has proved the receiver's rejection sources.
    pub fn member(self) -> BuiltinMember {
        match self.0 {
            ErrorProjection::Message => BuiltinMember::ErrorMessage,
            ErrorProjection::Name => BuiltinMember::ErrorName,
            ErrorProjection::Field(field, scalar) => BuiltinMember::ErrorField(field, scalar),
        }
    }

    /// The packet cell that only some constructions store, which every rejection must then hold.
    pub fn required_cell(self) -> Option<i32> {
        match self.0 {
            ErrorProjection::Field(field, _)
                if field != ERROR_NAME_FIELD && field != ERROR_MESSAGE_FIELD =>
            {
                Some(ERROR_FIELD_CELL_BASE + i32::from(field))
            }
            _ => None,
        }
    }
}
