//! The actual value result of a position and the Number-update carrier contract. Invocation and
//! constructor lowering may return no value; a read or update consumes the actual refined carrier.
use super::*;
use crate::refusals::RuleId;

#[derive(Clone, Copy)]
pub(super) enum MissingValue {
    Call { never: bool },
    Construction,
}

impl MissingValue {
    fn rule(self) -> RuleId {
        match self {
            Self::Call { never: true } => RuleId::NeverCallCannotProduceValue,
            Self::Call { never: false } => RuleId::VoidCallCannotProduceValue,
            Self::Construction => RuleId::DiscardedConstructorCannotProduceValue,
        }
    }

    pub(super) fn require(self, value: Option<Value>) -> Result<Value> {
        value.ok_or_else(|| self.rule().error())
    }
}

/// The actual value read for the Number step; bigint and present mixed/brand steps are selected
/// by the existing update dispatch before asking this narrower contract.
pub(super) fn require_number_update(ty: ValueType) -> Result<()> {
    let refusal = if ty.nullable() && ty.present().is_branded_bigint() {
        RuleId::BrandedIntegerUpdateRequiresPresence
    } else if ty.present() == ValueType::plain(ScalarKind::UdonByte) {
        RuleId::UdonByteUpdateRequiresConversion
    } else if !ty.accepts(ValueType::plain(ScalarKind::Number)) {
        RuleId::NumberUpdateRequiresMutableStorage
    } else {
        return Ok(());
    };
    Err(refusal.error())
}
