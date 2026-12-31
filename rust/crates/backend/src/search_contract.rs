//! Typed contracts for element-search operands and the slice arity boundary.
//!
//! Why one module: array and list searches share the positional and needle-compatibility
//! decisions, and slice lowering consumes the same positional value domain. Their exact
//! diagnostics live here instead of in each lowering caller.
use super::*;
use crate::refusals::RuleId;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    SearchFromIndex,
    SearchNeedle,
    SliceArguments,
}

impl Refusal {
    fn rule(self) -> RuleId {
        match self {
            Self::SearchFromIndex => RuleId::ArraySearchFromIndexRequiresNumberOrUndefined,
            Self::SearchNeedle => RuleId::SearchRequiresCompatibleNeedle,
            Self::SliceArguments => RuleId::SliceSupportsAtMostTwoArguments,
        }
    }

    fn error(self) -> anyhow::Error {
        self.rule().error()
    }
}

/// The optional `fromIndex` of a search: omitted `undefined`, or a present Number-backed scalar.
pub(super) enum SearchPosition {
    Omitted,
    Present(ScalarValue),
}

pub(super) fn search_position(value: Value) -> Result<SearchPosition> {
    if value.ty == ValueType::UNDEFINED {
        return Ok(SearchPosition::Omitted);
    }
    let Some(number) = value
        .present()
        .plain_scalar()
        .filter(|number| !value.ty.null && number.kind.is_number_backed())
    else {
        return Err(Refusal::SearchFromIndex.error());
    };
    Ok(SearchPosition::Present(number))
}

/// The needle's scalar kind must be admitted by the receiver element kind's search domain.
pub(super) fn require_search_needle(element: ScalarKind, needle: ScalarKind) -> Result<()> {
    if element.accepts_search_needle(needle) {
        Ok(())
    } else {
        Err(Refusal::SearchNeedle.error())
    }
}

/// ECMAScript slice takes only start and end; the checked call form carries at most two
/// arguments past the receiver.
pub(super) fn require_slice_argument_count(count: usize) -> Result<()> {
    if count <= 2 {
        Ok(())
    } else {
        Err(Refusal::SliceArguments.error())
    }
}
