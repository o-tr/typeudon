//! The ways a body analysed with symbolic arguments defers a proof to its callers, and the ledger
//! that records which proof and where.
//!
//! Why one place: the sites spelled the same `validating || unreachable` test and flag update by
//! hand, and the verdict recorder of the admission pass needs one point to hook the rule and the
//! function of each deferral. Why a ledger and not a flag: the caller of a body learns which proof
//! was deferred, not only that one was; whether the analysis of the frames (`settle_frames`) may be narrowed to those
//! functions is a separate, measured change, so the consumers still read only whether it is empty.
use super::*;
use std::collections::BTreeSet;

/// One family of deferred proofs; a row per site family, named by what the site could not show.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum ProofRule {
    NativeCopyDensity,
    ElementReadDensity,
    ElementWriteDensity,
    ElementWriteBounds,
    IterationDensity,
    PushHoleDensity,
    ArrayCopyDensity,
    ElementPresence,
    HoleFree,
    ArrayIndexOnlyKeys,
    AssignedDensity,
    ReferenceMinimumLength,
    NativeArrayLength,
    NativeArrayIndex,
    SystemArraySparseDestination,
    SystemArrayInitRange,
    SystemArrayRange,
    DigitsRange,
    MathfCandidates,
    AsciiReceiver,
    BigIntRange,
    BigIntInt32,
    BigIntNumberCompare,
    NumberFromStringHelper,
    BigIntHelper,
    NumberPrinter,
}

/// The deferred proofs of a body: each rule with the function whose body deferred it (none before
/// the first call is entered). A set, so a memo hit replays a callee's entries without growth.
#[derive(Clone, Default, Debug)]
pub(super) struct Ledger(BTreeSet<(ProofRule, Option<FunctionId>)>);

impl Ledger {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn absorb(&mut self, other: &Ledger) {
        self.0.extend(other.0.iter().copied());
    }
}

impl Emitter<'_> {
    /// Whether a proof was deferred to the callers of this body.
    pub(super) fn unresolved(&self) -> bool {
        !self.mode.ledger.is_empty()
    }

    fn record(&mut self, rule: ProofRule) {
        let function = self.call.calls.last().copied();
        self.mode.ledger.0.insert((rule, function));
    }

    /// A proof the site needs but cannot show. Returns `Ok(false)` with a placeholder expected
    /// when a validating or unreachable body defers it, and refuses with `message` when the body is
    /// emitted for real. Only a validating body that is reachable leaves an obligation for its
    /// callers.
    pub(super) fn admit(
        &mut self,
        rule: ProofRule,
        holds: bool,
        message: impl FnOnce() -> String,
    ) -> Result<bool> {
        if holds {
            return Ok(true);
        }
        if !(self.mode.validating || self.mode.unreachable) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::DeferredProof,
                format_args!("{}", message()),
            ));
        }
        self.defer_reachable(rule);
        Ok(false)
    }

    /// A bare deferral: the site keeps its own placeholder and only leaves the obligation.
    pub(super) fn defer(&mut self, rule: ProofRule) {
        self.record(rule);
    }

    /// A deferral that leaves the obligation only when the body is validated and reachable.
    pub(super) fn defer_reachable(&mut self, rule: ProofRule) {
        if self.mode.validating && !self.mode.unreachable {
            self.record(rule);
        }
    }
}
