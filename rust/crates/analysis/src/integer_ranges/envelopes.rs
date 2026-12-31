//! Proposals that hold an accumulating local within so much per pass of a counter:
//! `sign * step * (local - entry) <= slope * direction * (counter - entry)`. Each is only a
//! candidate: it holds where the loop is entered by construction, and is kept when every edge
//! back to the head keeps it, as the other head relations are. A local summed or built up in a
//! loop has no other relation at its entry, and its head range alone widens without end. What the
//! elements of an array are at most is bounded the same way.
use super::relations::{Form, Term};
use super::*;
use crate::integer_ranges::lengths::Reference;

/// The times a slope that did not hold is raised before the proposal is given up.
const RAISES: u8 = 3;
/// The most proposals of one loop, so that they leave the head room for its other relations.
const PROPOSALS: usize = 8;

/// What an envelope bounds.
#[derive(Clone, PartialEq)]
pub(super) enum Subject {
    Local(BindingId),
    Elements(Reference),
}

impl Subject {
    fn term(&self) -> Term {
        match self {
            Self::Local(id) => Term::Value(Reference::Local(*id)),
            Self::Elements(array) => Term::Elem(array.clone()),
        }
    }
}

#[derive(Clone, PartialEq)]
pub(super) struct Envelope {
    pub(super) subject: Subject,
    pub(super) counter: BindingId,
    /// The step of the counter, never zero.
    step: i64,
    /// `1` bounds the local from above, `-1` from below.
    sign: i64,
    slope: i64,
    raises: u8,
}

impl Envelope {
    /// The relation at the entry ranges `local` (of the subject) and `counter`, or `None` when it
    /// overflows. It starts from the end of the counter's range that the counter moves away from:
    /// every other entry value has the slope allow more, so it holds at each of them.
    pub(super) fn relation(&self, local: Range, counter: Range) -> Option<(Form, i64)> {
        let weight = self.sign.checked_mul(self.step.checked_abs()?)?;
        let slope = self.slope.checked_mul(self.step.signum())?;
        let start = if self.sign > 0 { local.max } else { local.min };
        let counted = if self.step > 0 {
            counter.min
        } else {
            counter.max
        };
        Form::anchored_difference(
            (self.subject.term(), weight, start),
            (Term::Value(Reference::Local(self.counter)), slope, counted),
        )
    }
    /// The envelope with a slope that covers an edge that passed the bound by `excess`.
    pub(super) fn raised(self, excess: i128) -> Option<Self> {
        let step = i128::from(self.step.checked_abs()?);
        let slope = i128::from(self.slope) + (excess + step - 1) / step;
        let slope = i64::try_from(slope).ok()?;
        (self.raises < RAISES).then_some(Self {
            slope,
            raises: self.raises + 1,
            ..self
        })
    }
}

/// The envelopes of one loop search.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Envelopes {
    pub(super) held: Vec<Envelope>,
    proposed: Vec<(Subject, i64)>,
}

impl Envelopes {
    /// Proposes to bound `subject` on the side of `sign` by the passes `counter` counts.
    /// Returns whether it did.
    pub(super) fn reserve(
        &mut self,
        subject: Subject,
        sign: i64,
        counter: (BindingId, i64),
    ) -> bool {
        let (counter, step) = counter;
        let proposal = (subject, sign);
        if self.held.len() >= PROPOSALS || self.proposed.contains(&proposal) {
            return false;
        }
        self.proposed.push(proposal.clone());
        self.held.push(Envelope {
            subject: proposal.0,
            counter,
            step,
            sign,
            slope: 1,
            raises: 0,
        });
        true
    }
    /// The locals an envelope bounds.
    pub(super) fn locals(&self) -> HashSet<BindingId> {
        self.held
            .iter()
            .filter_map(|envelope| match &envelope.subject {
                Subject::Local(id) => Some(*id),
                Subject::Elements(_) => None,
            })
            .collect()
    }
    /// The arrays whose elements an envelope bounds.
    pub(super) fn arrays(&self) -> Vec<Reference> {
        self.held
            .iter()
            .filter_map(|envelope| match &envelope.subject {
                Subject::Elements(array) => Some(array.clone()),
                Subject::Local(_) => None,
            })
            .collect()
    }
}
