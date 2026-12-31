//! The hypotheses about the fields of heap objects that a solve may assume until a later solve
//! has proved them: one store of candidates, one view of what they assume, and one loop that drops
//! the candidates a store of the last solve did not keep (a greatest fixed point reached by
//! removals). A relation between the fields of one object is a candidate; it says only what it
//! assumes and whether the stores kept it.
use super::*;

use relations::Form;

type LinearFact = (Form, i64);

/// What a method of an object assumes of its fields where it is entered. A constructor assumes
/// nothing: it is what establishes them.
pub(super) fn seed(
    relation: &field_relations::Invariant,
    function: &Function,
) -> Option<LinearFact> {
    (function.kind != CallableKind::Constructor).then(|| relation.fact())
}

/// What the candidates assume, as one value so that a restart compares all of it.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Assumed {
    /// Relations between fields of one object.
    pub(super) relations: Vec<field_relations::Invariant>,
    /// The pieces inside its bound that every store leaves a field in (`field_gaps`).
    pub(super) pieces: HashMap<(ShapeId, FieldId), points::Shape>,
}

pub(super) struct Store<'f> {
    /// The range every element of an array family of Numbers is assumed to lie in
    /// (`element_hypotheses`).
    pub(super) elements: element_hypotheses::Candidates<'f>,
    /// The bound of each number or bigint field of a class instance (the interval kind).
    pub(super) intervals: field_intervals::Intervals,
    relations: Vec<field_relations::Entry>,
    gaps: field_gaps::Gaps,
}

impl<'f> Store<'f> {
    pub(super) fn new(
        elements: element_hypotheses::Candidates<'f>,
        intervals: field_intervals::Intervals,
        relations: Vec<field_relations::Entry>,
    ) -> Self {
        Self {
            elements,
            intervals,
            relations,
            gaps: field_gaps::Gaps::default(),
        }
    }

    /// Assumes the entry-value proofs of the counter fields; see `Intervals::assume_entries`.
    pub(super) fn assume_entries(
        &mut self,
        program: &Program,
        effects: &write_effects::Analysis,
        first: &Analysis,
    ) {
        self.intervals.assume_entries(program, effects, first);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.elements.is_empty() && self.relations.is_empty() && self.intervals.is_empty()
    }

    pub(super) fn assumed(&self) -> Assumed {
        Assumed {
            relations: self.relations.iter().map(|entry| entry.invariant).collect(),
            pieces: self.gaps.held().clone(),
        }
    }

    /// Proposes the gaps of the fields whose bounds have settled, and reports whether any was.
    pub(super) fn propose_gaps(&mut self, analysis: &Analysis) -> bool {
        self.gaps.propose(&self.intervals, analysis)
    }

    /// Narrows the field bounds to what their stores leave outside the gaps now assumed.
    pub(super) fn shrink_to_gaps(&mut self, analysis: &Analysis) -> bool {
        self.intervals.shrink_to_gaps(analysis, &self.gaps)
    }

    /// Gives up the gaps a store leaves a field in, once the bounds have settled.
    pub(super) fn remove_unproved_gaps(&mut self, analysis: &Analysis) -> bool {
        self.gaps.remove_unproved(&self.intervals, analysis, true)
    }

    /// Drops the candidates a store of the last solve did not keep, and reports whether anything changed. `bounds_quiet` says that no field
    /// bound moved in this round, which is when a gap may be given up.
    pub(super) fn remove_unproved(&mut self, analysis: &Analysis, bounds_quiet: bool) -> bool {
        let mut changed = self
            .gaps
            .remove_unproved(&self.intervals, analysis, bounds_quiet);
        self.relations.retain(|entry| {
            let kept = entry.holds(analysis);
            changed |= !kept;
            kept
        });
        changed
    }
}
