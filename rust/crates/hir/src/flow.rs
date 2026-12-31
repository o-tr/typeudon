//! Derived tables over a borrowed `Program` that every analysis would otherwise rebuild with a walk
//! of its own. `Index` says what is where in a program.

mod answers;
mod build;

/// Before dispatch lowering, the calls already have their final helper identities
/// but the helpers have no bodies from which to build strongly connected components.
pub(crate) fn named_calls(program: &crate::Program) -> crate::HashSet<crate::FunctionId> {
    let ids = program.functions.keys().copied().collect::<Vec<_>>();
    build::collect(program, &ids)
        .project_calls()
        .map(|site| site.callee)
        .collect()
}

mod calls;
mod comparisons;
mod coverage;
mod deletes;
mod entry_value;
mod events;
mod fixpoint;
mod index;
mod loops;
mod order;
mod promise_cells;
mod spans;
mod text_origin;

pub use answers::Answers;
pub use comparisons::{
    LocalSide, OrderedComparison, OrderedRelation, Ordering, additive_operands,
    comparison_operands, conjunction_operands, find_conjunct, ordered_comparison, ordering,
    written_left_ordering, written_ordering,
};
pub use coverage::LocalUseCoverage;
pub use deletes::OwnedRecordDelete;
pub use entry_value::{
    DeadEntryStorage, EntryAction, EntryBody, dead_entry_domain, live_entry_domain,
    observations_after_replacement,
};
pub use entry_value::{
    checked_expression_carrier, entry_read_facts, opaque_live_entry_domain, ordinary_entry_carrier,
    ordinary_entry_storage, ordinary_live_entry_domain, preserves_narrowed_entry_reads,
};
pub use events::{Event, Events};
pub use fixpoint::{Equations, Solution, solve, solve_within};
pub use index::{
    CallKind, CallSite, FieldKey, FieldRead, FieldSites, FieldWrite, HandlerJobs, Index,
    LocalObservations, LocalValues, Mentions, Read, Receiver, Repeated, Role, Site, Unit, UnitId,
    UnitKind, Write, WriteKind,
};
pub use loops::{CounterWrites, LoopJumps, local_increment, loop_jumps};
pub use order::{Order, before_effects, order};
pub use spans::{Kind, Span, StatementFacts, statement_suspends};

pub use promise_cells::{AsyncProjectCall, direct_async_project_call, settles_cell};

pub use text_origin::{TextOrigin, text_origin};

/// Dense positions in a diagnostic graph span multiple independent function id spaces.
pub fn recursive_positions(graph: &[Vec<usize>]) -> impl Iterator<Item = usize> {
    let ids: Vec<_> = (0..graph.len())
        .map(|i| crate::FunctionId(i as u32))
        .collect();
    calls::components(&ids, graph)
        .recursive
        .into_iter()
        .map(|id| id.0 as usize)
}
