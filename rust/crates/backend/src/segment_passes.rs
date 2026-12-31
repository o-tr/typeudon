//! The instruction passes that run on one function segment at a time (`instruction::segments`),
//! a segment per core. The passes here read the program only through the segment they are given,
//! so what they do to one segment cannot depend on another.
use super::*;
use instruction::facts::Unit;
use instruction::segments::{self, View};

/// The size of the code from which the segments run on their own. Why not for every program:
/// the passes follow calls where they can resolve them, while a segment sees a call as an exit
/// that resolves nothing. Cutting a program with resolved calls can therefore lose facts across
/// calls and increase its instruction count. Large programs tend not to resolve calls (see the
/// notes on `link_calls`), so they benefit from the cut without losing those facts. The
/// forwarding phase is also cut below this size when `instruction::resolves_calls` finds no
/// resolved call, and from `MINIMUM_WITH_SUMMARIES` when the segments hold what their callees do. The sharing phase is not: `coalesce_cells` resolves returns for indirect
/// jumps even then, and cutting it enlarges the output without saving time.
pub(crate) const MINIMUM: usize = 200_000;

/// The size from which a program whose calls resolve is cut when each segment holds what its
/// callees do (`instruction::summarize`). Why still a size: a cut loses what the passes proved
/// across cells that two segments name, which the summaries do not give back, and small
/// programs (up to 50,000 instructions at this point) executed up to 8% more instructions when cut.
pub(crate) const MINIMUM_WITH_SUMMARIES: usize = 60_000;

/// What the passes of a phase read besides the segment.
pub(crate) struct Shared<'a> {
    pub(crate) exported: &'a HashSet<&'a str>,
    pub(crate) extern_inputs: &'a HashMap<String, usize>,
    pub(crate) roots: &'a HashSet<LabelId>,
    /// What the calls out of a segment do, when the phase keeps facts across calls.
    pub(crate) summaries: Option<&'a instruction::Summaries>,
    pub(crate) slots: &'a CellSets,
    /// Whether the whole program has a frame operation.
    pub(crate) frame_operations: bool,
    pub(crate) extern_supported: Option<fn(&str) -> bool>,
    pub(crate) budget: &'a typeudon_hir::budget::CompilationBudget,
    pub(crate) diagnostics: &'a typeudon_hir::diagnostics::Diagnostics,
}

/// The cell classes the emitter recorded, by program cell: what the early passes may treat as
/// copies, results or snapshots. A segment sees only those it names itself.
pub(crate) struct CellSets {
    pub(crate) snapshots: HashSet<SlotId>,
    pub(crate) private_copies: HashSet<SlotId>,
    pub(crate) conditional_results: HashSet<SlotId>,
}

impl CellSets {
    pub(crate) fn of(e: &Listing) -> CellSets {
        CellSets {
            snapshots: e.slots.snapshot_slots.clone(),
            private_copies: e
                .slots
                .snapshot_slots
                .union(&e.slots.declared_local_slots)
                .copied()
                .collect(),
            conditional_results: e.slots.conditional_results.clone(),
        }
    }
}

/// The cells of `cells` that only this segment names, as local ids. A cell another segment also
/// names is exported, and a pass that reasons from the reads it sees must not take it as private.
fn private_local(view: &View, cells: &HashSet<SlotId>) -> HashSet<SlotId> {
    let mut local = view.local_cells(cells);
    local.retain(|cell| {
        view.heap
            .get(cell.0)
            .is_none_or(|slot| !view.exported.contains(&slot.symbol))
    });
    local
}

/// Runs `phase` on every segment of `code` and puts the segments back.
pub(crate) fn run(
    e: &mut Listing,
    heap: &mut Vec<HeapSlot>,
    shared: &Shared<'_>,
    phase: impl Fn(&mut View, &Shared<'_>, &[bool]) + Sync + Send,
) {
    // Why for the whole program: a cell that two segments name is exported in each view, but a
    // literal that nothing in the program writes is still a constant.
    let mut clock = std::time::Instant::now();
    let constants = instruction::facts::cells::constant_cells(
        &e.buffer.code,
        heap,
        shared.exported,
        shared.extern_inputs,
        &e.buffer.relocations,
    );
    crate::lap("optimize/run/constants", &mut clock, shared.budget);
    let views = parallel::install(|| {
        segments::transform(
            &e.buffer.code,
            heap,
            &e.buffer.relocations,
            shared.roots,
            shared.exported,
            shared.summaries,
            !cfg!(feature = "expansion-counter"),
            |view| phase(view, shared, &constants),
        )
    });
    crate::lap("optimize/run/transform", &mut clock, shared.budget);
    segments::close(
        views,
        &mut e.buffer.code,
        heap,
        &mut e.buffer.relocations,
        &mut e.buffer.labels,
    );
    crate::lap("optimize/run/close", &mut clock, shared.budget);
}

/// `run` with the shared facts taken from the emitter.
pub(crate) fn run_phase(
    e: &mut Listing,
    heap: &mut Vec<HeapSlot>,
    exported: &HashSet<&str>,
    roots: &HashSet<LabelId>,
    summaries: Option<&instruction::Summaries>,
    phase: impl Fn(&mut View, &Shared<'_>, &[bool]) + Sync + Send,
) {
    let mut clock = std::time::Instant::now();
    let name = std::any::type_name_of_val(&phase)
        .rsplit("::")
        .next()
        .unwrap_or("phase")
        .to_owned();
    let extern_inputs = e.buffer.extern_inputs.clone();
    let slots = CellSets::of(e);
    let frame_operations = instruction::result_coalesce::has_frame_operations(&e.buffer.code);
    run(
        e,
        heap,
        &Shared {
            exported,
            extern_inputs: &extern_inputs,
            roots,
            summaries,
            slots: &slots,
            frame_operations,
            extern_supported: e.extern_supported,
            budget: e.budget,
            diagnostics: e.diagnostics,
        },
        phase,
    );
    crate::lap(&format!("optimize/{name}"), &mut clock, e.budget);
}

/// The forwarding passes on a segment.
pub(crate) fn forwarding_view<const RETARGET: bool>(
    view: &mut View,
    shared: &Shared<'_>,
    constants: &[bool],
) {
    let local_constants = view.local_flags(constants);
    let exported: HashSet<&str> = view.exported.iter().map(String::as_str).collect();
    let View {
        code,
        heap,
        relocations,
        entries,
        labels,
        ..
    } = view;
    forwarding(
        &mut Unit::new(
            code,
            heap,
            &exported,
            shared.extern_inputs,
            relocations,
            entries,
            labels,
        )
        .with_constants(local_constants),
        shared.diagnostics,
        RETARGET,
    );
}

/// From the test that a difference decides to the widenings sunk to their reads: the passes that
/// follow the single-call return addresses having become constants.
///
/// `retarget` is false for a program that is yet to be cut into slices.
pub(crate) fn forwarding(
    unit: &mut Unit,
    diagnostics: &typeudon_hir::diagnostics::Diagnostics,
    retarget: bool,
) {
    instruction::facts::orderings::implied(unit);
    instruction::forward_copies::forward(unit);
    unread_stores(unit);
    if instruction::array_lengths::reuse(unit) {
        instruction::forward_copies::forward(unit);
        unread_stores(unit);
    }
    let simplified = instruction::facts::rules::identity(unit);
    // Why a loop: forwarding the copies of one round makes the operands of two computations the
    // same cells, which only the next round sees.
    let mut looped = false;
    while instruction::common_subexpressions::eliminate(unit) {
        looped = true;
        instruction::forward_copies::forward(unit);
    }
    // Why not forward once more after the loop: its last round already forwarded this code.
    if !looped && simplified {
        instruction::forward_copies::forward(unit);
    }
    if looped || simplified {
        unread_stores(unit);
    }
    // Why before the loop passes although the program is threaded again later: an edge threaded
    // onto a test leaves the test after it undecided, and an inlined `return -1` keeps the path
    // to the loop's next pass, which keeps the loop from computing its invariants once.
    // Why not follow the chain inside the first threading: some programs ran more instructions that way.
    // Why not before the cut: a redirected edge steps over the barriers the cut needs, and what
    // was optimized ahead of it is then thrown away.
    if retarget {
        instruction::known_branches::retarget(unit);
    }
    let guards = instruction::hoist_array_loads::hoist(unit, diagnostics);
    if instruction::common_subexpressions::eliminate_loads(unit) {
        instruction::forward_copies::forward(unit);
    }
    // Why a loop: forwarding one shared token gives the lookups that take it the same operand.
    while instruction::common_subexpressions::eliminate_lookups(unit) {
        instruction::forward_copies::forward(unit);
    }
    unread_stores(unit);
    instruction::unread_stores::eliminate_overwritten(unit);
    instruction::sink_results::sink(unit);
    // Last, on the forwarded values. The marked tests go once cells are shared.
    instruction::hoist_array_loads::unguard(unit, &guards);
}

fn unread_stores(unit: &mut Unit) {
    let p = unit.edit();
    instruction::unread_stores::eliminate(p.code, p.heap, p.exported);
}

/// Cells that can share one, and the branches that can test the other way round.
pub(crate) fn sharing_view(view: &mut View, shared: &Shared<'_>, _constants: &[bool]) {
    let exported: HashSet<&str> = view.exported.iter().map(String::as_str).collect();
    let View {
        code,
        heap,
        relocations,
        entries,
        labels,
        ..
    } = view;
    let mut unit = Unit::new(
        code,
        heap,
        &exported,
        shared.extern_inputs,
        relocations,
        entries,
        labels,
    );
    instruction::coalesce_cells::coalesce(&mut unit, shared.budget);
    // After the cells are shared, which is what puts two values' writes into one cell.
    instruction::unread_stores::eliminate_overwritten(&mut unit);
    instruction::branch_inversion::invert(&mut unit, shared.extern_supported);
}

/// The copy and result passes that precede the first branch threading, up to the byte
/// comparisons: those add an extern to the program's table, so they run on the whole program.
pub(crate) fn early_view(view: &mut View, shared: &Shared<'_>, _constants: &[bool]) {
    let snapshots = private_local(view, &shared.slots.snapshots);
    let private = private_local(view, &shared.slots.private_copies);
    let exported: HashSet<&str> = view.exported.iter().map(String::as_str).collect();
    let View {
        code,
        heap,
        relocations,
        entries,
        ..
    } = view;
    let extern_inputs = shared.extern_inputs;
    instruction::unread_stores::eliminate(code, heap, &exported);
    instruction::copies::eliminate_snapshots(code, &snapshots, extern_inputs);
    instruction::copies::eliminate_multiple_reads(code, heap, &private, extern_inputs);
    instruction::copies::eliminate_branch_snapshots(
        code,
        heap,
        &private,
        extern_inputs,
        relocations,
        entries,
    );
    instruction::result_coalesce::coalesce_in(
        code,
        heap,
        relocations,
        &exported,
        shared.frame_operations,
    );
}

/// From the conditional copies to the threading of known branches.
pub(crate) fn decided_view(view: &mut View, shared: &Shared<'_>, constants: &[bool]) {
    let local_constants = view.local_flags(constants);
    let conditional = private_local(view, &shared.slots.conditional_results);
    let exported: HashSet<&str> = view.exported.iter().map(String::as_str).collect();
    let View {
        code,
        heap,
        relocations,
        entries,
        labels,
        ..
    } = view;
    let extern_inputs = shared.extern_inputs;
    instruction::conditional_copies::coalesce(code, heap, &conditional, relocations, entries);
    instruction::unread_stores::eliminate(code, heap, &exported);
    {
        let mut unit = Unit::new(
            code,
            heap,
            &exported,
            extern_inputs,
            relocations,
            entries,
            labels,
        )
        .with_constants(local_constants);
        instruction::facts::rules::branch_on_constant(&mut unit);
        instruction::facts::orderings::implied(&mut unit);
        instruction::known_branches::thread(&mut unit);
    }
}

/// The passes between the straightening of the jumps and the single-call return addresses.
pub(crate) fn placed_view(view: &mut View, shared: &Shared<'_>, constants: &[bool]) {
    let local_constants = view.local_flags(constants);
    let snapshots = private_local(view, &shared.slots.snapshots);
    let exported: HashSet<&str> = view.exported.iter().map(String::as_str).collect();
    let View {
        code,
        heap,
        relocations,
        entries,
        labels,
        ..
    } = view;
    let extern_inputs = shared.extern_inputs;
    instruction::copies::eliminate_snapshots(code, &snapshots, extern_inputs);
    let mut unit = Unit::new(
        code,
        heap,
        &exported,
        extern_inputs,
        relocations,
        entries,
        labels,
    )
    .with_constants(local_constants);
    instruction::object_array_forward::forward(&mut unit);
    instruction::scalar_arrays::replace(&mut unit);
    instruction::forward_copies::forward(&mut unit);
    unread_stores(&mut unit);
}
