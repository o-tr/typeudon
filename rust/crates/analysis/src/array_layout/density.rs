//! The density solve of `array_layout`: which allocations keep the sparse storage or can have a
//! hole, and the class of every place an array is held in. Alias unions are conservative and
//! independent of loop trips.
use super::flow::{
    Collect, Flow, FlowPurpose, Location, Sink, Source, copied_allocations, defined_store_fields,
    flow, sources, with_copied, without_paired_unknown,
};
use crate::array_kinds::Kind;
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use crate::refine::Stores;
use crate::{array_extents, integer_ranges};
use std::sync::Arc;
use typeudon_hir::{HashMap, HashSet, diagnostics::Diagnostics};

#[derive(Default)]
pub(crate) struct Analysis {
    /// `array_mutation::Analysis::stores_unproven_read`. The solve follows holes, and an element
    /// read past the end of an array without one hands on a missing element all the same.
    pub(super) unproven_reads: bool,
    pub(crate) descriptor_presence: HashSet<BindingId>,
    pub(super) map_storage: super::map_values::Storage,
    pub(super) map_arrays: HashMap<ExprId, super::MapArrayPool>,
    /// The parameters `read_views` gives the sparse class.
    pub(crate) read_views: HashSet<BindingId>,
    /// The array reads the range solve proved to have every position present at the read.
    pub(crate) covered_reads: HashSet<ExprId>,
    /// The array reads proved to have an element (including stored `null`) at every index.
    pub(crate) semantic_covered_reads: HashSet<ExprId>,
    /// The `new Array(n)` that is filled completely by a value that is never `undefined`, whose
    /// every alias is a local, parameter or return, or that only an unaliased behaviour field
    /// holds, and that nothing writes at an index it does not prove inside: no hole can ever
    /// exist, so the backend allocates it without a presence cell. Why not an array that reaches
    /// another field or a module variable: those keep one density for every array stored in
    /// them, and a filled array there still takes the sparse storage.
    pub(crate) filled_dense: HashSet<ExprId>,
    /// The array allocations the backend makes sparse, and the `slice` and `concat` copies it
    /// gives a sparse class of their own.
    pub(crate) allocations: HashSet<ExprId>,
    /// Closed private results whose actual sized host reference origins all
    /// use the same flagged descriptor, even for a folded zero length.
    pub(crate) sparse_host_results: HashSet<FunctionId>,
    pub(crate) sparse_host_constructors: HashSet<ExprId>,
    pub(crate) parameters: HashSet<BindingId>,
    /// The places an export's requirement on its callers makes hole free for a copy of them.
    pub(crate) copied_hole_free: Places,
    /// The received arrays that `copied_hole_free` takes to have no hole, which their exports have
    /// to require of every caller.
    pub(crate) hole_free_arguments: HashSet<ExprId>,
    /// The behaviour fields and module variables whose every incoming array is an allocation that
    /// never has a hole, so their storage can keep its elements present.
    pub(crate) dense_fields: HashSet<FieldId>,
    /// The same for the fields of fixed-object classes, whose instance is only ever a receiver, so
    /// every array a field holds came through an assignment to it.
    pub(crate) dense_object_fields: HashSet<FieldId>,
    /// The fields of fixed-object classes whose every incoming array is an allocation the backend
    /// makes sparse, so the field holds sparse arrays only.
    pub(crate) sparse_object_fields: HashSet<FieldId>,
    /// Behaviour fields that retain their sole record allocation’s presence flags.
    pub(crate) sparse_record_fields: HashSet<FieldId>,
    pub(crate) dense_modules: HashSet<BindingId>,
    /// The places whose every incoming array is an allocation that never has a hole: an element
    /// read at an index inside the array is present, even when the array's storage keeps the
    /// sparse capability. A copy is a `slice` or `concat` result without a hole.
    pub(crate) hole_free: Places,
    /// Whole-lifetime absence and any stronger observation-specific proofs.
    pub(super) property_free: super::properties::Absence,
    /// The places whose arrays are hole free as long as no index store has ever gone past the end
    /// of an array: `hole_free` for the program in which every such store stays inside. The backend
    /// records that one has, so a read of these places tests presence only after it.
    pub(crate) hole_free_until_grown: Places,
    /// The same as `hole_free`, counting an array that stores an explicit `undefined` element as
    /// one that has no hole: Node visits that element, and a hole it skips, but one presence flag
    /// stands for both. An element read at an index inside such an array is `undefined` where its
    /// flag is unset.
    pub(crate) undefined_stored: Places,
    /// Unset flags before this boundary denote stored undefined, later ones denote holes.
    pub(crate) stored_prefixes: HashMap<FieldId, i32>,
    /// The places whose every incoming array is traced and never given an `undefined` element.
    pub(crate) never_given_undefined: Places,
    /// The same with what this program stores alone, for an array whose element type rules
    /// `undefined` out: the check of the author's types holds every other program to that type,
    /// while an element type inferred here from a read that may miss does not say so. `None`
    /// where this program stores no `undefined` at all.
    pub(crate) never_given_undefined_here: Option<Places>,
    /// The places no array of which can lack an element: neither a hole nor a stored `undefined`
    /// reaches one.
    pub(crate) never_lacking: WalkProof,
    /// `never_lacking` with the received arrays of `hole_free_arguments` taken to have no hole.
    /// Absent when no wire requirement was selected.
    pub(crate) never_lacking_received: Option<WalkProof>,
    /// Exact peer result helpers whose decoder assumptions are in the final
    /// conditional solve. These never justify a provider guarantee recursively.
    pub(crate) demanded_result_calls: HashSet<FunctionId>,
    /// The authenticated received/native array allocations, separate from local holes.
    pub(crate) wire_copies: HashSet<ExprId>,
    /// The sized allocations that may start without flags: no store extends or holes them.
    pub(crate) fresh_dense: HashSet<ExprId>,
    /// The storage density the origin flow fixes for each scalar array expression when every
    /// possible origin agrees on one class.
    pub(crate) known_density: HashMap<ExprId, super::ArrayStorageDensity>,
    /// Whether an index store that the analysis does not place inside its array has a receiver
    /// whose arrays it cannot name: an element read out of a pool of nested arrays, or a copy.
    /// Consumed by the component analysis to exclude exposed allocations from
    /// fresh_dense; it is not an emitter-wide layout decision.
    pub(crate) untraced_stores: bool,
    /// The allocations that can have a hole, a `new Array(n)` that is not filled and a filled
    /// one written at an index nothing proves inside included.
    unsure: HashSet<ExprId>,
    /// The `concat` calls that are given an element that may be absent: their result has a hole
    /// whatever the arrays it copies have.
    pub(crate) absent_copies: HashSet<ExprId>,
}
/// The places an array can be read from that a fact about its arrays holds for.
#[derive(Clone, Default)]
pub(crate) struct Places {
    pub(crate) locals: HashSet<BindingId>,
    pub(crate) fields: HashSet<FieldId>,
    /// The fields of fixed-object classes.
    pub(crate) object_fields: HashSet<FieldId>,
    /// The `slice` and `concat` results the fact is proven for from their operands.
    pub(crate) copies: HashSet<ExprId>,
    /// Every expression whose possible array origins the same presence proof covers.
    pub(crate) expressions: HashSet<ExprId>,
}
impl Analysis {
    pub(crate) fn never_given_here(&self, array: &Expr) -> bool {
        self.never_given_undefined_here
            .as_ref()
            .is_none_or(|places| places.holds_at(array))
    }
}
impl Places {
    /// Whether a read can have the fact here and not in `other`.
    pub(crate) fn names_more_than(&self, other: &Places) -> bool {
        !self.locals.is_subset(&other.locals)
            || !self.fields.is_subset(&other.fields)
            || !self.object_fields.is_subset(&other.object_fields)
            || !self.copies.is_subset(&other.copies)
            || !self.expressions.is_subset(&other.expressions)
    }
    /// Whether the fact holds for the array an expression evaluates to.
    pub(crate) fn holds_at(&self, array: &Expr) -> bool {
        self.holds_for_value(array, false)
    }
    pub(super) fn holds_for_value(&self, array: &Expr, immediate: bool) -> bool {
        if self.expressions.contains(&array.id) {
            return true;
        }
        match &array.kind {
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } if immediate => self.holds_for_value(left, true) && self.holds_for_value(right, true),
            ExprKind::Array { items, .. } if immediate => items.is_empty(),
            ExprKind::Local(binding) => self.locals.contains(binding),
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                ..
            } => self.fields.contains(field),
            ExprKind::Get {
                target: FieldTarget::Object { field, .. },
                ..
            } => self.object_fields.contains(field),
            _ => self.copies.contains(&array.id),
        }
    }
}
impl Analysis {
    /// Whether an array has no hole at the moment that a transfer copies it.
    pub(super) fn hole_free_to_send(&self, array: &Expr) -> bool {
        self.covered_reads.contains(&array.id)
            || !self.unproven_reads && self.hole_free.holds_for_value(array, true)
    }
}
/// Whether an array that came from this allocation can lack an element at some position.
fn can_lack(
    id: &ExprId,
    sparse: &HashSet<ExprId>,
    holey: &HashSet<ExprId>,
    sparse_copies: &HashSet<ExprId>,
) -> bool {
    sparse_copies.contains(id) || sparse.contains(id) || holey.contains(id)
}
/// Whether an array from this allocation holds a position without an element. Unlike `can_lack`,
/// it leaves out an allocation that only has the sparse storage capability because a field or
/// module variable it reaches also receives an array with holes.
/// `sources` without the `Unknown` that goes beside each copy, one per copy.
fn without_sentinels(mut sources: Vec<&Source>) -> Vec<&Source> {
    let copies = sources
        .iter()
        .filter(|source| matches!(source, Source::Copy(_)))
        .count();
    for _ in 0..copies {
        if let Some(at) = sources.iter().position(|s| matches!(s, Source::Unknown)) {
            sources.remove(at);
        }
    }
    sources
}
fn has_hole(id: &ExprId, holey: &HashSet<ExprId>, holey_copies: &HashSet<ExprId>) -> bool {
    holey_copies.contains(id) || holey.contains(id)
}
/// What the density fixpoint knows so far, to ask whether the array behind a source lacks elements.
struct Density<'a> {
    reference_arrays: &'a HashSet<ExprId>,
    constructed: &'a HashSet<ExprId>,
    filled: &'a HashSet<ExprId>,
    semantic_references: bool,
    reached: &'a HashSet<Location>,
    origins: &'a HashMap<Location, HashSet<Option<ExprId>>>,
    sparse: &'a HashSet<ExprId>,
    holey: &'a HashSet<ExprId>,
    sparse_copies: &'a HashSet<ExprId>,
    /// The copies of an array that really has a hole, apart from the storage capability.
    holey_copies: &'a HashSet<ExprId>,
}
impl<'a> Density<'a> {
    /// Reads one step of the solve, with the same semantic/storage mode and
    /// origin facts as its context.
    fn at(
        cx: Context<'a>,
        reached: &'a HashSet<Location>,
        (sparse, holey, sparse_copies, holey_copies): (
            &'a HashSet<ExprId>,
            &'a HashSet<ExprId>,
            &'a HashSet<ExprId>,
            &'a HashSet<ExprId>,
        ),
    ) -> Self {
        Self {
            reference_arrays: &cx.collected.reference_arrays,
            constructed: &cx.collected.constructed,
            filled: &cx.collected.filled,
            semantic_references: cx.semantic_references,
            reached,
            origins: cx.origins,
            sparse,
            holey,
            sparse_copies,
            holey_copies,
        }
    }

    /// Whether the array behind `input` can lack an element. `storage` counts the sparse storage
    /// capability too, which a copy of the array inherits; an element read out of the array is
    /// absent only where it really has a hole.
    fn can_lack(&self, storage: bool, input: &Source) -> bool {
        let one = |id: &ExprId| {
            if storage {
                can_lack(id, self.sparse, self.holey, self.sparse_copies)
            } else {
                has_hole(id, self.holey, self.holey_copies)
            }
        };
        match input {
            Source::Allocation(origin) => one(origin),
            Source::Hole(origin)
                if !storage
                    && self.semantic_references
                    && self.reference_arrays.contains(origin) =>
            {
                self.holey.contains(origin)
                    || (self.constructed.contains(origin) && !self.filled.contains(origin))
            }
            Source::Hole(origin) => !self.reference_arrays.contains(origin),
            Source::Copy(origin) if storage => self.sparse_copies.contains(origin),
            Source::Copy(origin) => self.holey_copies.contains(origin),
            // What a recursive function's parameter holds is unknown to the backend, which is storage
            // uncertainty: it says nothing about a hole in the array an element is read from.
            Source::Location(location) if storage && self.reached.contains(location) => true,
            Source::Location(location) => self.origins.get(location).is_some_and(|set| {
                set.iter()
                    .flatten()
                    .filter(|id| {
                        (!storage && self.semantic_references)
                            || !self.reference_arrays.contains(id)
                    })
                    .any(one)
            }),
            Source::Unknown => false,
        }
    }
}
/// Whether the store `array[index]` is at a whole number from zero that a relation keeps at or
/// below the array's length (`integer_ranges::Analysis::at_most_length`).
pub fn appends_in_place(
    ranges: &integer_ranges::Analysis,
    array: ExprId,
    index: ExprId,
    stable: bool,
) -> bool {
    (ranges.store_after_removal_appends(array) || (stable && ranges.at_most_length(array)))
        && ranges.get(index).is_some_and(|range| range.min >= 0)
}
/// The array allocations an untraced store through an element or held read can target.
#[derive(Clone, Copy)]
pub(super) struct RowTargets<'a> {
    pub(super) nested: &'a HashSet<ExprId>,
    pub(super) held: &'a HashSet<ExprId>,
    pub(super) origins: &'a crate::escape::Escape,
    pub(super) index: Option<&'a typeudon_hir::flow::Index<'a>>,
    pub(super) components: super::flow::ArrayComponents<'a>,
}
pub(crate) fn analyze(
    program: &Program,
    inputs: &super::Inputs<'_>,
    stores: &Arc<Stores>,
    rows: RowTargets<'_>,
    grids: &crate::grid_rows::Analysis,
    fields: HashMap<ExprId, u32>,
    received_arguments: &[&[ExprId]],
) -> Analysis {
    let RowTargets {
        nested: nested_rows,
        held: held_arrays,
        origins,
        index,
        components,
    } = rows;
    let super::Inputs {
        index_text: _,
        extents,
        ranges,
        calls,
        loops,
        mutations,
        fixed_objects,
        present_reads: _,
        diagnostics,
        allow_result_contracts,
        live,
    } = *inputs;
    let is_live = |function: FunctionId| live.is_none_or(|live| live(function));
    let containers = std::cell::OnceCell::new();
    let private = || containers.get_or_init(|| origins.container_values(program, calls));
    let flow_of = |record_fields, unpublished: &HashSet<ExprId>| {
        let mut flow = flow(
            program,
            calls,
            fixed_objects,
            stores,
            record_fields,
            &is_live,
            &private,
            &components,
        );
        // A peer can change payload and presence together. Feed both
        // ordinary store inventories for every solve, including the
        // semantic walk that distinguishes a hole from stored undefined.
        for source in origins
            .foreign_arrays()
            .filter(|id| !unpublished.contains(id))
            .map(Source::Allocation)
        {
            flow.collected.sparse_destinations.push(source);
            flow.collected.received_absent.push(source);
        }
        flow.collected.defined_store_fields =
            defined_store_fields(program, &flow.collected.unaliased_fields, |value| {
                extents.value_present(value)
            });
        flow
    };
    let mut flow = flow_of(FlowPurpose::Storage, &HashSet::default());
    let parameter_minima = extents.parameter_minima(program);
    let solve_layout = |flow: &Flow, absent_is_hole, inside, references| {
        solve(
            flow,
            program,
            extents,
            ranges,
            calls,
            loops,
            mutations,
            diagnostics,
            &fields,
            &parameter_minima,
            nested_rows,
            held_arrays,
            grids,
            absent_is_hole,
            inside,
            references,
        )
    };
    let storage = |flow: &Flow| solve_layout(flow, true, false, false);
    let mut analysis = storage(&flow);
    if let Some(index) = index {
        select_sized_host_results(index, &flow, calls, origins, &mut analysis);
    }
    analysis.property_free = super::properties::analyze(program, index, &flow, inputs, &private);
    // Reference constructors keep flags independently of literal widening.
    // The store checks the actual descriptor too, including folded zero lengths.
    let flagged = |id| {
        analysis.allocations.contains(&id)
            || (flow.collected.constructed.contains(&id)
                && flow.collected.reference_arrays.contains(&id))
    };
    if !flow.collected.map_arrays.is_empty() {
        (analysis.map_arrays, analysis.map_storage) =
            super::map_values::pools(program, private(), &flow.collected, flagged);
    }
    analysis.read_views = read_views(program, flagged);
    analysis.unproven_reads = mutations.stores_unproven_read();
    analysis.covered_reads = ranges.covered_reads();
    analysis.semantic_covered_reads = ranges.semantic_covered_reads();
    let semantic_layout = |flow: &Flow| {
        solve_layout(
            flow,
            true,
            false,
            !flow.collected.reference_arrays.is_empty(),
        )
    };
    let (walked, skipping, typed, observes_log) = walked_operands(program, &is_live);
    // Null and a hole share a storage flag on nullable literals. Their allocation
    // still identifies which stores can reach a walk that skips holes.
    if skipping
        .iter()
        .any(|array| !analysis.never_given_undefined.holds_at(array))
        || typed.iter().any(|array| !analysis.never_given_here(array))
    {
        let traced = flow_of(FlowPurpose::StoredUndefined, &HashSet::default());
        let traced = semantic_layout(&traced);
        analysis.never_given_undefined = traced.never_given_undefined;
        analysis.never_given_undefined_here = traced.never_given_undefined_here;
    }
    let semantic_references = !walked.is_empty() && !flow.collected.reference_arrays.is_empty();
    if semantic_references {
        analysis.never_lacking = semantic_layout(&flow).never_lacking;
    }
    // Record fields, container reads and default parameters can have unknown origins
    // in the storage flow. Follow them only for unresolved walks, never to select storage.
    let admitted = |never: &WalkProof, walk: &Expr| {
        ranges.fully_covered_at(walk.id)
            || ranges.semantically_covered_at(walk.id)
            || never.holds(walk)
    };
    let mut semantic_flow = if walked
        .iter()
        .any(|walk| !admitted(&analysis.never_lacking, walk))
    {
        let mut semantic = flow_of(
            FlowPurpose::SemanticWalk(&flow.collected),
            &HashSet::default(),
        );
        if !semantic.collected.holes.is_empty() {
            let built;
            let index = match index {
                Some(index) => index,
                None => {
                    built = typeudon_hir::flow::Index::build(program);
                    &built
                }
            };
            covered_local_returns(index, &mut semantic, calls, ranges, origins, held_arrays);
        }
        analysis.never_lacking.semantic = Some(semantic_layout(&semantic).never_lacking.direct);
        Some(semantic)
    } else {
        None
    };
    // Why only with index stores: without one no array can grow past its end.
    if !flow.collected.writes.is_empty() {
        let inside = solve_layout(&flow, true, true, false);
        analysis.hole_free_until_grown = inside.hole_free;
    }
    // Why a second run rather than a second set carried through the first: every rule that
    // widens or spreads `holey` is also a rule about holes, so only the seeds differ, and running
    // the same fixpoint keeps the two from drifting apart.
    let stored = solve_layout(&flow, false, false, false);
    analysis.undefined_stored = stored.hole_free;
    // A literal starts with an own property at every index. With only defined
    // overwrites and growth, no property disappears and no new undefined
    // is stored. The boundary stays fixed even when the backing is replaced.
    for field in &program.fields {
        if flow
            .collected
            .defined_store_fields
            .contains(&field.identity)
            && let FieldInitializer::Runtime(value) = &field.initializer
            && let Some(slots) = super::flow::literal_slots(value)
            && let Ok(length) = i32::try_from(slots)
        {
            analysis.stored_prefixes.insert(field.identity, length);
        }
    }
    analysis.fresh_dense = flow
        .collected
        .filled
        .iter()
        .filter(|id| !analysis.allocations.contains(id) && !analysis.unsure.contains(id))
        .copied()
        .collect();
    analysis.known_density = known_array_densities(program, &flow, &analysis);
    // The unconditional storage choice remains unchanged. Only the semantic
    // proof of a copy or an element walk may depend on a checked wire contract.
    analysis.descriptor_presence =
        descriptor_presence(program, index, &flow.collected, |origins| {
            storage(&flow_of(FlowPurpose::Storage, origins))
        });
    let copies = flow.collected.host_copies.clone();
    let groups = wire_assumptions(
        program,
        received_arguments,
        allow_result_contracts,
        &copies,
        index,
        observes_log.then_some(&mut analysis.wire_copies),
    );
    let operands = copy_operands(program);
    let sent = sent_arrays(program);
    let ordinary_copy = |op: &Expr| analysis.hole_free.holds_at(op);
    let ordinary_send = |array: &Expr| analysis.hole_free_to_send(array);
    let ordinary_walk = |walk: &Expr| admitted(&analysis.never_lacking, walk);
    let without = operands.iter().filter(|op| ordinary_copy(op)).count()
        + walked.iter().filter(|walk| ordinary_walk(walk)).count();
    let sendable = sent.iter().filter(|array| ordinary_send(array)).count();
    let needed = without < operands.len() + walked.len();
    if groups.is_empty() || !needed && sendable == sent.len() {
        return analysis;
    }
    let mut copied_assuming = |assumed: &HashSet<ExprId>, sent: &[Expr]| {
        // Entry occupancy of a projected leaf refines the semantic
        // element walk below. It is not a storage proof for copying a
        // row whose identity the storage solve does not track.
        flow.collected.assumed_host_present.clone_from(assumed);
        flow.collected
            .assumed_host_present
            .retain(|id| !flow.collected.leaves.contains(id));
        let found = storage(&flow);
        let places = found.hole_free;
        let mut never_lacking = if !semantic_references {
            found.never_lacking
        } else {
            semantic_layout(&flow).never_lacking
        };
        // Every trial must use exactly its own checked inputs, including
        // when a walk needs the more precise record and parameter origins.
        if let Some(semantic) = &mut semantic_flow
            && walked
                .iter()
                .any(|walk| !ordinary_walk(walk) && !admitted(&never_lacking, walk))
        {
            semantic.collected.assumed_host_present.clone_from(assumed);
            never_lacking.semantic = Some(semantic_layout(semantic).never_lacking.direct);
        }
        let count = operands
            .iter()
            .filter(|op| ordinary_copy(op) || places.holds_at(op))
            .count()
            + walked
                .iter()
                .filter(|walk| ordinary_walk(walk) || admitted(&never_lacking, walk))
                .count()
            + sent
                .iter()
                .filter(|array| ordinary_send(array) || places.holds_for_value(array, true))
                .count();
        (places, never_lacking, count)
    };
    // Why the sent arrays come second and rest on inputs alone: a call that passes a peer's result
    // on would otherwise demand of the peer what its receiver may not need.
    let inputs: Vec<_> = groups
        .iter()
        .filter(|group| matches!(group, WireAssumption::Input(_)))
        .cloned()
        .collect();
    let mut chosen = needed
        .then(|| {
            let mut solve = |assumed: &HashSet<ExprId>| copied_assuming(assumed, &[]);
            select_wire_assumptions(groups, &copies, &mut solve, without)
        })
        .flatten();
    let on_inputs = chosen.as_ref().is_none_or(|(_, _, selected)| {
        selected
            .iter()
            .all(|assumption| matches!(assumption, WireAssumption::Input(_)))
    });
    if on_inputs && sendable < sent.len() && !inputs.is_empty() {
        let mut solve = |assumed: &HashSet<ExprId>| copied_assuming(assumed, &sent);
        chosen = select_wire_assumptions(inputs, &copies, &mut solve, without + sendable);
    }
    if let Some((places, never_lacking, selected)) = chosen {
        for assumption in selected {
            match assumption {
                WireAssumption::Input(export) => analysis.hole_free_arguments.extend(export),
                WireAssumption::Result(helper, _) => {
                    analysis.demanded_result_calls.insert(helper);
                }
            }
        }
        analysis.copied_hole_free = places;
        analysis.never_lacking_received = Some(never_lacking);
    }
    analysis
}

fn descriptor_presence(
    program: &Program,
    index: Option<&typeudon_hir::flow::Index<'_>>,
    collected: &Collect,
    before_publication: impl FnOnce(&HashSet<ExprId>) -> Analysis,
) -> HashSet<BindingId> {
    let mut present = HashSet::default();
    // A direct allocation has no prior holder. A whole-program absence
    // proof for a published local cannot be recovered by subtracting its
    // last call: an earlier call may already have changed that same array.

    let spread: HashSet<_> = collected.spreads.iter().map(|(id, _, _)| *id).collect();
    let dense_literal = |id| {
        collected.scalar_literals.contains(&id)
            && !collected.absent_literals.contains(&id)
            && !spread.contains(&id)
    };
    for helper in program.behaviour_call_abis.keys() {
        let Some(function) = program.functions.get(helper) else {
            continue;
        };
        for parameter in &function.parameters {
            if let Some(inputs) = collected.initializers.get(&parameter.binding)
                && !inputs.is_empty()
                && inputs.iter().all(|source| {
                    matches!(source, Source::Allocation(id)
                    if dense_literal(*id))
                })
            {
                present.insert(parameter.binding);
            }
        }
    }
    // Storage stays sparse. Only the semantic proof at the first
    // publication can exclude the subsequent foreign writes.
    if let Some(index) = index
        && !program.behaviour_call_abis.is_empty()
    {
        let first =
            super::publication::first_arguments(index, collected, dense_literal, &mut present);
        if !first.is_empty() {
            let origins = first.values().flatten().map(|(id, _)| *id).collect();
            let local = before_publication(&origins);
            for (binding, args) in first {
                if args.iter().all(|(_, arg)| local.hole_free.holds_at(arg)) {
                    present.insert(binding);
                }
            }
        }
    }
    present
}

/// One independently enforceable direction of the existing Behaviour ABI.
#[derive(Clone)]
enum WireAssumption {
    Input(Vec<ExprId>),
    Result(FunctionId, Vec<ExprId>),
}
impl WireAssumption {
    fn copies(&self) -> &[ExprId] {
        match self {
            Self::Input(ids) => ids,
            Self::Result(_, ids) => ids,
        }
    }
}

fn wire_assumptions(
    program: &Program,
    received: &[&[ExprId]],
    allow_results: bool,
    host_copies: &HashSet<ExprId>,
    index: Option<&typeudon_hir::flow::Index<'_>>,
    mut wire_copies: Option<&mut HashSet<ExprId>>,
) -> Vec<WireAssumption> {
    let mut groups: Vec<_> = received
        .iter()
        .filter(|ids| ids.iter().any(|id| host_copies.contains(id)))
        .map(|ids| WireAssumption::Input(ids.to_vec()))
        .collect();
    if let Some(wire) = wire_copies.as_deref_mut() {
        wire.extend(
            received
                .iter()
                .flat_map(|ids| ids.iter().copied())
                .filter(|id| host_copies.contains(id)),
        );
    }
    if (allow_results && index.is_some()) || wire_copies.is_some() {
        let repeated: HashSet<_> = index
            .filter(|_| allow_results)
            .into_iter()
            .flat_map(|index| index.repeated())
            .filter_map(|repeat| {
                if let typeudon_hir::flow::Repeated::Expr(id) = repeat {
                    Some(*id)
                } else {
                    None
                }
            })
            .collect();
        let mut results: Vec<_> = program
            .behaviour_call_abis
            .iter()
            .filter_map(|(helper, call)| {
                if call.scalar_array_reads.is_empty() && wire_copies.is_none() {
                    return None;
                }
                let function = program.functions.get(helper)?;
                let actual: HashSet<_> = behaviour_result::scalar_decoders(function)
                    .into_iter()
                    .collect();
                // A local physical descriptor built by an actual peer result
                // decoder is not an ordinary local source. Keep the source
                // contract even without permission to assume result presence.
                if let Some(wire) = wire_copies.as_deref_mut() {
                    wire.extend(
                        actual
                            .iter()
                            .map(|read| read.allocation)
                            .filter(|id| host_copies.contains(id)),
                    );
                }
                if !allow_results {
                    return None;
                }
                let index = index?;
                let unit = index.function_unit(*helper)?;
                let mut ids: Vec<_> = call
                    .scalar_array_reads
                    .iter()
                    .filter(|read| {
                        actual.contains(read)
                            && [read.allocation, read.positions, read.presence]
                                .iter()
                                .all(|&id| {
                                    index.expr_unit(id) == Some(unit) && !repeated.contains(&id)
                                })
                            && host_copies.contains(&read.allocation)
                    })
                    .map(|read| read.allocation)
                    .collect();
                ids.sort_unstable();
                ids.dedup();
                (!ids.is_empty()).then_some((*helper, ids))
            })
            .collect();
        results.sort_unstable();
        groups.extend(
            results
                .into_iter()
                .map(|(helper, allocation)| WireAssumption::Result(helper, allocation)),
        );
    }
    groups
}

type WireProof = (Places, WalkProof, usize);

/// Removing equally redundant assumptions one at a time keeps the exact
/// final proved set enforceable. Removing all individually redundant groups
/// at once could keep a proof that no surviving published contract justifies.
fn select_wire_assumptions(
    groups: Vec<WireAssumption>,
    host_copies: &HashSet<ExprId>,
    solve: &mut impl FnMut(&HashSet<ExprId>) -> WireProof,
    without: usize,
) -> Option<(Places, WalkProof, Vec<WireAssumption>)> {
    let mut selected: Vec<_> = groups.into_iter().map(Some).collect();
    let assumed = |selected: &[Option<WireAssumption>]| {
        selected
            .iter()
            .flatten()
            .flat_map(WireAssumption::copies)
            .filter(|id| host_copies.contains(id))
            .copied()
            .collect()
    };
    let (mut places, mut never, count) = solve(&assumed(&selected));
    if count <= without {
        return None;
    }
    for position in (0..selected.len()).rev() {
        let removed = selected[position].take();
        let (trial_places, trial_never, trial_count) = solve(&assumed(&selected));
        if trial_count == count {
            places = trial_places;
            never = trial_never;
        } else {
            selected[position] = removed;
        }
    }
    Some((places, never, selected.into_iter().flatten().collect()))
}

/// Operands requiring every element to be defined, operands that skip holes, and those of them
/// whose element type rules `undefined` out.
fn walked_operands(
    program: &Program,
    live: &dyn Fn(FunctionId) -> bool,
) -> (Vec<Expr>, Vec<Expr>, Vec<Expr>, bool) {
    #[derive(Default)]
    struct Walked(Vec<Expr>, Vec<Expr>, Vec<Expr>, bool);
    impl Visit for Walked {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::ForOf {
                binding, iterable, ..
            } = &stmt.kind
                && binding.presence() == WalkPresence::RequireNeverLacking
            {
                self.0.push(iterable.clone());
                self.3 |= binding.observation() == Some(IterationObservation::ClosedLog);
            }
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call {
                target: CallTarget::Host(operation),
                receiver: Some(array),
                ..
            } = &expr.kind
            {
                if *operation == HostCall::ArrayRequireNeverLacking {
                    self.0.push(array.as_ref().clone());
                } else if *operation == HostCall::ArrayRequireNoStoredUndefined
                    || *operation == HostCall::ArrayRequireUniformUnset
                {
                    self.1.push(array.as_ref().clone());
                } else if *operation == HostCall::ArrayRequireNoUndefinedStoredHere {
                    self.2.push(array.as_ref().clone());
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Walked::default();
    visit::reachable_program(&mut found, program, live);
    (found.0, found.1, found.2, found.3)
}

/// The operands of the spreads and `Array.from` copies of a program.
fn copy_operands(program: &Program) -> Vec<Expr> {
    #[derive(Default)]
    struct Operands(Vec<Expr>);
    impl Visit for Operands {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Array { items, .. } = &expr.kind {
                for item in items {
                    match item {
                        ArrayItem::Spread(value) => self.0.push(value.clone()),
                        ArrayItem::Element(_) | ArrayItem::Guarded { .. } => {}
                    }
                }
            }
            if let ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayCopy),
                receiver: Some(source),
                ..
            } = &expr.kind
            {
                self.0.push(source.as_ref().clone());
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Operands::default();
    visit::initializers(&mut found, program);
    visit::program(&mut found, program);
    found.0
}

/// The arrays that a call hands to another program, whose export may require them without a hole.
fn sent_arrays(program: &Program) -> Vec<Expr> {
    #[derive(Default)]
    struct Sent(Vec<Expr>);
    impl Visit for Sent {
        fn expr(&mut self, expr: &Expr) {
            if let Some((target, arguments)) = expr.direct_construction()
                && target.scalar_array_transfer() == Some(ScalarArrayTransfer::Sent)
            {
                self.0.extend(arguments.first().cloned());
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Sent::default();
    let mut helpers: Vec<_> = program.behaviour_call_abis.keys().collect();
    helpers.sort_unstable();
    for function in helpers
        .into_iter()
        .filter_map(|id| program.functions.get(id))
    {
        visit::function(&mut found, function);
    }
    found.0
}

/// What places a store inside its array.
#[derive(Clone, Copy)]
struct Bounds<'a> {
    extents: &'a array_extents::Analysis,
    ranges: &'a integer_ranges::Analysis,
    loops: &'a crate::array_loops::Analysis,
    mutations: &'a crate::array_mutation::Analysis,
    field_minima: &'a HashMap<ExprId, u32>,
    parameter_minima: &'a HashMap<BindingId, u32>,
}

/// What one density solve reads: where every array flows, the analyses that place a store inside
/// its array, and the way the solve counts a hole.
#[derive(Clone, Copy)]
struct Context<'a> {
    collected: &'a Collect,
    seeds: &'a Vec<(Location, Option<ExprId>)>,
    origins: &'a HashMap<Location, HashSet<Option<ExprId>>>,
    origins_traced: &'a HashMap<Location, HashSet<Option<ExprId>>>,
    uncalled_parameters: &'a HashSet<BindingId>,
    program: &'a Program,
    extents: &'a array_extents::Analysis,
    ranges: &'a integer_ranges::Analysis,
    calls: &'a crate::call_graph::Analysis,
    loops: &'a crate::array_loops::Analysis,
    mutations: &'a crate::array_mutation::Analysis,
    diagnostics: &'a Diagnostics,
    field_minima: &'a HashMap<ExprId, u32>,
    parameter_minima: &'a HashMap<BindingId, u32>,
    /// The allocations that are elements of arrays the solve cannot name: what a store through an
    /// element read of such an array can reach.
    nested_rows: &'a HashSet<ExprId>,
    /// The array allocations a field, element or pool can hand out, which an unplaced store
    /// through a reference array read may reach.
    held_arrays: &'a HashSet<ExprId>,
    /// The lengths every row of a grid has at least.
    grids: &'a crate::grid_rows::Analysis,
    /// Whether storing an `undefined` (a literal element, a push, an index write, or an element
    /// read from a hole) makes an array one that can have a hole.
    absent_is_hole: bool,
    /// Whether no index store goes past the end of an array, so none leaves a hole.
    stores_stay_inside: bool,
    /// The semantic never-lacking query, not a choice of storage representation.
    semantic_references: bool,
}
impl<'a> Context<'a> {
    fn bounds(self) -> Bounds<'a> {
        Bounds {
            extents: self.extents,
            ranges: self.ranges,
            loops: self.loops,
            mutations: self.mutations,
            field_minima: self.field_minima,
            parameter_minima: self.parameter_minima,
        }
    }
}
/// The allocations the seeds and the index stores make sparse or holey, before a hole spreads.
struct Writes<'a> {
    sparse: HashSet<ExprId>,
    holey: HashSet<ExprId>,
    /// The allocations an index store reaches, which a field or module variable keeps sparse.
    grown: HashSet<ExprId>,
    /// The allocations written at an index nothing proves inside them.
    unproven: HashSet<ExprId>,
    written_in_place: HashSet<ExprId>,
    written_copies: HashSet<ExprId>,
    holey_written_copies: HashSet<ExprId>,
    copy_inputs_of: HashMap<ExprId, &'a Vec<Source>>,
    /// The arrays of every store proven inside its array.
    inside_writes: Vec<Vec<Source>>,
    untraced_stores: bool,
    /// The allocations that a store of a possibly `undefined` value reaches.
    given_absent: HashSet<ExprId>,
    /// The same through a name that another program may hold.
    received_absent: HashSet<ExprId>,
    /// The allocations a field or module variable holds. Only a proven single owner can keep
    /// the sparse descriptor of a record array.
    held: HashSet<ExprId>,
    /// The literals of references that a store may leave a hole in, and that take the sparse
    /// storage for it.
    gapped: HashSet<ExprId>,
}
/// What the hole fixpoint adds beside `Writes`: the places widened to the sparse storage and the
/// copies that can lack an element.
struct Spread {
    widened: HashSet<Location>,
    sparse_copies: HashSet<ExprId>,
    holey_copies: HashSet<ExprId>,
    /// The locations a recursive function's parameter reaches, unknown to the backend.
    reached: HashSet<Location>,
}
#[allow(clippy::too_many_arguments)]
fn solve(
    flow: &Flow,
    program: &Program,
    extents: &array_extents::Analysis,
    ranges: &integer_ranges::Analysis,
    calls: &crate::call_graph::Analysis,
    loops: &crate::array_loops::Analysis,
    mutations: &crate::array_mutation::Analysis,
    diagnostics: &Diagnostics,
    field_minima: &HashMap<ExprId, u32>,
    parameter_minima: &HashMap<BindingId, u32>,
    nested_rows: &HashSet<ExprId>,
    held_arrays: &HashSet<ExprId>,
    grids: &crate::grid_rows::Analysis,
    absent_is_hole: bool,
    stores_stay_inside: bool,
    semantic_references: bool,
) -> Analysis {
    let Flow {
        collected,
        seeds,
        origins,
        origins_traced,
        uncalled_parameters,
    } = flow;
    let context = Context {
        collected,
        seeds,
        origins,
        origins_traced,
        uncalled_parameters,
        program,
        extents,
        ranges,
        calls,
        loops,
        mutations,
        diagnostics,
        field_minima,
        parameter_minima,
        nested_rows,
        held_arrays,
        grids,
        absent_is_hole,
        stores_stay_inside,
        semantic_references,
    };
    let (writes, spread) = spread(context, writes(context));
    places(context, writes, spread)
}
/// Seeds the sparse and holey allocations and classifies every index store.
fn writes(cx: Context<'_>) -> Writes<'_> {
    let Context {
        collected,
        origins,
        ranges,
        absent_is_hole,
        ..
    } = cx;
    let mut sparse: HashSet<ExprId> = HashSet::default();
    sparse.extend(collected.absent_literals.iter().copied());
    sparse.extend(collected.sized_empty.iter().copied());
    sparse.extend(collected.host_copies.iter().copied());
    // The allocations written at an index nothing proves inside them. A field or module variable
    // admits such a write only through the sparse capability, so it keeps that capability.
    let grown: HashSet<ExprId> = HashSet::default();
    // The allocations written at an index that neither the loop analysis nor the index's range
    // proves inside them. One that keeps the sparse capability admits such a write past its end,
    // which leaves a hole at the positions between.
    let unproven: HashSet<ExprId> = HashSet::default();
    // The allocations written at such an index through an expression that is the allocation
    // itself, which `unproven` leaves out.
    let written_in_place: HashSet<ExprId> = HashSet::default();
    // The `slice` and `concat` results written at such an index.
    let written_copies: HashSet<ExprId> = HashSet::default();
    // The copies written at an index that may leave a hole in them.
    let mut holey_written_copies: HashSet<ExprId> = HashSet::default();
    // The allocations that really can have a hole, apart from the widening above.
    // A nullable literal needs flags even for a stored null. Only undefined
    // and real gaps invalidate a walk that consumes the nullable element.
    let mut holey: HashSet<ExprId> = if collected.sources.semantic_walk {
        collected.undefined_literals.clone()
    } else if absent_is_hole {
        collected.absent_literals.clone()
    } else {
        HashSet::default()
    };
    holey.extend(collected.holes.iter().copied());
    holey.extend(
        collected
            .host_copies
            .difference(&collected.assumed_host_present)
            // Native nullable conversion visits every native position. The
            // storage solve must keep its null flags; only semantic walks
            // distinguish those occupied nulls from holes or undefined.
            .filter(|id| {
                !collected.sources.semantic_walk || !collected.native_null_copies.contains(id)
            })
            .copied(),
    );
    // Why a store into a copy widens the copy's inputs: the backend gives a `slice` or `concat`
    // result the density of what it copies, so the copy itself has no allocation to widen.
    let copy_inputs_of: HashMap<ExprId, &Vec<Source>> = collected
        .copies
        .iter()
        .map(|(copy, inputs)| (*copy, inputs))
        .collect();
    // The allocations that a store of a possibly `undefined` value reaches.
    let mut given_absent: HashSet<ExprId> = HashSet::default();
    // Those that a store of another program may reach.
    let mut received_absent: HashSet<ExprId> = HashSet::default();
    for (source, is_hole, absent, received) in collected
        .sparse_destinations
        .iter()
        .copied()
        .map(|source| (source, true, false, false))
        .chain(
            collected
                .received_absent
                .iter()
                .map(|source| (*source, absent_is_hole, true, true)),
        )
        .chain(
            collected
                .absent_stores
                .iter()
                .copied()
                .filter(|(_, index)| index.is_none_or(|id| !ranges.numeric_property_range(id)))
                .map(|(source, _)| (source, absent_is_hole, true, false)),
        )
    {
        let given = if received {
            &mut received_absent
        } else {
            &mut given_absent
        };
        let mut pending: Vec<ExprId> = Vec::new();
        let mut seen: HashSet<ExprId> = HashSet::default();
        match source {
            Source::Allocation(origin) if copy_inputs_of.contains_key(&origin) => {
                // A published copy can replace its backing. Its inputs may need
                // flags for the copy operation, but no store reaches them.
                sparse.extend(copied_allocations(origin, &copy_inputs_of, origins));
                holey_written_copies.insert(origin);
                given.insert(origin);
            }
            Source::Allocation(origin) => pending.push(origin),
            Source::Location(location) => pending.extend(
                origins
                    .get(&location)
                    .into_iter()
                    .flatten()
                    .filter_map(|origin| *origin),
            ),
            Source::Copy(copy) => pending.push(copy),
            // `new Array(n).fill(undefined)`: the slots already have flags and stay unset, but
            // from now on they are stored elements.
            Source::Hole(origin) if absent => {
                given.insert(origin);
            }
            Source::Hole(_) | Source::Unknown => {}
        }
        while let Some(origin) = pending.pop() {
            if !seen.insert(origin) {
                continue;
            }
            sparse.insert(origin);
            if absent {
                given.insert(origin);
            }
            if is_hole {
                holey.insert(origin);
            }
            let Some(inputs) = copy_inputs_of.get(&origin) else {
                continue;
            };
            for input in inputs.iter() {
                match input {
                    Source::Allocation(id) | Source::Copy(id) => pending.push(*id),
                    Source::Location(location) => pending.extend(
                        origins
                            .get(location)
                            .into_iter()
                            .flatten()
                            .filter_map(|origin| *origin),
                    ),
                    Source::Hole(_) | Source::Unknown => {}
                }
            }
        }
    }
    let held = origins
        .iter()
        .filter(|(location, _)| {
            matches!(
                location,
                Location::Field(_) | Location::ObjectField(_) | Location::Module(_)
            )
        })
        .flat_map(|(_, allocations)| allocations.iter().flatten().copied())
        .collect();
    let mut writes = Writes {
        held,
        gapped: HashSet::default(),
        sparse,
        holey,
        grown,
        unproven,
        written_in_place,
        written_copies,
        holey_written_copies,
        copy_inputs_of,
        given_absent,
        received_absent,
        inside_writes: Vec::new(),
        untraced_stores: false,
    };
    // Why restored afterwards rather than not recorded: the run that takes every store as inside
    // still needs the storage each store asks for, and only leaves out the holes it would open.
    let before = cx.stores_stay_inside.then(|| {
        (
            writes.holey.clone(),
            writes.unproven.clone(),
            writes.holey_written_copies.clone(),
        )
    });
    for (inputs, array, index, index_origin) in collected.writes.iter().cloned() {
        // Own properties need their table, but never ask for element growth or leave holes.
        // Retain the untraced storage warning for a possibly shared receiver.
        if collected.property_indices.contains(&index) || ranges.numeric_property_range(index) {
            writes.untraced_stores |= store_reaches_untraced(&inputs, origins);
        } else {
            store(cx, &mut writes, inputs, array, index, index_origin);
        }
    }
    if let Some((holey, unproven, holey_written_copies)) = before {
        writes.holey = holey;
        writes.unproven = unproven;
        writes.holey_written_copies = holey_written_copies;
    }
    writes
}
/// Adds to `into` the allocations the arrays of `sources` were made by.
fn extend_allocations(
    sources: &[Source],
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    into: &mut HashSet<ExprId>,
) {
    for source in sources {
        match source {
            Source::Allocation(origin) => {
                into.insert(*origin);
            }
            Source::Location(location) => {
                into.extend(origins.get(location).into_iter().flatten().flatten());
            }
            Source::Hole(_) | Source::Copy(_) | Source::Unknown => {}
        }
    }
}
/// Marks the semantic holes an unplaced reference-array store can open. A copy's
/// written holes belong to the copy, not the arrays it reads.
fn mark_reference_gaps(
    cx: Context<'_>,
    inputs: &[Source],
    copy_inputs_of: &HashMap<ExprId, &Vec<Source>>,
    array: ExprId,
    (holey, holey_written_copies): (&mut HashSet<ExprId>, &mut HashSet<ExprId>),
) {
    if !cx.semantic_references {
        return;
    }
    let Context {
        collected, origins, ..
    } = cx;
    let receiver_reference = collected.reference_writes.contains(&array);
    // A semantic hole belongs to the written array, not to the input of a copy.
    for source in inputs {
        match source {
            Source::Allocation(origin) | Source::Hole(origin) => {
                if collected.reference_arrays.contains(origin) {
                    holey.insert(*origin);
                }
            }
            Source::Location(location) => {
                for origin in origins.get(location).into_iter().flatten().flatten() {
                    if collected.reference_arrays.contains(origin) {
                        holey.insert(*origin);
                    }
                    if copy_inputs_of.contains_key(origin)
                        && (receiver_reference
                            || copied_allocations(*origin, copy_inputs_of, origins)
                                .iter()
                                .any(|id| collected.reference_arrays.contains(id)))
                    {
                        holey_written_copies.insert(*origin);
                    }
                }
            }
            Source::Copy(copy) => {
                if receiver_reference
                    || copied_allocations(*copy, copy_inputs_of, origins)
                        .iter()
                        .any(|id| collected.reference_arrays.contains(id))
                {
                    holey_written_copies.insert(*copy);
                }
            }
            Source::Unknown => {}
        }
    }
}
/// Classifies the index store `array[index]`: whether it stays inside the arrays it reaches, and
/// which of them it widens to the sparse storage or leaves a hole in.
fn store<'a>(
    cx: Context<'a>,
    writes: &mut Writes<'a>,
    inputs: Vec<Source>,
    array: ExprId,
    index: ExprId,
    index_origin: Origin,
) {
    let Context {
        collected,
        origins,
        extents,
        ranges,
        loops,
        mutations,
        field_minima,
        parameter_minima,
        absent_is_hole,
        ..
    } = cx;
    let Writes {
        sparse,
        holey,
        grown,
        unproven,
        written_in_place,
        written_copies,
        holey_written_copies,
        copy_inputs_of,
        inside_writes,
        untraced_stores,
        held,
        gapped,
        ..
    } = writes;
    // Why a store at or below the length leaves no hole: it overwrites an element or appends
    // the one that follows the last. The backend extends the array there without the sparse
    // capability, as `push` does, so the write is not one that the capability admits. It
    // still counts as inside for the arrays that share its storage.
    if appends_in_place(ranges, array, index, mutations.stable_expr(array)) {
        inside_writes.push(inputs.clone());
        return;
    }
    // A field that receives a native array is hole free by construction, so a write the loop
    // analysis proves inside it needs no sparse capability: storing one would be refused at
    // the incoming copy, which cannot carry an absent element.
    let received = !inputs.is_empty()
        && inputs.iter().all(|source| match source {
            Source::Location(location) => origins.get(location).is_some_and(|set| {
                set.iter()
                    .flatten()
                    .any(|origin| collected.native.contains(origin))
            }),
            _ => false,
        });
    if received && loops.contains(array, index) && mutations.stable_expr(array) {
        return;
    }
    // Why the array must never shrink for the length too: the length is the one it had when the
    // array operand was read, and the stored value is evaluated after that (`a[2] =
    // a.splice(0, 3).length` stores past the end of an emptied array).
    // Why the room relation alone, with no allocation analysis: the walk drops a length relation
    // at every shortening, so a store it leaves below the length lands inside whatever else
    // shrinks the array elsewhere. Why the index range too: the relation bounds the index from
    // above only, and a negative one stores a property that is no element.
    // Why never inside through `flag ? array : null`: the backend joins the density of the
    // choice with the unrecorded one of `null`, so it needs what an unproven store records.
    let through_choice = inputs.iter().any(|source| {
        matches!(source, Source::Location(location)
            if collected.chosen_against_null.contains(location))
    });
    let inside = !through_choice && store_inside(cx.bounds(), array, index);
    if inside {
        inside_writes.push(inputs.clone());
    } else {
        record_unproven(
            cx,
            (array, index, index_origin),
            (&inputs, through_choice),
            (sparse, holey),
            (unproven, written_in_place, written_copies),
            untraced_stores,
        );
    }
    // Why every allocation here, not only an empty one: a write past the end of any array
    // leaves a hole at the positions between, whatever value it stores. The run that counts
    // a stored `undefined` as no hole has no other way to see that.
    if !absent_is_hole && !inside {
        extend_allocations(&inputs, origins, holey);
    }
    // Whatever the index proves, a write is what the sparse capability admits to a field or a
    // module variable, so the arrays it reaches keep that capability.
    extend_allocations(&inputs, origins, grown);
    // Why no widening below the length: the store overwrites an element and leaves no hole.
    if stored_below_length(ranges, array, index) {
        return;
    }
    // Why the inputs of a copy: a `slice` or `concat` result takes the density of what it
    // copies, so a write past its end can only extend it when those inputs keep the sparse
    // capability.
    let allocations_of = |source: Source| -> Vec<ExprId> {
        match source {
            Source::Allocation(origin) => vec![origin],
            Source::Location(location) => origins
                .get(&location)
                .into_iter()
                .flatten()
                .filter_map(|origin| *origin)
                .flat_map(|origin| with_copied(origin, copy_inputs_of, origins))
                .collect(),
            Source::Copy(copy) => copied_allocations(copy, copy_inputs_of, origins),
            Source::Hole(_) | Source::Unknown => Vec::new(),
        }
    };
    let Some(range) = ranges.get(index).filter(|range| range.growth_index()) else {
        // Why the sparse capability without a hole: a key that may be `undefined` is stored as
        // a property when it is, and the backend finds that property in the dictionary only
        // of an array that has the capability. The array stays hole free, since every other
        // key is inside it.
        if inside && ranges.get(index).is_none() && !loops.contains(array, index) {
            for origin in inputs.iter().copied().flat_map(allocations_of) {
                if !collected.reference_arrays.contains(&origin)
                    && !collected.native.contains(&origin)
                {
                    sparse.insert(origin);
                }
            }
        }
        if inside || collected.literal_indices.contains(&index) {
            return;
        }
        // Why every allocation and not only an empty one: no proof places this index inside
        // any array, so the backend reads and stores it by a runtime test that a store past
        // the end of the array extends, which needs the sparse capability and may leave a
        // hole. An array of references has no storage for either and keeps its refusal.
        for origin in inputs.iter().copied().flat_map(allocations_of) {
            if !collected.reference_arrays.contains(&origin) && !collected.native.contains(&origin)
            {
                sparse.insert(origin);
                holey.insert(origin);
            }
        }
        let gaps = (holey, holey_written_copies);
        mark_reference_gaps(cx, &inputs, copy_inputs_of, array, gaps);
        return;
    };
    // Preserve an existing dense-write proof, including symbolic incoming
    // minima which a complete caller contract may supply. This query only
    // decides whether to widen storage; it never certifies an array access.
    let known_minimum = extents
        .minimum(array, |binding| {
            parameter_minima.get(&binding).copied().unwrap_or(0)
        })
        .into_iter()
        .chain(field_minima.get(&array).copied())
        .max();
    let possible_minimum = known_minimum.unwrap_or(0);
    // A lower bound from the receiver read or a relation at the index can be
    // stale at the store. Even a non-empty allocation needs flags when the
    // assignment itself can shrink it past the saved position.
    let can_open_gap = range.max > 0
        && !inside
        && !mutations.stable_expr(array)
        && mutations.shrinking_store(array);
    if !can_open_gap && (range.max as u32) < possible_minimum {
        return;
    }
    // A write the loop analysis proves inside the array keeps the sparse capability (callers
    // that disagree about the array's density must still agree on its storage) but leaves no
    // hole, so the array stays hole free.
    let leaves_hole = !(loops.contains(array, index) && mutations.stable_expr(array));
    // Why a non-empty allocation is placed only by a fact this pass has (a relation, a draw
    // below the length): the backend gives a write no such fact places a runtime test that a
    // store past the end faults, and an array that stays Dense has no storage for the hole that
    // store would leave, so the array has to keep the sparse capability. Why not an unknown
    // minimum length as a reason to leave it Dense: a program that stores past the end after a
    // removal would fault where ECMAScript extends the array.
    let placed_elsewhere = !can_open_gap && ranges.below_length(array);
    let copy_placed = |copy: ExprId| {
        if can_open_gap {
            return false;
        }
        ranges.below_length(array)
            || (mutations.stable_expr(array)
                && collected
                    .copy_minimum
                    .get(&copy)
                    .is_some_and(|least| (range.max as u32) < *least))
    };
    // Equality with a stable minimum can append one element but cannot open a gap.
    // The same shrinking-store proof that protects the minimum's strict bound above
    // is required here. This fact concerns presence, not the allocation's storage.
    let reference_gap = |origin: &ExprId| {
        cx.semantic_references
            && collected.reference_arrays.contains(origin)
            && leaves_hole
            && !placed_elsewhere
            && (can_open_gap || range.max as u32 > possible_minimum)
    };
    let widened_by_write = |origin: &ExprId| {
        collected.empty.contains(origin)
            || (!placed_elsewhere
                && !collected.reference_arrays.contains(origin)
                && !collected.native.contains(origin))
    };
    // A literal of references takes the sparse storage only for a store that can leave a hole.
    let gappable = |origin: &ExprId| {
        leaves_hole
            && !placed_elsewhere
            && collected.gappable_literals.contains_key(origin)
            && (!held.contains(origin) || collected.owned_records.contains_key(origin))
    };
    for source in inputs {
        match source {
            Source::Allocation(origin) => {
                if reference_gap(&origin) {
                    holey.insert(origin);
                }
                if gappable(&origin) {
                    gapped.insert(origin);
                }
                if widened_by_write(&origin) || gappable(&origin) {
                    sparse.insert(origin);
                    if leaves_hole {
                        holey.insert(origin);
                    }
                }
            }
            // Why not `widened_by_write`: the length of a copy is not known here, so that test
            // would take every write as placed by a proof it lacks. Why the input is made
            // holey too: the copy takes its density, and a copy has presence cells only where
            // its input has them.
            Source::Copy(copy) if !copy_placed(copy) => {
                if leaves_hole {
                    holey_written_copies.insert(copy);
                }
                for origin in copied_allocations(copy, copy_inputs_of, origins) {
                    if !collected.reference_arrays.contains(&origin)
                        && !collected.native.contains(&origin)
                    {
                        sparse.insert(origin);
                        if leaves_hole {
                            holey.insert(origin);
                        }
                    }
                }
            }
            Source::Copy(_) => {}
            Source::Hole(origin) if reference_gap(&origin) => {
                holey.insert(origin);
            }
            Source::Hole(_) | Source::Unknown => {}
            Source::Location(location) => {
                for origin in origins
                    .get(&location)
                    .into_iter()
                    .flatten()
                    .filter_map(|origin| *origin)
                {
                    if copy_inputs_of.contains_key(&origin) {
                        if !copy_placed(origin) {
                            if leaves_hole {
                                holey_written_copies.insert(origin);
                            }
                            for input in copied_allocations(origin, copy_inputs_of, origins) {
                                if !collected.reference_arrays.contains(&input)
                                    && !collected.native.contains(&input)
                                {
                                    sparse.insert(input);
                                    if leaves_hole {
                                        holey.insert(input);
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if reference_gap(&origin) {
                        holey.insert(origin);
                    }
                    if gappable(&origin) {
                        gapped.insert(origin);
                    }
                    if widened_by_write(&origin) || gappable(&origin) {
                        sparse.insert(origin);
                        if leaves_hole {
                            holey.insert(origin);
                        }
                    }
                }
            }
        }
    }
}
/// `locations` with every location an array held at one of them flows on to.
fn flows_to(collected: &Collect, mut locations: HashSet<Location>) -> HashSet<Location> {
    let mut frontier: Vec<Location> = locations.iter().copied().collect();
    while let Some(location) = frontier.pop() {
        for &target in collected.edges.get(&location).into_iter().flatten() {
            if locations.insert(target) {
                frontier.push(target);
            }
        }
    }
    locations
}
/// Spreads a hole through copies, reads, `map` results and spreads, and widens the places that
/// keep one storage for every array they hold, until nothing changes.
fn spread<'a>(cx: Context<'a>, writes: Writes<'a>) -> (Writes<'a>, Spread) {
    let Context {
        collected,
        origins,
        program,
        calls,
        mutations,
        absent_is_hole,
        ..
    } = cx;
    let Writes {
        mut sparse,
        mut holey,
        grown,
        unproven,
        written_in_place,
        written_copies,
        holey_written_copies,
        copy_inputs_of,
        inside_writes,
        untraced_stores,
        given_absent,
        received_absent,
        held,
        mut gapped,
    } = writes;
    widen_shared_empties(collected, origins, &inside_writes, &mut sparse);
    // Behaviour fields and globals retain one density capability across writes. A location whose
    // arrays include one that can have a hole, or one from an unknown origin, is widened with
    // every array that reaches it, and so is any other location such an array reaches. A
    // location that is not widened keeps its elements present.
    // The `slice` and `concat` results whose inputs can have a hole. They stay out of `sparse` and
    // `holey`: those widen storage and refuse a spread, and a copy of an array whose origin the
    // analysis cannot trace is accepted there. The `map` test asks for them alone.
    // What a parameter of a recursive function holds is as unknown to the backend as a copy
    // (an Unknown density unless every incoming array is sparse), and so is every location it
    // reaches.
    // A parameter that holds references is not one of them: the backend normalizes its Unknown
    // density to Dense, because no storage can hold a hole in an array of references.
    let reached: HashSet<Location> = program
        .functions
        .iter()
        .filter(|(function, _)| calls.recursive(**function))
        .flat_map(|(_, function)| &function.parameters)
        .filter(|parameter| {
            matches!(
                parameter.ty.payload,
                Some(PayloadKind::Array(kind)) if !kind.is_reference()
            )
        })
        .map(|parameter| Location::Local(parameter.binding))
        .collect();
    let reached = flows_to(collected, reached);
    // Why a call result of these is unknown: the backend gives a return inside a `try` with a
    // `finally` the `Unknown` class, and joins a recursive function's own result, which a cycle
    // erases, into what it returns. Why every location such a result reaches: the backend keeps
    // `Unknown` through a local that holds it and through a function that returns it on.
    let unknown_results: HashSet<Location> = program
        .functions
        .keys()
        .filter(|function| {
            calls.recursive(**function) || collected.finally_returns.contains(function)
        })
        .map(|function| Location::Return(*function))
        .collect();
    let unknown_results = flows_to(collected, unknown_results);
    let unknown_parameters: HashSet<BindingId> = collected
        .parameters
        .iter()
        .filter(|(function, _)| !calls.recursive(**function))
        .flat_map(|(_, parameters)| parameters.iter().map(|(binding, _)| *binding))
        .collect();
    let recursive_parameters: HashSet<BindingId> = collected
        .parameters
        .iter()
        .filter(|(function, _)| calls.recursive(**function))
        .flat_map(|(_, parameters)| parameters.iter().map(|(binding, _)| *binding))
        .collect();
    let classes = LocalClasses {
        collected,
        origins,
        copy_inputs_of: &copy_inputs_of,
        recursive_parameters: &recursive_parameters,
        unknown_results: &unknown_results,
        reached: &reached,
    };
    let mut sparse_copies: HashSet<ExprId> = collected.absent_copies.clone();
    sparse_copies.extend(holey_written_copies.iter().copied());
    let mut holey_copies: HashSet<ExprId> = if absent_is_hole {
        collected.absent_copies.clone()
    } else {
        HashSet::default()
    };
    holey_copies.extend(holey_written_copies.iter().copied());
    let widened = loop {
        let before = (
            sparse.len(),
            holey.len(),
            sparse_copies.len(),
            holey_copies.len(),
        );
        let copies: Vec<ExprId> = collected
            .copies
            .iter()
            .filter(|(copy, inputs)| {
                !sparse_copies.contains(copy)
                    && inputs.iter().any(|input| {
                        Density::at(
                            cx,
                            &reached,
                            (&sparse, &holey, &sparse_copies, &holey_copies),
                        )
                        .can_lack(true, input)
                    })
            })
            .map(|(copy, _)| *copy)
            .collect();
        sparse_copies.extend(copies);
        let real: Vec<ExprId> = collected
            .copies
            .iter()
            .filter(|(copy, inputs)| {
                !holey_copies.contains(copy)
                    && inputs.iter().any(|input| {
                        Density::at(
                            cx,
                            &reached,
                            (&sparse, &holey, &sparse_copies, &holey_copies),
                        )
                        .can_lack(false, input)
                    })
            })
            .map(|(copy, _)| *copy)
            .collect();
        holey_copies.extend(real);
        // An element read from an array that can lack one is absent itself, so what receives it
        // can lack one as well.
        let triggered: Vec<usize> = collected
            .conditional
            .iter()
            .enumerate()
            .filter(|(index, (_, reads))| {
                // Why a read no proof places inside also counts: past the end it is
                // `undefined`, and what receives it keeps that, so a dense destination would
                // refuse the store.
                collected.conditional_reads[*index]
                    .iter()
                    .any(|(array, at)| !store_inside(cx.bounds(), *array, *at))
                    || reads.iter().flatten().any(|input| {
                        Density::at(
                            cx,
                            &reached,
                            (&sparse, &holey, &sparse_copies, &holey_copies),
                        )
                        .can_lack(false, input)
                    })
            })
            .map(|(index, _)| index)
            .collect();
        // Why `absent_is_hole` here too: the element read from a hole is `undefined`, and what
        // stores it keeps an `undefined` element, not a hole.
        for index in triggered {
            widen_sink(
                &collected.conditional[index].0,
                origins,
                absent_is_hole,
                &mut sparse,
                &mut holey,
            );
        }
        // A `map` result has a hole wherever its source can lack an element: a source that is
        // sparse or holey, or that the program shrinks. A source of unknown origin (a copy such as
        // `slice`) is taken to have none, because the backend knows its density and makes the
        // same test; a hole that does come from one is refused there, where the result is not
        // sparse.
        widen_mapped(
            collected,
            mutations,
            origins,
            &reached,
            (&mut sparse, &mut holey),
            &sparse_copies,
        );
        // A `map` result that takes a hole is a literal a store leaves a hole in.
        gapped.extend(
            holey
                .iter()
                .filter(|id| {
                    collected.gappable_literals.contains_key(id)
                        && collected.mapped.iter().any(|(results, _, _)| {
                            results.iter().any(|result| match result {
                                Source::Allocation(origin) => origin == *id,
                                Source::Location(location) => origins
                                    .get(location)
                                    .is_some_and(|set| set.contains(&Some(**id))),
                                Source::Hole(_) | Source::Copy(_) | Source::Unknown => false,
                            })
                        })
                        && !held.contains(id)
                })
                .copied(),
        );
        // Why a literal that spreads an array that can lack an element takes the sparse storage: the
        // copy carries the flags of its source, and the backend allocates the literal before it
        // reads the source.
        for (literal, _, inputs) in &collected.spreads {
            let lacks = inputs.iter().any(|input| {
                Density::at(
                    cx,
                    &reached,
                    (&sparse, &holey, &sparse_copies, &holey_copies),
                )
                .can_lack(true, input)
            });
            if lacks {
                sparse.insert(*literal);
            }
        }
        // A local that is assigned again holds one density class as well: the backend gives it
        // the class of its initializer and refuses an assignment of another. Such a local is
        // widened only by an array that can lack an element already (a sparse one, one with a
        // hole such as `new Array(n)`, or a copy of either). Why not by an unknown origin or a
        // grown array, as storage is: the backend knows the class of each value it assigns to a
        // local, and widening the dense arrays beside a copy would make their elements absent
        // for nothing. Why not a parameter of a function that is not recursive, even one that is
        // assigned again: the backend reads it as `Unknown` when its callers disagree, without
        // refusing it, and widening would take the dense class from every array that is only
        // passed to a function a sparse one is passed to as well; a read of it tests the presence
        // cell at run time instead. A recursive function's
        // parameter is storage to the backend (`reached` above) and is widened like a local.
        // Why at all: without it a program was accepted when the arrays its local receives
        // happened to agree, which depended on what else the program declared.
        let widened = widened_locations(
            collected,
            origins,
            &grown,
            &unproven,
            &classes,
            &unknown_parameters,
            (&sparse, &holey, &sparse_copies),
        );
        for location in &widened {
            sparse.extend(origins[location].iter().filter_map(|origin| *origin));
        }
        if (
            sparse.len(),
            holey.len(),
            sparse_copies.len(),
            holey_copies.len(),
        ) == before
        {
            break widened;
        }
    };
    (
        Writes {
            sparse,
            holey,
            grown,
            unproven,
            written_in_place,
            written_copies,
            holey_written_copies,
            copy_inputs_of,
            inside_writes,
            untraced_stores,
            given_absent,
            received_absent,
            held,
            gapped,
        },
        Spread {
            widened,
            sparse_copies,
            holey_copies,
            reached,
        },
    )
}
/// `given`, the allocations a possibly `undefined` value is stored into, with those that may hold
/// one from the start and those given an element read that may find no element.
fn holding_undefined(
    cx: Context<'_>,
    mut given: HashSet<ExprId>,
    density: &Density<'_>,
) -> HashSet<ExprId> {
    let collected = cx.collected;
    given.extend(collected.undefined_literals.iter().copied());
    given.extend(collected.absent_copies.iter().copied());
    for ((sink, reads), sites) in collected
        .conditional
        .iter()
        .zip(&collected.conditional_every_read)
    {
        let absent = sites
            .iter()
            .any(|(array, at)| !store_inside(cx.bounds(), *array, *at))
            || reads
                .iter()
                .flatten()
                .any(|input| density.can_lack(false, input));
        if !absent {
            continue;
        }
        match sink {
            Sink::Literal(literal) => {
                given.insert(*literal);
            }
            Sink::Destination(_, inputs) => {
                for input in inputs {
                    match input {
                        Source::Allocation(origin)
                        | Source::Copy(origin)
                        | Source::Hole(origin) => {
                            given.insert(*origin);
                        }
                        Source::Location(location) => given.extend(
                            density
                                .origins
                                .get(location)
                                .into_iter()
                                .flatten()
                                .flatten(),
                        ),
                        Source::Unknown => {}
                    }
                }
            }
        }
    }
    given
}
/// The classes of the places an array is held in, and the allocations that need presence cells.
fn places<'a>(cx: Context<'a>, writes: Writes<'a>, spread: Spread) -> Analysis {
    let Context {
        collected,
        origins,
        origins_traced,
        absent_is_hole,
        ..
    } = cx;
    let Writes {
        sparse,
        holey,
        grown,
        unproven,
        written_in_place,
        written_copies,
        holey_written_copies: _,
        copy_inputs_of,
        given_absent,
        received_absent,
        untraced_stores,
        gapped,
        ..
    } = writes;
    let Spread {
        widened,
        sparse_copies,
        holey_copies,
        reached,
    } = spread;
    let mut dense_fields = HashSet::default();
    let mut dense_modules = HashSet::default();
    for (location, allocations) in origins {
        if widened.contains(location) || allocations.is_empty() {
            continue;
        }
        match location {
            Location::Field(id) => {
                dense_fields.insert(*id);
            }

            Location::Module(id) => {
                dense_modules.insert(*id);
            }
            _ => {}
        }
    }
    let unsure = unsure_allocations(
        collected,
        &holey,
        &unproven,
        &sparse,
        &holey_copies,
        absent_is_hole,
    );
    let Presence {
        locals: hole_free,
        storage: hole_free_storage,
        unsure,
        places: _,
    } = hole_free_places(cx, None, unsure, &holey_copies, &copy_inputs_of);
    // Why after the proof: a literal that spreads an array which may have a hole (a copy of a
    // sparse one included) is an allocation of its own, which the backend makes sparse.
    let dense_object_fields = dense_object_fields_of(
        collected,
        origins_traced,
        (&sparse, &sparse_copies),
        &grown,
        &unsure,
        &hole_free_storage.copies,
    );
    // A field holds sparse arrays only when every array that reaches it is a sparse allocation. The
    // values each location is given are followed rather than `origins`, which leaves a literal of
    // null holes untraced; a location given nothing traced falls back to `origins`.
    // A `new Array(n)` of scalars is sparse in the backend; one of references keeps a dense class.
    // Why not every allocation in `sparse`: a field that holds a copy of a native array stays
    // unclassified here, so a read of it tests the layout at run time instead of trusting a label.
    // A filled `new Array(n)` that an unproven store reached is `unsure`, and the backend gives it
    // the sparse storage as well, so it counts here: left out, a field it reaches would be neither
    // sparse nor dense and every read of it would test the layout at run time.
    let leaves_sparse = |id: &ExprId| leaves_sparse_array(id, &sparse, &unsure, collected);
    let sparse_object_fields = sparse_object_fields_of(collected, origins, &sparse, &unsure);

    let parameters: HashSet<_> = collected
        .parameters
        .values()
        .flatten()
        .filter_map(|(binding, _)| {
            let allocations = origins.get(&Location::Local(*binding))?;
            (!allocations.is_empty()
                && allocations
                    .iter()
                    .all(|origin| origin.is_some_and(|id| leaves_sparse(&id))))
            .then_some(*binding)
        })
        .collect();
    let anchored: HashSet<ExprId> = origins
        .iter()
        .filter(|(location, _)| match location {
            Location::Field(_) => widened.contains(location),
            Location::Module(_) | Location::ObjectField(_) => true,
            _ => false,
        })
        .flat_map(|(_, allocations)| allocations.iter().flatten().copied())
        .collect();
    let copy_tainted = copy_tainted_origins(origins, &copy_inputs_of, &written_copies, &unproven);
    let filled_dense: HashSet<ExprId> = collected
        .filled
        .iter()
        .copied()
        .filter(|id| {
            !sparse.contains(id)
                && !holey.contains(id)
                && !unproven.contains(id)
                && !written_in_place.contains(id)
                && !copy_tainted.contains(id)
                && !unsure.contains(id)
                && !anchored.contains(id)
        })
        .collect();
    // Why only the literals that hold an absent value stay: they were not traced before, so the
    // sparse class they never had must not come from the solve's stores into an alias, which
    // would reject the held array of references that is dense. A literal that a store may leave a
    // hole in joins them if every holder can keep its flags (`Writes::gapped`).
    let sparse: HashSet<ExprId> = sparse
        .into_iter()
        .filter(|id| {
            !collected.reference_literals.contains(id)
                || collected.absent_literals.contains(id)
                || gapped.contains(id)
                || (collected.promise_literals.contains(id)
                    && (given_absent.contains(id) || received_absent.contains(id)))
        })
        .collect();
    let mut holding_undefined = holding_undefined(
        cx,
        given_absent.clone(),
        &Density::at(
            cx,
            &reached,
            (&sparse, &holey, &sparse_copies, &holey_copies),
        ),
    );
    // Why a spread of an unproven source counts as given `undefined`: the backend refuses the
    // copy of a hole, but only after this solve, so no answer here may rest on that refusal.
    holding_undefined.extend(
        collected
            .spreads
            .iter()
            .filter_map(|(id, _, _)| unsure.contains(id).then_some(*id)),
    );
    let holding_here = holding_undefined.clone();
    // Why every array that comes from outside: what filled it is not in this program, and the
    // sender's element type may admit `undefined`. A native array holds `null` at most.
    holding_undefined.extend(
        collected
            .host_copies
            .difference(&collected.assumed_host_present)
            .filter(|id| !collected.native_null_copies.contains(id))
            .copied(),
    );
    holding_undefined.extend(received_absent.iter().copied());
    let mut lacking = holding_undefined.clone();
    lacking.extend(unsure.iter().chain(&holey_copies).copied());
    // Why every `new Array(n)` that nothing fills: one written inside a literal or an argument
    // is bound to no place, so it is in none of the sets above.
    lacking.extend(collected.constructed.difference(&collected.filled).copied());
    // Why solved even when no allocation can lack an element: whether an array of unknown origin
    // lacks one would otherwise depend on an allocation elsewhere in the program.
    let never_lacking = {
        let presence = hole_free_places(
            cx,
            Some(&collected.covered_returns),
            lacking,
            &HashSet::default(),
            &copy_inputs_of,
        );
        let mut places = presence.places;
        places.retain(|location| !matches!(location, Location::Local(_)));
        places.extend(presence.locals.into_iter().map(Location::Local));
        NeverLacking {
            sources: collected.sources.clone(),
            lacking: presence.unsure,
            places,
            copies: presence.storage.copies,
        }
    };
    // Why solved even when no allocation is given one: an array of unknown origin, such as one
    // another behaviour hands over, has no store here and may still hold an `undefined`.
    let never_given = |given| {
        let given = hole_free_places(cx, None, given, &HashSet::default(), &copy_inputs_of);
        Places {
            locals: given.locals,
            ..given.storage
        }
    };
    let never_given_undefined_here = (!holding_here.is_empty()).then(|| never_given(holding_here));
    let never_given_undefined = never_given(holding_undefined);
    Analysis {
        unproven_reads: false,
        descriptor_presence: HashSet::default(),
        map_storage: Default::default(),
        map_arrays: HashMap::default(),
        covered_reads: HashSet::default(),
        semantic_covered_reads: HashSet::default(),
        never_given_undefined,
        never_given_undefined_here,
        never_lacking: WalkProof {
            direct: never_lacking,
            semantic: None,
        },
        never_lacking_received: None,
        demanded_result_calls: HashSet::default(),
        wire_copies: HashSet::default(),
        filled_dense,
        sparse_record_fields: gapped
            .iter()
            .filter_map(|id| collected.owned_records.get(id).copied())
            .collect(),
        allocations: sparse,
        parameters,
        // `analyze` fills it once, from the run that decides the allocations.
        read_views: HashSet::default(),
        copied_hole_free: Places::default(),
        hole_free_arguments: HashSet::default(),
        dense_fields,
        dense_object_fields,
        sparse_object_fields,
        dense_modules,
        hole_free: Places {
            locals: hole_free,
            ..hole_free_storage
        },
        property_free: Default::default(),
        // `analyze` fills it from the run that counts a stored `undefined` as no hole.
        undefined_stored: Places::default(),
        stored_prefixes: HashMap::default(),
        fresh_dense: HashSet::default(),
        sparse_host_results: HashSet::default(),
        sparse_host_constructors: HashSet::default(),
        known_density: HashMap::default(),
        hole_free_until_grown: Places::default(),
        untraced_stores,
        absent_copies: collected.absent_copies.clone(),
        unsure: unsure
            .into_iter()
            .chain(collected.sized.difference(&collected.filled).copied())
            .chain(sparse_copies.iter().copied())
            .chain(holey_copies.iter().copied())
            .collect(),
    }
}
/// The parameters of arrays of objects through which callees only read: every array such a
/// parameter can name is followed, and no name that can hold all of them writes an element. Why
/// the common writes: every alias of the parameter can name what it names, so a write through any
/// of them is a change to each of these arrays, while an owner filling its own array is a change
/// to that one only. Where calls pass such a parameter arrays with and without holes, the backend
/// gives it the sparse class, which reads the presence flags that an array of objects has at
/// either class, and the arrays keep their own. `holey` only says whether the program makes any
/// array that could have one.
fn read_views(program: &Program, holey: impl Fn(ExprId) -> bool) -> HashSet<BindingId> {
    let candidates: Vec<BindingId> = program
        .functions
        .values()
        .flat_map(|function| &function.parameters)
        .filter(|parameter| {
            matches!(
                parameter.ty.payload,
                Some(PayloadKind::Array(kind)) if kind.is_reference()
            )
        })
        .map(|parameter| parameter.binding)
        .collect();
    // Why the early returns: the solve below is a whole-program one, and only a program that
    // has both such a parameter and a sparse array needs it.
    if candidates.is_empty() {
        return HashSet::default();
    }
    struct Holey<'a> {
        holey: &'a dyn Fn(ExprId) -> bool,
        found: bool,
    }
    impl Visit for Holey<'_> {
        fn expr(&mut self, expr: &Expr) {
            self.found |= (self.holey)(expr.id);
            visit::walk_expr(self, expr);
        }
    }
    let mut search = Holey {
        holey: &holey,
        found: false,
    };
    visit::program(&mut search, program);
    if !search.found {
        return HashSet::default();
    }
    let escape = crate::escape::Escape::whole_program(program);
    candidates
        .into_iter()
        .filter(|binding| {
            let Some(arrays) = escape.binding_arrays(*binding, |_| false) else {
                return false;
            };
            let mut writers = arrays.iter().map(|array| {
                array
                    .writes
                    .iter()
                    .map(|(operand, _)| *operand)
                    .collect::<HashSet<ExprId>>()
            });
            let Some(mut common) = writers.next() else {
                return false;
            };
            for others in writers {
                common.retain(|operand| others.contains(operand));
            }
            common.is_empty()
        })
        .collect()
}

/// The allocations a store or a written copy can leave a hole in. What a `slice` or a spread
/// takes over from its inputs is the presence proof's to say (`hole_free_places`).
fn unsure_allocations(
    collected: &Collect,
    holey: &HashSet<ExprId>,
    unproven: &HashSet<ExprId>,
    sparse: &HashSet<ExprId>,
    holey_copies: &HashSet<ExprId>,
    absent_is_hole: bool,
) -> HashSet<ExprId> {
    let mut unsure: HashSet<ExprId> = holey.clone();
    // Why only the sparse ones: the backend refuses a write to a dense array at an index it does
    // not prove inside, so such a write never leaves a hole there.
    // A filled `new Array(n)` has the sparse storage of every scalar `new Array(n)`, which admits
    // such a write, so it counts here like a sparse allocation.
    unsure.extend(
        unproven
            .iter()
            .filter(|origin| sparse.contains(origin) || collected.filled.contains(origin)),
    );
    // Why the holey copies only here: an array that stores `undefined` is admitted on the claim
    // that it has no hole, and a `slice` or `concat` of one that has keeps the holes.
    if !absent_is_hole {
        unsure.extend(holey_copies.iter().copied());
    }
    unsure
}

/// The fields of fixed-object classes whose every incoming array is dense.
fn dense_object_fields_of(
    collected: &Collect,
    origins_traced: &HashMap<Location, HashSet<Option<ExprId>>>,
    (sparse, sparse_copies): (&HashSet<ExprId>, &HashSet<ExprId>),
    grown: &HashSet<ExprId>,
    unsure: &HashSet<ExprId>,
    hole_free_copies: &HashSet<ExprId>,
) -> HashSet<FieldId> {
    let plain = |id: &ExprId| {
        !sparse.contains(id)
            && !grown.contains(id)
            && !unsure.contains(id)
            // A `slice` takes the storage of what it copies and has its holes.
            && (!collected.sliced.contains(id)
                || (!sparse_copies.contains(id) && hole_free_copies.contains(id)))
    };
    origins_traced
        .iter()
        .filter_map(|(location, origins)| match location {
            Location::ObjectField(field)
                if !origins.is_empty()
                    && origins
                        .iter()
                        .all(|origin| origin.is_some_and(|id| plain(&id))) =>
            {
                Some(*field)
            }
            _ => None,
        })
        .collect()
}

/// Whether the backend gives an allocation the sparse storage: a sparse one, or a filled
/// `new Array(n)` of scalars that an unproven store reached.
fn leaves_sparse_array(
    id: &ExprId,
    sparse: &HashSet<ExprId>,
    unsure: &HashSet<ExprId>,
    collected: &Collect,
) -> bool {
    sparse.contains(id)
        || (collected.filled.contains(id)
            && unsure.contains(id)
            && !collected.reference_arrays.contains(id))
}

/// The fields of fixed-object classes that hold sparse arrays only.
fn sparse_object_fields_of(
    collected: &Collect,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    sparse: &HashSet<ExprId>,
    unsure: &HashSet<ExprId>,
) -> HashSet<FieldId> {
    let leaves_sparse = |id: &ExprId| leaves_sparse_array(id, sparse, unsure, collected);
    let sparse_allocation = |id: &ExprId| {
        (leaves_sparse(id) && !collected.native.contains(id))
            || (collected.holes.contains(id) && !collected.reference_arrays.contains(id))
            || collected.sized_defaults.contains(id)
    };
    let holds_sparse_only = |start: Location| {
        let mut seen: HashSet<Location> = HashSet::default();
        let mut pending = vec![start];
        while let Some(location) = pending.pop() {
            if !seen.insert(location) {
                continue;
            }
            let Some(inputs) = collected.traced_values.get(&location) else {
                let known = origins.get(&location).is_some_and(|set| {
                    !set.is_empty()
                        && set
                            .iter()
                            .all(|origin| origin.is_some_and(|id| sparse_allocation(&id)))
                });
                if !known {
                    return false;
                }
                continue;
            };
            if inputs.is_empty() {
                return false;
            }
            let mut widened_copy = false;
            for input in inputs {
                // Why the `Unknown` after a copy is skipped: `sources` pushes it beside every copy
                // for what the copy may hold, which the copy's own storage already answers.
                let after_copy = std::mem::take(&mut widened_copy);
                match input {
                    Source::Allocation(id) | Source::Hole(id) if sparse_allocation(id) => {}
                    // Why a copy in `sparse` counts: the backend gives such a `slice` or `concat`
                    // the presence cells of a sparse array whatever its input is.
                    Source::Copy(id) if sparse.contains(id) => widened_copy = true,
                    Source::Unknown if after_copy => {}
                    Source::Location(next) => pending.push(*next),
                    _ => return false,
                }
            }
        }
        true
    };
    collected
        .traced_values
        .keys()
        .filter_map(|location| match location {
            Location::ObjectField(field) if holds_sparse_only(*location) => Some(*field),
            _ => None,
        })
        .collect()
}

/// What a presence fact is about.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PresencePlace {
    Held(Location),
    /// The result of a `slice`, a `concat` or a literal with a spread.
    Copy(ExprId),
}

#[derive(Clone, Copy)]
struct PresenceEdge {
    user: PresencePlace,
    requires_origin: bool,
}
#[derive(Default)]
struct PresenceProof {
    nodes: HashSet<PresencePlace>,
    users: HashMap<PresencePlace, Vec<PresenceEdge>>,
    /// How many inputs of each `concat` have no known origin yet.
    joined: HashMap<ExprId, usize>,
    seeded: HashSet<PresencePlace>,
    tainted: HashSet<PresencePlace>,
}
impl PresenceProof {
    fn leaf(&mut self, place: PresencePlace, present: bool) {
        self.nodes.insert(place);
        if !present {
            self.tainted.insert(place);
        }
        // An unknown or holey seed is still an incoming value, not an empty alias. A joined copy
        // is one too (`finish`), but its operands decide whether it has an origin.
        if !matches!(place, PresencePlace::Copy(id) if self.joined.contains_key(&id)) {
            self.seeded.insert(place);
        }
    }

    /// Makes `id` a copy that has an origin only where each of its inputs has one.
    fn join(&mut self, id: ExprId) {
        self.joined.entry(id).or_default();
    }

    fn alias(&mut self, user: PresencePlace, input: PresencePlace) {
        self.connect(user, input, false);
    }

    fn requires(&mut self, user: PresencePlace, input: PresencePlace) {
        self.connect(user, input, true);
        if let PresencePlace::Copy(id) = user
            && let Some(inputs) = self.joined.get_mut(&id)
        {
            *inputs += 1;
        }
    }

    fn connect(&mut self, user: PresencePlace, input: PresencePlace, requires_origin: bool) {
        self.nodes.extend([user, input]);
        self.users.entry(input).or_default().push(PresenceEdge {
            user,
            requires_origin,
        });
    }

    fn propagate(
        users: &HashMap<PresencePlace, Vec<PresenceEdge>>,
        set: &mut HashSet<PresencePlace>,
        include: impl Fn(&PresencePlace, &PresenceEdge) -> bool,
    ) {
        let mut pending: Vec<_> = set.iter().copied().collect();
        while let Some(input) = pending.pop() {
            for edge in users.get(&input).into_iter().flatten() {
                if include(&input, edge) && set.insert(edge.user) {
                    pending.push(edge.user);
                }
            }
        }
    }

    fn finish(mut self) -> HashSet<PresencePlace> {
        // Whatever may bring a holder a value, proved or not: a joined copy whose operand is holey
        // or has no known origin does, and its holders pass that on.
        let mut arriving = self.seeded.clone();
        arriving.extend(self.joined.keys().map(|&id| PresencePlace::Copy(id)));
        Self::propagate(&self.users, &mut arriving, |_, _| true);
        // A holder gets an origin from any incoming value; a `concat` needs all operand
        // origins. In particular [1].concat(acc) cannot initialize its own acc.
        self.seeded
            .extend(self.joined.iter().filter_map(|(&id, &inputs)| {
                let copy = PresencePlace::Copy(id);
                (inputs == 0 && !self.tainted.contains(&copy)).then_some(copy)
            }));
        let mut pending: Vec<_> = self.seeded.iter().copied().collect();
        while let Some(input) = pending.pop() {
            for &PresenceEdge { user, .. } in self.users.get(&input).into_iter().flatten() {
                let ready = match user {
                    PresencePlace::Copy(id) => self.joined.get_mut(&id).is_none_or(|inputs| {
                        *inputs -= 1;
                        *inputs == 0
                    }),
                    PresencePlace::Held(_) => true,
                };
                if ready && self.seeded.insert(user) {
                    pending.push(user);
                }
            }
        }
        // Every incoming value must be safe, including other branches of a seeded holder.
        self.tainted
            .extend(self.nodes.difference(&self.seeded).copied());
        // A legacy alias contributes only its actual origins. An empty alias never
        // inserted a poison row in origins_traced, but an opaque value did. A copy
        // actually reading an empty origin row needs a value.
        Self::propagate(&self.users, &mut self.tainted, |input, edge| {
            edge.requires_origin || arriving.contains(input)
        });
        self.seeded.retain(|place| !self.tainted.contains(place));
        self.seeded
    }
}

/// The same two origin solves apply with or without checked wire assumptions.
#[derive(Default)]
pub(crate) struct WalkProof {
    direct: NeverLacking,
    /// Only unresolved reads need a second solve through record and parameter origins.
    semantic: Option<NeverLacking>,
}

impl WalkProof {
    pub(crate) fn holds(&self, array: &Expr) -> bool {
        self.direct.holds(array)
            || self
                .semantic
                .as_ref()
                .is_some_and(|proof| proof.holds(array))
    }
}

/// What holds no array that can lack an element: neither a hole nor a stored `undefined`.
#[derive(Default)]
struct NeverLacking {
    sources: super::flow::SourceFacts,
    /// The allocations that can lack one.
    lacking: HashSet<ExprId>,
    /// The locals, storage and returns whose every incoming array lacks none, and the copies
    /// (`slice`, `concat`, spread) that take no missing element over.
    places: HashSet<Location>,
    copies: HashSet<ExprId>,
}
impl NeverLacking {
    /// Whether every array `array` may be is proved to lack no element.
    pub(crate) fn holds(&self, array: &Expr) -> bool {
        let mut found = Vec::new();
        super::flow::sources(&self.sources, array, &mut found);
        let mut after_copy = false;
        !found.is_empty()
            && found.iter().all(|source| {
                let sentinel =
                    std::mem::replace(&mut after_copy, matches!(source, Source::Copy(_)));
                match source {
                    Source::Allocation(id) | Source::Hole(id) => !self.lacking.contains(id),
                    Source::Copy(id) => self.copies.contains(id),
                    Source::Location(location) => self.places.contains(location),
                    Source::Unknown => sentinel,
                }
            })
    }
}

/// What the presence proof finds.
struct Presence {
    locals: HashSet<BindingId>,
    storage: Places,
    /// Every location whose arrays the proof holds for, a function's return included.
    places: HashSet<Location>,
    /// `unsure`, plus the literals that spread an array which may have a hole.
    unsure: HashSet<ExprId>,
}

/// The one answer to whether an array value may have a hole: the locals and the storage whose
/// every incoming array has none, and the copies (`slice`, `concat`, spread) that take none over
/// from their inputs.
fn hole_free_places(
    cx: Context<'_>,
    covered_returns: Option<&HashSet<FunctionId>>,
    mut unsure: HashSet<ExprId>,
    holey_copies: &HashSet<ExprId>,
    copy_inputs_of: &HashMap<ExprId, &Vec<Source>>,
) -> Presence {
    let Context {
        collected,
        seeds,
        origins,
        origins_traced,
        uncalled_parameters,
        program,
        ..
    } = cx;
    use PresencePlace::{Copy, Held};
    // One row for each spread of a literal, and every row has to be proved.
    let spreads: HashSet<ExprId> = collected
        .spreads
        .iter()
        .map(|(literal, _, _)| *literal)
        .collect();
    // The arrays whose holes are those of their inputs.
    let derived = |id: &ExprId| copy_inputs_of.contains_key(id) || spreads.contains(id);

    // Work from direct seeds and alias edges, not the transitive allocation set for every
    // module slot / return. One node per holder or copy and one edge per alias or operand.
    // Each worklist visits an edge once.
    let mut proof = PresenceProof::default();
    // What contributes no array: a projection without a possible receiver, an omitted argument.
    // Keep this separate from an undefined location, whose value remains unknown.
    proof.leaf(Held(Location::NoReceiver), true);
    let safe = |id: &ExprId| !unsure.contains(id);
    for (location, origin) in without_paired_unknown(seeds, &collected.paired, |id| {
        copy_inputs_of.contains_key(&id)
    }) {
        let holder = Held(location);
        match origin {
            Some(id) if derived(&id) => proof.requires(holder, Copy(id)),
            Some(id) => proof.leaf(holder, safe(&id)),
            None => proof.leaf(holder, false),
        }
    }
    for (&source, destinations) in &collected.edges {
        for &destination in destinations {
            if let Location::Return(id) = destination
                && covered_returns.is_some_and(|covered| covered.contains(&id))
            {
                proof.leaf(Held(destination), true);
                continue;
            }
            proof.alias(Held(destination), Held(source));
        }
    }
    let copies = copy_inputs_of.iter().map(|(&id, &inputs)| (id, inputs));
    let rows = collected
        .spreads
        .iter()
        .map(|(id, _, inputs)| (*id, inputs));
    for (id, inputs) in copies.chain(rows) {
        // An operand of unknown kind stays an input, which has to be proved like an array:
        // an unclassified object is not taken as one present element.
        let spread = spreads.contains(&id);
        let copy = Copy(id);
        // For own-property presence, a spread starts with every index
        // present. Later writes to the literal still need to be safe.
        if spread && !cx.absent_is_hole {
            proof.leaf(copy, safe(&id));
            continue;
        }
        if collected.copy_minimum.contains_key(&id) {
            proof.join(id);
        }
        proof.leaf(
            copy,
            !inputs.is_empty() && safe(&id) && !holey_copies.contains(&id),
        );
        let mut paired = false;
        for &input in inputs {
            let after_copy = std::mem::replace(&mut paired, matches!(input, Source::Copy(_)));
            match input {
                Source::Unknown if after_copy => {}
                Source::Allocation(origin) if spreads.contains(&origin) => {
                    proof.requires(copy, Copy(origin))
                }
                Source::Allocation(origin) if safe(&origin) => {}
                // Why the unknown origin of such a parameter is left out of a spread: it
                // stands for callers that do not exist, and the arrays of the dead callers
                // there are still in the origins. The same unknown reached through an alias
                // stays unproven.
                Source::Location(location @ Location::Local(binding))
                    if spread && uncalled_parameters.contains(&binding) =>
                {
                    let Some(allocations) = origins_traced.get(&location) else {
                        proof.leaf(copy, false);
                        continue;
                    };
                    for &origin in allocations.iter().flatten() {
                        if derived(&origin) {
                            proof.requires(copy, Copy(origin));
                        } else if !safe(&origin) {
                            proof.leaf(copy, false);
                        }
                    }
                }
                Source::Location(location) => {
                    proof.requires(copy, Held(location));
                }
                Source::Copy(inner) if derived(&inner) => proof.requires(copy, Copy(inner)),
                _ => proof.leaf(copy, false),
            }
        }
    }

    let proved = proof.finish();
    let mut hole_free = HashSet::default();
    let mut hole_free_storage = Places::default();
    let storage_present = |location| proved.contains(&Held(location));
    let places = proved
        .iter()
        .filter_map(|place| match place {
            Held(location) => Some(*location),
            _ => None,
        })
        .collect();
    for &location in origins.keys() {
        match location {
            Location::Field(id) if storage_present(location) => {
                hole_free_storage.fields.insert(id);
            }
            Location::ObjectField(id) if storage_present(location) => {
                hole_free_storage.object_fields.insert(id);
            }
            _ => {}
        }
    }
    let unproven_spreads: Vec<ExprId> = spreads
        .iter()
        .filter(|id| !proved.contains(&Copy(**id)))
        .copied()
        .collect();
    for &place in &proved {
        match place {
            Held(Location::Local(binding)) => {
                hole_free.insert(binding);
            }
            Copy(id) if copy_inputs_of.contains_key(&id) => {
                hole_free_storage.copies.insert(id);
            }
            _ => {}
        }
    }
    unsure.extend(unproven_spreads);
    // The same presence proof, asked for every expression through the shared source flow, so a
    // coalesce or another spelling of a value gets the answer of its origins rather than a local
    // syntactic rule.
    struct ExpressionValues<'a> {
        sources: &'a super::flow::SourceFacts,
        collected: &'a Collect,
        proved: &'a HashSet<PresencePlace>,
        unsure: &'a HashSet<ExprId>,
        expressions: &'a mut HashSet<ExprId>,
    }
    impl Visit for ExpressionValues<'_> {
        fn expr(&mut self, expr: &Expr) {
            let mut found = Vec::new();
            super::flow::sources(self.sources, expr, &mut found);
            let mut after_copy = false;
            let covered = !found.is_empty()
                && found.iter().all(|source| {
                    let sentinel =
                        std::mem::replace(&mut after_copy, matches!(source, Source::Copy(_)));
                    match source {
                        Source::Allocation(id) | Source::Hole(id) => {
                            !self.unsure.contains(id)
                                && (!self.collected.constructed.contains(id)
                                    || self.collected.filled.contains(id))
                        }
                        Source::Copy(id) => self.proved.contains(&Copy(*id)),
                        Source::Location(location) => self.proved.contains(&Held(*location)),
                        Source::Unknown => sentinel,
                    }
                });
            if covered {
                self.expressions.insert(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut expressions = HashSet::default();
    let mut values = ExpressionValues {
        sources: &collected.sources,
        collected,
        proved: &proved,
        unsure: &unsure,
        expressions: &mut expressions,
    };
    visit::program(&mut values, program);
    hole_free_storage.expressions = expressions;
    Presence {
        locals: hole_free,
        storage: hole_free_storage,
        places,
        unsure,
    }
}

/// The allocations a written copy takes its density from.
fn copy_tainted_origins(
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    copy_inputs_of: &HashMap<ExprId, &Vec<Source>>,
    written_copies: &HashSet<ExprId>,
    unproven: &HashSet<ExprId>,
) -> HashSet<ExprId> {
    // Why the inputs of a written copy: the copy takes the density of what it copies, so a write
    // past its end needs the input to keep its sparse storage. A copy that is itself held in a
    // location is among `unproven`.
    let mut copy_taint: Vec<ExprId> = written_copies
        .iter()
        .chain(unproven.iter().filter(|id| copy_inputs_of.contains_key(id)))
        .copied()
        .collect();
    let mut copy_tainted: HashSet<ExprId> = HashSet::default();
    while let Some(copy) = copy_taint.pop() {
        let Some(inputs) = copy_inputs_of.get(&copy) else {
            continue;
        };
        for source in inputs.iter() {
            match source {
                Source::Allocation(origin) | Source::Hole(origin) => {
                    copy_tainted.insert(*origin);
                }
                Source::Location(location) => {
                    for origin in origins.get(location).into_iter().flatten().flatten() {
                        if copy_tainted.insert(*origin) {
                            copy_taint.push(*origin);
                        }
                    }
                }
                Source::Copy(inner) => {
                    if copy_tainted.insert(*inner) {
                        copy_taint.push(*inner);
                    }
                }
                Source::Unknown => {}
            }
        }
    }
    copy_tainted
}

/// Widens the empty literals that share an in-bounds store with an array that may hold an
/// absent element.
fn widen_shared_empties(
    collected: &Collect,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    inside_writes: &[Vec<Source>],
    sparse: &mut HashSet<ExprId>,
) {
    let spread_literals: HashSet<ExprId> = collected
        .spreads
        .iter()
        .map(|(literal, _, _)| *literal)
        .collect();
    // Why an empty literal takes sparse storage when an array that may hold an absent element
    // shares an in-bounds store with it: the arrays a function stores into through a parameter
    // must agree on one storage, and the store keeps whatever element it read back, absent or not.
    // A store proven inside leaves no hole, so this widens storage only and never makes an array
    // holey.
    loop {
        let mut changed = false;
        for inputs in inside_writes {
            let mut shared: Vec<ExprId> = Vec::new();
            let mut absent = false;
            for source in inputs {
                match source {
                    Source::Allocation(origin) => shared.push(*origin),
                    Source::Location(location) => match origins.get(location) {
                        Some(set) => {
                            for origin in set {
                                match origin {
                                    Some(id) => shared.push(*id),
                                    None => absent = true,
                                }
                            }
                        }
                        None => absent = true,
                    },
                    Source::Hole(_) | Source::Copy(_) | Source::Unknown => absent = true,
                }
            }
            if absent
                || shared.iter().any(|origin| {
                    sparse.contains(origin)
                        || spread_literals.contains(origin)
                        || collected.holes.contains(origin)
                })
            {
                for origin in shared {
                    if collected.empty.contains(&origin) {
                        changed |= sparse.insert(origin);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// What the class of a local that is assigned again is computed from.
struct LocalClasses<'a> {
    collected: &'a Collect,
    origins: &'a HashMap<Location, HashSet<Option<ExprId>>>,
    copy_inputs_of: &'a HashMap<ExprId, &'a Vec<Source>>,
    recursive_parameters: &'a HashSet<BindingId>,
    unknown_results: &'a HashSet<Location>,
    reached: &'a HashSet<Location>,
}
impl LocalClasses<'_> {
    // The class the backend gives a local that is assigned again, from the arrays its class
    // sources resolve to: `Some(true)` when every one can lack an element, `Some(false)` when
    // none can, `None` when they join to `Unknown`, which accepts an assignment of either.
    // Why a copy is resolved through its inputs: the backend keeps the joined class of what it
    // copies. Why a recursive parameter is definite only when every array can lack an element:
    // the backend gives it `Unknown` otherwise, never `Dense`, and so is a local initialized from
    // anything that parameter reaches (`reached`). Why the local itself is skipped as
    // a source: a recursive call that passes it on adds no class.
    fn class(
        &self,
        local: &BindingId,
        sparse: &HashSet<ExprId>,
        holey: &HashSet<ExprId>,
        sparse_copies: &HashSet<ExprId>,
    ) -> Option<bool> {
        let Self {
            collected,
            origins,
            copy_inputs_of,
            recursive_parameters,
            unknown_results,
            reached,
        } = self;
        let lacks = |id: &ExprId| can_lack(id, sparse, holey, sparse_copies);
        let (mut lacking, mut present) = (false, false);
        let mut never_dense = recursive_parameters.contains(local);
        // Why one `Unknown` goes for each copy: `sources` pushes it beside every `slice` and
        // `concat` result, and the walk below reaches an array it cannot trace through the copy's
        // own inputs, so the sentinel adds nothing but a refusal to widen a copy. It is
        // taken off wherever a copy's sources are listed, nested copies included.
        let mut pending: Vec<&Source> = without_sentinels(
            collected
                .initializers
                .get(local)
                .into_iter()
                .flatten()
                .collect(),
        );
        let mut copies_seen: HashSet<ExprId> = HashSet::default();
        while let Some(source) = pending.pop() {
            match source {
                Source::Allocation(id) => {
                    if lacks(id) {
                        lacking = true;
                    } else {
                        present = true;
                    }
                }
                // Why its inputs are not walked: the argument that makes it sparse joins to
                // `Unknown` there, which would hide that the local's class lacks an element.
                Source::Copy(id) if collected.absent_copies.contains(id) => lacking = true,
                Source::Copy(id) => {
                    if copies_seen.insert(*id) {
                        let inputs = copy_inputs_of.get(id).copied();
                        pending.extend(without_sentinels(inputs.into_iter().flatten().collect()));
                    }
                }
                Source::Hole(_) => lacking = true,
                Source::Location(Location::Local(own)) if own == local => {}
                Source::Location(location) if unknown_results.contains(location) => {
                    return None;
                }
                Source::Location(location) => {
                    never_dense |= reached.contains(location);
                    for origin in origins.get(location).into_iter().flatten() {
                        match origin {
                            Some(id) if lacks(id) => lacking = true,
                            Some(_) => present = true,
                            None => return None,
                        }
                    }
                }
                Source::Unknown => return None,
            }
        }
        match (lacking, present) {
            (true, false) => Some(true),
            (false, true) if !never_dense => Some(false),
            _ => None,
        }
    }
}

/// The locations the density fixpoint widens to the sparse storage in one round.
fn widened_locations(
    collected: &Collect,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    grown: &HashSet<ExprId>,
    unproven: &HashSet<ExprId>,
    classes: &LocalClasses<'_>,
    unknown_parameters: &HashSet<BindingId>,
    (sparse, holey, sparse_copies): (&HashSet<ExprId>, &HashSet<ExprId>, &HashSet<ExprId>),
) -> HashSet<Location> {
    let definite_class =
        |local: &BindingId| classes.class(local, sparse, holey, sparse_copies).is_some();

    origins
        .iter()
        .filter(|(location, allocations)| match location {
            // Why an unaliased field that stores only defined values is widened only by a store
            // nothing places inside the array:
            // a store that lands inside leaves no hole, and every store goes through the field.
            // Why also a `fill` with anything but a literal: a dense `fill` refuses a value that
            // may be `undefined`, such as an element read, which the sparse storage holds.
            // Any other field and a module variable keep the sparse capability for every store.
            Location::Field(field) if collected.defined_store_fields.contains(field) => {
                allocations.iter().any(|origin| {
                    origin.is_none_or(|id| {
                        sparse.contains(&id)
                            || holey.contains(&id)
                            || unproven.contains(&id)
                            || (collected.filled.contains(&id)
                                && !collected.literal_filled.contains(&id))
                    })
                })
            }
            // Why a filled `new Array(n)` widens as a sparse allocation does: the backend gives
            // it the sparse storage of every scalar `new Array(n)`, and a dense field would
            // refuse a store through a name the solve does not trace to it.
            Location::Field(_) | Location::Module(_) => allocations.iter().any(|origin| {
                origin.is_none_or(|id| {
                    sparse.contains(&id)
                        || holey.contains(&id)
                        || grown.contains(&id)
                        || collected.filled.contains(&id)
                })
            }),
            // Why an object field does not widen what it holds: the backend reads it as of
            // unknown density, so its arrays keep their own class; it is only dense or not.
            Location::ObjectField(_) => false,
            Location::Local(local) => {
                collected.rebound.contains(local)
                    && !unknown_parameters.contains(local)
                    && !collected.reference_locals.contains(local)
                    && definite_class(local)
                    && allocations
                        .iter()
                        .flatten()
                        .any(|id| can_lack(id, sparse, holey, sparse_copies))
            }
            Location::Return(_) | Location::NoReceiver | Location::Component(_) => false,
        })
        .map(|(location, _)| *location)
        .collect()
}

/// Widens what receives an element read from an array that can lack one.
fn widen_sink(
    sink: &Sink,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    absent_is_hole: bool,
    sparse: &mut HashSet<ExprId>,
    holey: &mut HashSet<ExprId>,
) {
    match sink {
        Sink::Literal(literal) => {
            sparse.insert(*literal);
            if absent_is_hole {
                holey.insert(*literal);
            }
        }
        Sink::Destination(_, inputs) => {
            for input in inputs {
                match input {
                    Source::Allocation(origin) => {
                        sparse.insert(*origin);
                        if absent_is_hole {
                            holey.insert(*origin);
                        }
                    }
                    Source::Location(location) => {
                        for origin in origins.get(location).into_iter().flatten().flatten() {
                            sparse.insert(*origin);
                            if absent_is_hole {
                                holey.insert(*origin);
                            }
                        }
                    }
                    Source::Hole(_) | Source::Copy(_) | Source::Unknown => {}
                }
            }
        }
    }
}

/// A `map` result has a hole wherever its source can lack an element.
fn widen_mapped(
    collected: &Collect,
    mutations: &crate::array_mutation::Analysis,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    reached: &HashSet<Location>,
    (sparse, holey): (&mut HashSet<ExprId>, &mut HashSet<ExprId>),
    sparse_copies: &HashSet<ExprId>,
) {
    for (results, inputs, source) in &collected.mapped {
        // Map visits nulls. A spread still depends on its inputs, which the
        // presence graph checks only after this fixpoint.
        let intact_origin = |id: &ExprId| {
            !can_lack(id, sparse, holey, sparse_copies)
                || (collected.sources.semantic_walk
                    && collected.absent_literals.contains(id)
                    && !holey.contains(id)
                    && !collected
                        .spreads
                        .iter()
                        .any(|(literal, _, _)| literal == id))
        };
        // A semantic walk can keep a captured length even where the
        // physical origin solve cannot classify the array as globally
        // unshortened. The source must independently prove every element.
        let keeps_length = if collected.sources.semantic_walk {
            mutations.walk_keeps_length(*source)
        } else {
            mutations.stable_expr(*source)
        };
        let intact = keeps_length
            && !inputs.is_empty()
            && inputs.iter().all(|input| match input {
                Source::Allocation(origin) => intact_origin(origin),
                Source::Location(location) if reached.contains(location) => false,
                Source::Location(location) => origins.get(location).is_some_and(|set| {
                    (!collected.sources.semantic_walk || !set.is_empty())
                        && set.iter().all(|id| match id {
                            Some(id) => intact_origin(id),
                            None => !collected.sources.semantic_walk,
                        })
                }),
                Source::Copy(origin) => !sparse_copies.contains(origin),
                Source::Hole(_) | Source::Unknown => false,
            });
        if intact {
            continue;
        }
        for result in results {
            match result {
                Source::Allocation(origin) => {
                    sparse.insert(*origin);
                    holey.insert(*origin);
                }
                Source::Location(location) => {
                    for origin in origins.get(location).into_iter().flatten().flatten() {
                        sparse.insert(*origin);
                        holey.insert(*origin);
                    }
                }
                Source::Hole(_) | Source::Copy(_) | Source::Unknown => {}
            }
        }
    }
}

/// Whether the store `array[index]` lands inside its array.
/// Whether a relation puts the store below the length, at an index that is an array index.
fn stored_below_length(ranges: &integer_ranges::Analysis, array: ExprId, index: ExprId) -> bool {
    ranges.below_length(array)
        && ranges
            .value_when_defined(index)
            .is_some_and(|range| range.array_index())
}
fn store_inside(cx: Bounds<'_>, array: ExprId, index: ExprId) -> bool {
    let Bounds {
        extents,
        ranges,
        loops,
        mutations,
        field_minima,
        parameter_minima,
    } = cx;
    stored_below_length(ranges, array, index)
        || mutations.stable_expr(array)
            && (loops.contains(array, index)
            // Why the range where defined: an index that may be `undefined` stores the
            // property `"undefined"`, which is no element, so only the numbers it can be
            // decide whether the store stays inside.
            || ranges
                .value_when_defined(index)
                .filter(|range| range.array_index())
                .is_some_and(|range| {
                    (range.max as u32)
                        < extents
                            .minimum(array, |binding| parameter_minima.get(&binding).copied().unwrap_or(0))
                            .into_iter()
                            .chain(field_minima.get(&array).copied())
                            .max()
                            .unwrap_or(0)
                }))
}

fn store_reaches_untraced(
    inputs: &[Source],
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
) -> bool {
    inputs.is_empty()
        || inputs.iter().any(|source| match source {
            Source::Allocation(_) | Source::Hole(_) => false,
            Source::Location(location) => origins
                .get(location)
                .is_none_or(|set| set.iter().any(Option::is_none)),
            Source::Copy(_) | Source::Unknown => true,
        })
}

/// Records what a store that no proof places inside its array does to the arrays it reaches.
fn record_unproven(
    cx: Context<'_>,
    (array, index, index_origin): (ExprId, ExprId, Origin),
    (inputs, through_choice): (&[Source], bool),
    (sparse, holey): (&mut HashSet<ExprId>, &mut HashSet<ExprId>),
    (unproven, written_in_place, written_copies): (
        &mut HashSet<ExprId>,
        &mut HashSet<ExprId>,
        &mut HashSet<ExprId>,
    ),
    untraced_stores: &mut bool,
) {
    let Context {
        collected,
        origins,
        ranges,
        diagnostics,
        absent_is_hole,
        ..
    } = cx;
    *untraced_stores |= store_reaches_untraced(inputs, origins);
    // Why every row of the arrays the solve cannot name: the receiver is an element read out
    // of one, so the store can reach any array such an array holds, and a scalar array that
    // stays dense faults where ECMAScript extends it past its end.
    // A choice reaches no array through `null`. A chosen array that is itself a row still
    // shares its storage with the other rows.
    let chose_a_row = || {
        inputs.iter().any(|source| match source {
            Source::Location(location) => origins.get(location).is_some_and(|set| {
                set.iter()
                    .flatten()
                    .any(|origin| cx.nested_rows.contains(origin))
            }),
            _ => false,
        })
    };
    if inputs.is_empty()
        || (through_choice && chose_a_row())
        || inputs.iter().any(|source| match source {
            Source::Unknown => true,
            Source::Location(location) => origins
                .get(location)
                .is_none_or(|set| set.iter().any(Option::is_none)),
            _ => false,
        })
    {
        // Why a bound: the grid names its row and every row keeps at least the length its
        // literal gave it, so an index below that length lands inside the row.
        let within_every_row = ranges
            .value_when_defined(index)
            .filter(|range| range.array_index())
            .zip(
                cx.grids
                    .row_length_at(array)
                    .or_else(|| cx.grids.row_variable_length(array)),
            )
            .is_some_and(|(range, length)| (range.max as usize) < length);
        if !within_every_row {
            for row in cx.nested_rows {
                if collected.native.contains(row) {
                    continue;
                }
                if !collected.reference_arrays.contains(row) {
                    sparse.insert(*row);
                    holey.insert(*row);
                } else if cx.semantic_references {
                    // Why only the semantic run: an array of references keeps its dense storage,
                    // but a store through a row the solve cannot name still opens a hole in it
                    // that the never-lacking question must see.
                    holey.insert(*row);
                }
            }
            let no_known_target = inputs.is_empty()
                || inputs.iter().any(|source| match source {
                    Source::Unknown => true,
                    Source::Location(location) => origins
                        .get(location)
                        .is_none_or(|set| set.iter().all(Option::is_none)),
                    _ => false,
                });
            if cx.semantic_references
                && no_known_target
                && collected.reference_writes.contains(&array)
            {
                // The semantic container solve follows all aliases of these private
                // literals. Their insertions still take the ordinary absence edges,
                // but an unplaced index store cannot be one of their writes.
                for row in cx.held_arrays.difference(&collected.closed_literals) {
                    if collected.reference_arrays.contains(row) && !collected.native.contains(row) {
                        holey.insert(*row);
                    }
                }
            }
        }
    }
    // Why only the run that counts every hole: the other runs see the same writes and
    // would record each of them again.
    if absent_is_hole && !cx.semantic_references && diagnostics.missed.enabled() {
        let reason = match ranges.get(index) {
            Some(range) => format!(
                "the index ranges over [{}, {}], which the array's known length does not contain",
                range.min, range.max
            ),
            None => "the index has no proven range".to_string(),
        };
        diagnostics.missed.record(
        "array-density",
        index_origin,
        format!(
            "array write not proven inside the array, so it may grow it and leave a hole: {reason}"
        ),
        None,
        );
    }
    for source in inputs {
        match source {
            Source::Allocation(origin) => {
                unproven.insert(*origin);
            }
            Source::Location(location) => {
                unproven.extend(origins.get(location).into_iter().flatten().flatten());
            }
            Source::Hole(origin) => {
                written_in_place.insert(*origin);
            }
            Source::Copy(copy) => {
                written_copies.insert(*copy);
            }
            Source::Unknown => {}
        }
    }
}

/// Coverage belongs to the exit, not to the allocation. A later write through
/// any alias must preserve it, including a write in another invocation.
fn covered_local_returns(
    index: &typeudon_hir::flow::Index<'_>,
    flow: &mut Flow,
    calls: &crate::call_graph::Analysis,
    ranges: &integer_ranges::Analysis,
    escape: &crate::escape::Escape,
    held: &HashSet<ExprId>,
) {
    let collected = &mut flow.collected;
    for (id, _) in crate::call_graph::fixed_parameter_body_entries(index) {
        let Some(returns) = collected.returned_locals.get(&id) else {
            continue;
        };
        let Some(&Some((local, _))) = returns.first() else {
            continue;
        };
        let Some(sites) = flow.origins.get(&Location::Return(id)) else {
            continue;
        };
        let Some(&Some(origin)) = sites.iter().next() else {
            continue;
        };
        if sites.len() == 1
            && collected.holes.contains(&origin)
            && !held.contains(&origin)
            && !index.program().functions[&id].is_async
            && !calls.recursive(id)
            && !collected.finally_returns.contains(&id)
            && index.sole_local_initialization(local, origin, id).is_some()
            && returns.iter().all(|result| {
                result.is_some_and(|(binding, read)| {
                    binding == local && ranges.semantically_covered_at(read)
                })
            })
            && escape.private_array(origin).is_some_and(|array| {
                array.writes.iter().all(|(operand, kind)| {
                    *kind == crate::escape::WriteKind::Fill
                        && collected.defined_writes.contains(operand)
                })
            })
        {
            collected.covered_returns.insert(id);
        }
    }
}

/// The actual closed direct-call census and the existing storage origin solve
/// agree on every sized host array returned by these private synchronous bodies.
/// No erased host ABI or unknown result acquires a sparse capability.
fn select_sized_host_results(
    index: &typeudon_hir::flow::Index<'_>,
    flow: &Flow,
    calls: &crate::call_graph::Analysis,
    escape: &crate::escape::Escape,
    analysis: &mut Analysis,
) {
    if flow.collected.sized_host_references.is_empty() {
        return;
    }
    let program = index.program();
    let entries = crate::call_graph::fixed_parameter_body_entries(index);
    for (id, _) in entries {
        let function = &program.functions[&id];
        let ReturnKind::Value(ValueType {
            payload: Some(PayloadKind::Array(element)),
            null: false,
            undefined: false,
        }) = function.return_kind
        else {
            continue;
        };
        if !matches!(
            element,
            ArrayElementKind::External(_) | ArrayElementKind::NullableExternal(_)
        ) || function.is_async
            || calls.recursive(id)
            || flow.collected.finally_returns.contains(&id)
        {
            continue;
        }
        let Some(origins) = flow.origins.get(&Location::Return(id)) else {
            continue;
        };
        if !origins
            .iter()
            .flatten()
            .any(|id| flow.collected.constructed.contains(id))
        {
            continue;
        }
        let sites = origins.iter().copied().collect::<Option<Vec<_>>>();
        let Some(sites) = sites else {
            continue;
        };
        if sites.iter().all(|site| {
            flow.collected.sized_host_references.get(site) == Some(&element)
                && !flow.collected.filled.contains(site)
                && escape.private_array(*site).is_some_and(|array| {
                    array
                        .writes
                        .iter()
                        .all(|(_, kind)| *kind != crate::escape::WriteKind::Unknown)
                })
        }) {
            analysis.sparse_host_results.insert(id);
            analysis
                .sparse_host_constructors
                .extend(sites.iter().copied());
            analysis.allocations.extend(sites);
        }
    }
}

/// The storage density every possible origin of each scalar array expression agrees on.
fn known_array_densities(
    program: &Program,
    flow: &Flow,
    analysis: &Analysis,
) -> HashMap<ExprId, super::ArrayStorageDensity> {
    struct Densities<'a> {
        collected: &'a Collect,
        origins: &'a HashMap<Location, HashSet<Option<ExprId>>>,
        analysis: &'a Analysis,
        out: HashMap<ExprId, super::ArrayStorageDensity>,
    }
    impl Visit for Densities<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let Some((call, _)) = crate::escape::results_call(expr) {
                // The backend builds the array of results in the class of its call.
                let density = if self.analysis.allocations.contains(&call.id) {
                    super::ArrayStorageDensity::Sparse
                } else {
                    super::ArrayStorageDensity::Dense
                };
                self.out.insert(expr.id, density);
            } else if let Some(kinds) = &self.collected.kinds
                && let Kind::Array(element) = kinds.expr(expr)
                && !element.is_reference()
                && let Some(density) =
                    expression_density(expr, self.collected, self.origins, self.analysis)
            {
                self.out.insert(expr.id, density);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut densities = Densities {
        collected: &flow.collected,
        origins: &flow.origins_traced,
        analysis,
        out: HashMap::default(),
    };
    visit::initializers(&mut densities, program);
    for function in program.functions.values() {
        visit::function(&mut densities, function);
    }
    densities.out
}

fn expression_density(
    expr: &Expr,
    collected: &Collect,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
    analysis: &Analysis,
) -> Option<super::ArrayStorageDensity> {
    let mut found = Vec::new();
    sources(&collected.sources, expr, &mut found);
    if found.is_empty() {
        return None;
    }
    let mut agreed = None;
    for source in found {
        let density = match source {
            Source::Allocation(id) | Source::Hole(id) => {
                allocation_storage_density(id, collected, analysis)?
            }
            Source::Location(location) => {
                let allocations = origins.get(&location)?;
                if allocations.is_empty() {
                    return None;
                }
                let mut location_density = None;
                for origin in allocations {
                    let density = allocation_storage_density((*origin)?, collected, analysis)?;
                    if location_density.is_some() && location_density != Some(density) {
                        return None;
                    }
                    location_density = Some(density);
                }
                location_density?
            }
            Source::Copy(_) | Source::Unknown => return None,
        };
        if agreed.is_some() && agreed != Some(density) {
            return None;
        }
        agreed = Some(density);
    }
    agreed
}

fn allocation_storage_density(
    id: ExprId,
    collected: &Collect,
    analysis: &Analysis,
) -> Option<super::ArrayStorageDensity> {
    use super::ArrayStorageDensity::{Dense, Sparse};
    if !collected.container_origins.contains(&id) {
        return None;
    }
    if collected.scalar_literals.contains(&id) {
        Some(if analysis.allocations.contains(&id) {
            Sparse
        } else {
            Dense
        })
    } else if collected.sized_empty.contains(&id)
        || (collected.sized.contains(&id) && !collected.filled.contains(&id))
        || (collected.copies.iter().any(|(copy, _)| *copy == id)
            && analysis.allocations.contains(&id))
    {
        Some(Sparse)
    } else {
        None
    }
}
