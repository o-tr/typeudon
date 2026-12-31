//! The may-alias components of every array of scalars and the layout each component needs.
//! Why components and not a flow-sensitive label: an array is one object however many names it
//! has, so a layout chosen per name can disagree with the layout of the array behind it. The
//! components are the unit a representation has to be chosen for.
//!
//! The backend reads the `lean_*` queries; the counters say how large each class is.
mod density;
pub mod element_retype;
mod flow;
mod map_values;
mod prefix;
mod properties;
mod publication;

pub use map_values::{MapArrayDescriptor, MapArrayPool, MapArrayProjection, MapArraySlots};

pub use density::appends_in_place;
pub(crate) use flow::{defined_store_fields, unaliased_fields};

use crate::array_kinds::{CopySources, Kind, Kinds, copy_sources};
use crate::escape::components::LayoutComponents;
use crate::escape::{ArrayMembers, Config, Escape};
use crate::hir::*;
use crate::{array_extents, array_loops, array_mutation, call_graph, integer_ranges};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::{HashMap, HashSet, diagnostics::Diagnostics};

/// What a component of aliasing arrays has to carry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// Some array of the component can have a hole, so every alias keeps presence flags.
    Flagged,
    /// No array of the component can have a hole: elements need no presence flags.
    Lean,
}

/// The storage density of one array value, as the density solve chooses the allocation or copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrayStorageDensity {
    Dense,
    Sparse,
}

/// How a sparse array represents the distinction between a hole and
/// a stored undefined alongside its per-element value flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnsetSlots {
    /// Every unset flag inside the logical length is a stored undefined.
    Stored,
    /// Only unset flags below the exclusive boundary are stored undefined.
    StoredPrefix(i32),
    /// An unset flag does not establish whether the index exists.
    Unknown,
}

/// The analyses the density solve (`density`) reads. Why the layout runs the solve: the
/// class of every allocation and every place an array is held in is what a layout is chosen from,
/// and no other reader needs those classes apart from the layout's own queries.
pub struct Inputs<'a> {
    pub extents: &'a array_extents::Analysis,
    pub ranges: &'a integer_ranges::Analysis,
    pub index_text: &'a crate::canonical_index_text::Analysis,
    pub calls: &'a call_graph::Analysis,
    pub loops: &'a array_loops::Analysis,
    pub mutations: &'a array_mutation::Analysis,
    pub fixed_objects: &'a HashSet<ShapeId>,
    /// The reads of a local or module value that no path leaves absent (`refine`).
    pub present_reads: &'a HashSet<ExprId>,
    pub diagnostics: &'a Diagnostics,
    /// Only a batch can hold an actual published peer to a result contract.
    pub allow_result_contracts: bool,
    /// Whether a function can run at all. Why an input: the call graph is built beside this
    /// analysis. Without it every function counts as live.
    pub live: Option<&'a dyn Fn(FunctionId) -> bool>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClassCounters {
    pub components: usize,
    /// The names (expressions, bindings, fields, returns) in the components of the class.
    pub nodes: usize,
    /// The array allocations in the components of the class.
    pub allocations: usize,
    pub largest: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    pub flagged: ClassCounters,
    pub lean: ClassCounters,
    /// The components joined with an opaque host value, a Promise or an exception, whose
    /// holders the compiler cannot enumerate.
    pub opaque: usize,
}

#[derive(Default)]
pub struct Analysis {
    layouts: Vec<Layout>,
    /// The components that are not closed: joined with an opaque host value, a Promise, an
    /// exception, or a pool of nested arrays or map values.
    unclosed: HashSet<u32>,
    /// Components deriving their elements from authenticated wire-copy inputs.
    wire_derived: HashSet<u32>,
    prefixes: HashMap<u32, u32>,
    allocations: HashMap<ExprId, u32>,
    bindings: HashMap<BindingId, u32>,
    fields: HashMap<FieldId, u32>,
    expressions: HashMap<ExprId, u32>,
    /// The flagged, closed components in which every array is an allocation the backend makes
    /// sparse.
    sparse_only: HashSet<u32>,
    counters: Counters,
    /// The class the density solve fixed for every allocation and every place an array is held
    /// in. Why per place beside the components: the solve follows where each array flows from, so
    /// a dense literal that joins a flagged component through an alias still gives its own place
    /// a dense storage, which the undirected component cannot say.
    density: density::Analysis,
}
impl Analysis {
    /// Takes over a later answer of `stores_unproven_read`.
    pub fn settle_unproven_reads(&mut self, mutations: &array_mutation::Analysis) {
        self.density.unproven_reads = mutations.stores_unproven_read();
    }
    /// Agreement of the incoming values of this Map allocation. This does
    /// not select a representation or establish that a lookup succeeds.
    pub fn map_array_pool(&self, allocation: ExprId) -> Option<&MapArrayPool> {
        self.density.map_arrays.get(&allocation)
    }

    /// A keyed projection whose entire private pool uses flagged record descriptors.
    pub fn map_array_storage(&self, call: ExprId) -> Option<MapArrayDescriptor> {
        self.density.map_storage.projections.get(&call).copied()
    }

    /// Whether the allocation keeps the sparse storage.
    pub fn sparse_allocation(&self, id: ExprId) -> bool {
        self.density.allocations.contains(&id)
    }
    /// An actual closed private result whose sized host reference
    /// allocations preserve the flagged descriptor at every return.
    pub fn sparse_host_result(&self, function: FunctionId) -> bool {
        self.density.sparse_host_results.contains(&function)
    }
    pub fn sparse_host_constructor(&self, id: ExprId) -> bool {
        self.density.sparse_host_constructors.contains(&id)
    }
    /// The allocations that keep the sparse storage, for an analysis that walks them all.
    pub fn sparse_allocations(&self) -> &HashSet<ExprId> {
        &self.density.allocations
    }
    /// Whether a filled `new Array(n)` can never hold a hole, so it needs no presence cells.
    pub fn filled_dense(&self, id: ExprId) -> bool {
        self.density.filled_dense.contains(&id)
    }
    /// The initialized prefix that holds throughout the lifetime of every possible origin.
    pub fn initialized_prefix(&self, id: ExprId) -> Option<u32> {
        self.prefixes.get(self.expressions.get(&id)?).copied()
    }
    /// The locals no array of which has a hole. Unlike `hole_free_at`, this says nothing about a
    /// missing element that a read stored (`stores_unproven_read`).
    pub fn hole_free_locals(&self) -> &HashSet<BindingId> {
        &self.density.hole_free.locals
    }
    /// Whether a sized allocation can start without presence cells.
    pub fn fresh_array_hole_free(&self, id: ExprId) -> bool {
        self.density.fresh_dense.contains(&id)
    }
    /// Whether a behaviour field keeps its elements present: every array it receives is dense.
    pub fn dense_field(&self, id: FieldId) -> bool {
        self.density.dense_fields.contains(&id)
    }
    /// A behaviour field that owns a single sparse array of records.
    pub fn sparse_record_field(&self, id: FieldId) -> bool {
        self.density.sparse_record_fields.contains(&id)
    }
    /// Whether every array a fixed-object field receives is dense.
    pub fn dense_object_field(&self, id: FieldId) -> bool {
        self.density.dense_object_fields.contains(&id)
    }
    /// The fixed-object fields every array of which is a sparse allocation.
    pub fn sparse_object_field(&self, id: FieldId) -> bool {
        self.density.sparse_object_fields.contains(&id)
    }
    /// Whether the range solve proved every position of the array read `id` present.
    pub fn covered_at(&self, id: ExprId) -> bool {
        self.density.covered_reads.contains(&id)
    }
    /// Whether an element read inside the array an expression names is present.
    pub fn hole_free_at(&self, array: &Expr) -> bool {
        // Why coverage needs no flag: it takes only values that no missing element can be.
        self.density.covered_reads.contains(&array.id)
            || !self.density.unproven_reads && self.density.hole_free.holds_at(array)
    }
    /// A transfer copies the positions immediately. An empty literal has no holes at
    /// that point, but this says nothing about its contents after a later store.
    pub fn hole_free_to_send(&self, array: &Expr) -> bool {
        self.density.hole_free_to_send(array)
    }
    /// [`Self::hole_free_to_send`], also where that follows from what this program's own exports
    /// require of their callers (`requires_hole_free`): the first array with a hole to cross would
    /// have to be sent by a program that had received none.
    ///
    /// Why not with a demanded result: a result guarantee does not state what it rests on.
    pub fn contracted_hole_free_to_send(&self, array: &Expr) -> bool {
        self.hole_free_to_send(array)
            || !self.density.unproven_reads
                && self.density.demanded_result_calls.is_empty()
                && self.density.copied_hole_free.holds_for_value(array, true)
    }
    /// Whether an element read inside the array an expression names is present unless an index
    /// store has gone past the end of an array, which the backend records at run time.
    pub fn hole_free_until_grown_at(&self, array: &Expr) -> bool {
        // Why not where an element read is stored unproven: that leaves a hole without growing.
        !self.density.unproven_reads
            && !self.hole_free_at(array)
            && self.density.hole_free_until_grown.holds_at(array)
    }
    /// Whether any read is such a one, so the backend has to record the stores.
    pub fn tracks_growth(&self) -> bool {
        !self.density.unproven_reads
            && self
                .density
                .hole_free_until_grown
                .names_more_than(&self.density.hole_free)
    }
    /// Whether non-index own properties are absent when this array is observed.
    pub fn property_free_at(&self, array: &Expr) -> bool {
        self.density.property_free.holds_at(array)
    }
    /// Whether the array has no position without an element, an explicit `undefined` included.
    pub fn undefined_stored_for(&self, array: &Expr) -> bool {
        if let Some(slots) = self.density.map_storage.slots.get(&array.id) {
            return *slots == MapArraySlots::StoredUndefined;
        }
        self.density.undefined_stored.holds_at(array)
    }
    /// The interpretation of unset flags for arrays whose missing value is undefined.
    pub fn unset_slots(&self, array: &Expr) -> UnsetSlots {
        if self.undefined_stored_for(array) {
            UnsetSlots::Stored
        } else if let ExprKind::Get {
            target: FieldTarget::Behavior(field),
            ..
        } = array.kind
            && let Some(&end) = self.density.stored_prefixes.get(&field)
        {
            UnsetSlots::StoredPrefix(end)
        } else if self.closed_sparse(array.id) && self.never_given_undefined(array) {
            UnsetSlots::StoredPrefix(0)
        } else {
            UnsetSlots::Unknown
        }
    }
    /// Whether the array an expression names is never given an `undefined` element, so that an
    /// absent element of it is a hole.
    pub fn never_given_undefined(&self, array: &Expr) -> bool {
        if let Some(slots) = self.density.map_storage.slots.get(&array.id) {
            return *slots == MapArraySlots::Holes;
        }
        self.density
            .never_given_undefined
            .holds_at(array)
            // An exact semantic origin proof excludes holes and stored
            // undefined, including later writes. Read coverage alone does not.
            || self.density.never_lacking.holds(array)
            || self.density.never_lacking_received.as_ref().is_some_and(|proof| proof.holds(array))
    }
    /// Whether every value the array is ever given is present, an element read that finds nothing
    /// included. A position nothing was stored at may still be a hole.
    pub fn given_only_present(&self, array: &Expr) -> bool {
        !self.density.unproven_reads && self.never_given_undefined(array)
    }
    /// Whether this program never gives the array an `undefined`. Enough only where the author's
    /// element type rules one out, which holds every other program to it.
    pub fn never_given_undefined_here(&self, array: &Expr) -> bool {
        self.density.never_given_here(array)
    }
    /// Whether the array an expression names never lacks an element: it has no hole and is never
    /// given an `undefined` one.
    pub fn never_lacks_an_element(&self, array: &Expr) -> bool {
        if self.density.covered_reads.contains(&array.id)
            || self.density.semantic_covered_reads.contains(&array.id)
        {
            return true;
        }
        self.density.never_lacking.holds(array)
            || self
                .density
                .never_lacking_received
                .as_ref()
                .is_some_and(|proof| proof.holds(array))
    }
    /// A provider may advertise a result guarantee only from a positive transfer proof,
    /// without any unadvertised assumptions about its incoming arrays. The ordinary
    /// walk query deliberately also includes the conditional received-argument solve.
    pub fn never_lacking_result(&self, array: &Expr, contracted_input: bool) -> bool {
        let unconditional = self.hole_free_to_send(array)
            && (self.covered_at(array.id) || self.density.never_lacking.holds(array));
        unconditional
            || (contracted_input
                && !self.density.unproven_reads
                && self.density.demanded_result_calls.is_empty()
                && self.density.copied_hole_free.holds_for_value(array, true)
                && self
                    .density
                    .never_lacking_received
                    .as_ref()
                    .is_some_and(|proof| proof.holds(array)))
    }
    /// The peer helpers whose exact result decoders the common presence solve
    /// uses provisionally. The batch must match every such demand to publication.
    pub fn demanded_result_calls(&self) -> &HashSet<FunctionId> {
        &self.density.demanded_result_calls
    }
    /// Whether a copy of a received array is admitted only for callers that hand over no array with
    /// a hole for `copy`, so its export must require that of them.
    pub fn requires_hole_free(&self, copy: ExprId) -> bool {
        self.density.hole_free_arguments.contains(&copy)
    }
    /// `hole_free_at` for a spread or `Array.from`, which may also lean on what an export
    /// requires of its callers (`requires_hole_free`). Nothing else may: an export that only
    /// reads by index takes the holes of its callers as they are.
    ///
    /// Why an array of null holes is answered by its element kind and `hole_free_at` still says
    /// no: there "hole free" means every presence flag is set, which a `null` element is not.
    /// The backend keeps every real hole out of such an array, so a copy, which keeps each unset
    /// flag as the same `null`, loses nothing.
    pub fn hole_free_to_copy(
        &self,
        array: Option<&Expr>,
        element: Option<ArrayElementKind>,
    ) -> bool {
        element.is_some_and(ArrayElementKind::null_holes)
            || array.is_some_and(|array| {
                self.hole_free_at(array)
                    || !self.density.unproven_reads && self.density.copied_hole_free.holds_at(array)
            })
    }
    pub fn dense_module(&self, id: BindingId) -> bool {
        self.density.dense_modules.contains(&id)
    }
    /// Whether every call supplies this input with all its elements present
    /// before the receiver can retain it.
    pub fn descriptor_present_on_entry(&self, id: BindingId) -> bool {
        !self.density.unproven_reads && self.density.descriptor_presence.contains(&id)
    }
    /// Whether a parameter can receive a sparse array.
    pub fn sparse_parameter(&self, id: BindingId) -> bool {
        self.density.parameters.contains(&id)
    }
    /// Whether nothing writes through a parameter of an array of objects, so it may take the
    /// sparse class for a dense array too (`density::read_views`).
    pub fn read_view(&self, id: BindingId) -> bool {
        self.density.read_views.contains(&id)
    }
    /// The layout of the component an allocation belongs to.
    pub fn allocation(&self, id: ExprId) -> Option<Layout> {
        self.allocations.get(&id).map(|c| self.layouts[*c as usize])
    }
    pub fn binding(&self, id: BindingId) -> Option<Layout> {
        self.bindings.get(&id).map(|c| self.layouts[*c as usize])
    }
    pub fn field(&self, id: FieldId) -> Option<Layout> {
        self.fields.get(&id).map(|c| self.layouts[*c as usize])
    }
    pub fn expression(&self, id: ExprId) -> Option<Layout> {
        self.expressions.get(&id).map(|c| self.layouts[*c as usize])
    }
    /// Whether the array behind an expression is in a lean component none of whose aliases
    /// can be an array this program did not allocate. Why only closed components: a host-made
    /// or packet-carried array has an origin the growth analysis does not list, so a hole in it
    /// cannot be ruled out by the density solve.
    pub fn lean_expression(&self, id: ExprId) -> bool {
        self.closed_lean(self.expressions.get(&id))
    }
    pub fn lean_binding(&self, id: BindingId) -> bool {
        self.closed_lean(self.bindings.get(&id))
    }
    /// Whether every array behind an expression is a sparse allocation: no alias of its component
    /// can be a dense array, so a label that joined to `Unknown` is `Sparse`. Why not any flagged
    /// component: a dense literal can share one with the sparse arrays assigned to its aliases.
    pub fn sparse_expression(&self, id: ExprId) -> bool {
        self.expressions
            .get(&id)
            .is_some_and(|c| self.sparse_only.contains(c))
    }
    /// The storage density the origin flow fixes for the array an expression evaluates to, when
    /// every origin agrees on one class.
    pub fn known_array_density(&self, id: ExprId) -> Option<ArrayStorageDensity> {
        self.density.known_density.get(&id).copied()
    }
    /// Whether the array an expression names is kept in the dense storage class: a field every
    /// array of which has no hole, or a closed lean component.
    pub fn dense_at(&self, array: &Expr) -> bool {
        self.lean_expression(array.id)
            || match &array.kind {
                ExprKind::Local(binding) => self.lean_binding(*binding),
                ExprKind::Get {
                    target: FieldTarget::Behavior(field),
                    ..
                } => self.dense_field(*field) || self.lean_field(*field),
                ExprKind::Get {
                    target: FieldTarget::Object { field, .. },
                    ..
                } => self.dense_object_field(*field) || self.lean_field(*field),
                _ => false,
            }
    }
    /// Every origin of this component is a tracked program array. Opaque
    /// host values, received packets and unproved pooled values do not inherit
    /// a local observation capability merely by sharing an array type.
    pub fn closed_array_storage(&self, array: &Expr) -> bool {
        self.expressions
            .get(&array.id)
            .is_some_and(|c| !self.unclosed.contains(c) && !self.wire_derived.contains(c))
    }
    /// Every alias is a tracked allocation that keeps presence flags.
    fn closed_sparse(&self, id: ExprId) -> bool {
        self.expressions
            .get(&id)
            .is_some_and(|c| self.sparse_only.contains(c) && !self.unclosed.contains(c))
    }
    pub fn lean_field(&self, id: FieldId) -> bool {
        self.closed_lean(self.fields.get(&id))
    }
    fn closed_lean(&self, component: Option<&u32>) -> bool {
        component.is_some_and(|c| {
            self.layouts[*c as usize] == Layout::Lean && !self.unclosed.contains(c)
        })
    }
    pub fn counters(&self) -> Counters {
        self.counters
    }
}

pub fn analyze(program: &Program, inputs: &Inputs<'_>) -> Analysis {
    analyze_layout(program, inputs, None, &|| {
        crate::proof::array_field_minima(program, inputs.extents, inputs.mutations)
    })
}

/// The classes whose fields the solve follows (`Inputs::fixed_objects`): no view names one of
/// their instances and none is there before the program runs, so every array such a field holds
/// comes from a store of the program.
pub fn followed_classes(program: &Program) -> HashSet<ShapeId> {
    let objects = &program.objects;
    let viewed = |shape: ShapeId| {
        let class = objects.copied_class(shape);
        let mut views = objects.views.values();
        views.any(|view| view.implementations.contains_key(&class))
    };
    let shapes = objects.constructors.keys().copied();
    shapes
        .filter(|&shape| !viewed(shape) && !objects.persistent.iter().any(|o| o.shape == shape))
        .collect()
}

/// Uses the immutable syntax index for the program being laid out.
pub fn analyze_with_index(index: &typeudon_hir::flow::Index<'_>, inputs: &Inputs<'_>) -> Analysis {
    analyze_layout(index.program(), inputs, Some(index), &|| {
        crate::proof::array_field_minima_with_index(index, inputs.extents, inputs.mutations)
    })
}

/// The functions a body in the live set, or a runtime initializer, names in a call expression.
/// Why not `Sources::called`: that visits every lowered body, so a call in a function the proof
/// does not follow would make its callee look supplied and close its parameters as flag-free.
fn called_by_live(
    program: &Program,
    live: Option<&dyn Fn(FunctionId) -> bool>,
) -> HashSet<FunctionId> {
    struct Called(HashSet<FunctionId>);
    impl Visit for Called {
        fn expr(&mut self, expr: &Expr) {
            if let actions::Action::Enter(function, _) = actions::action(expr) {
                self.0.insert(function);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut called = Called(HashSet::default());
    match live {
        Some(live) => visit::reachable_program(&mut called, program, live),
        None => visit::program(&mut called, program),
    }
    called.0
}

/// The origins run the components are read from.
fn origins_run(program: &Program, live: Option<&dyn Fn(FunctionId) -> bool>) -> Escape {
    let calls = crate::call_graph::analyze(program);
    let called_live = called_by_live(program, live);
    let open = crate::call_graph::open_functions(program);
    // Open helpers (including implicit printers and bigint helpers invoked by the emitter) have
    // no call expression in the retained source call graph, so keep their whole callee closure.
    // An open identity without a lowered body is no graph node and contributes no callees.
    let open_reachable = calls.reachable_from(
        open.iter()
            .copied()
            .filter(|id| program.functions.contains_key(id)),
    );
    let reachable: HashSet<FunctionId> = program
        .functions
        .keys()
        .copied()
        .filter(|id| open_reachable.contains(id) || live.is_none_or(|live| live(*id)))
        .collect();
    // Why the functions nothing calls need an unknown input seed beside the open ones: their parameters
    // hold an array no call site names, so without a site of their own they join nothing and
    // the pooling of an uncalled function's parameters below cannot reach the allocations
    // its body passes on. Whether such a parameter pools its component is the `live` input's
    // decision, made there. The same retained-body reachability and externally entered method
    // identity as the array flow decide this, without making a hypothetical invocation an outside
    // observer of its return. Dead code cannot lend an unknown parameter to a
    // retained callee and a method that another behaviour can enter keeps unknown inputs.
    let unknown_inputs: HashSet<FunctionId> = reachable
        .iter()
        .copied()
        .filter(|id| {
            if open.contains(id) {
                return false;
            }
            let function = &program.functions[id];
            let live = live.is_none_or(|live| live(*id));
            let entry_reachable = calls.entry_reachable(*id);
            let external_method = function.kind == CallableKind::InstanceMethod
                && !entry_reachable
                && !calls.called_outside_component(*id);
            live && (!called_live.contains(id) || external_method)
        })
        .collect();
    let handed: HashSet<ExprId> = HashSet::default();
    Escape::analyze_origins(
        program,
        &Config {
            reachable: &reachable,
            shapes: &crate::handover::tracked_shapes(program),
            external: &open,
            unknown_inputs: Some(&unknown_inputs),
            handed: &handed,
            aliasing: true,
            array_members: ArrayMembers::Private,
            private_statics: true,
        },
    )
}

/// The components `analyze_layout` partitions by, which the Int32 families join their locations by.
pub(crate) fn layout_components(program: &Program) -> (LayoutComponents, HashSet<FunctionId>) {
    let kinds = Kinds::new(program);
    let copies = Sources::collect(program, &kinds);
    let calls = crate::call_graph::analyze(program);
    let bodies = calls.retained_with_initialisers();
    let live = |id: FunctionId| bodies.contains(&id);
    (
        crate::escape::components::layout(&origins_run(program, Some(&live)), program),
        copies.called,
    )
}

fn analyze_layout(
    program: &Program,
    inputs: &Inputs<'_>,
    index: Option<&typeudon_hir::flow::Index<'_>>,
    field_minima: &dyn Fn() -> HashMap<ExprId, u32>,
) -> Analysis {
    // The may-alias components over an origins run of the escape analysis: an array code
    // outside the program supplies is a site of its own there, and the pools a read of an
    // unknown value draws from join the sites handed to them. Why origins and not the
    // whole-program run the other consumers share: a location that can name an outside array
    // must not be joined to every other such location by one unknown value.
    let kinds = Kinds::new(program);
    let copies = Sources::collect(program, &kinds);
    let escape = origins_run(program, inputs.live);
    let components = crate::escape::components::layout(&escape, program);
    let mut sizes = components.counts;
    let LayoutComponents {
        expressions,
        bindings,
        fields,
        opaque,
        mut pooled,
        nested,
        elements,
        host_built,
        ..
    } = components;
    let mut out = Analysis {
        expressions,
        bindings,
        fields,
        layouts: vec![Layout::Lean; sizes.len()],
        ..Analysis::default()
    };
    // An allocation no alias rule connects is an array of its own: nothing else can make it
    // sparse, so only a seed in `holey` flags it.
    let mut singletons = Vec::new();
    let mut once = HashSet::default();
    for id in allocations(program, &kinds)
        .iter()
        .filter(|id| once.insert(**id))
    {
        match out.expressions.get(id) {
            Some(c) => {
                out.allocations.insert(*id, *c);
            }
            None => singletons.push(*id),
        }
    }
    for id in singletons {
        out.layouts.push(Layout::Lean);
        let c = (out.layouts.len() - 1) as u32;
        out.allocations.insert(id, c);
        out.expressions.insert(id, c);
        sizes.push(1);
    }
    let mut outside = HashSet::default();
    let called_live = called_by_live(program, inputs.live);
    let open = crate::call_graph::open_functions(program);
    // Why a live function with no live caller, or a non-live externally entered function such as
    // a constructor: the arrays its parameters hold come from outside the proof, so no allocation
    // set describes them. A syntactic call inside a skipped body does not make its callee
    // supplied; otherwise a dead chain could pass a presence-bearing array to a closed flag-free
    // parameter. Why not every non-live function: non-open linked helpers are emitted as
    // standalone roots with their own checked density, and pooling them widened unrelated code.
    for function in program.functions.values().filter(|function| {
        let live = inputs.live.is_none_or(|live| live(function.id));
        if live {
            !called_live.contains(&function.id)
        } else {
            open.contains(&function.id)
        }
    }) {
        for parameter in &function.parameters {
            if let Some(c) = out.bindings.get(&parameter.binding) {
                pooled.insert(*c);
                outside.insert(*c);
            }
        }
    }
    let mut received_sparse = HashSet::default();
    // Host-writable fields may hold arrays with no allocation in the program for the holey sets to
    // name.
    for field in program.fields.iter().filter(|f| f.host_writable()) {
        if let Some(c) = out.fields.get(&field.identity) {
            pooled.insert(*c);
            // Other external inputs and dense allocations still veto a
            // sparse-only component.
            if !program.receives_descriptor(field) {
                outside.insert(*c);
            }
        }
    }
    // The checked descriptor is an external origin with a known storage capability.
    for place in program.peer_arrays() {
        if let Some(&component) = out.fields.get(&place.field()) {
            pooled.insert(component);
            received_sparse.insert(component);
            out.layouts[component as usize] = Layout::Flagged;
        }
    }
    // Prefix facts depend on origins and integer bounds, not on the density
    // being solved. Treat all pools as open here, including nested pools that
    // the density solve may later establish are closed.
    out.unclosed = pooled.clone();
    out.unclosed.extend(nested.iter().copied());
    // Why once and on demand: it is an escape solve of the whole program, and two passes below ask
    // the same question, or neither does.
    let exposed = std::cell::LazyCell::new(|| crate::array_mutation::pooled_allocations(program));
    let prefixes = prefix::analyze(program, &out, inputs, &|id| (*exposed)(id));
    // Why the rows of the nested pools: an element read out of an array the solve does not name
    // can be any of them.
    let nested_rows: HashSet<ExprId> = out
        .allocations
        .iter()
        .filter(|(_, c)| nested.contains(c) || pooled.contains(c))
        .map(|(id, _)| *id)
        .collect();
    let held_arrays = escape.held_arrays();
    // Why with no sparse set: only the lengths are read here, and a row keeps the length its
    // literal gave it whatever storage it ends up with.
    let grids = crate::grid_rows::analyze(program, &HashSet::default(), &escape, inputs.extents);
    // The independent adapter builds its index only during field_minima, not while
    // solving density.
    let own;
    let answers = match index {
        Some(index) => index.answers(),
        None => {
            own = typeudon_hir::flow::Answers::new(program);
            &own
        }
    };
    let stores = crate::refine::Stores::of(answers, inputs.present_reads, &prefixes.reads);
    let mut density = density::analyze(
        program,
        inputs,
        &std::sync::Arc::new(stores),
        density::RowTargets {
            nested: &nested_rows,
            held: &held_arrays,
            origins: &escape,
            index,
            components: flow::ArrayComponents {
                expressions: &out.expressions,
                bindings: &out.bindings,
                fields: &out.fields,
                allocations: &out.allocations,
            },
        },
        &grids,
        field_minima(),
        // Without a published export there is no caller to hold to the requirement.
        &program
            .behaviour_export_abi
            .iter()
            .flat_map(|export| &export.methods)
            .map(|method| method.received_arrays.as_slice())
            .collect::<Vec<_>>(),
    );
    out.prefixes = prefixes.bounds;
    // An unnecessary flag is safe, but an incorrectly flag-free array is not.
    flag_density_components(&mut out, &density);
    // Why the pools of the rows are flagged: an array of arrays that came from another behaviour
    // is built by the backend from the positions and the flags of its rows, so a row has a hole
    // wherever the sender's had one, and no allocation of this program is a row to name it.
    for pool in &copies.jagged_pools {
        if let Some(c) = elements.get(pool)
            && out.layouts[*c as usize] == Layout::Lean
        {
            out.layouts[*c as usize] = Layout::Flagged;
        }
    }
    for seed in copies.seeds.iter().chain(&density.absent_copies) {
        if let Some(c) = out.expressions.get(seed)
            && out.layouts[*c as usize] == Layout::Lean
        {
            out.layouts[*c as usize] = Layout::Flagged;
        }
    }
    // Why kept apart: the nested pool of rows holds no array that is not an allocation or a copy
    // counted below, so it can still be labelled sparse when every allocation in it is.
    if density.untraced_stores {
        pooled.extend(nested);
        // An untraced write can reach a pool, not an independently enumerated
        // allocation that never enters one. Unknown or wire origins keep the
        // conservative representation. This affects allocation admission only,
        // not the separate facts about what elements are initialized.
        if !density.fresh_dense.is_empty() {
            density.fresh_dense.retain(|id| {
                inputs.mutations.closed_stable_origin(*id)
                    && !(*exposed)(*id)
                    && out.allocations.get(id).is_some_and(|c| !pooled.contains(c))
            });
        }
    }
    // Why a fixpoint: a copy of a copy of a holey array has the holes too, and a component
    // flagged here can be the input of another copy.
    out.wire_derived.extend(
        density
            .wire_copies
            .iter()
            .filter_map(|id| out.expressions.get(id).copied()),
    );
    flag_holey_copies(&mut out, &copies, &pooled);
    // Why a component with a copy or an array a host call answers is not sparse only: the copy
    // keeps the density of its input and the backend makes most host arrays dense, which the
    // allocations do not say.
    let mut dense_in_backend: HashSet<u32> = copies
        .copies
        .iter()
        .map(|copy| &copy.result)
        .filter_map(|expression| out.expressions.get(expression).copied())
        .chain(host_built.iter().map(|(_, component)| *component))
        .collect();
    let mut sparse_allocations: HashMap<u32, usize> = HashMap::default();
    for (id, c) in &out.allocations {
        let sparse = density.allocations.contains(id) && !copies.native.contains(id);
        if sparse {
            *sparse_allocations.entry(*c).or_default() += 1;
        } else {
            dense_in_backend.insert(*c);
        }
    }
    // Why a pool alone does not rule a component out: every array of the program that a pool
    // hands out is joined to it, so a dense one is in `dense_in_backend`. An uncalled parameter
    // or a serialized field holds arrays no expression of the program names.
    out.sparse_only = sparse_allocations
        .into_keys()
        .chain(received_sparse)
        .filter(|c| {
            out.layouts[*c as usize] == Layout::Flagged
                && !outside.contains(c)
                && !dense_in_backend.contains(c)
        })
        .collect();
    let mut counters = Counters {
        opaque: opaque.len(),
        ..Counters::default()
    };
    let mut allocations = vec![0usize; sizes.len()];
    for c in out.allocations.values() {
        allocations[*c as usize] += 1;
    }
    for (c, size) in sizes.iter().enumerate() {
        let class = match out.layouts[c] {
            Layout::Flagged => &mut counters.flagged,
            Layout::Lean => &mut counters.lean,
        };
        class.components += 1;
        class.nodes += size;
        class.allocations += allocations[c];
        class.largest = class.largest.max(*size);
    }
    out.unclosed = pooled;
    out.counters = counters;
    out.density = density;
    out
}

/// Flags the components that hold an array the density solve makes sparse.
fn flag_density_components(out: &mut Analysis, density: &density::Analysis) {
    let mut flagged: HashSet<u32> = HashSet::default();
    for (e, c) in &out.expressions {
        if density.allocations.contains(e) {
            flagged.insert(*c);
        }
    }
    for (b, c) in &out.bindings {
        if density.parameters.contains(b) {
            flagged.insert(*c);
        }
    }
    for (f, c) in &out.fields {
        if density.sparse_object_fields.contains(f) {
            flagged.insert(*c);
        }
    }
    for c in flagged {
        if out.layouts[c as usize] == Layout::Lean {
            out.layouts[c as usize] = Layout::Flagged;
        }
    }
}

/// Flags the components of a copy whose input is flagged or pooled, until nothing changes.
fn flag_holey_copies(out: &mut Analysis, copies: &Sources<'_>, pooled: &HashSet<u32>) {
    let mut changed = true;
    while changed {
        changed = false;
        for copy in &copies.copies {
            let Some(c) = out.expressions.get(&copy.result).copied() else {
                continue;
            };
            // Reuse the exact copy relation for the distinct origin capability,
            // even when this copy already has flags.
            if !out.wire_derived.is_empty()
                && !out.wire_derived.contains(&c)
                && copy.inputs.iter().any(|input| {
                    out.expressions
                        .get(input)
                        .is_some_and(|i| out.wire_derived.contains(i))
                })
            {
                changed |= out.wire_derived.insert(c);
            }
            if out.layouts[c as usize] != Layout::Lean {
                continue;
            }
            // Why an input in no component counts as holey: nothing is known of its origin.
            let holey_input = copy
                .inputs
                .iter()
                .any(|input| match out.expressions.get(input) {
                    Some(i) => out.layouts[*i as usize] != Layout::Lean || pooled.contains(i),
                    None => true,
                });
            if holey_input {
                out.layouts[c as usize] = Layout::Flagged;
                changed = true;
            }
        }
    }
}

/// A copy has its own array identity; its inputs constrain the representation
/// and element presence without making it an alias of those arrays.
struct CopyStorage {
    result: ExprId,
    inputs: Vec<ExprId>,
    /// A hole-preserving copy of exactly one checked nullable scalar kind.
    /// A materializing copy or an unknown/mixed kind never shares that proof.
    nullable_kind: Option<ScalarKind>,
}

/// The copy sources and allocations that determine the physical array capabilities.
struct Sources<'k> {
    kinds: &'k Kinds,
    copies: Vec<CopyStorage>,
    seeds: Vec<ExprId>,
    nullable: HashSet<ExprId>,
    nullable_kinds: HashMap<ExprId, ScalarKind>,
    filled: HashSet<ExprId>,
    fixed: Vec<ExprId>,
    /// The arrays rebuilt from a host array that the backend can make dense.
    native: HashSet<ExprId>,
    called: HashSet<FunctionId>,
    /// The element kinds of the arrays that an array of arrays rebuilt from a host array holds
    /// at every depth, each the key of a pool of nested arrays.
    jagged_pools: HashSet<ArrayElementKind>,
}
impl<'k> Sources<'k> {
    fn components(program: &Program) -> LayoutComponents {
        let calls = crate::call_graph::analyze(program);
        let bodies = calls.retained_with_initialisers();
        let live = |id: FunctionId| bodies.contains(&id);
        crate::escape::components::layout(&origins_run(program, Some(&live)), program)
    }
    fn collect(program: &Program, kinds: &'k Kinds) -> Self {
        let mut sources = Self {
            kinds,
            copies: Vec::new(),
            seeds: Vec::new(),
            nullable: HashSet::default(),
            nullable_kinds: HashMap::default(),
            filled: HashSet::default(),
            fixed: Vec::new(),
            native: HashSet::default(),
            called: HashSet::default(),
            jagged_pools: HashSet::default(),
        };
        visit::program(&mut sources, program);
        sources
    }
}
impl Visit for Sources<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let actions::Action::Enter(function, _) = actions::action(expr) {
            self.called.insert(function);
        }
        // Only a full fill initializes every position before an alias can see it.
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            arguments,
        } = &expr.kind
            && arguments.len() == 1
        {
            self.filled.insert(receiver.id);
        }
        if let ExprKind::New {
            target: NewTarget::NativeArrayOfNulls,
            arguments,
        } = &expr.kind
        {
            self.fixed.extend(arguments.iter().map(|value| value.id));
        }
        // Why a literal with a spread is a copy: the literal's own storage is a
        // different array from its source.
        if let ExprKind::Array { element, items } = &expr.kind {
            if let ArrayElementKind::NullHoles(kind) = element {
                self.nullable_kinds.insert(expr.id, *kind);
            } else {
                self.fixed.push(expr.id);
            }
            let spreads: Vec<ExprId> = items
                .iter()
                .filter_map(|item| match item {
                    ArrayItem::Spread(source) => Some(source.id),
                    ArrayItem::Element(_) | ArrayItem::Guarded { .. } => None,
                })
                .collect();
            if !spreads.is_empty() {
                self.copies.push(CopyStorage {
                    result: expr.id,
                    inputs: spreads,
                    nullable_kind: None,
                });
            }
        }
        if let actions::Action::Construct(target) = actions::action(expr) {
            match target {
                NewTarget::Array(element) => {
                    self.seeds.push(expr.id);
                    if let ArrayElementKind::NullHoles(kind) = element {
                        self.nullable.insert(expr.id);
                        self.nullable_kinds.insert(expr.id, *kind);
                    }
                }
                NewTarget::ArrayFromNativeElements(_) | NewTarget::ArrayFromNativeNulls => {
                    self.seeds.push(expr.id);
                }
                NewTarget::ArrayFromNative(_)
                | NewTarget::ArrayFromBoxedElements(_)
                | NewTarget::ArrayFromJagged(_) => {
                    self.seeds.push(expr.id);
                    self.native.insert(expr.id);
                    if let NewTarget::ArrayFromJagged(element) = target {
                        let mut kind = *element;
                        while let ArrayElementKind::Array(nested) = kind {
                            kind = nested.element();
                            self.jagged_pools.insert(kind);
                        }
                    }
                }
                _ => {}
            }
        }
        if let ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            arguments,
        } = &expr.kind
            && let Some(CopySources { arrays, .. }) =
                copy_sources(self.kinds, host, receiver, arguments)
        {
            let nullable_kind = match self.kinds.expr(expr) {
                Kind::Array(ArrayElementKind::NullHoles(kind))
                    if matches!(host, HostCall::ArraySlice | HostCall::ArrayConcat { .. })
                        && arrays.iter().all(|array| {
                            self.kinds.expr(array) == Kind::Array(ArrayElementKind::NullHoles(kind))
                        }) =>
                {
                    Some(kind)
                }
                _ => None,
            };
            self.copies.push(CopyStorage {
                result: expr.id,
                inputs: arrays.iter().map(|array| array.id).collect(),
                nullable_kind,
            });
        }
        visit::walk_expr(self, expr);
    }
}

/// The allocations of an array of scalars, in visiting order.
pub(crate) fn allocations(program: &Program, kinds: &Kinds) -> Vec<ExprId> {
    struct Collect<'k> {
        kinds: &'k Kinds,
        out: Vec<ExprId>,
    }
    impl Visit for Collect<'_> {
        fn expr(&mut self, expr: &Expr) {
            let relevant = match self.kinds.expr(expr) {
                Kind::Array(kind) => !kind.is_reference(),
                Kind::Unknown => true,
                Kind::Typed | Kind::Other => false,
            };
            let allocates = match &expr.kind {
                ExprKind::Array { .. } => true,
                ExprKind::New { target, .. } => matches!(
                    target,
                    NewTarget::Array(_)
                        | NewTarget::ArrayFromBoxedElements(_)
                        | NewTarget::ArrayFromJagged(_)
                        | NewTarget::ArrayFromNative(_)
                        | NewTarget::ArrayFromNativeElements(_)
                        | NewTarget::ArrayFromNativeNulls
                ),
                _ => false,
            };
            if relevant && allocates {
                self.out.push(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut collect = Collect {
        kinds,
        out: Vec::new(),
    };
    visit::program(&mut collect, program);
    collect.out
}
