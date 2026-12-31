//! Where every array of scalars flows in a program, followed from where each is made: the
//! locations (locals, module variables, fields, returns) and the allocations, copies and holes
//! that reach each of them, which the density solve reads.
use crate::array_kinds::{Kind, Kinds, copies_elements, copy_sources};
use crate::escape::{ArrayNameChoices, ArraySite, Escape, Name, WriteKind};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{ResultKind, host_effect};
use crate::refine::Stores;
use std::collections::VecDeque;
use std::sync::Arc;
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Location {
    Local(BindingId),
    Module(BindingId),
    Field(FieldId),
    /// A field of a class whose instance lives in fixed cells (`fixed_objects`): it is only ever a
    /// receiver, so an assignment to the field is the only way an array reaches it.
    ObjectField(FieldId),
    Return(FunctionId),
    /// A field projection whose receiver cannot name any object in the semantic solve.
    NoReceiver,
    /// Every array of one may-alias component, for a write through a name this flow does not
    /// trace (`Collect::reach_untraced`).
    Component(u32),
}
#[derive(Clone, Copy)]
pub(super) enum Source {
    Location(Location),
    Allocation(ExprId),
    /// A `new Array(n)`: every position of it is a hole until written.
    Hole(ExprId),
    /// A `slice` or `concat` result: the backend gives it the density of what it copies, so it is
    /// holey exactly when one of its inputs is.
    Copy(ExprId),
    Unknown,
}
/// `origin` with the allocations it copies where it is a `slice` or `concat` result.
pub(super) fn with_copied(
    origin: ExprId,
    copy_inputs_of: &HashMap<ExprId, &Vec<Source>>,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
) -> Vec<ExprId> {
    let mut all = vec![origin];
    if copy_inputs_of.contains_key(&origin) {
        all.extend(copied_allocations(origin, copy_inputs_of, origins));
    }
    all
}
/// The allocations a `slice` or `concat` result copies, through copies of copies.
pub(super) fn copied_allocations(
    copy: ExprId,
    copy_inputs_of: &HashMap<ExprId, &Vec<Source>>,
    origins: &HashMap<Location, HashSet<Option<ExprId>>>,
) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut seen: HashSet<ExprId> = HashSet::default();
    let mut pending = vec![copy];
    while let Some(copy) = pending.pop() {
        if !seen.insert(copy) {
            continue;
        }
        for input in copy_inputs_of
            .get(&copy)
            .into_iter()
            .flat_map(|inputs| inputs.iter())
        {
            match input {
                Source::Allocation(id) => found.push(*id),
                Source::Location(location) => found.extend(
                    origins
                        .get(location)
                        .into_iter()
                        .flatten()
                        .filter_map(|origin| *origin),
                ),
                Source::Copy(inner) => pending.push(*inner),
                Source::Hole(_) | Source::Unknown => {}
            }
        }
    }
    found
}
#[derive(Default, Clone)]
pub(super) struct SourceFacts {
    received: HashSet<ExprId>,
    trace_null_literals: bool,
    pub(super) semantic_walk: bool,
    fixed: HashSet<FieldId>,
    pub(super) no_receiver: HashSet<ExprId>,
    /// The arrays a container read resolves to. The ordinary presence proof still judges
    /// every literal, its spreads and the stores reaching it.
    reads: HashMap<ExprId, Vec<Source>>,
}

#[derive(Default)]
struct ContainerReads {
    reads: HashMap<ExprId, Vec<Source>>,
    iterated: HashMap<BindingId, Vec<Source>>,
    origins: HashSet<ExprId>,
    closed_literals: HashSet<ExprId>,
    no_receiver: HashSet<ExprId>,
    store_targets: HashMap<ExprId, Vec<ExprId>>,
    shrinks: HashMap<ExprId, Vec<ExprId>>,
}
impl ContainerReads {
    fn apply(self, collected: &mut Collect) {
        collected.sources.reads = self.reads;
        collected.iterated = self.iterated;
        collected.container_origins.extend(self.origins);
        collected.closed_literals = self.closed_literals;
        collected.sources.no_receiver = self.no_receiver;
        collected.store_targets = self.store_targets;
        collected.shrink_targets = self.shrinks;
    }
    fn changes_storage(&self) -> bool {
        !self.reads.is_empty() || !self.iterated.is_empty() || !self.no_receiver.is_empty()
    }
}

fn container_reads(
    program: &Program,
    escape: &Escape,
    storage: &Collect,
    include_reference: bool,
) -> ContainerReads {
    struct Reads<'a> {
        function: FunctionId,
        escape: &'a Escape,
        storage: &'a Collect,
        include_reference: bool,
        store_targets: HashMap<ExprId, Vec<ExprId>>,
        shrinks: HashMap<ExprId, Vec<ExprId>>,
        reads: HashMap<ExprId, (Vec<ArraySite>, bool)>,
        literals: Vec<ArraySite>,
        no_receiver: HashSet<ExprId>,
    }
    impl Visit for Reads<'_> {
        fn expr(&mut self, expr: &Expr) {
            if self.storage.reference_literals.contains(&expr.id)
                && let Some(sites) = self.escape.private_arrays(self.function, expr)
            {
                self.literals.extend(sites);
            }
            let indexed =
                self.include_reference && self.storage.reference_writes.contains(&expr.id);
            if (self.storage.store_targets.contains_key(&expr.id) || indexed)
                && let Some(sites) = self.escape.private_arrays(self.function, expr)
                && (!indexed
                    || sites
                        .iter()
                        .all(|site| self.storage.reference_literals.contains(&site.expr)))
            {
                self.store_targets
                    .insert(expr.id, sites.into_iter().map(|site| site.expr).collect());
            }
            if self.storage.shrink_targets.contains_key(&expr.id)
                && let Some(sites) = self.escape.private_arrays(self.function, expr)
            {
                self.shrinks
                    .insert(expr.id, sites.into_iter().map(|site| site.expr).collect());
            }
            if let Some(Kind::Array(k)) = self.storage.kinds.as_ref().map(|kinds| kinds.expr(expr))
            {
                // A field projection without any possible receiver names no array, for a scalar
                // field in the storage flow too; reference arrays still take that fact only in
                // the semantic walk.
                if (!k.is_reference() || self.include_reference)
                    && let ExprKind::Get {
                        target: FieldTarget::Object { shape, .. },
                        receiver: Some(receiver),
                    } = &expr.kind
                    && self.escape.no_receiver(self.function, *shape, receiver)
                {
                    self.no_receiver.insert(expr.id);
                }
                if k.is_reference() {
                    if self.include_reference
                        && (!self.storage.reference_literals.is_empty()
                            || !self.storage.trees.is_empty())
                    {
                        let mut inputs = Vec::new();
                        sources(&self.storage.sources, expr, &mut inputs);
                        if matches!(inputs.as_slice(), [Source::Unknown])
                            && let Some(sites) = self.escape.private_arrays(self.function, expr)
                        {
                            self.reads.insert(expr.id, (sites, false));
                        }
                    }
                } else if (self.include_reference && !self.storage.trees.is_empty())
                    || !self.storage.scalar_literals.is_empty()
                    || !self.storage.sized.is_empty()
                    || !self.storage.sized_empty.is_empty()
                {
                    let mut inputs = Vec::new();
                    sources(&self.storage.sources, expr, &mut inputs);
                    if matches!(inputs.as_slice(), [Source::Unknown])
                        && let Some(sites) = self.escape.private_arrays(self.function, expr)
                    {
                        self.reads.insert(expr.id, (sites, true));
                    }
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut reads = Reads {
        escape,
        storage,
        include_reference,
        function: crate::escape::NO_FUNCTION,
        store_targets: HashMap::default(),
        shrinks: HashMap::default(),
        reads: HashMap::default(),
        literals: Vec::new(),
        no_receiver: HashSet::default(),
    };
    visit::initializers(&mut reads, program);
    for function in program.functions.values() {
        reads.function = function.id;
        visit::function(&mut reads, function);
    }
    // An indexed store needs both its value and its position checked. Only
    // close a literal when every such receiver feeds this allocation to
    // both checks, even if the write uses a different alias.
    let traced_reference = |site: &ArraySite| {
        include_reference
            && storage.reference_literals.contains(&site.expr)
            && site.writes.iter().all(|(array, kind)| match kind {
                WriteKind::Push => reads.store_targets.contains_key(array),
                WriteKind::Store => reads
                    .store_targets
                    .get(array)
                    .is_some_and(|targets| targets.contains(&site.expr)),
                WriteKind::Shrink => reads.shrinks.contains_key(array),
                _ => false,
            })
    };
    let traced_scalar = |site: &ArraySite| {
        (storage.scalar_literals.contains(&site.expr)
            || storage.sized.contains(&site.expr)
            || storage.sized_empty.contains(&site.expr))
            && site.writes.iter().all(|(array, kind)| match kind {
                WriteKind::Store => true,
                WriteKind::Push | WriteKind::Fill => reads.store_targets.contains_key(array),
                WriteKind::Shrink => reads.shrinks.contains_key(array),
                WriteKind::Unknown => false,
            })
    };
    let copies: HashSet<ExprId> = storage.copies.iter().map(|(id, _)| *id).collect();
    let supported = |sites: Vec<ArraySite>, scalar: bool| {
        let mut origins = Vec::new();
        for site in sites {
            // The transfer rejects missing rows. The presence of elements
            // in a row is a separate, checked condition. Only unchanged
            // projections can rely on either entry fact.
            let received = if scalar {
                &storage.leaves
            } else {
                &storage.trees
            };
            if include_reference && site.writes.is_empty() && received.contains(&site.expr) {
                origins.push(Source::Allocation(site.expr));
            } else if traced_reference(&site) || (scalar && traced_scalar(&site)) {
                origins.push(
                    if scalar
                        && storage.sized.contains(&site.expr)
                        && !storage.filled.contains(&site.expr)
                    {
                        Source::Hole(site.expr)
                    } else {
                        Source::Allocation(site.expr)
                    },
                );
            } else if scalar && copies.contains(&site.expr) && site.writes.is_empty() {
                origins.push(Source::Copy(site.expr));
                origins.push(Source::Unknown);
            } else {
                return None;
            }
        }
        Some(origins)
    };
    let closed_literals = reads
        .literals
        .into_iter()
        .filter(traced_reference)
        .map(|site| site.expr)
        .collect();
    let mut out = ContainerReads {
        closed_literals,
        no_receiver: reads.no_receiver,
        ..ContainerReads::default()
    };
    let record_sources = |sources: &[Source], origins: &mut HashSet<ExprId>| {
        for source in sources {
            match source {
                Source::Allocation(id) | Source::Hole(id) | Source::Copy(id) => {
                    origins.insert(*id);
                }
                Source::Location(_) | Source::Unknown => {}
            }
        }
    };
    for (id, (sites, scalar)) in reads.reads {
        if let Some(sources) = supported(sites, scalar) {
            record_sources(&sources, &mut out.origins);
            out.reads.insert(id, sources);
        }
    }
    for &binding in storage.iterated.keys() {
        let scalar = storage.kinds.as_ref().is_some_and(
            |kinds| matches!(kinds.binding(binding), Kind::Array(k) if !k.is_reference()),
        );
        if let Some(sources) = escape
            .binding_arrays(binding, |id| {
                include_reference && storage.trees.contains(&id)
            })
            .and_then(|sites| supported(sites, scalar))
        {
            record_sources(&sources, &mut out.origins);
            out.iterated.insert(binding, sources);
        }
    }
    out.store_targets = reads.store_targets;
    out.shrinks = reads.shrinks;
    out
}

impl SourceFacts {
    /// Whether the result of a copying call is traced to what it copies. Why not every copy for
    /// storage: that solve still treats the result of a `splice` or `Array.from` as unknown.
    fn traces_copy(&self, host: &HostCall) -> bool {
        copies_elements(host)
            && (self.semantic_walk
                || matches!(host, HostCall::ArraySlice | HostCall::ArrayConcat { .. }))
    }
}

pub(super) fn sources(facts: &SourceFacts, expr: &Expr, output: &mut Vec<Source>) {
    match &expr.kind {
        // A checked read of a borrowed input supplies an independent initial
        // value. Its storage still needs flags even when entry presence holds.
        ExprKind::Get { .. } if facts.received.contains(&expr.id) => {
            output.push(Source::Allocation(expr.id))
        }
        ExprKind::Get { .. } if facts.no_receiver.contains(&expr.id) => {
            output.push(Source::Location(Location::NoReceiver))
        }
        ExprKind::Local(id) => output.push(Source::Location(Location::Local(*id))),
        ExprKind::Module(id) => output.push(Source::Location(Location::Module(*id))),
        ExprKind::Get {
            target: FieldTarget::Behavior(id),
            ..
        } => output.push(Source::Location(Location::Field(*id))),
        ExprKind::Get {
            target: FieldTarget::Object { field, .. },
            ..
        } if facts.fixed.contains(field) => {
            output.push(Source::Location(Location::ObjectField(*field)))
        }
        ExprKind::Array {
            element:
                ArrayElementKind::Scalar(_)
                | ArrayElementKind::Int32Number
                | ArrayElementKind::Int64BigInt
                | ArrayElementKind::SparseNullableScalar(_)
                | ArrayElementKind::NullableScalar(_),
            ..
        } => output.push(Source::Allocation(expr.id)),
        ExprKind::Array { element, .. }
            if element.is_reference() || (facts.trace_null_literals && element.null_holes()) =>
        {
            output.push(Source::Allocation(expr.id))
        }
        ExprKind::New {
            target:
                NewTarget::ArrayFromNative(_)
                | NewTarget::ArrayFromNativeElements(_)
                | NewTarget::ArrayFromNativeNulls,
            ..
        } => output.push(Source::Allocation(expr.id)),
        // The sender's copy (`BoxedArrayOfElements`) refuses an array of host references that may
        // have a hole, and no carried element type admits `undefined`. Why only for a walk: the
        // storage solve has no density for an array of references that another program built.
        ExprKind::New {
            target: NewTarget::ArrayFromBoxedElements(_),
            ..
        } if facts.semantic_walk => output.push(Source::Allocation(expr.id)),
        ExprKind::New {
            target: NewTarget::Array(_),
            arguments,
        } => {
            let empty = matches!(
                arguments.first().map(|length| &length.kind),
                Some(ExprKind::Literal(Literal::Number(0.0)))
            );
            // Only the backend's density tells a zero length apart: an array of references is
            // dense then, while an array of scalars is always sparse. Why the scalar one is an
            // empty allocation, not a hole source: it has no hole until an index write adds one,
            // and a spread of it must stay accepted.
            if !empty {
                output.push(Source::Hole(expr.id));
            } else {
                output.push(Source::Allocation(expr.id));
            }
        }
        // The pieces of a `split` and the keys or values of a Map or Set are allocations of the
        // program like a literal: a store past their length is a store the solve classifies, not
        // one into an array it cannot see.
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringSplit | HostCall::MapToArray(..)),
            ..
        } => output.push(Source::Allocation(expr.id)),
        // So is the array of results of a `Promise.all`, which has every element when it is seen.
        ExprKind::Await(_) => match crate::escape::results_call(expr) {
            Some((call, _)) => output.push(Source::Allocation(call.id)),
            None => untraced(facts, expr, output),
        },
        ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(_),
            ..
        } if facts.traces_copy(host) => {
            output.push(Source::Copy(expr.id));
            output.push(Source::Unknown);
        }
        // In-place array operations return the very same logical array. Follow
        // the receiver, rather than treating its result as an untraced source:
        // a later store through that alias must affect the original allocation.
        ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            ..
        } if host_effect(host).result == ResultKind::Receiver
            && !host_effect(host).native_container =>
        {
            sources(facts, receiver, output)
        }
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => output.push(Source::Location(Location::Return(*function))),
        ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            value,
            ..
        } => sources(facts, value, output),
        // Why the nullish branch is no source: it is no array, so no store reaches anything
        // through it. Counted as untraced, one `flag ? new Array(n) : null` would make every
        // store through its binding reach every row of every nested array.
        ExprKind::Conditional { yes, no, .. } => match (is_nullish(yes), is_nullish(no)) {
            (false, true) => sources(facts, yes, output),
            (true, false) => sources(facts, no, output),
            _ => {
                sources(facts, yes, output);
                sources(facts, no, output);
            }
        },
        ExprKind::Logical {
            operator,
            left,
            right,
        } => {
            // An array is always truthy, so the left of `&&` is never the array it yields.
            if *operator != LogicalOperator::And {
                sources(facts, left, output);
            }
            sources(facts, right, output);
        }
        _ => untraced(facts, expr, output),
    }
}
/// The origins the escape solve gives an expression whose form says nothing of them.
fn untraced(facts: &SourceFacts, expr: &Expr, output: &mut Vec<Source>) {
    if let Some(origins) = facts.reads.get(&expr.id) {
        output.extend(origins.iter().copied());
    } else if !is_nullish(expr) {
        output.push(Source::Unknown);
    }
}
fn is_nullish(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::Literal(Literal::Null | Literal::Undefined)
    )
}
/// Whether a value may be what a conditional with one nullish branch chose.
fn chooses_against_null(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Conditional { yes, no, .. } => {
            is_nullish(yes) != is_nullish(no)
                || chooses_against_null(yes)
                || chooses_against_null(no)
        }
        ExprKind::Assign { value, .. } => chooses_against_null(value),
        ExprKind::Logical { left, right, .. } => {
            chooses_against_null(left) || chooses_against_null(right)
        }
        _ => false,
    }
}
/// The arrays a value assigned to a fixed-object field may be, as `sources` gives them, except that
/// a literal of null holes is the allocation it is. Why only here: `sources` leaves that literal
/// untraced so a copy or spread of it stays accepted, while the field needs to know it holds a
/// sparse array, which every such literal is (`absent_literals`).
fn field_sources(facts: &SourceFacts, expr: &Expr, output: &mut Vec<Source>) {
    match &expr.kind {
        ExprKind::Array {
            element: ArrayElementKind::NullHoles(_),
            ..
        } => output.push(Source::Allocation(expr.id)),
        ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            value,
            ..
        } => field_sources(facts, value, output),
        ExprKind::Conditional { yes, no, .. } => {
            field_sources(facts, yes, output);
            field_sources(facts, no, output);
        }
        ExprKind::Logical {
            operator,
            left,
            right,
        } => {
            if *operator != LogicalOperator::And {
                field_sources(facts, left, output);
            }
            field_sources(facts, right, output);
        }
        _ => sources(facts, expr, output),
    }
}
/// The `new Array(n)` of scalars a default value can evaluate to, through the branches of a
/// conditional, a logical expression and an assignment, as `field_sources` follows them.
fn sized_default_leaves(expr: &Expr, output: &mut HashSet<ExprId>) {
    match &expr.kind {
        ExprKind::New {
            target: NewTarget::Array(kind),
            ..
        } if !kind.is_reference() => {
            output.insert(expr.id);
        }
        ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            value,
            ..
        } => sized_default_leaves(value, output),
        ExprKind::Conditional { yes, no, .. } => {
            sized_default_leaves(yes, output);
            sized_default_leaves(no, output);
        }
        ExprKind::Logical {
            operator,
            left,
            right,
        } => {
            if *operator != LogicalOperator::And {
                sized_default_leaves(left, output);
            }
            sized_default_leaves(right, output);
        }
        _ => {}
    }
}
/// What an element that is an indexed read of a sparse array makes sparse.
pub(super) enum Sink {
    /// An array literal whose element is the read.
    Literal(ExprId),
    /// The arrays that receive the read through a push, fill, splice, unshift or index write, and
    /// the operand that names them.
    Destination(ExprId, Vec<Source>),
}
/// A write that can leave an array without an element, by the operand that names the array.
struct AbsentReceiver {
    array: ExprId,
    sources: Vec<Source>,
    write: AbsentWrite,
}
enum AbsentWrite {
    /// A copy of host elements, which can leave holes.
    HostCopy,
    /// A store of a maybe-`undefined` value, with the index of an index store.
    Store(Option<ExprId>),
}
#[derive(Default)]
pub(super) struct Collect {
    /// A read of a replaceable peer slot can introduce storage with
    /// no allocation in this program, even after a local assignment.
    foreign: HashSet<Location>,
    /// The outer allocation and the scalar positions of a received tree.
    trees: HashSet<ExprId>,
    pub(super) leaves: HashSet<ExprId>,
    /// The locations that may hold the result of a conditional with one nullish branch.
    pub(super) chosen_against_null: HashSet<Location>,
    /// The private behaviour fields whose array nothing else can name: the initializer makes it,
    /// it is never assigned again, and no other name holds it (`Escape::only_names`). Why only
    /// these: the origins of a store through any other name are not all traced (a parameter
    /// default, a returned closure, an awaited value).
    pub(super) unaliased_fields: HashSet<FieldId>,
    /// Record literals whose holders retain the selected descriptor’s presence flags.
    pub(super) owned_records: HashMap<ExprId, FieldId>,
    /// Array operands whose inserted values cannot be undefined, even via element reads.
    pub(super) defined_writes: HashSet<ExprId>,
    /// Direct local returns, with a missing entry for any other return expression.
    pub(super) returned_locals: HashMap<FunctionId, Vec<Option<(BindingId, ExprId)>>>,
    /// The semantic walk can start from coverage at these exits. Earlier reads
    /// of the local still see its original allocation.
    pub(super) covered_returns: HashSet<FunctionId>,
    /// Those of `unaliased_fields` whose every element store writes a value that cannot be
    /// `undefined`.
    pub(super) defined_store_fields: HashSet<FieldId>,
    /// The `filled` allocations whose fill value is a literal.
    pub(super) literal_filled: HashSet<ExprId>,
    /// The static array/non-array kind of each expression, for a concat argument that cannot
    /// be an array to spread.
    pub(super) kinds: Option<Kinds>,
    pub(super) map_arrays: HashMap<ExprId, MapType>,
    pub(super) edges: HashMap<Location, HashSet<Location>>,
    pub(super) seeds: Vec<(Location, Option<ExprId>)>,
    pub(super) defined: HashSet<Location>,
    pub(super) parameters: HashMap<FunctionId, Vec<(BindingId, bool)>>,
    /// The locals an assignment writes after their declaration.
    pub(super) rebound: HashSet<BindingId>,
    /// The arrays rebuilt from the elements and presence a peer sent: always sparse, and they
    /// can have holes whatever the program does.
    pub(super) host_copies: HashSet<ExprId>,
    /// Exact native string-array conversions: each CLR array position is a
    /// string or null. Its nullable physical flag distinguishes null, not a
    /// semantic hole. Later writes still participate in the same origin solve.
    pub(super) native_null_copies: HashSet<ExprId>,
    /// Independently checked wire presence constrains the received initial values,
    /// never their backing or any later store. Empty for the ordinary solve.
    pub(super) assumed_host_present: HashSet<ExprId>,
    /// The arrays that give a local its density class in the backend: those its declaration
    /// initializes it with, or for a parameter those its calls pass.
    pub(super) initializers: HashMap<BindingId, Vec<Source>>,
    /// The functions with a `return` inside a `try` that has a `finally`.
    pub(super) finally_returns: HashSet<FunctionId>,
    /// The locals declared as arrays of references.
    pub(super) reference_locals: HashSet<BindingId>,
    pub(super) empty: HashSet<ExprId>,
    /// `new Array(0)` of scalars: the backend allocates it sparse.
    pub(super) sized_empty: HashSet<ExprId>,
    /// `new Array(n)` of references. The backend makes one dense when it proves `n` is 0, and a
    /// copy has the density of its input, so these never make a copy sparse here. A copy of one
    /// that does have holes is refused where `map` keeps them, like the array itself.
    pub(super) reference_arrays: HashSet<ExprId>,
    /// The array literals of references: an allocation the density solve traces whose storage is
    /// always dense.
    pub(super) reference_literals: HashSet<ExprId>,
    /// Scalar array literals, whose storage capability the density solve selects from the writes
    /// that reach them.
    pub(super) scalar_literals: HashSet<ExprId>,
    /// Private reference literals whose only writes are fully traced insertions.
    pub(super) closed_literals: HashSet<ExprId>,
    /// The literals of records, class instances or arrays. A position of one without an element
    /// reads as a null reference, so the sparse storage can hold it, unlike a literal of views or
    /// host objects.
    pub(super) gappable_literals: HashMap<ExprId, ArrayElementKind>,
    /// The literals whose elements are Promises. A store of `undefined` gives one the sparse
    /// layout, unlike other reference literals.
    pub(super) promise_literals: HashSet<ExprId>,
    /// The locations a `slice` result is written to, with the call: the `Unknown` that `sources`
    /// adds beside its `Copy` stands for what the copy may hold, which `sliced` traces.
    pub(super) paired: Vec<(Location, ExprId)>,
    /// The arrays every traced copy takes its elements from.
    pub(super) copies: Vec<(ExprId, Vec<Source>)>,
    /// The copies of one array with nothing appended.
    pub(super) sliced: HashSet<ExprId>,
    pub(super) writes: Vec<(Vec<Source>, ExprId, ExprId, Origin)>,
    /// Receivers of index stores whose declared kind may be an array of references (or is not
    /// known), which an unplaced code store can leave a semantic hole in.
    pub(super) reference_writes: HashSet<ExprId>,
    /// The indices of stores that are a number literal, which the backend reads as an element
    /// or as an own property by its value, never by a runtime test.
    pub(super) literal_indices: HashSet<ExprId>,
    /// Exact numeric keys whose shared constant classification excludes element indices.
    pub(super) property_indices: HashSet<ExprId>,
    pub(super) property_observations: Vec<(ExprId, BindingId)>,
    /// The least length a `concat` result has: what its literal and non-array arguments hold,
    /// with an argument appended as one element.
    pub(super) copy_minimum: HashMap<ExprId, u32>,
    pub(super) sparse_destinations: Vec<Source>,
    /// The array operands of `sparse_destinations` and `absent_stores` with their sources and, for
    /// an index store of a maybe-`undefined` value, the index.
    absent_receivers: Vec<AbsentReceiver>,
    /// The arrays that a maybe-`undefined` value is pushed or written into: it is stored as an
    /// `undefined` element, which Node visits and a hole it skips.
    pub(super) absent_stores: Vec<(Source, Option<ExprId>)>,
    /// The arrays that another program may write an `undefined` into.
    pub(super) received_absent: Vec<Source>,
    /// Used only for the semantic no-stored-undefined query. Storage still
    /// accounts for every write, including movement of an unset flag.
    permutation_stores: HashSet<ExprId>,
    /// The `concat` results that receive a maybe-`undefined` argument as an element.
    pub(super) absent_copies: HashSet<ExprId>,
    /// The `map` results that receive a hole where their source has no element: the result, the
    /// source and the expression that reads the source.
    pub(super) mapped: Vec<(Vec<Source>, Vec<Source>, ExprId)>,
    pub(super) absent_literals: HashSet<ExprId>,
    /// The array literals written with an element that may be `undefined`. A literal of null
    /// holes is among `absent_literals` without one.
    pub(super) undefined_literals: HashSet<ExprId>,
    /// The elements that are absent only when the array they are read from can lack an element:
    /// the sink they would make sparse and the arrays they are read from.
    pub(super) conditional: Vec<(Sink, Vec<Vec<Source>>)>,
    /// For each entry of `conditional`, the element reads (array, index) whose value the sink
    /// receives and that no presence proof covers.
    pub(super) conditional_reads: Vec<Vec<(ExprId, ExprId)>>,
    /// For each entry of `conditional`, every element read whose value the sink receives.
    pub(super) conditional_every_read: Vec<Vec<(ExprId, ExprId)>>,
    /// What a stored value may lack.
    pub(super) stores: Arc<Stores>,
    pub(super) sources: SourceFacts,
    /// The storage pass identifies queries by key. Only the semantic
    /// pass supplies their private allocations, omitting unresolved keys.
    iterated: HashMap<BindingId, Vec<Source>>,
    /// Array expressions that a resolved container read can supply.
    pub(super) container_origins: HashSet<ExprId>,
    store_targets: HashMap<ExprId, Vec<ExprId>>,
    /// Receivers of `pop`, `shift`, and `splice` whose insertions passed the shared store proof.
    shrink_targets: HashMap<ExprId, Vec<ExprId>>,
    /// The arrays every location is given, a literal of null holes included (see
    /// `field_sources`), which `origins` leaves untraced.
    pub(super) traced_values: HashMap<Location, Vec<Source>>,
    /// The arrays a defaulted parameter's default may be, as `field_sources` gives them.
    pub(super) parameter_defaults: HashMap<BindingId, Vec<Source>>,
    /// The default expression of each defaulted parameter.
    parameter_default_values: HashMap<BindingId, Expr>,
    /// The `new Array(n)` of scalars that are parameter defaults. Why not `holes`: a default is not
    /// bound through `binding`, so nothing else records it there.
    pub(super) sized_defaults: HashSet<ExprId>,
    /// `new Array(n)` allocations with a length that is not the literal 0.
    pub(super) holes: HashSet<ExprId>,
    /// Every `new Array(n)` of scalars with a length that is not the literal 0, wherever its value
    /// goes: `holes` sees only one that is stored in a variable or a field.
    pub(super) sized: HashSet<ExprId>,
    /// Every `new Array(n)` of any element kind with a length that is not the literal 0, wherever
    /// its value goes, so one written straight into a container is known to have holes.
    pub(super) constructed: HashSet<ExprId>,
    /// Actual sized host-reference constructors, including a literal zero length.
    pub(super) sized_host_references: HashMap<ExprId, ArrayElementKind>,
    /// The `new Array(n)` of numbers that is the receiver of a `fill` with one value: every
    /// position holds that value before the array is first observed, so it has no hole.
    pub(super) filled: HashSet<ExprId>,
    /// The arrays built from a received native array: they carry no hole, and a hole cannot be
    /// stored in them.
    pub(super) native: HashSet<ExprId>,
    /// The sources of every spread element of an array literal, by the spread expression.
    pub(super) spreads: Vec<(ExprId, ExprId, Vec<Source>)>,
}
impl Collect {
    fn compatible_choices(&self, choices: &ArrayNameChoices) -> bool {
        let Some(kind) = self.gappable_literals.get(&choices.representative) else {
            return false;
        };
        choices
            .origins
            .iter()
            .all(|id| self.empty.contains(id) && self.gappable_literals.get(id) == Some(kind))
    }

    pub(super) fn may_be_absent(&self, expr: &Expr) -> bool {
        self.stores.absence(expr).stored
    }
    // Keep ordinary sources alongside the private aliases. A mixed or
    // untraced input still has to participate in the same proof.
    fn store_inputs(&self, array: &Expr) -> Vec<Source> {
        let mut inputs = Vec::new();
        sources(&self.sources, array, &mut inputs);
        if self.sources.semantic_walk
            && let Some(aliases) = self.store_targets.get(&array.id)
        {
            inputs.extend(aliases.iter().copied().map(Source::Allocation));
        }
        inputs
    }
    fn absent_receiver(&mut self, array: &Expr, inputs: &[Source], write: AbsentWrite) {
        self.absent_receivers.push(AbsentReceiver {
            array: array.id,
            sources: inputs.to_vec(),
            write,
        });
    }
    /// Gives every write whose receiver this flow does not trace (a variable a callback captured,
    /// a field of a class instance) all arrays of the receiver's may-alias component. Why not
    /// leave it untraced: the write would then mark no array, and a read of the same array
    /// through a traced name would take its elements for present.
    fn reach_untraced(
        &mut self,
        origins: &mut OriginMap,
        origins_traced: &OriginMap,
        components: &ArrayComponents<'_>,
    ) {
        let mut reached = HashSet::default();
        let mut reach = |array: ExprId, inputs: &mut Vec<Source>| {
            if !names_every_array(inputs, origins_traced)
                && let Some(&component) = components.expressions.get(&array)
            {
                inputs.push(Source::Location(Location::Component(component)));
                reached.insert(component);
            }
        };
        for (inputs, array, ..) in &mut self.writes {
            reach(*array, inputs);
        }
        for (sink, _) in &mut self.conditional {
            if let Sink::Destination(array, inputs) = sink {
                reach(*array, inputs);
            }
        }
        for receiver in &mut self.absent_receivers {
            reach(receiver.array, &mut receiver.sources);
        }
        for receiver in std::mem::take(&mut self.absent_receivers) {
            let sources = receiver.sources.into_iter();
            match receiver.write {
                AbsentWrite::HostCopy => self.sparse_destinations.extend(sources),
                AbsentWrite::Store(index) => self
                    .absent_stores
                    .extend(sources.map(|source| (source, index))),
            }
        }
        if reached.is_empty() {
            return;
        }
        let mut arrays: HashMap<u32, HashSet<Option<ExprId>>> = HashMap::default();
        let mut add = |component: Option<&u32>, array: ExprId| {
            if let Some(component) = component.filter(|c| reached.contains(*c)) {
                arrays.entry(*component).or_default().insert(Some(array));
            }
        };
        for (array, component) in components.allocations {
            add(Some(component), *array);
        }
        // Why the places too: the result of a host call is an array with no allocation to list.
        for (location, held) in origins.iter() {
            let place = match location {
                Location::Local(id) | Location::Module(id) => components.bindings.get(id),
                Location::Field(id) | Location::ObjectField(id) => components.fields.get(id),
                Location::Return(_) | Location::NoReceiver | Location::Component(_) => None,
            };
            for array in held.iter().flatten() {
                add(place, *array);
                add(components.expressions.get(array), *array);
            }
        }
        origins.extend(
            arrays
                .into_iter()
                .map(|(component, held)| (Location::Component(component), held)),
        );
    }
    fn record_shrink_target(&mut self, array: &Expr) {
        if !self.sources.semantic_walk {
            self.shrink_targets.entry(array.id).or_default();
        }
    }

    fn host_array_receiver_call(&mut self, call: &HostCall, array: &Expr, arguments: &[Expr]) {
        if matches!(call, HostCall::ArrayRequireIndexOnlyKeys)
            && let ExprKind::Local(binding) = array.kind
        {
            self.property_observations.push((array.id, binding));
        }
        let effect = host_effect(call);
        let inserted: Vec<_> = effect.receiver_elements.operands(arguments).collect();
        let mut insertion_defined = inserted.is_empty();
        if !inserted.is_empty() {
            let inputs = self.store_inputs(array);
            if !self.sources.semantic_walk {
                self.store_targets.entry(array.id).or_default();
            }
            if inserted.iter().any(|value| self.may_be_absent(value)) {
                self.absent_receiver(array, &inputs, AbsentWrite::Store(None));
            }
            let mut defined = true;
            for value in inserted {
                defined &= self.conditional_sink(
                    || Sink::Destination(array.id, inputs.clone()),
                    value,
                    false,
                );
            }
            if defined {
                self.defined_writes.insert(array.id);
            }
            insertion_defined = defined;
        }
        if matches!(call, HostCall::ArrayPop | HostCall::ArrayShift)
            || matches!(call, HostCall::ArraySplice) && insertion_defined
        {
            self.record_shrink_target(array);
        }
    }

    /// `unproven` also names the reads no proof places inside, for a sink that cannot take the
    /// `undefined` such a read gives past the end of its source.
    /// Returns true only if the value is defined independently of all element reads.
    fn conditional_sink(
        &mut self,
        sink: impl FnOnce() -> Sink,
        value: &Expr,
        unproven: bool,
    ) -> bool {
        let absence = self.stores.absence(value);
        let elements = absence.elements;
        if !elements.is_empty() {
            let reads = elements
                .iter()
                .map(|(array, _)| {
                    let mut inputs = Vec::new();
                    sources(&self.sources, array, &mut inputs);
                    inputs
                })
                .collect();
            // Why only a literal index: it is the one position a program names on purpose past
            // the end of a source it knows to be short; the rest of the reads are placed inside
            // by proofs this solve does not see, and widening for each would make arrays sparse
            // that the backend reads as present.
            let sites = elements
                .iter()
                .filter_map(|(array, index)| Some((array, (*index)?)))
                .filter(|(_, index)| unproven && matches!(index.kind, ExprKind::Literal(_)))
                .map(|(array, index)| (array.id, index.id))
                .collect();
            self.conditional_every_read.push(
                elements
                    .iter()
                    .filter_map(|(array, index)| Some((array.id, (*index)?.id)))
                    .collect(),
            );
            self.conditional.push((sink(), reads));
            self.conditional_reads.push(sites);
            return false;
        }
        !absence.stored
    }
    fn binding(&mut self, id: Location, value: &Expr) {
        self.defined.insert(id);
        let mut traced = Vec::new();
        field_sources(&self.sources, value, &mut traced);
        self.traced_values.entry(id).or_default().extend(traced);
        let mut inputs = Vec::new();
        sources(&self.sources, value, &mut inputs);
        if chooses_against_null(value) {
            self.chosen_against_null.insert(id);
        }
        let mut copied = None;
        for input in inputs {
            let previous = copied.take();
            match input {
                Source::Unknown if previous.is_some() => {
                    self.paired.extend(previous.map(|call| (id, call)));
                    self.seeds.push((id, None));
                }
                Source::Copy(call) => {
                    copied = Some(call);
                    self.seeds.push((id, Some(call)));
                }
                Source::Location(source) => {
                    self.edges.entry(source).or_default().insert(id);
                }
                Source::Allocation(origin) => self.seeds.push((id, Some(origin))),
                Source::Hole(origin) if self.filled.contains(&origin) => {
                    self.seeds.push((id, Some(origin)));
                }
                Source::Hole(origin) => {
                    self.holes.insert(origin);
                    self.seeds.push((id, Some(origin)));
                }
                Source::Unknown => self.seeds.push((id, None)),
            }
        }
    }
}
impl Collect {
    /// The destination of an array copy into a JS array is sparse.
    fn copy_destination(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target:
                CallTarget::Host(HostCall::SystemArray(
                    SystemArrayCall::CopyJs | SystemArrayCall::CopyJsRange,
                )),
            ..
        } = &expr.kind
            && let Some(change) = crate::effects::named_change(expr)
        {
            let mut inputs = Vec::new();
            sources(&self.sources, change.array, &mut inputs);
            self.absent_receiver(change.array, &inputs, AbsentWrite::HostCopy);
        }
    }
    /// Notes that what reaches `location` here is no array, which leaves its other origins to
    /// decide what it holds.
    fn brings_no_array(&mut self, location: Location) {
        self.defined.insert(location);
        let none = self.edges.entry(Location::NoReceiver).or_default();
        none.insert(location);
    }
    /// Adds an argument's origins to its parameter and its initializers.
    fn bind_argument(&mut self, binding: BindingId, argument: &Expr) {
        self.binding(Location::Local(binding), argument);
        sources(
            &self.sources,
            argument,
            self.initializers.entry(binding).or_default(),
        );
    }
    /// Binds the arguments of a call to a project function or constructor to its parameters.
    fn project_call(&mut self, expr: &Expr) {
        let call = match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => Some((*function, arguments)),
            _ => None,
        };
        if let Some((function, arguments)) = call {
            for (index, (binding, direct)) in
                self.parameters[&function].clone().into_iter().enumerate()
            {
                let location = Location::Local(binding);
                if direct && let Some(argument) = arguments.get(index) {
                    self.bind_argument(binding, argument);
                } else {
                    // A defaulted or optional parameter holds the argument given to it, unless that is
                    // the literal `undefined`. Why the default is added even then: an argument that
                    // is `undefined` when called selects it. An optional parameter left without an
                    // argument holds `undefined`.
                    let given = arguments.get(index).filter(|argument| {
                        !matches!(argument.kind, ExprKind::Literal(Literal::Undefined))
                    });
                    // Why the default is left out of a call whose argument is provably present: only
                    // an `undefined` argument selects it, so it never reaches the parameter here.
                    let selects_default = given.is_none_or(|argument| {
                        let absence = self.stores.absence(argument);
                        absence.stored || !absence.elements.is_empty()
                    });
                    let default = self
                        .parameter_default_values
                        .get(&binding)
                        .filter(|_| selects_default)
                        .cloned();
                    // For an element-presence walk, follow the selected argument and default
                    // through the same origin/alias edges; an omitted one brings no array.
                    // A defaulted receiver constructor still needs its conservative storage
                    // origins in the layout flow. Unknown callers and unknown argument origins
                    // remain unknown in this flow as well.
                    if self.sources.semantic_walk {
                        if let Some(argument) = given {
                            self.bind_argument(binding, argument);
                        }
                        if let Some(default) = &default {
                            self.bind_argument(binding, default);
                        }
                        if given.is_none() && default.is_none() {
                            self.brings_no_array(location);
                        }
                        continue;
                    }
                    self.initializers
                        .entry(binding)
                        .or_default()
                        .push(Source::Unknown);
                    self.defined.insert(location);
                    self.seeds.push((location, None));
                    let traced = self.traced_values.entry(location).or_default();
                    if let Some(argument) = given {
                        field_sources(&self.sources, argument, traced);
                    }
                    match self.parameter_defaults.get(&binding) {
                        Some(default) if selects_default => traced.extend(default.iter().copied()),
                        Some(_) => {}
                        None if given.is_none() => traced.push(Source::Unknown),
                        None => {}
                    }
                    // Why edges as well: a store through the parameter must reach the arrays it
                    // can hold, or one of them stays dense and grows with zeros for holes. Why not
                    // for a constructor: a dense default of one that reaches a field has to keep
                    // refusing an absent value, and a store its solve cannot place is refused.
                    if matches!(expr.kind, ExprKind::Call { .. }) {
                        if let Some(argument) = given {
                            self.binding(location, argument);
                        }
                        if let Some(default) = default {
                            self.binding(location, &default);
                        }
                    }
                }
            }
        }
    }
}
impl Visit for Collect {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(ds)
            | StmtKind::For {
                init: Some(ForInit::Declarations(ds)),
                ..
            } => {
                for d in ds {
                    self.binding(Location::Local(d.binding.id), &d.initializer);
                    let mut inputs = Vec::new();
                    sources(&self.sources, &d.initializer, &mut inputs);
                    self.initializers.insert(d.binding.id, inputs);
                    if matches!(
                        d.binding.declared.payload,
                        Some(PayloadKind::Array(kind)) if kind.is_reference()
                    ) {
                        self.reference_locals.insert(d.binding.id);
                    }
                }
            }
            // An untraced element needs an unknown seed even if the body rebinds it.
            StmtKind::ForOf { binding, .. } => {
                let location = Location::Local(binding.id);
                if let Some(origins) = self.iterated.get(&binding.id) {
                    self.defined.insert(location);
                    let mut copied = None;
                    for origin in origins {
                        let previous = copied.take();
                        match origin {
                            Source::Allocation(id) => self.seeds.push((location, Some(*id))),
                            Source::Hole(id) if self.filled.contains(id) => {
                                self.seeds.push((location, Some(*id)));
                            }
                            Source::Hole(id) => {
                                self.holes.insert(*id);
                                self.seeds.push((location, Some(*id)));
                            }
                            Source::Copy(id) => {
                                copied = Some(*id);
                                self.seeds.push((location, Some(*id)));
                            }
                            Source::Unknown if previous.is_some() => {
                                self.paired.extend(previous.map(|call| (location, call)));
                                self.seeds.push((location, None));
                            }
                            Source::Location(_) | Source::Unknown => {
                                self.seeds.push((location, None));
                            }
                        }
                    }
                } else {
                    self.seeds.push((location, None));
                    if !self.sources.semantic_walk
                        && matches!(binding.declared.payload, Some(PayloadKind::Array(_)))
                    {
                        self.iterated.entry(binding.id).or_default();
                    }
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        self.copy_destination(expr);
        if let ExprKind::New {
            target: NewTarget::Map(kind),
            arguments,
        } = &expr.kind
            && !self.sources.semantic_walk
            && !self.sources.trace_null_literals
            && arguments.is_empty()
            && !kind.null_value
            && let Kind::Array(element) = Kind::of(kind.value_type())
            && element.is_reference()
        {
            self.map_arrays.insert(expr.id, *kind);
        }
        // A pushed value that may be `undefined` gives the array an element it can lack, as an
        // index write of one does.
        if let ExprKind::Call {
            target: CallTarget::Host(call),
            receiver: Some(array),
            arguments,
        } = &expr.kind
        {
            self.host_array_receiver_call(call, array, arguments);
        }
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayPushHole),
            receiver: Some(result),
            arguments,
        } = &expr.kind
            && let [source] = &arguments[..]
        {
            let (mut results, mut sources_of) = (Vec::new(), Vec::new());
            sources(&self.sources, result, &mut results);
            sources(&self.sources, source, &mut sources_of);
            self.mapped.push((results, sources_of, source.id));
        }
        if let ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            arguments,
        } = &expr.kind
            && self.sources.traces_copy(host)
            && let Some(copy) = self
                .kinds
                .as_ref()
                .and_then(|kinds| copy_sources(kinds, host, receiver, arguments))
        {
            // Why an appended element is no input: it is never an array to copy, and the
            // `Unknown` it would add makes the result look like a copy of an untraced array.
            let mut inputs = Vec::new();
            for array in &copy.arrays {
                sources(&self.sources, array, &mut inputs);
            }
            if let ([_], []) = (&copy.arrays[..], &copy.elements[..]) {
                self.sliced.insert(expr.id);
            } else {
                let added = || copy.arrays[1..].iter().chain(&copy.elements);
                if added().any(|operand| {
                    let absence = self.stores.absence(operand);
                    absence.stored || !absence.elements.is_empty()
                }) {
                    self.absent_copies.insert(expr.id);
                }
                let least = added()
                    .filter_map(|operand| literal_slots(operand))
                    .sum::<u32>()
                    + copy.elements.len() as u32;
                self.copy_minimum.insert(expr.id, least);
            }
            self.copies.push((expr.id, inputs));
        }
        if let ExprKind::New {
            target: NewTarget::Array(kind),
            ..
        } = &expr.kind
            && kind.is_reference()
        {
            self.reference_arrays.insert(expr.id);
            if matches!(
                kind,
                ArrayElementKind::External(_) | ArrayElementKind::NullableExternal(_)
            ) {
                self.sized_host_references.insert(expr.id, *kind);
            }
        }
        if let ExprKind::Array { element, .. } = &expr.kind
            && element.is_reference()
        {
            self.reference_arrays.insert(expr.id);
            self.reference_literals.insert(expr.id);
            if element.owned_reference_slots() || matches!(element, ArrayElementKind::Array(_)) {
                self.gappable_literals.insert(expr.id, *element);
            }
            if *element == ArrayElementKind::Promise {
                self.promise_literals.insert(expr.id);
            }
        }
        if let ExprKind::Array { element, .. } = &expr.kind
            && !element.is_reference()
        {
            self.scalar_literals.insert(expr.id);
        }
        if let ExprKind::New {
            target: NewTarget::Array(kind),
            arguments,
        } = &expr.kind
            && !kind.is_reference()
            && matches!(
                arguments.first().map(|length| &length.kind),
                Some(ExprKind::Literal(Literal::Number(0.0)))
            )
        {
            self.empty.insert(expr.id);
            self.sized_empty.insert(expr.id);
        }
        if let ExprKind::New {
            target: NewTarget::Array(kind),
            arguments,
        } = &expr.kind
            && !matches!(
                arguments.first().map(|length| &length.kind),
                Some(ExprKind::Literal(Literal::Number(0.0)))
            )
        {
            self.constructed.insert(expr.id);
            if !kind.is_reference() {
                self.sized.insert(expr.id);
            }
        }
        if let ExprKind::Array { element, items } = &expr.kind {
            let mut written_absent = false;
            for item in items {
                let value = match item {
                    ArrayItem::Element(value) => value,
                    ArrayItem::Spread(source) => {
                        let mut inputs = Vec::new();
                        sources(&self.sources, source, &mut inputs);
                        self.spreads.push((expr.id, source.id, inputs));
                        continue;
                    }
                    ArrayItem::Guarded { value, .. } => value,
                };
                self.conditional_sink(|| Sink::Literal(expr.id), value, false);
                written_absent |= self.may_be_absent(value);
            }
            // Null holes also need sparse storage for their unset presence flags.
            if written_absent {
                self.undefined_literals.insert(expr.id);
            }
            if written_absent || matches!(element, ArrayElementKind::NullHoles(_)) {
                self.absent_literals.insert(expr.id);
            }
        }
        if let ExprKind::Record { fields, .. } = &expr.kind {
            for item in fields {
                match item {
                    RecordItem::Presence(..) => {}
                    RecordItem::Field(field, value) if self.sources.fixed.contains(field) => {
                        self.binding(Location::ObjectField(*field), value);
                    }
                    RecordItem::Spread { fields: pairs, .. } => {
                        for (from, to) in pairs
                            .iter()
                            .filter(|(_, to)| self.sources.fixed.contains(to))
                        {
                            let target = Location::ObjectField(*to);
                            self.defined.insert(target);
                            if self.sources.fixed.contains(from) {
                                let source = Location::ObjectField(*from);
                                self.edges.entry(source).or_default().insert(target);
                                self.traced_values
                                    .entry(target)
                                    .or_default()
                                    .push(Source::Location(source));
                            } else {
                                self.seeds.push((target, None));
                                self.traced_values
                                    .entry(target)
                                    .or_default()
                                    .push(Source::Unknown);
                            }
                        }
                    }
                    RecordItem::Field(..) => {}
                }
            }
        }
        self.project_call(expr);
        if let ExprKind::Get { target, .. } = &expr.kind {
            let location = match target {
                FieldTarget::Behavior(id) => Some(Location::Field(*id)),
                FieldTarget::Object { field, .. } => Some(Location::ObjectField(*field)),
                FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::ObjectPresence { .. }
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => None,
            };
            if self.sources.received.contains(&expr.id) {
                self.host_copies.insert(expr.id);
            } else if let Some(slot) = location.filter(|slot| self.foreign.contains(slot)) {
                // A descriptor input can have holes, but a hole is not a
                // store of undefined. Only a shared object slot can also
                // be replaced by the peer. Keep each such read as an
                // origin for the slot’s foreign stores.
                if let Location::ObjectField(_) = slot {
                    self.seeds.push((slot, Some(expr.id)));
                }
                self.host_copies.insert(expr.id);
            }
        }
        if let Some((target, [positions, _])) = expr.direct_construction()
            && target.scalar_array_transfer() == Some(ScalarArrayTransfer::ReceivedLeaves)
        {
            self.trees.insert(expr.id);
            self.leaves.insert(positions.id);
            self.host_copies.insert(positions.id);
        }
        if matches!(&expr.kind, ExprKind::Array { items, .. } if items.is_empty()) {
            self.empty.insert(expr.id);
        }
        if let ExprKind::New {
            target:
                target @ (NewTarget::ArrayFromNativeElements(_) | NewTarget::ArrayFromNativeNulls),
            ..
        } = &expr.kind
        {
            self.host_copies.insert(expr.id);
            if *target == NewTarget::ArrayFromNativeNulls {
                self.native_null_copies.insert(expr.id);
            }
        }
        if matches!(
            &expr.kind,
            ExprKind::New {
                target: NewTarget::ArrayFromNative(_),
                ..
            }
        ) {
            self.native.insert(expr.id);
        }
        if let ExprKind::Assign {
            operator,
            target,
            value,
        } = &expr.kind
            && (*operator == AssignmentOperator::Assign || operator.to_logical_operator().is_some())
        {
            if let Place::Index { array, index } = target
                && !typeudon_hir::literals::constant_numeric_array_property(index)
                && !self.permutation_stores.contains(&expr.id)
            {
                let inputs = self.store_inputs(array);
                if self.may_be_absent(value) {
                    self.absent_receiver(array, &inputs, AbsentWrite::Store(Some(index.id)));
                }
                if self.conditional_sink(|| Sink::Destination(array.id, inputs), value, true) {
                    self.defined_writes.insert(array.id);
                }
            }
            let location = match target {
                Place::Local(id) => {
                    self.rebound.insert(*id);
                    Some(Location::Local(*id))
                }
                Place::Module(id) => Some(Location::Module(*id)),
                Place::Field {
                    target: FieldTarget::Behavior(id),
                    ..
                } => Some(Location::Field(*id)),
                Place::Field {
                    target: FieldTarget::Object { field, .. },
                    ..
                } if self.sources.fixed.contains(field) => Some(Location::ObjectField(*field)),
                _ => None,
            };
            if let Some(location) = location {
                self.binding(location, value);
            }
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Index { array, index } = place {
            let inputs = self.store_inputs(array);
            if let Some(kinds) = &self.kinds
                && match kinds.expr(array) {
                    Kind::Unknown => true,
                    Kind::Array(element) => element.is_reference(),
                    Kind::Typed | Kind::Other => false,
                }
            {
                self.reference_writes.insert(array.id);
            }
            if matches!(&index.kind, ExprKind::Literal(_))
                || matches!(&index.kind, ExprKind::Unary { argument, .. }
                    if matches!(argument.kind, ExprKind::Literal(_)))
            {
                self.literal_indices.insert(index.id);
            }
            if typeudon_hir::literals::constant_numeric_array_property(index) {
                self.property_indices.insert(index.id);
            }
            self.writes.push((inputs, array.id, index.id, index.origin));
        }
        visit::walk_place(self, place);
    }
}

/// A spread contributes a runtime number of slots. Without one, every
/// item initializes exactly one slot, even when its value is undefined.
pub(super) fn literal_slots(expr: &Expr) -> Option<u32> {
    let ExprKind::Array { items, .. } = &expr.kind else {
        return None;
    };
    items
        .iter()
        .all(|item| matches!(item, ArrayItem::Element(_)))
        .then_some(items.len() as u32)
}

/// The private behaviour fields whose array nothing else can name, see [`Collect`]: the field is
/// never assigned again, `Escape::only_names` holds for it, and its elements are stored only through
/// the read of the field itself, which is where `defined_store_fields` and the layout solve look.
pub(crate) fn unaliased_fields(program: &Program) -> HashSet<FieldId> {
    owned_fields(program, None).unaliased
}

#[derive(Default)]
struct OwnedFields {
    unaliased: HashSet<FieldId>,
    grow_only: HashMap<FieldId, ExprId>,
}

fn owned_fields(program: &Program, flow: Option<&Collect>) -> OwnedFields {
    let mut owned = OwnedFields::default();
    let names: HashSet<Name> = program
        .fields
        .iter()
        .filter(|field| {
            !field.host_writable() && matches!(field.initializer, FieldInitializer::Runtime(_))
        })
        .map(|field| Name::BehaviorField(field.identity))
        .collect();
    if names.is_empty() {
        return owned;
    }
    let mut uses = FieldUses::default();
    visit::program(&mut uses, program);
    let groups = Escape::whole_program(program).array_name_groups(
        program,
        &names,
        flow.is_some_and(|facts| {
            !facts.defined_writes.is_empty()
                || facts
                    .gappable_literals
                    .values()
                    .any(|kind| kind.stores_undefined())
        }),
    );
    let mut growth = HashMap::default();
    let mut compatible = HashMap::default();
    for (name, arrays) in &groups {
        let Name::BehaviorField(field) = *name else {
            continue;
        };
        if uses.stored.contains(&field) {
            continue;
        }
        // All writes need one physical representation. A nullable record's flag
        // cannot encode stored undefined; an optional record's occupied null
        // payload can. Mixed choices still start empty and see identical writes,
        // but each must retain its own descriptor.
        if let [site] = arrays.as_slice()
            && let Some(facts) = flow
            && site.choices.as_ref().is_none_or(|choices| {
                *compatible
                    .entry(choices.representative)
                    .or_insert_with(|| facts.compatible_choices(choices))
            })
            && site.array.writes.iter().all(|(operand, kind)| {
                matches!(kind, WriteKind::Store | WriteKind::Push)
                    && (uses.reads.get(operand) == Some(&field)
                        || uses
                            .locals
                            .get(operand)
                            .is_some_and(|local| site.local_aliases.contains(local)))
                    && (facts.defined_writes.contains(operand)
                        || facts
                            .gappable_literals
                            .get(&site.array.expr)
                            .is_some_and(|kind| kind.stores_undefined()))
            })
        {
            if site.choices.is_some() {
                growth.insert(field, site);
            } else {
                owned.grow_only.insert(field, site.array.expr);
            }
        }
        let stored_in_place = arrays.iter().all(|site| {
            site.local_aliases.is_empty()
                && site.array.writes.iter().all(|(operand, kind)| match kind {
                    WriteKind::Store => uses.reads.get(operand) == Some(&field),
                    // A `fill` of the allocation itself runs before anything names the array.
                    WriteKind::Fill => *operand == site.array.expr,
                    WriteKind::Push | WriteKind::Shrink | WriteKind::Unknown => false,
                })
        });
        if stored_in_place {
            owned.unaliased.insert(field);
        }
    }
    if growth.is_empty() {
        return owned;
    }
    // All actual persistent owners must be eligible before publishing any of
    // the group. A static field type or an alternative ExprId alone does not
    // establish that its initializer is the physical sparse record allocation.
    let records: HashMap<_, _> = program
        .fields
        .iter()
        .filter_map(|field| {
            let FieldInitializer::Runtime(value) = &field.initializer else {
                return None;
            };
            matches!(
                value.kind,
                ExprKind::Array { element, .. } if element.owned_reference_slots()
            )
            .then_some((field.identity, value.id))
        })
        .collect();
    let mut closed = HashMap::default();
    for (&field, site) in &growth {
        if site.choices.as_ref().is_none_or(|choices| {
            *closed.entry(choices.representative).or_insert_with(|| {
                choices.owners.iter().all(|(owner, origin)| {
                    records.get(owner) == Some(origin)
                        && growth
                            .get(owner)
                            .is_some_and(|site| site.array.expr == *origin)
                })
            })
        }) {
            owned.grow_only.insert(field, site.array.expr);
        }
    }
    owned
}

/// The `fields` into whose elements only values that `present` holds are stored: what
/// `refine::Analysis::present_values` certified.
pub(crate) fn defined_store_fields(
    program: &Program,
    fields: &HashSet<FieldId>,
    present: impl Fn(&Expr) -> bool,
) -> HashSet<FieldId> {
    struct Stores<F> {
        fields: HashSet<FieldId>,
        present: F,
    }
    impl<F: Fn(&Expr) -> bool> Visit for Stores<F> {
        fn expr(&mut self, expr: &Expr) {
            // The value of an assignment is what its place then holds, or `undefined` where a
            // logical one can leave it so.
            if let ExprKind::Assign {
                target: Place::Index { array, .. },
                ..
            } = &expr.kind
                && let ExprKind::Get {
                    target: FieldTarget::Behavior(field),
                    ..
                } = array.kind
                && !(self.present)(expr)
            {
                self.fields.remove(&field);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut stores = Stores {
        fields: fields.clone(),
        present,
    };
    visit::program(&mut stores, program);
    stores.fields
}

/// The expressions that read each behaviour field, and the fields something assigns. Why not
/// `flow::Index`: it does not walk parameter defaults.
#[derive(Default)]
struct FieldUses {
    reads: HashMap<ExprId, FieldId>,
    locals: HashMap<ExprId, BindingId>,
    stored: HashSet<FieldId>,
}
impl Visit for FieldUses {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Get {
            target: FieldTarget::Behavior(field),
            ..
        } = &expr.kind
        {
            self.reads.insert(expr.id, *field);
        } else if let ExprKind::Local(binding) = &expr.kind {
            self.locals.insert(expr.id, *binding);
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Field {
            target: FieldTarget::Behavior(field),
            ..
        } = place
        {
            self.stored.insert(*field);
        }
        visit::walk_place(self, place);
    }
}

/// Records the `new Array(n)` whose only use as a receiver is `fill(value)` for a value that is
/// never `undefined`, which would leave an element the presence flag cannot tell from a hole. An
/// array of references is held dense, and the backend refuses a fill value that may be
/// `undefined` there. Storage density still excludes arrays whose stored `null` needs a flag.
/// The semantic walk asks a different question, whether every position contains a value
/// (including `null`), without changing the storage classification.
struct Filled<'a> {
    filled: HashSet<ExprId>,
    /// Those of `filled` whose value is spelled as a literal.
    literal: HashSet<ExprId>,
    collected: &'a Collect,
}
impl Filled<'_> {
    fn complete(&self, kind: ArrayElementKind, value: &Expr) -> bool {
        if kind.is_reference() {
            return true;
        }
        if matches!(
            kind,
            ArrayElementKind::Scalar(_) | ArrayElementKind::Int32Number
        ) {
            return !self.collected.may_be_absent(value);
        }
        if self.collected.sources.semantic_walk {
            let absence = self.collected.stores.absence(value);
            return !absence.stored && absence.elements.is_empty();
        }
        false
    }
}
impl Visit for Filled<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Host(HostCall::ArrayFill),
            receiver: Some(receiver),
            arguments,
        } = &expr.kind
            && let ExprKind::New {
                target: NewTarget::Array(kind),
                ..
            } = &receiver.kind
            && let [value] = &arguments[..]
            && self.complete(*kind, value)
        {
            self.filled.insert(receiver.id);
            if is_literal(value) {
                self.literal.insert(receiver.id);
            }
        }
        visit::walk_expr(self, expr);
    }
}
fn is_literal(value: &Expr) -> bool {
    match &value.kind {
        ExprKind::Literal(literal) => !matches!(literal, Literal::Undefined | Literal::Null),
        ExprKind::Unary {
            operator: UnaryOperator::UnaryNegation,
            argument,
        } => is_literal(argument),
        _ => false,
    }
}
/// Where every array can flow, followed from where each is made: what the density solve reads,
/// whatever it counts as a hole. Why apart from the solve: the solve runs once for each way of
/// counting, and none of them changes what flows where.
pub(super) struct Flow {
    pub(super) collected: Collect,
    pub(super) seeds: Vec<(Location, Option<ExprId>)>,
    pub(super) origins: HashMap<Location, HashSet<Option<ExprId>>>,
    /// `origins` without the `Unknown` that a `slice` of a traced array adds beside its copy.
    pub(super) origins_traced: HashMap<Location, HashSet<Option<ExprId>>>,
    /// The parameters of the functions that nothing in the program calls.
    pub(super) uncalled_parameters: HashSet<BindingId>,
}
fn new_collect(program: &Program, purpose: FlowPurpose<'_>) -> Collect {
    let mut collected = Collect {
        foreign: program
            .peer_arrays()
            .map(|place| match place {
                PeerArray::Input(field) => Location::Field(field),
                PeerArray::Slot(field) => Location::ObjectField(field),
            })
            .collect(),
        kinds: Some(Kinds::new(program)),
        parameters: program
            .functions
            .iter()
            .map(|(id, function)| {
                (
                    *id,
                    function
                        .parameters
                        .iter()
                        .map(|p| {
                            (
                                p.binding,
                                // A supplied optional argument has no default that can
                                // contribute another array. Only the walk can follow it
                                // directly: storage still has to represent absence.
                                matches!(p.initialization, ParameterInit::Required)
                                    || (matches!(purpose, FlowPurpose::SemanticWalk(_))
                                        && matches!(p.initialization, ParameterInit::Optional)
                                        && matches!(p.ty.payload, Some(PayloadKind::Array(_)))),
                            )
                        })
                        .collect(),
                )
            })
            .collect(),
        ..Collect::default()
    };
    if let Some(abi) = &program.behaviour_export_abi {
        collected.sources.received.extend(
            abi.methods
                .iter()
                .flat_map(|method| method.received_arrays.iter().copied()),
        );
    }
    collected.sources.semantic_walk = matches!(purpose, FlowPurpose::SemanticWalk(_));
    collected.sources.trace_null_literals = !matches!(purpose, FlowPurpose::Storage);
    if matches!(purpose, FlowPurpose::StoredUndefined) {
        collected
            .permutation_stores
            .clone_from(&program.permutation_stores);
    }
    collected
}

fn fill_collect(
    program: &Program,
    fixed_objects: &HashSet<ShapeId>,
    stores: &Arc<Stores>,
    purpose: FlowPurpose<'_>,
    live: &dyn Fn(FunctionId) -> bool,
    collected: &mut Collect,
) {
    collected.stores = Arc::clone(stores);
    for shape in fixed_objects {
        for field in &program.objects.shapes[shape] {
            if let ReadyField::ConstructedValue { identity, .. } = field {
                collected.sources.fixed.insert(*identity);
            }
        }
    }
    track_record_fields(program, fixed_objects, purpose, collected);
    for function in program.functions.values() {
        for parameter in &function.parameters {
            if let ParameterInit::Default(default) = &parameter.initialization {
                let mut traced = Vec::new();
                field_sources(&collected.sources, default, &mut traced);
                sized_default_leaves(default, &mut collected.sized_defaults);
                collected
                    .parameter_defaults
                    .insert(parameter.binding, traced);
                collected
                    .parameter_default_values
                    .insert(parameter.binding, default.clone());
            }
        }
    }
    let mut filled = Filled {
        filled: HashSet::default(),
        literal: HashSet::default(),
        collected,
    };
    visit::reachable_program(&mut filled, program, live);
    (collected.filled, collected.literal_filled) = (filled.filled, filled.literal);
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            collected.binding(Location::Field(field.identity), value);
        }
    }
    for declaration in &program.modules {
        collected.binding(
            Location::Module(declaration.binding.id),
            &declaration.initializer,
        );
    }
    // A class field's initializer is stored by the constructor's prologue, not by an assignment.
    for fields in program
        .functions
        .values()
        .filter_map(|f| f.object_fields.as_ref())
    {
        for field in fields {
            if let Some(value) = &field.initializer
                && collected.sources.fixed.contains(&field.identity)
            {
                collected.binding(Location::ObjectField(field.identity), value);
            }
        }
    }
    connect_returns(program, collected);
    // Why a local of references is never widened: the backend normalizes the density of an
    // array of references to `Dense`, so an assignment of either class is accepted, and widening
    // gave its literals a raw sparse class that a recursive call refuses.
    collected.reference_locals.extend(
        program
            .functions
            .values()
            .flat_map(|function| &function.parameters)
            .filter(|parameter| {
                matches!(
                    parameter.ty.payload,
                    Some(PayloadKind::Array(kind)) if kind.is_reference()
                )
            })
            .map(|parameter| parameter.binding),
    );
    visit::reachable_program(collected, program, live);
    let owned = owned_fields(program, Some(collected));
    collected.unaliased_fields = owned.unaliased;
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer
            && let ExprKind::Array { element, items } = &value.kind
            && element.owned_reference_slots()
            && owned.grow_only.get(&field.identity) == Some(&value.id)
            && items.iter().all(|item| match item {
                ArrayItem::Element(v) => {
                    let absence = collected.stores.absence(v);
                    !absence.stored && absence.elements.is_empty()
                }
                _ => false,
            })
        {
            collected.owned_records.insert(value.id, field.identity);
        }
    }
}

/// The may-alias component of every place and allocation of an array of scalars.
#[derive(Clone, Copy)]
pub(super) struct ArrayComponents<'a> {
    pub(super) expressions: &'a HashMap<ExprId, u32>,
    pub(super) bindings: &'a HashMap<BindingId, u32>,
    pub(super) fields: &'a HashMap<FieldId, u32>,
    pub(super) allocations: &'a HashMap<ExprId, u32>,
}

/// Whether the sources name every array a write can reach. Why the unknown beside a copy does not
/// count against it: that one stands for what the copy may hold, and the array written is the copy.
fn names_every_array(inputs: &[Source], origins_traced: &OriginMap) -> bool {
    let mut after_copy = false;
    !inputs.is_empty()
        && inputs.iter().all(|source| {
            let paired = std::mem::replace(&mut after_copy, matches!(source, Source::Copy(_)));
            match source {
                Source::Allocation(_) | Source::Hole(_) | Source::Copy(_) => true,
                Source::Location(location) => origins_traced
                    .get(location)
                    .is_some_and(|set| set.iter().all(Option::is_some)),
                Source::Unknown => paired,
            }
        })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn flow<'a>(
    program: &Program,
    calls: &crate::call_graph::Analysis,
    fixed_objects: &HashSet<ShapeId>,
    stores: &Arc<Stores>,
    purpose: FlowPurpose<'_>,
    live: &dyn Fn(FunctionId) -> bool,
    containers: &dyn Fn() -> &'a Escape,
    components: &ArrayComponents<'_>,
) -> Flow {
    let mut collected = match purpose {
        FlowPurpose::SemanticWalk(storage) => {
            let mut collected = new_collect(program, purpose);
            if !storage.trees.is_empty()
                || !storage.reference_literals.is_empty()
                || !storage.scalar_literals.is_empty()
                || !storage.sized.is_empty()
                || !storage.sized_empty.is_empty()
            {
                let mut preloaded = container_reads(program, containers(), storage, true);
                preloaded
                    .origins
                    .extend(storage.container_origins.iter().copied());
                for (id, origins) in &storage.sources.reads {
                    preloaded
                        .reads
                        .entry(*id)
                        .or_insert_with(|| origins.clone());
                }
                for (&binding, origins) in &storage.iterated {
                    if !origins.is_empty() {
                        preloaded
                            .iterated
                            .entry(binding)
                            .or_insert_with(|| origins.clone());
                    }
                }
                preloaded.apply(&mut collected);
            }
            fill_collect(
                program,
                fixed_objects,
                stores,
                purpose,
                live,
                &mut collected,
            );
            collected
        }
        _ => {
            let mut collected = new_collect(program, purpose);
            fill_collect(
                program,
                fixed_objects,
                stores,
                purpose,
                live,
                &mut collected,
            );
            if !collected.scalar_literals.is_empty()
                || !collected.sized.is_empty()
                || !collected.sized_empty.is_empty()
            {
                let reads = container_reads(program, containers(), &collected, false);
                if reads.changes_storage() {
                    let mut traced = new_collect(program, purpose);
                    reads.apply(&mut traced);
                    fill_collect(program, fixed_objects, stores, purpose, live, &mut traced);
                    collected = traced;
                }
            }
            collected
        }
    };
    // A peer can replace the array even when every locally visible store
    // supplies a dense literal. Keep this incoming origin alongside those
    // stores, including in the semantic solves. A checked borrowed read
    // still has its own origin and entry contract in sources().
    for &location in &collected.foreign {
        collected.seeds.push((location, None));
        collected
            .sparse_destinations
            .push(Source::Location(location));
        collected.received_absent.push(Source::Location(location));
    }
    let uncalled_parameters = seed_unknown_parameters(program, calls, live, &mut collected);
    let (seeds, mut origins, origins_traced) = solve_origins(&mut collected);
    collected.reach_untraced(&mut origins, &origins_traced, components);
    Flow {
        collected,
        seeds,
        origins,
        origins_traced,
        uncalled_parameters,
    }
}

/// What the origin flow is allowed to establish.
#[derive(Clone, Copy)]
pub(super) enum FlowPurpose<'a> {
    /// What a storage layout is chosen from. Why not every array: the backend reads the density of
    /// no other array a field holds, and an array of references that a `new Array(n)` makes would
    /// be taken for a sparse one where the backend keeps it dense.
    Storage,
    /// Track nullable literals through aliases and stores without changing the sparse
    /// storage decisions for copies and spreads of those literals.
    StoredUndefined,
    /// Every array field and the selected reference-array defaults, for an element-presence
    /// question no layout follows from.
    SemanticWalk(&'a Collect),
}

/// Tracks the array fields of record shapes like those of fixed objects.
fn track_record_fields(
    program: &Program,
    fixed_objects: &HashSet<ShapeId>,
    purpose: FlowPurpose<'_>,
    collected: &mut Collect,
) {
    // The fields of record shapes are tracked like those of fixed objects: a record is built by a
    // literal and changed by an assignment to a field, both of which the walk below sees, so the
    // arrays a field holds are exactly the ones assigned to it. Why not a class, a persistent
    // object or the record inside one: a class builds its fields in a constructor the fixed-object
    // rule accounts for, and a persistent object is a cell array that code outside the program's
    // calls holds.
    let persistent: HashSet<ShapeId> = program
        .objects
        .persistent
        .iter()
        .map(|object| object.shape)
        .chain(
            program
                .objects
                .shapes
                .values()
                .flatten()
                .filter_map(|field| match field {
                    ReadyField::Object(child) => Some(child.shape),
                    _ => None,
                }),
        )
        .collect();
    for (shape, fields) in &program.objects.shapes {
        if fixed_objects.contains(shape)
            || persistent.contains(shape)
            || program.objects.constructors.contains_key(shape)
        {
            continue;
        }
        for field in fields {
            if let ReadyField::ConstructedValue { identity, ty, .. } = field
                && let Some(PayloadKind::Array(element)) = ty.payload
                && (matches!(purpose, FlowPurpose::SemanticWalk(_))
                    || matches!(
                        element,
                        ArrayElementKind::Scalar(_)
                            | ArrayElementKind::Int32Number
                            | ArrayElementKind::Int64BigInt
                            | ArrayElementKind::NullHoles(_)
                            | ArrayElementKind::SparseNullableScalar(_)
                            | ArrayElementKind::NullableScalar(_)
                    ))
            {
                collected.sources.fixed.insert(*identity);
            }
        }
    }
}

/// Connects what each function returns to its return location.
fn connect_returns(program: &Program, collected: &mut Collect) {
    struct Returns<'a>(&'a mut Collect, FunctionId, usize);
    impl Visit for Returns<'_> {
        fn stmt(&mut self, statement: &Stmt) {
            if let StmtKind::Return(value) = &statement.kind {
                if self.0.sources.semantic_walk {
                    let local = value
                        .as_ref()
                        .and_then(|value| value.direct_local().map(|binding| (binding, value.id)));
                    self.0
                        .returned_locals
                        .entry(self.1)
                        .or_default()
                        .push(local);
                }
                if let Some(value) = value {
                    // A return can preserve an argument/module alias. Connect its
                    // origins instead of treating the result as a fresh allocation.
                    self.0.binding(Location::Return(self.1), value);
                    if self.2 > 0 {
                        self.0.finally_returns.insert(self.1);
                    }
                }
            }
            let finally = matches!(
                &statement.kind,
                StmtKind::Try {
                    finalizer: Some(_),
                    ..
                }
            );
            self.2 += usize::from(finally);
            visit::walk_stmt(self, statement);
            self.2 -= usize::from(finally);
        }
    }
    for function in program.functions.values() {
        let mut returns = Returns(collected, function.id, 0);
        for statement in &function.body.statements {
            returns.stmt(statement);
        }
    }
}

/// Seeds an unknown origin for parameters that retained or runtime field/persistent initializer
/// callers do not supply (entries, behaviour methods not called from another component, and
/// functions no retained or initializer root reaches), and for every location nothing defines.
/// In an element-presence walk only a function something outside the calls can enter has an
/// unknown caller: one that has no caller at all is given no array.
/// Returns the parameters of functions no retained or initializer root reaches.
fn seed_unknown_parameters(
    program: &Program,
    calls: &crate::call_graph::Analysis,
    live: &dyn Fn(FunctionId) -> bool,
    collected: &mut Collect,
) -> HashSet<BindingId> {
    // Uncalled roots and unmodelled locations cannot borrow another caller's
    // allocation. Seed unknown before solving, including dead source calls.
    // Only initializer paths this flow follows supply actual arguments.
    let initialised = calls.reachable_from_initialisers(live);
    let mut uncalled_parameters: HashSet<BindingId> = HashSet::default();
    let open = typeudon_hir::call_graph::open_functions(program);
    let mut never_given = Vec::new();
    for (function, parameters) in &collected.parameters {
        let entry = program.is_entry(*function);
        let entry_reachable = calls.entry_reachable(*function);
        let method_reachable = calls.method_reachable(*function);
        let initialized_reachable = initialised.contains(function);
        let external_method = program.functions.get(function).is_some_and(|f| {
            f.kind == CallableKind::InstanceMethod
                && !entry_reachable
                && !calls.called_outside_component(*function)
                && !initialized_reachable
        });
        if !entry && !entry_reachable && !method_reachable && !initialized_reachable {
            uncalled_parameters.extend(parameters.iter().map(|(binding, _)| *binding));
        }
        if entry
            || external_method
            || (!entry_reachable && !method_reachable && !initialized_reachable)
        {
            if collected.sources.semantic_walk && !open.contains(function) {
                never_given.extend(parameters.iter().map(|(id, _)| Location::Local(*id)));
                continue;
            }
            for (binding, _) in parameters {
                collected.seeds.push((Location::Local(*binding), None));
                collected
                    .traced_values
                    .entry(Location::Local(*binding))
                    .or_default()
                    .push(Source::Unknown);
                collected
                    .initializers
                    .entry(*binding)
                    .or_default()
                    .push(Source::Unknown);
            }
        }
    }
    if collected.sources.semantic_walk {
        // Every array that a followed field holds is assigned to it in this program, so one that
        // nothing assigns holds none. A slot another behaviour can fill is seeded at each read of
        // it (`foreign`).
        let fields = collected.sources.fixed.iter().copied();
        let unassigned: Vec<_> = fields
            .map(Location::ObjectField)
            .filter(|field| !collected.defined.contains(field))
            .collect();
        for location in unassigned.into_iter().chain(never_given) {
            collected.brings_no_array(location);
        }
    }
    for location in collected.edges.keys() {
        if *location != Location::NoReceiver && !collected.defined.contains(location) {
            collected.seeds.push((*location, None));
        }
    }
    uncalled_parameters
}

type OriginMap = HashMap<Location, HashSet<Option<ExprId>>>;

/// Omits only the unknown seed paired with an admitted copy; any other unknown at that
/// location stays a seed. A copy has its own inputs for a proof that can inspect them.
pub(super) fn without_paired_unknown<'a>(
    seeds: &'a [(Location, Option<ExprId>)],
    paired: &[(Location, ExprId)],
    known_copy: impl Fn(ExprId) -> bool,
) -> impl Iterator<Item = (Location, Option<ExprId>)> + 'a {
    let mut skipped: HashMap<Location, usize> = HashMap::default();
    for &(location, copy) in paired {
        if known_copy(copy) {
            *skipped.entry(location).or_default() += 1;
        }
    }
    seeds.iter().copied().filter(move |(location, origin)| {
        if origin.is_none()
            && let Some(count) = skipped.get_mut(location)
            && *count > 0
        {
            *count -= 1;
            return false;
        }
        true
    })
}

/// The allocations every location can hold, with and without the `Unknown` a `slice` adds.
fn solve_origins(
    collected: &mut Collect,
) -> (Vec<(Location, Option<ExprId>)>, OriginMap, OriginMap) {
    let mut origins = OriginMap::default();
    let mut pending = VecDeque::new();
    let seeds = std::mem::take(&mut collected.seeds);
    for &(binding, origin) in &seeds {
        if origins.entry(binding).or_default().insert(origin) {
            pending.push_back((binding, origin));
        }
    }
    while let Some((binding, origin)) = pending.pop_front() {
        for &target in collected.edges.get(&binding).into_iter().flatten() {
            if origins.entry(target).or_default().insert(origin) {
                pending.push_back((target, origin));
            }
        }
    }
    let mut reached: Vec<Location> = collected.chosen_against_null.iter().copied().collect();
    while let Some(location) = reached.pop() {
        for &target in collected.edges.get(&location).into_iter().flatten() {
            if collected.chosen_against_null.insert(target) {
                reached.push(target);
            }
        }
    }
    // The origins again without the `Unknown` that a `slice` of a traced array adds beside its
    // copy: the copy's own inputs say whether it has a hole, which only `slice_storage` below asks.
    let mut origins_traced = OriginMap::default();
    {
        let mut pending = VecDeque::new();
        for (location, origin) in without_paired_unknown(&seeds, &collected.paired, |copy| {
            collected.sliced.contains(&copy)
        }) {
            if origins_traced.entry(location).or_default().insert(origin) {
                pending.push_back((location, origin));
            }
        }
        while let Some((location, origin)) = pending.pop_front() {
            for &target in collected.edges.get(&location).into_iter().flatten() {
                if origins_traced.entry(target).or_default().insert(origin) {
                    pending.push_back((target, origin));
                }
            }
        }
    }
    (seeds, origins, origins_traced)
}
