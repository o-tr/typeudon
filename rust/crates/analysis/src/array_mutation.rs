//! Which arrays no code of the program shortens, and which writes can clear what an array holds.
//! This certifies absence of shrinking and of writes that could destroy an established
//! initialized prefix, never a length or prefix by itself. The arrays are the sites of
//! `escape::lengths`; the scope queries read `effects::arrays`.
mod read_values;
mod snapshot_walks;

use crate::effects::arrays::{ArrayEffect, ArrayEffects, Impact, RemovalLimits};
use crate::escape::{self, Escape};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{Reach, host_effect};
use typeudon_hir::{HashMap, HashSet};

// Effects encountered while evaluating an indexed assignment. Resolve direct
// receivers against the sites and project calls after the call fixed point.
enum Shortening {
    Receiver(ExprId),
    Call(FunctionId),
    Unknown,
}

#[derive(Clone, Default)]
pub struct Analysis {
    /// Closed cell reads and their original continuation values. This proof
    /// says nothing about density, presence or receiver disjointness.
    resumed: HashMap<ExprId, crate::exception_flow::Fulfillment>,
    settled: HashSet<ExprId>,
    unrestricted: bool,
    /// What escape names only by arrays that nothing shortens (`escape::lengths`).
    kept_expressions: HashSet<ExprId>,
    kept_bindings: HashSet<BindingId>,
    /// Receiver reads within a synchronous, authenticated snapshot-length walk.
    snapshot_walk_kept: HashSet<ExprId>,
    /// The kept expressions whose arrays no presence-clearing write can reach.
    prefix_expressions: HashSet<ExprId>,
    // Fast path for a program with no presence-clearing operations; no origin
    // inventory is needed to exclude a write that cannot occur.
    no_presence_clears: bool,
    /// Whether some array is given an element read that nothing proves finds one;
    /// false where no presence proof was given to judge by.
    stores_unproven_read: bool,
    /// The functions something can run.
    live: HashSet<FunctionId>,
    shrinking_stores: HashSet<ExprId>,
    /// Finite positive upper removal bounds for actual indexed assignment RHSs.
    store_removals: HashMap<ExprId, u32>,
    external: bool,
    effects: ArrayEffects,
}
impl Analysis {
    pub(super) fn settled_operand(&self, id: ExprId) -> bool {
        self.settled.contains(&id)
    }

    pub(super) fn resumed_value(&self, id: ExprId) -> Option<crate::exception_flow::Fulfillment> {
        self.resumed.get(&id).cloned()
    }

    pub fn stable_expr(&self, id: ExprId) -> bool {
        self.unrestricted || (!self.external && self.kept_expressions.contains(&id))
    }
    /// Whether this read is inside a closed interval that keeps its captured
    /// length, independently of earlier or unrelated shrinking operations.
    pub(super) fn snapshot_walk_keeps_length(&self, id: ExprId) -> bool {
        self.snapshot_walk_kept.contains(&id)
    }
    /// Whether a source keeps its length throughout an authenticated walk,
    /// either because no run can shrink it or because its snapshot interval
    /// cannot contain a shrink.
    pub fn walk_keeps_length(&self, id: ExprId) -> bool {
        self.stable_expr(id) || self.snapshot_walk_keeps_length(id)
    }
    /// The key or value evaluation can shorten an indexed assignment's receiver.
    /// Used only to widen storage; absence is not a bounds proof.
    pub(super) fn shrinking_store(&self, receiver: ExprId) -> bool {
        self.shrinking_stores.contains(&receiver)
    }
    pub(super) fn into_store_removals(self) -> HashMap<ExprId, u32> {
        self.store_removals
    }
    /// The origin walk actually enumerated this array and found no shrink or
    /// unmodelled program-wide effect, even when the program has no explicit
    /// shrinking operation.
    pub(super) fn closed_stable_origin(&self, id: ExprId) -> bool {
        !self.external && self.kept_expressions.contains(&id)
    }
    /// Whether an already-established prefix survives every presence-clearing
    /// write. With such writes present, only enumerated, non-pooled origins
    /// disjoint from their receivers are certified. Length is a separate fact.
    pub fn presence_preserved(&self, id: ExprId) -> bool {
        !self.stores_unproven_read
            && (self.no_presence_clears || self.prefix_expressions.contains(&id))
    }
    /// Whether some array may hold a hole an unproven element read left. Why of the whole program
    /// and not of the arrays stored into: a copy of one is another site with the same holes, and a
    /// read out of a container names no site of the array it gives.
    pub fn stores_unproven_read(&self) -> bool {
        self.stores_unproven_read
    }
    /// This analysis with `stores_unproven_read` answered again, where `presence` places every read
    /// that enters an array inside its own. Why not one answer: the ranges and extents that place a
    /// read are found with this analysis, so the first answer has to do without them.
    /// `defined` holds the values no visit finds `undefined`.
    pub fn without_unproven_reads(
        &self,
        program: &Program,
        defined: &HashSet<ExprId>,
        presence: &crate::element_presence::ElementPresence<'_>,
    ) -> Option<Self> {
        let inside = |function, read: &IndexRead| {
            presence.index_inside_within(function, &read.array, &read.index, None)
        };
        (self.stores_unproven_read
            && !read_values::enter_an_array(program, defined, &inside, &self.live))
        .then(|| Self {
            stores_unproven_read: false,
            ..self.clone()
        })
    }
    pub fn stable_binding(&self, id: BindingId) -> bool {
        self.unrestricted || (!self.external && self.kept_bindings.contains(&id))
    }
    /// The bindings whose arrays nothing shortens, or `None` when no array of the program is
    /// shortened and every binding qualifies.
    pub fn stable_bindings(&self) -> Option<HashSet<BindingId>> {
        if self.unrestricted {
            return None;
        }
        Some(
            self.kept_bindings
                .iter()
                .copied()
                .filter(|_| !self.external)
                .collect(),
        )
    }
    pub fn function_stable(&self, id: FunctionId) -> bool {
        self.effects.stable(id)
    }
    /// Whether the function and everything it calls leaves every array length alone, which a
    /// bound established inside the function then keeps until it returns. Weaker than
    /// `function_stable`: the read of a native member is no shrinking.
    pub fn function_shrink_free(&self, id: FunctionId) -> bool {
        self.effects.shrink_free(id)
    }
    /// Whether a run of the statement, the calls in it included, leaves every array length alone,
    /// so a bound its test establishes holds until it ends.
    pub fn statement_shrink_free(&self, statement: &Stmt) -> bool {
        self.effects.statement_shrink_free(statement)
    }
}
#[derive(Default)]
struct Collect<'a> {
    transfers: crate::exception_flow::CellTransfers,
    impact: Impact,
    shortenings: Vec<Shortening>,
    // Only possible entrances contribute to whole-program alias effects. The
    // direct effect and each store evaluation are still measured in every body.
    entered: bool,
    global_receivers: Vec<ExprId>,
    store_effects: Vec<(ExprId, std::ops::Range<usize>)>,
    presence_clearing: Vec<Option<ExprId>>,
    present_values: Option<&'a HashSet<ExprId>>,
    removals: Option<RemovalLimits<'a>>,
    store_removals: HashMap<ExprId, u32>,
    external: bool,
    local_owner: bool,
}
impl Collect<'_> {
    /// Records a node that may leave a position of an existing array without an element, or
    /// with one moved to another position.
    fn presence_effect(&mut self, expression: &Expr) {
        let Some(present) = self.present_values else {
            return;
        };
        let cleared = match &expression.kind {
            ExprKind::Assign {
                operator,
                value,
                target,
            } => match target {
                Place::Index { array, .. } => {
                    // A compound operator stores its result, which is always a value.
                    if (*operator != AssignmentOperator::Assign
                        && operator.to_logical_operator().is_none())
                        || present.contains(&value.id)
                    {
                        return;
                    }
                    Some(array.as_ref())
                }
                // Why not a write of `length`: it moves no element, and `shortening` records it.
                Place::Local(_) | Place::Module(_) | Place::Field { .. } => return,
            },
            ExprKind::Call {
                target: CallTarget::Host(host),
                arguments,
                ..
            } => {
                let effect = host_effect(host);
                // The engine holds no array of the program, and a list is not one.
                if !effect.writes_elements
                    || effect.native_container
                    || matches!(effect.reach, Reach::Engine | Reach::Query)
                {
                    return;
                }
                match host {
                    // Why not `pop`: it moves nothing, and `shortening` records the length.
                    HostCall::ArrayPop => return,
                    // A typed array holds an element at every position.
                    HostCall::TypedArraySet
                    | HostCall::SystemByteArray(_)
                    | HostCall::SystemInt32Array(_)
                    | HostCall::SystemInt64Array(_)
                    | HostCall::SystemBooleanArray(_)
                    | HostCall::SystemSingleArray(_)
                    | HostCall::SystemNativeByteArray(_) => return,
                    HostCall::ArrayFill
                        if arguments
                            .first()
                            .is_none_or(|value| present.contains(&value.id)) =>
                    {
                        return;
                    }
                    // These write the cells of a Promise; what they start is walked itself.
                    HostCall::PromiseReject
                    | HostCall::PromiseResolve(_)
                    | HostCall::PromiseCellReason
                    | HostCall::PromiseCellReasonValue(_)
                    | HostCall::PromiseExecutorCell { .. }
                    | HostCall::PromiseExecutorSettle { .. }
                    | HostCall::PromiseExecutorAdopt
                    | HostCall::PromiseExecutorPending
                    | HostCall::PromiseExecutorResult
                    | HostCall::PromiseAdopt(_)
                    | HostCall::PromiseAdoptThenable { .. }
                    | HostCall::PromiseCellValue(..)
                    | HostCall::PromiseStart
                    | HostCall::PromiseCombinator { .. } => return,
                    // Why every other writer of elements: one the catalog gains later is taken
                    // to clear the array it names, or, where it may reach others, every array.
                    _ => {
                        let change = crate::effects::array_change(expression);
                        change
                            .named
                            .filter(|_| !change.others)
                            .map(|named| named.array)
                    }
                }
            }
            // Why nothing for the rest: an update stores a value, a function of the program is
            // walked itself, a construction makes a new array and nothing else writes an element.
            ExprKind::Update { .. }
            | ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => return,
        };
        self.presence_clearing.push(cleared.map(|array| array.id));
    }
}
impl Visit for Collect<'_> {
    fn expr(&mut self, expression: &Expr) {
        if self.entered {
            self.presence_effect(expression);
        }
        let effect = ArrayEffect::of(expression);
        self.impact = self.impact.max(effect.direct());
        match effect {
            ArrayEffect::Receiver(id) => {
                self.shortenings.push(Shortening::Receiver(id));
                if self.entered {
                    self.global_receivers.push(id);
                }
            }
            ArrayEffect::Enter(id) => self.shortenings.push(Shortening::Call(id)),
            ArrayEffect::LocalOwner | ArrayEffect::External | ArrayEffect::Unknown => {
                if self.entered {
                    self.local_owner |= matches!(effect, ArrayEffect::LocalOwner);
                    if matches!(effect, ArrayEffect::External) {
                        self.external = true;
                        self.transfers.observe(expression);
                    }
                }
                self.shortenings.push(Shortening::Unknown);
            }
            ArrayEffect::None | ArrayEffect::Unstable | ArrayEffect::Insert => {}
        }
        let store = match &expression.kind {
            ExprKind::Assign {
                target,
                value,
                operator,
            } => Some((target, Some(value), *operator == AssignmentOperator::Assign)),
            ExprKind::Update { target, .. } => Some((target, None, false)),
            _ => None,
        };
        if let Some((Place::Index { array, index }, value, plain)) = store {
            // Capture the receiver first. Both stores and ++/-- evaluate the
            // key before reading or writing; only assignments also evaluate an RHS.
            self.expr(array);
            let before = self.shortenings.len();
            self.expr(index);
            if let Some(value) = value {
                self.expr(value);
            }
            if before != self.shortenings.len() {
                self.store_effects
                    .push((array.id, before..self.shortenings.len()));
                // The key must not disturb the receiver before its observed
                // room. A compound write also needs the pre-RHS element read.
                if plain
                    && crate::effects::reads_only(index)
                    && let Some(value) = value
                    && let Some(bound) = self
                        .removals
                        .as_mut()
                        .and_then(|limits| limits.expression(value))
                    && bound > 0
                {
                    self.store_removals.insert(array.id, bound);
                }
            }
        } else {
            visit::walk_expr(self, expression);
        }
    }
}

/// Whether an allocation can be named by a read from a pool, which is the only way a shrinking
/// receiver of unknown origin reaches it. Why the escape analysis: an array is in a pool when it is
/// stored into an element of some array or something outside the program's flow can name it; a
/// read of a pool never names an array that was only joined to a pooled one by a name.
pub(super) fn pooled_allocations(program: &Program) -> impl Fn(ExprId) -> bool + use<> {
    let escape = Escape::whole_program(program);
    struct Scalars(HashSet<ExprId>);
    impl Visit for Scalars {
        fn expr(&mut self, expression: &Expr) {
            let scalar = match &expression.kind {
                ExprKind::Array { element, .. } => !element.is_reference(),
                ExprKind::New { target, .. } => match target {
                    NewTarget::Array(k)
                    | NewTarget::ArrayFromBoxedElements(k)
                    | NewTarget::ArrayFromJagged(k) => !k.is_reference(),
                    NewTarget::ArrayFromNative(_)
                    | NewTarget::ArrayFromNativeElements(_)
                    | NewTarget::ArrayFromNativeNulls => true,
                    _ => false,
                },
                _ => false,
            };
            if scalar {
                self.0.insert(expression.id);
            }
            visit::walk_expr(self, expression);
        }
    }
    let mut scalars = Scalars(HashSet::default());
    visit::program(&mut scalars, program);
    let scalar = scalars.0;
    // Why every site outside the scalar allocations: a fresh result of a host call or an array
    // of references has no site to show it stays out of the pools.
    let pooled = escape.pooled_arrays();
    move |site| !scalar.contains(&site) || pooled.contains(&site)
}

/// Why the arguments of `new` are followed and the reachable functions are all of them: the arrays
/// a constructor receives come from its callers, and an outside array is a site of its own.
fn origin_escape(program: &Program) -> Escape {
    let reachable: HashSet<FunctionId> = program.functions.keys().copied().collect();
    let external = super::call_graph::open_functions_following_new(program);
    Escape::analyze_origins(
        program,
        &escape::Config {
            reachable: &reachable,
            shapes: &super::handover::tracked_shapes(program),
            external: &external,
            unknown_inputs: None,
            handed: &HashSet::default(),
            aliasing: true,
            array_members: escape::ArrayMembers::Private,
            private_statics: true,
        },
    )
}

/// Whether a peer can change the length of an array that this program reads.
pub(crate) fn foreign_resizes(program: &Program) -> bool {
    foreign_resizes_with(program, || {
        origin_escape(program).foreign_arrays().next().is_some()
    })
}

/// `published` is asked last because it needs an origin solve of the whole program.
fn foreign_resizes_with(program: &Program, published: impl FnOnce() -> bool) -> bool {
    crate::effects::has_foreign_writes(program)
        && (program.peer_arrays().next().is_some() || published())
}

/// Suspension checks consult the program before any per-expression mutation
/// solve. Include published ordinary storage at that boundary too, without
/// treating a fixed native handle as resizable.
///
/// Why the tuple lengths go as well: the check that no write changes the length
/// of a tuple sees this program only, not the peer that holds the same array.
pub fn include_foreign_changes(program: &mut Program) {
    if foreign_resizes(program) {
        program.arrays_may_shrink = true;
        program.tuple_rows.clear();
    }
}

/// Length-only callers do not need the stored-value or presence-effect inventory.
pub fn analyze(program: &Program) -> Analysis {
    analyze_with_index(&flow::Index::build(program), None)
}

/// Use the flow of present values already solved by the caller. The same
/// origin propagation certifies both length stability and prefix survival.
pub fn analyze_with_presence(program: &Program, present: &HashSet<ExprId>) -> Analysis {
    analyze_with_index(&flow::Index::build(program), Some(present))
}

pub fn analyze_with_index(index: &flow::Index<'_>, present: Option<&HashSet<ExprId>>) -> Analysis {
    let program = index.program();
    let mut collect = Collect {
        entered: true, // Initializers outside a function are possible entrances.
        present_values: present,
        removals: program
            .arrays_may_shrink
            .then(|| RemovalLimits::new(program)),
        ..Default::default()
    };
    visit::initializers(&mut collect, program);
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                collect.expr(value);
            }
        }
    }
    let origins = std::cell::LazyCell::new(|| origin_escape(program));
    // A possible write into replaceable storage rules out the global
    // no-shrink and no-clear shortcuts, even with no syntactic mutation.
    let foreign_changes =
        foreign_resizes_with(program, || origins.foreign_arrays().next().is_some());
    let unentered = typeudon_hir::call_graph::unentered_private_methods(index);
    let effects = ArrayEffects::solve(index, |function| {
        collect.entered = !unentered.contains(&function.id);
        collect.impact =
            if foreign_changes && program.behaviour_call_abis.contains_key(&function.id) {
                Impact::MayShrink
            } else {
                Impact::Stable
            };
        visit::function(&mut collect, function);
        collect.impact
    });
    let live = index.project_call_graph().retained_with_initialisers();
    let mut result = Analysis {
        unrestricted: !program.arrays_may_shrink && !foreign_changes,
        no_presence_clears: present.is_some()
            && collect.presence_clearing.is_empty()
            && !foreign_changes,
        stores_unproven_read: present.is_some_and(|present| {
            read_values::enter_an_array(program, present, &|_, _| false, &live)
        }),
        live,
        external: collect.external,
        store_removals: std::mem::take(&mut collect.store_removals),
        effects,
        ..Default::default()
    };
    if program.arrays_may_shrink {
        result.snapshot_walk_kept = snapshot_walks::kept_reads(index, &result);
    }
    let receivers = collect.global_receivers;
    if collect.external {
        // Promise operations remain opaque to alias and storage analyses.
        // Only when all external effects are closed cell transfers and no
        // operation shortens an array can the original extent survive.
        if !collect.local_owner
            && result.unrestricted
            && let Some(resumed) = collect.transfers.closed(program)
        {
            let lengths =
                escape::lengths::analyze(&origins, program, &receivers, collect.local_owner);
            for (read, value) in resumed {
                match &value {
                    crate::exception_flow::Fulfillment::Settled(operands)
                        if operands
                            .iter()
                            .all(|operand| lengths.expressions.contains(operand)) =>
                    {
                        result.settled.extend(operands.iter().copied());
                        result.resumed.insert(read, value);
                    }
                    crate::exception_flow::Fulfillment::Started(_) => {
                        result.resumed.insert(read, value);
                    }
                    crate::exception_flow::Fulfillment::Settled(_) => {}
                }
            }
        }
        // Why every effect: with the whole program unmodelled no store receiver is known apart.
        result.shrinking_stores.extend(
            collect
                .store_effects
                .iter()
                .filter(|(_, effects)| !effects.is_empty())
                .map(|(receiver, _)| *receiver),
        );
        return result;
    }
    let mut lengths = escape::lengths::analyze(&origins, program, &receivers, collect.local_owner);
    for (receiver, effects) in &collect.store_effects {
        if collect.shortenings[effects.clone()]
            .iter()
            .any(|effect| match effect {
                Shortening::Receiver(node) => lengths.may_alias(*receiver, *node),
                Shortening::Call(function) => !result.function_shrink_free(*function),
                Shortening::Unknown => true,
            })
        {
            result.shrinking_stores.insert(*receiver);
        }
    }
    // Why every receiver must be present to trace presence: one the program does not name has no
    // sites to subtract.
    if present.is_some()
        && !result.no_presence_clears
        && collect.presence_clearing.iter().all(Option::is_some)
    {
        let cleared = lengths.sites_of(collect.presence_clearing.iter().flatten().copied());
        result.prefix_expressions = lengths
            .expressions
            .iter()
            .copied()
            .filter(|id| lengths.prefix_preserved(*id, &cleared))
            .collect();
    }
    result.kept_expressions = std::mem::take(&mut lengths.expressions);
    result.kept_bindings = std::mem::take(&mut lengths.bindings);
    result
}
