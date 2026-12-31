//! Which local functions are lifted to the module, and which bindings each takes.
//!
//! A local function that is only ever called is a function of the module whose leading
//! parameters are the bindings it captures. The checker records direct captures.
//! Planning after cell allocation lets all callers pass the same storage.
use oxc_semantic::{ScopeId, Scoping};
use oxc_span::Span;
use oxc_syntax::reference::ReferenceId;
use oxc_syntax::symbol::{SymbolFlags, SymbolId};
use typeudon_frontend_registration::check::type_projection::PrintableType;
use typeudon_frontend_registration::statement_order::{Position, StatementOrder, execution_scope};
use typeudon_hir::{HashMap, HashSet, PayloadKind, ValueType};

/// A local function that may be lifted.
pub struct Candidate {
    pub symbol: SymbolId,
    /// Whether this normalization phase may move the function.
    pub selected: bool,
    /// Source registration requires an exact direct lift for a later-declared cell.
    pub requires_lift: bool,
    /// Source registration authenticated this declaration as owned by a validated module.
    pub module_initialized: bool,
    /// The function's own scope.
    pub scope: ScopeId,
    /// The whole declaration statement.
    pub statement: Span,
    /// A declaration is hoisted; a function expression is read after it is declared.
    pub hoisted: bool,
    /// The bindings its body reads that it does not declare.
    pub direct: Vec<SymbolId>,
    /// The constants that only name this function. A call through one is a site of the function
    /// and of the constant, which has to be initialized there too.
    pub names: Vec<SymbolId>,
}

/// A call of a local function by its name.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Site {
    pub callee: Span,
    /// Actual direct callee reference; an immediate wrapper anchor has none.
    pub reference: Option<ReferenceId>,
    pub scope: ScopeId,
    pub execution: Option<ScopeId>,
    pub position: Option<Position>,
}

#[derive(Clone, Copy)]
pub enum Initialization {
    Statement(Position),
    /// An authenticated generated binding has no authored relative byte coordinate.
    /// Its actual current statement must dominate every invocation anchor.
    GeneratedStatement(Position),
    Entry(Position),
    Parameter,
}

/// One actual semantic reference read during the local function census.
#[derive(Clone, Copy)]
pub struct Read {
    pub at: u32,
    pub symbol: SymbolId,
    pub reference: ReferenceId,
}

#[derive(Clone, Copy)]
pub struct EnumFragment {
    pub span: Span,
    pub position: Position,
}

pub struct EnumReadQuery {
    pub execution: ScopeId,
    pub symbol: SymbolId,
    pub member: String,
    /// Equal groups mean the exact member produces the same value for these initialized prefixes.
    /// None is a prefix whose observation cannot be represented.
    pub groups: Vec<Option<usize>>,
}

/// A hidden observed scalar comes from a proved declaration prefix at a home call, or
/// is forwarded from the calling lifted function on its authenticated direct edge.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ObservationArgument {
    Prefix(usize),
    Forward,
}

pub struct ProjectionRoute {
    pub functions: Vec<SymbolId>,
    pub anchors: Vec<Site>,
}

pub struct ObservationRoute {
    pub reads: Vec<ReferenceId>,
    pub functions: Vec<SymbolId>,
    pub arguments: HashMap<ReferenceId, ObservationArgument>,
}

impl ObservationRoute {
    /// One actual enum member can be observed through several direct functions. Share the
    /// parameter on their common paths, without conflating different observations at a call.
    fn merge(&mut self, other: Self) -> bool {
        for (reference, argument) in other.arguments {
            if let Some(prior) = self.arguments.insert(reference, argument)
                && prior != argument
            {
                return false;
            }
        }
        self.reads.extend(other.reads);
        self.functions.extend(other.functions);
        self.functions.sort_by_key(|symbol| symbol.index());
        self.functions.dedup();
        true
    }
}

/// A checker-authenticated literal read to consume only after its actual owning direct
/// function's ordinary captured-binding invocation proof has succeeded.
pub struct BindingErasure {
    pub receiver: ReferenceId,
    pub symbol: SymbolId,
    pub execution: ScopeId,
}

pub struct Census<'s> {
    pub scoping: &'s Scoping,
    pub order: &'s StatementOrder,
    pub final_phase: bool,
    pub initialization: &'s HashMap<SymbolId, Initialization>,
    /// An authenticated inline execution (immediate arrow or synchronous callback)
    /// can only enter from this exact outer anchor. It need not execute exactly once.
    pub immediate: &'s HashMap<ScopeId, Site>,
    /// All authenticated current ordinary held body entrances. A present
    /// empty set has no execution; an absent row is not a proof.
    pub held_entries: &'s HashMap<ScopeId, Vec<Site>>,
    /// Async and generator executions may outlast the invocation anchor.
    pub deferred_execution: &'s HashSet<ScopeId>,
    pub candidates: Vec<Candidate>,
    pub sites: HashMap<SymbolId, Vec<Site>>,
    /// Calls and retained variable declarations authenticated against this semantic tree.
    pub exact_calls: HashSet<ReferenceId>,
    pub exact_bindings: HashSet<SymbolId>,
    pub callee_references: HashSet<ReferenceId>,
    /// Every read of a variable, with its actual semantic occurrence.
    pub reads: Vec<Read>,
    /// Authenticated erased enum reads, by exact reference and its lexical scope.
    /// These are materialized only if the resulting lift requires the occurrence erased.
    pub erased_reads: HashMap<ReferenceId, ScopeId>,
    /// A complete transport proof for the exact nominal lexical declaration and every reference.
    pub relocated_reads: HashMap<ReferenceId, SymbolId>,
    /// A binding read erased by an exact verified occurrence (key read -> enum receiver read).
    pub erased_binding_reads: HashMap<ReferenceId, BindingErasure>,
    /// New materializations whose affected generated helpers must strictly represent their prefix.
    pub strict_reads: HashSet<ReferenceId>,
    pub enum_fragments: HashMap<SymbolId, Vec<EnumFragment>>,
    pub deferred_reads: HashMap<ReferenceId, EnumReadQuery>,
    pub projection_routes: HashSet<SymbolId>,
    /// The functions declared inside another function that stay where they are when read.
    pub functionish: HashSet<SymbolId>,
    /// The end of the declaration that initializes each variable.
    pub declared_end: HashMap<SymbolId, u32>,
    /// Bindings whose checked direct readers do not all agree on one representation.
    pub conflicting: HashSet<SymbolId>,
    /// Ordinary source bindings whose separate immutable reader receipts may
    /// establish independent transports; a shared cell cannot be split.
    pub splittable: HashSet<SymbolId>,
    pub capture_types: HashMap<CaptureSlot, CaptureType<'s>>,
    /// Actual selected direct-call references with an independently checked
    /// full-domain caller's guarded argument for this same binding.
    pub guarded_capture_edges: HashMap<(ReferenceId, SymbolId, SymbolId), CaptureDomainGuard<'s>>,
    /// Functions that capture a variable the stage has no record of.
    pub missing: HashSet<SymbolId>,
}

pub struct Plan {
    /// Generated forwarding slots, keyed by selected owner and original declaration.
    pub forwarding: Forwarding,
    pub capture_components: CaptureComponents,
    /// The bindings each lifted function takes, in the order every call passes them.
    pub lifts: Vec<(SymbolId, Vec<SymbolId>)>,
    /// Direct function bindings whose body reads an enclosing declaration that cannot be carried.
    /// Keep the reason until the actual retained binding needs a runtime type.
    pub lexical_blocked: HashSet<SymbolId>,
    /// Every exact occurrence the accepted lifts require materialized before moving.
    pub erased_reads: HashSet<ReferenceId>,
    pub deferred_reads: HashMap<ReferenceId, usize>,
    pub observations: Vec<ObservationRoute>,
    pub projection_routes: HashMap<SymbolId, ProjectionRoute>,
    /// Selected direct callables in a proved nontrivial mutual recursion component.
    pub mutual_recursive_symbols: HashSet<SymbolId>,
    pub strict_lifts: HashSet<SymbolId>,
    pub entry_projections: EntryProjections,
    pub relocated_homes: HashSet<SymbolId>,
    pub relocated_lifts: HashSet<SymbolId>,
}

/// Actual selected entries whose capture prefix must be exactly printable.
/// Distinguish the existing direct-cell obligation from the additional
/// late authored invocation transport, while sharing the emitted receipt.
pub struct EntryProjections {
    pub late_cells: HashSet<SymbolId>,
    pub transitive: HashSet<SymbolId>,
    pub distinct_components: HashSet<SymbolId>,
}

/// The bindings each lifted function takes, in the order every call passes them.
pub fn plan(census: &Census<'_>) -> Result<Plan, LiftRefusal> {
    let scoping = census.scoping;
    let (direct_symbols, actual) = direct_functions(census);
    let mut alive: Vec<&Candidate> = census
        .candidates
        .iter()
        .filter(|candidate| {
            candidate.selected
                && direct_symbols.contains(&candidate.symbol)
                && census.sites.contains_key(&candidate.symbol)
        })
        .collect();
    // A written forward reference is not an execution. Retain these direct
    // candidates in the same selected fixed point; their actual initialization
    // and exact caller route are extra obligations of the existing home proof.
    let forward: HashSet<_> = alive
        .iter()
        .filter(|candidate| {
            !candidate.hoisted
                && census.sites[&candidate.symbol].iter().any(|site| {
                    site.callee.start < candidate.statement.end
                        && !(site.callee.start >= candidate.statement.start
                            && site.callee.end <= candidate.statement.end)
                })
        })
        .map(|candidate| candidate.symbol)
        .collect();
    let mut early_forward = if census.final_phase {
        alive
            .iter()
            .copied()
            .filter(|candidate| forward.contains(&candidate.symbol))
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    // By position, so that each function looks only at the reads inside it.
    let mut reads = census.reads.clone();
    reads.sort_by_key(|read| read.at);
    let mut plans: HashMap<SymbolId, Vec<SymbolId>> = HashMap::default();
    let mut lexical_blocked = HashSet::default();
    let mut erased = HashMap::<SymbolId, Vec<ReferenceId>>::default();
    let key_erasures: HashMap<_, _> = census
        .erased_binding_reads
        .values()
        .map(|key| (key.receiver, key))
        .collect();
    let (
        deferred_reads,
        observations,
        mut transitive,
        projection_routes,
        mutual_recursive_symbols,
        forwarding,
        capture_components,
    ) = loop {
        let symbols: HashSet<SymbolId> = alive.iter().map(|candidate| candidate.symbol).collect();
        let callers = callers(census, &alive, &actual);
        for candidate in early_forward.drain(..) {
            if callers.early_read(census, &symbols, candidate.symbol, candidate.symbol) {
                return Err(LiftRefusal {
                    statement: candidate.statement,
                    reason: RefusalReason::Early,
                });
            }
        }
        let needs = capture_needs(scoping, &alive, &symbols, &callers, |_, _| true);
        let before = alive.len();
        plans.clear();
        erased.clear();
        let mut transport_blocked = HashSet::default();
        let CaptureTransport {
            forwarding,
            components,
            conflicting,
        } = forwarding_slots(census, &alive, &callers, &needs, &mut transport_blocked);
        alive.retain(|candidate| {
            if census.missing.contains(&candidate.symbol) {
                return false;
            }
            let mut list = needs[&candidate.symbol].clone();
            list.sort_by_key(|symbol| symbol.index());
            if transport_blocked.contains(&candidate.symbol) {
                return false;
            }
            let mut names = HashSet::default();
            if conflicting.contains(&candidate.symbol) {
                return false;
            }
            for &symbol in &list {
                let name = scoping.symbol_name(symbol);
                if !forwarding.contains_key(&(candidate.symbol, symbol))
                    && (!names.insert(name)
                        || scoping.get_binding(candidate.scope, name.into()).is_some())
                {
                    transport_blocked.insert(candidate.symbol);
                    return false;
                }
                let flags = scoping.symbol_flags(symbol);
                // A captured declaration must exist and have a variable representation.
                // Its initialization is proved only against the actual home entrances
                // of the selected caller graph, after the fixed point below.
                if !census.declared_end.contains_key(&symbol)
                    || !(flags.is_variable() || flags.is_function_scoped_declaration())
                {
                    return false;
                }
            }
            let first = reads.partition_point(|read| read.at < candidate.statement.start);
            let mut required = Vec::new();
            let mut readable = true;
            let record_lexical = census.final_phase && !candidate.hoisted;
            for read in reads[first..]
                .iter()
                .take_while(|read| read.at < candidate.statement.end)
            {
                let symbol = &read.symbol;
                let own = || {
                    scoping
                        .scope_ancestors(scoping.symbol_scope_id(*symbol))
                        .any(|scope| scope == candidate.scope)
                };
                // A function declared outside this one that it reads stays where it is, so
                // it must be a lifted one.
                let function =
                    !census.functionish.contains(symbol) || symbols.contains(symbol) || own();
                let lexical = lexical_declaration_read(scoping, read) && !own();
                if lexical && record_lexical {
                    // A rejected lift retains this read even if erasure could have worked.
                    lexical_blocked.insert(candidate.symbol);
                }
                let key_ready = key_erasures.get(&read.reference).is_none_or(|key| {
                    actual
                        .get(&key.execution)
                        .copied()
                        .flatten()
                        .is_some_and(|owner| {
                            symbols.contains(&owner) && needs[&owner].contains(&key.symbol)
                        })
                });
                let relocated =
                    lexical && census.relocated_reads.get(&read.reference) == Some(symbol);
                let materialized = lexical
                    && !relocated
                    && key_ready
                    && census
                        .erased_reads
                        .get(&read.reference)
                        .is_some_and(|scope| {
                            scoping
                                .scope_ancestors(*scope)
                                .any(|ancestor| ancestor == candidate.scope)
                        });
                // A nested selected direct body's exact receipt will be consumed before
                // either body moves. The enclosing candidate cannot claim its invocation
                // anchors; if the real owner falls out, the fixed point revisits this read.
                let deferred_owner = (lexical && !relocated)
                    .then(|| census.deferred_reads.get(&read.reference))
                    .flatten()
                    .and_then(|query| {
                        if query.symbol != *symbol
                            || !scoping
                                .scope_ancestors(query.execution)
                                .any(|scope| scope == candidate.scope)
                        {
                            return None;
                        }
                        actual
                            .get(&query.execution)
                            .copied()
                            .flatten()
                            .filter(|owner| symbols.contains(owner))
                    });
                let can_defer = deferred_owner.is_some();
                if relocated || materialized || deferred_owner == Some(candidate.symbol) {
                    required.push(read.reference);
                }
                readable &= function && (!lexical || relocated || materialized || can_defer);
                // The old short circuit remains for phases that cannot publish this reason.
                // Otherwise look for the lexical blocker only until it is established.
                if !readable && (!record_lexical || lexical) {
                    break;
                }
            }
            if !readable {
                return false;
            }
            plans.insert(candidate.symbol, list);
            if !required.is_empty() {
                erased.insert(candidate.symbol, required);
            }
            true
        });
        if census.final_phase && alive.len() != before {
            callers.refuse_dropped(
                census,
                &symbols,
                &alive,
                &needs,
                &transport_blocked,
                &conflicting,
            )?;
        }
        if alive.len() == before {
            let (
                deferred,
                resolved,
                observations,
                transitive,
                projection_routes,
                mutual_recursive_symbols,
            ) = callers.deferred(census, &symbols, &alive, &plans, &erased, &forward)?;
            if deferred.is_empty() {
                break (
                    resolved,
                    observations,
                    transitive,
                    projection_routes,
                    mutual_recursive_symbols,
                    forwarding,
                    components,
                );
            }
            alive.retain(|candidate| !deferred.contains(&candidate.symbol));
        }
    };
    let callers = callers(census, &alive, &actual);
    let symbols: HashSet<_> = alive.iter().map(|candidate| candidate.symbol).collect();
    let accepted: HashSet<_> = erased.values().flatten().copied().collect();
    let strict_lifts = affected_lifts(&callers, &erased, &census.strict_reads);
    // The receiving helpers and their forwarding callers must mint complete
    // checked prefixes even if no call was written before the declaration.
    for slot in forwarding.values() {
        transitive.extend(slot.arguments.iter().map(|&(_, callee)| callee));
    }
    let entry_projections = EntryProjections {
        late_cells: dependent_lifts(
            &callers,
            alive
                .iter()
                .filter(|candidate| candidate.requires_lift)
                .map(|candidate| candidate.symbol)
                .collect(),
        ),
        transitive: dependent_lifts(&callers, transitive.into_iter().collect()),
        distinct_components: capture_components
            .slots
            .keys()
            .map(|&(function, _)| function)
            .collect(),
    };
    let relocated_lifts = affected_lifts(
        &callers,
        &erased,
        &census.relocated_reads.keys().copied().collect(),
    );
    let relocated_homes = accepted
        .iter()
        .filter_map(|reference| census.relocated_reads.get(reference).copied())
        .collect();
    minimize_erased_capture_requirements(census, &alive, &symbols, &callers, &accepted, &mut plans);
    let observed: HashSet<_> = observations
        .iter()
        .flat_map(|route| route.reads.iter().copied())
        .collect();
    let mut erased_reads = HashSet::default();
    for symbol in plans.keys() {
        lexical_blocked.remove(symbol);
        erased_reads.extend(
            erased
                .remove(symbol)
                .into_iter()
                .flatten()
                .filter(|reference| {
                    !census.relocated_reads.contains_key(reference)
                        && !deferred_reads.contains_key(reference)
                        && !observed.contains(reference)
                }),
        );
    }
    let mut order: Vec<_> = plans.into_iter().collect();
    order.sort_by_key(|(symbol, _)| symbol.index());
    Ok(Plan {
        lifts: order,
        forwarding,
        capture_components,
        lexical_blocked,
        erased_reads,
        deferred_reads,
        observations,
        projection_routes,
        mutual_recursive_symbols,
        strict_lifts,
        entry_projections,
        relocated_homes,
        relocated_lifts,
    })
}

/// Only calls inside a selected caller can use a fresh slot. A direct
/// read in the same caller must refer to that very parameter too.
#[derive(Default)]
pub struct ForwardedCapture {
    pub arguments: Vec<(ReferenceId, SymbolId)>,
    pub reads: Vec<ReferenceId>,
}

pub type Forwarding = HashMap<(SymbolId, SymbolId), ForwardedCapture>;

pub type CaptureSlot = (SymbolId, SymbolId);

/// The same captured declaration may have several independent actual
/// transports. A component is identified by a selected owner and the binding.
#[derive(Default)]
pub struct CaptureComponents {
    pub slots: HashMap<CaptureSlot, SymbolId>,
    pub origins: HashMap<CaptureSlot, Vec<SymbolId>>,
    /// Receiver components whose distinct source domain is established by
    /// an authenticated guarded crossing in the selected capture graph.
    pub guarded_components: HashSet<CaptureSlot>,
    /// Full-domain components that supply a guarded crossing and must retain
    /// their complete actual invocation transport, not a presence marker.
    pub guarded_transports: HashMap<CaptureSlot, HashSet<SymbolId>>,
}

struct CaptureTransport {
    forwarding: Forwarding,
    components: CaptureComponents,
    conflicting: HashSet<SymbolId>,
}

/// A direct checked reader and its exact source relationship to the authored type.
#[derive(Clone, Copy)]
pub struct CaptureType<'a> {
    pub ty: ValueType,
    pub exact: Option<&'a PrintableType>,
    pub narrowed_from: Option<&'a PrintableType>,
}

/// Carriers are usually sufficient to partition entries. A checker-backed
/// direct entry receipt additionally distinguishes source domains of the same
/// carrier, so a receiving body's own guard never widens a forwarding prefix.
type EntryDomain<'a> = (ValueType, Option<&'a PrintableType>);

/// Checker-owned exact full and narrowed source domains, matched to one
/// actual reference and declaration by the retained census.
#[derive(Clone, Copy)]
pub struct CaptureDomainGuard<'a> {
    pub declared: &'a PrintableType,
    pub projection: &'a PrintableType,
}

impl CaptureDomainGuard<'_> {
    fn accepts(self, target: CaptureType<'_>, source: CaptureType<'_>) -> bool {
        target.ty == source.ty
            && source.exact == Some(self.declared)
            && target.exact == Some(self.projection)
            && target.narrowed_from == Some(self.declared)
    }
}

impl<'a> CaptureType<'a> {
    fn entry_sensitive(self) -> bool {
        matches!(self.exact, Some(PrintableType::DirectEntry(_)))
    }

    fn entry_domain(self, source_sensitive: bool) -> Option<EntryDomain<'a>> {
        Some((
            self.ty,
            if source_sensitive {
                Some(self.exact?)
            } else {
                None
            },
        ))
    }

    fn accepts_from(self, source: Self, source_sensitive: bool) -> bool {
        let same = self.ty == source.ty;
        let scalar_to_mixed = matches!(source.ty.payload, Some(PayloadKind::Scalar(_)))
            && matches!(self.ty.payload, Some(PayloadKind::Mixed(_)))
            && self.ty.accepts(source.ty);
        if source_sensitive {
            return self.exact.is_some()
                && source.exact.is_some()
                && ((same
                    && (self.exact == source.exact
                        || self.exact == source.narrowed_from
                        || matches!(source.exact, Some(PrintableType::DirectEntry(receipt)) if self.exact == Some(receipt.declared()))))
                    || ((same || scalar_to_mixed)
                        && matches!(self.exact, Some(PrintableType::DirectEntry(receipt)) if source.narrowed_from == Some(receipt.entry()))));
        }
        same || (scalar_to_mixed && self.exact.is_some() && self.exact == source.narrowed_from)
    }
}

#[derive(Default)]
struct CaptureGraph {
    nodes: HashSet<CaptureSlot>,
    callers: HashMap<CaptureSlot, Vec<(ReferenceId, CaptureSlot)>>,
    callees: HashMap<CaptureSlot, Vec<(ReferenceId, CaptureSlot)>>,
}

impl CaptureGraph {
    fn neighbors(&self, slot: CaptureSlot) -> impl Iterator<Item = CaptureSlot> + '_ {
        self.callers
            .get(&slot)
            .into_iter()
            .flatten()
            .chain(self.callees.get(&slot).into_iter().flatten())
            .map(|&(_, peer)| peer)
    }
}

impl CaptureComponents {
    fn insert_group(
        &mut self,
        members: Vec<CaptureSlot>,
        mut origins: Vec<SymbolId>,
    ) -> Option<()> {
        if origins.is_empty() {
            return None;
        }
        let representative = members
            .iter()
            .map(|&(owner, _)| owner)
            .min_by_key(|owner| owner.index())?;
        origins.sort_by_key(|owner| owner.index());
        self.origins
            .insert((representative, members.first()?.1), origins);
        for slot in members {
            self.slots.insert(slot, representative);
        }
        Some(())
    }
}

/// Each actual reader contributes one required carrier to its callers.
/// A forwarder may use an existing reader carrier only when every downstream
/// reader accepts that carrier. The checked source assignability receipt and
/// the HIR scalar-to-mixed storage relation jointly authorize directional edges.
fn directional_components(
    census: &Census<'_>,
    graph: &CaptureGraph,
    members: &[CaptureSlot],
    source_sensitive: bool,
) -> Option<CaptureComponents> {
    let mut classes = HashMap::<EntryDomain<'_>, CaptureType<'_>>::default();
    let mut pending = Vec::new();
    let mut required = HashMap::<CaptureSlot, HashSet<EntryDomain<'_>>>::default();
    for &slot in members {
        if let Some(&proof) = census.capture_types.get(&slot) {
            // A different nonprimitive carrier has no directional edge in this
            // relation. Reject before propagating requirements, keeping the
            // carrier domain finite even for arbitrary nominal reader layouts.
            if !matches!(
                proof.ty.payload,
                Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
            ) {
                return None;
            }
            let domain = proof.entry_domain(source_sensitive)?;
            classes
                .entry(domain)
                .and_modify(|known| {
                    if known.exact != proof.exact {
                        known.exact = None;
                    }
                    if known.narrowed_from != proof.narrowed_from {
                        known.narrowed_from = None;
                    }
                })
                .or_insert(proof);
            required.entry(slot).or_default().insert(domain);
            pending.push((slot, domain));
        }
    }
    while let Some((slot, ty)) = pending.pop() {
        for &(reference, caller) in graph.callers.get(&slot).into_iter().flatten() {
            // A full body reader keeps its own source domain. Only this
            // actual guarded argument can discharge the narrower demand.
            if census.capture_types.get(&caller).is_some_and(|&source| {
                census
                    .guarded_capture_edges
                    .get(&(reference, caller.1, caller.0))
                    .is_some_and(|guard| guard.accepts(classes[&ty], source))
            }) {
                continue;
            }
            if required.entry(caller).or_default().insert(ty) {
                pending.push((caller, ty));
            }
        }
    }
    let mut selected = HashMap::default();
    for &slot in members {
        let requirements = required.get(&slot)?;
        let mut choices = requirements.iter().copied().filter(|source| {
            census
                .capture_types
                .get(&slot)
                .is_none_or(|proof| proof.entry_domain(source_sensitive) == Some(*source))
                && requirements
                    .iter()
                    .all(|target| classes[target].accepts_from(classes[source], source_sensitive))
        });
        let choice = choices.next()?;
        if choices.next().is_some() {
            return None;
        }
        selected.insert(slot, choice);
    }
    let mut guarded_crossings = HashSet::default();
    for &caller in members {
        for &(reference, callee) in graph.callees.get(&caller).into_iter().flatten() {
            let target = classes[&selected[&callee]];
            let source = classes[&selected[&caller]];
            if !target.accepts_from(source, source_sensitive) {
                if !census
                    .guarded_capture_edges
                    .get(&(reference, caller.1, caller.0))
                    .is_some_and(|guard| guard.accepts(target, source))
                {
                    return None;
                }
                guarded_crossings.insert((caller, callee));
            }
        }
    }
    let mut result = CaptureComponents::default();
    let mut seen = HashSet::default();
    for &seed in members {
        if !seen.insert(seed) {
            continue;
        }
        let mut pending = vec![seed];
        let mut group = Vec::new();
        let mut origins = Vec::new();
        while let Some(slot) = pending.pop() {
            group.push(slot);
            if census.capture_types.contains_key(&slot) {
                origins.push(slot.0);
            }
            pending.extend(
                graph
                    .neighbors(slot)
                    .filter(|next| selected[next] == selected[&slot] && seen.insert(*next)),
            );
        }
        result.insert_group(group, origins)?;
    }
    for (source, receiver) in guarded_crossings {
        let source_component = *result.slots.get(&source)?;
        let receiver_component = *result.slots.get(&receiver)?;
        result
            .guarded_components
            .insert((receiver_component, receiver.1));
        result
            .guarded_transports
            .entry((source_component, source.1))
            .or_default()
            .insert(receiver_component);
    }
    Some(result)
}

/// Group only bindings for which one shared representation did not already
/// suffice. The exact selected forwarding edges are the transport authority.
fn capture_components(
    census: &Census<'_>,
    needs: &HashMap<SymbolId, Vec<SymbolId>>,
    routes: &Forwarding,
    invalid: &HashSet<CaptureSlot>,
) -> (CaptureComponents, HashSet<SymbolId>) {
    if census.conflicting.is_empty() {
        return (CaptureComponents::default(), HashSet::default());
    }
    let invalid_bindings: HashSet<_> = invalid.iter().map(|&(_, binding)| binding).collect();
    let guarded_bindings: HashSet<_> = census
        .guarded_capture_edges
        .keys()
        .map(|&(_, binding, _)| binding)
        .collect();
    let mut graph = CaptureGraph::default();
    let mut conflicting = HashSet::default();
    for (&function, bindings) in needs {
        for &binding in bindings
            .iter()
            .filter(|binding| census.conflicting.contains(binding))
        {
            if !census.splittable.contains(&binding) || invalid_bindings.contains(&binding) {
                conflicting.insert(function);
            } else {
                graph.nodes.insert((function, binding));
            }
        }
    }
    for (&caller, route) in routes {
        if !graph.nodes.contains(&caller) {
            continue;
        }
        for &(reference, callee) in &route.arguments {
            let slot = (callee, caller.1);
            if graph.nodes.contains(&slot) {
                graph
                    .callers
                    .entry(slot)
                    .or_default()
                    .push((reference, caller));
                graph
                    .callees
                    .entry(caller)
                    .or_default()
                    .push((reference, slot));
            }
        }
    }
    let mut components = CaptureComponents::default();
    let mut seen = HashSet::default();
    for &seed in &graph.nodes {
        if !seen.insert(seed) {
            continue;
        }
        let mut pending = vec![seed];
        let mut members = Vec::new();
        let mut origins = Vec::new();
        let mut source_sensitive = guarded_bindings.contains(&seed.1);
        while let Some(slot) = pending.pop() {
            members.push(slot);
            if let Some(proof) = census.capture_types.get(&slot) {
                origins.push(slot.0);
                source_sensitive |= proof.entry_sensitive();
            }
            pending.extend(graph.neighbors(slot).filter(|next| seen.insert(*next)));
        }
        let mut domains = members
            .iter()
            .filter_map(|slot| census.capture_types.get(slot))
            .map(|proof| proof.entry_domain(source_sensitive));
        let compatible = domains
            .next()
            .flatten()
            .is_some_and(|domain| domains.all(|other| other == Some(domain)));
        if compatible && !origins.is_empty() {
            components
                .insert_group(members, origins)
                .expect("nonempty component");
        } else if let Some(directional) =
            directional_components(census, &graph, &members, source_sensitive)
        {
            components.slots.extend(directional.slots);
            components.origins.extend(directional.origins);
            components
                .guarded_components
                .extend(directional.guarded_components);
            components
                .guarded_transports
                .extend(directional.guarded_transports);
        } else {
            conflicting.extend(members.iter().map(|&(owner, _)| owner));
        }
    }
    (components, conflicting)
}

fn forwarding_slots(
    census: &Census<'_>,
    alive: &[&Candidate],
    callers: &Callers<'_>,
    needs: &HashMap<SymbolId, Vec<SymbolId>>,
    blocked: &mut HashSet<SymbolId>,
) -> CaptureTransport {
    let scoping = census.scoping;
    let scopes: HashMap<_, _> = alive.iter().map(|c| (c.scope, c.symbol)).collect();
    let mut routes = Forwarding::default();
    let mut shadowed = HashSet::default();
    let mut invalid = HashSet::default();
    for callee in alive {
        for site in &census.sites[&callee.symbol] {
            let owner = scoping
                .scope_ancestors(site.scope)
                .find_map(|s| scopes.get(&s));
            for &binding in &needs[&callee.symbol] {
                let visible = scoping.find_binding(site.scope, scoping.symbol_name(binding).into())
                    == Some(binding);
                let Some(&caller) = owner.filter(|&c| needs[c].contains(&binding)) else {
                    if !visible {
                        blocked.insert(callee.symbol);
                    }
                    continue;
                };
                let slot = (caller, binding);
                if !visible {
                    shadowed.insert(slot);
                }
                if let Some(reference) = site.reference.filter(|id| census.exact_calls.contains(id))
                    && census.exact_bindings.contains(&binding)
                    && callers
                        .dependents
                        .get(&callee.symbol)
                        .is_some_and(|edges| edges.contains(&caller))
                {
                    routes
                        .entry(slot)
                        .or_default()
                        .arguments
                        .push((reference, callee.symbol));
                } else {
                    invalid.insert(slot);
                }
            }
        }
    }
    // A slot must supply every outgoing argument for this binding, even
    // where an inner block does not itself shadow the original name.
    for &(owner, _) in invalid.intersection(&shadowed) {
        blocked.insert(owner);
    }
    let (components, conflicting) = capture_components(census, needs, &routes, &invalid);
    routes.retain(|slot, _| shadowed.contains(slot) && !invalid.contains(slot));
    // A nested lift owns its own reads. Its caller owns just the
    // argument passed at the nested call, even when both use this slot.
    if !routes.is_empty() {
        for read in &census.reads {
            let scope = scoping.get_reference(read.reference).scope_id();
            if let Some(&owner) = scoping.scope_ancestors(scope).find_map(|s| scopes.get(&s))
                && let Some(slot) = routes.get_mut(&(owner, read.symbol))
            {
                slot.reads.push(read.reference);
            }
        }
    }
    CaptureTransport {
        forwarding: routes,
        components,
        conflicting,
    }
}

/// Minimize only after all consumed reads are authenticated by the fixed point.
fn minimize_erased_capture_requirements(
    census: &Census<'_>,
    alive: &[&Candidate],
    symbols: &HashSet<SymbolId>,
    callers: &Callers<'_>,
    accepted: &HashSet<ReferenceId>,
    plans: &mut HashMap<SymbolId, Vec<SymbolId>>,
) {
    if census
        .erased_binding_reads
        .values()
        .any(|read| accepted.contains(&read.receiver))
    {
        let retained = capture_needs(
            census.scoping,
            alive,
            symbols,
            callers,
            |candidate, symbol| !binding_fully_erased(census, candidate, symbol, accepted),
        );
        for (symbol, list) in plans {
            list.retain(|binding| retained[symbol].contains(binding));
        }
    }
}

fn lexical_declaration_read(scoping: &Scoping, read: &Read) -> bool {
    // A lexical type or value declaration (rather than a captured variable or
    // function) has to retain its original home or have a relocation proof.
    let flags = scoping.symbol_flags(read.symbol);
    scoping.symbol_scope_id(read.symbol) != scoping.root_scope_id()
        && (flags.intersects(
            SymbolFlags::Class
                | SymbolFlags::RegularEnum
                | SymbolFlags::ConstEnum
                | SymbolFlags::NamespaceModule
                | SymbolFlags::ValueModule,
        ) || (flags.intersects(SymbolFlags::TypeAlias | SymbolFlags::Interface)
            && !scoping.get_reference(read.reference).flags().is_value()))
}

/// The same transitive capture requirements are proved before any read is erased and
/// minimized afterwards; no erased binding can bypass the invocation readiness proof.
fn capture_needs(
    scoping: &Scoping,
    alive: &[&Candidate],
    symbols: &HashSet<SymbolId>,
    callers: &Callers<'_>,
    keep: impl Fn(&Candidate, SymbolId) -> bool,
) -> HashMap<SymbolId, Vec<SymbolId>> {
    // The bindings each function takes: its own, and what the functions it calls take that it
    // does not declare. Grows until no function gains one.
    let mut needs: HashMap<SymbolId, Vec<SymbolId>> = alive
        .iter()
        .map(|candidate| {
            (
                candidate.symbol,
                candidate
                    .direct
                    .iter()
                    .copied()
                    .filter(|symbol| !symbols.contains(symbol) && keep(candidate, *symbol))
                    .collect(),
            )
        })
        .collect();
    let by_symbol: HashMap<SymbolId, &Candidate> = alive
        .iter()
        .map(|candidate| (candidate.symbol, *candidate))
        .collect();
    // A function is visited again only when one it calls gains a binding.
    let mut pending: Vec<SymbolId> = alive.iter().map(|candidate| candidate.symbol).collect();
    while let Some(callee) = pending.pop() {
        for caller in callers.dependents.get(&callee).into_iter().flatten() {
            let scope = by_symbol[caller].scope;
            let inside = |symbol: SymbolId| {
                scoping
                    .scope_ancestors(scoping.symbol_scope_id(symbol))
                    .any(|ancestor| ancestor == scope)
            };
            let taken = needs[&callee].clone();
            let list = needs.get_mut(caller).expect("known");
            let before = list.len();
            for symbol in taken {
                if !inside(symbol) && !list.contains(&symbol) {
                    list.push(symbol);
                }
            }
            if list.len() != before {
                pending.push(*caller);
            }
        }
    }
    needs
}

/// Only erase a captured binding after every current semantic use under the candidate's
/// lexical scope is consumed. Declaration and invocation proofs already included this binding.
fn binding_fully_erased(
    census: &Census<'_>,
    candidate: &Candidate,
    symbol: SymbolId,
    accepted: &HashSet<ReferenceId>,
) -> bool {
    let mut observed = false;
    for &reference in census.scoping.get_resolved_reference_ids(symbol) {
        let read = census.scoping.get_reference(reference);
        if !census
            .scoping
            .scope_ancestors(read.scope_id())
            .any(|scope| scope == candidate.scope)
        {
            continue;
        }
        observed = true;
        if !census
            .erased_binding_reads
            .get(&reference)
            .is_some_and(|erasure| accepted.contains(&erasure.receiver))
        {
            return false;
        }
    }
    observed
}

/// These are the selected lifted functions whose direct/transitive callees receive a new
/// materialization. The whole generated prefix, including those of callers, must be printable.
fn affected_lifts(
    callers: &Callers<'_>,
    erased: &HashMap<SymbolId, Vec<ReferenceId>>,
    strict_reads: &HashSet<ReferenceId>,
) -> HashSet<SymbolId> {
    let pending = erased
        .iter()
        .filter(|(_, reads)| reads.iter().any(|read| strict_reads.contains(read)))
        .map(|(symbol, _)| *symbol)
        .collect();
    dependent_lifts(callers, pending)
}

/// The same selected forwarding closure carries all new capture-prefix obligations.
fn dependent_lifts(callers: &Callers<'_>, mut pending: Vec<SymbolId>) -> HashSet<SymbolId> {
    let mut affected = HashSet::default();
    while let Some(symbol) = pending.pop() {
        if affected.insert(symbol) {
            pending.extend(
                callers
                    .dependents
                    .get(&symbol)
                    .into_iter()
                    .flatten()
                    .copied(),
            );
        }
    }
    affected
}

fn direct_functions(
    census: &Census<'_>,
) -> (HashSet<SymbolId>, HashMap<ScopeId, Option<SymbolId>>) {
    let direct_symbols: HashSet<_> = census
        .candidates
        .iter()
        .filter(|candidate| direct(census, candidate.symbol))
        .map(|candidate| candidate.symbol)
        .collect();
    let mut actual = HashMap::default();
    for candidate in &census.candidates {
        if direct_symbols.contains(&candidate.symbol) {
            actual
                .entry(candidate.scope)
                .and_modify(|known| *known = None)
                .or_insert(Some(candidate.symbol));
        }
    }
    (direct_symbols, actual)
}

/// A lexical read moved out of its original body needs the same all-entrance
/// initialization proof as a capture, even when the lift will erase the read.
/// Only current checked direct functions have such an execution identity.
pub fn initialized_at_invocations(
    census: &Census<'_>,
    queries: &HashSet<(ScopeId, SymbolId)>,
) -> HashSet<(ScopeId, SymbolId)> {
    let (direct, actual) = direct_functions(census);
    let callers = callers(census, &[], &actual);
    let mut grouped = HashMap::<ScopeId, Vec<_>>::default();
    for &(execution, binding) in queries {
        let Some(&Some(target)) = actual.get(&execution) else {
            continue;
        };
        let Some(&end) = census.declared_end.get(&binding) else {
            continue;
        };
        if let InitializationQuery::Anchored {
            home,
            scope,
            initialization,
            ..
        } = InitializationQuery::new(census, target, binding, end)
            && home != execution
        {
            grouped.entry(home).or_default().push((
                execution,
                binding,
                target,
                scope,
                initialization,
                end,
            ));
        }
    }
    let mut proved = HashSet::default();
    for (home, requests) in grouped {
        let targets = requests.iter().map(|request| request.2).collect();
        let readiness = callers.home(census, &direct, home, &targets, true);
        for (execution, binding, target, scope, initialization, end) in requests {
            if !readiness.facts[&target].deferred
                && matches!(
                    readiness.initialized(census, target, scope, initialization, end),
                    Readiness::Ready
                )
            {
                proved.insert((execution, binding));
            }
        }
    }
    proved
}

/// A cell allocated before its authored initializer must not expose a value
/// at any current access, including a write. Use the same invocation routes
/// and initialization test as the direct capture planner, before moving it.
pub fn initialized_accesses(census: &Census<'_>, accesses: &HashMap<SymbolId, Vec<Site>>) -> bool {
    let (direct, actual) = direct_functions(census);
    let callers = callers(census, &[], &actual);
    let mut grouped: HashMap<_, Vec<_>> = HashMap::default();
    for (&binding, sites) in accesses {
        let Some(&initialization) = census.initialization.get(&binding) else {
            return false;
        };
        let Some(&end) = census.declared_end.get(&binding) else {
            return false;
        };
        let scope = census.scoping.symbol_scope_id(binding);
        let home = execution_scope(census.scoping, scope);
        let mut targets = HashSet::default();
        let mut ready = true;
        for &site in sites {
            callers.invocations(census, home, site, |invocation| match invocation {
                Invocation::Anchor(outer) => {
                    ready &=
                        initialized_anchor(census, outer, scope, initialization, end) == Some(true);
                }
                Invocation::Caller(caller) => {
                    targets.insert(caller);
                }
                Invocation::Inactive => {}
                Invocation::Unknown => ready = false,
            });
            if !ready {
                return false;
            }
        }
        grouped.entry(home).or_default().extend(
            targets
                .into_iter()
                .map(|target| (target, scope, initialization, end)),
        );
    }
    grouped.into_iter().all(|(home, requests)| {
        let targets = requests.iter().map(|request| request.0).collect();
        let readiness = callers.home(census, &direct, home, &targets, false);
        requests
            .into_iter()
            .all(|(target, scope, initialization, end)| {
                !readiness.facts[&target].deferred
                    && matches!(
                        readiness.initialized(census, target, scope, initialization, end),
                        Readiness::Ready
                    )
            })
    })
}

fn direct(census: &Census<'_>, symbol: SymbolId) -> bool {
    // A read that is not a plain call makes the binding a value.
    census
        .scoping
        .get_resolved_reference_ids(symbol)
        .iter()
        .all(|reference| census.callee_references.contains(reference))
}

pub struct LiftRefusal {
    pub statement: Span,
    pub reason: RefusalReason,
}

pub enum RefusalReason {
    Early,
    Unproved,
    Transport,
    CaptureRepresentation,
}

enum Readiness {
    Ready,
    Early,
    Unproved,
    NotSelected,
    /// No authenticated initialization receipt exists for the binding in this phase.
    MissingInitializer,
}

struct Callers<'a> {
    dependents: HashMap<SymbolId, Vec<SymbolId>>,
    /// All checked direct function candidates, including ones selected only by a later phase.
    actual: &'a HashMap<ScopeId, Option<SymbolId>>,
    deferred_symbols: HashSet<SymbolId>,
}

#[derive(Clone, Copy)]
enum InitializationQuery {
    Unused,
    MissingInitializer,
    Anchored {
        home: ScopeId,
        scope: ScopeId,
        initialization: Initialization,
        end: u32,
    },
}

impl InitializationQuery {
    /// Authored statement order is not an execution proof. When an actual
    /// initialized invocation transports a capture through a written earlier
    /// statement, the generated prefix must also be exactly projected.
    fn written_before(self, census: &Census<'_>, target: SymbolId) -> bool {
        let Self::Anchored {
            initialization: Initialization::Statement(position) | Initialization::Entry(position),
            ..
        } = self
        else {
            return false;
        };
        census.sites[&target].iter().any(|site| {
            site.position.is_some_and(|written| {
                census.order.relative_to(position, written) == Some(std::cmp::Ordering::Less)
            })
        })
    }

    fn new(census: &Census<'_>, target: SymbolId, binding: SymbolId, end: u32) -> Self {
        // An unused local declaration has no observation.
        if census.sites[&target].is_empty() {
            return Self::Unused;
        }
        let Some(&initialization) = census.initialization.get(&binding) else {
            return Self::MissingInitializer;
        };
        let scoping = census.scoping;
        let scope = scoping.symbol_scope_id(binding);
        Self::Anchored {
            home: execution_scope(scoping, scope),
            scope,
            initialization,
            end,
        }
    }
}

#[derive(Clone, Copy)]
enum Invocation {
    Anchor(Site),
    Caller(SymbolId),
    Inactive,
    Unknown,
}

#[derive(Clone, Copy)]
enum Delta {
    Anchor(usize),
    SelectedAnchor(usize),
    Inactive,
    Unknown,
    Deferred,
}

#[derive(Clone, Default)]
struct InvocationFacts {
    anchors: HashSet<usize>,
    selected_anchors: HashSet<usize>,
    unknown: bool,
    inactive: bool,
    deferred: bool,
}

impl InvocationFacts {
    fn add(&mut self, delta: Delta) -> bool {
        match delta {
            Delta::Anchor(anchor) => self.anchors.insert(anchor),
            Delta::SelectedAnchor(anchor) => self.selected_anchors.insert(anchor),
            Delta::Unknown => !std::mem::replace(&mut self.unknown, true),
            Delta::Inactive => !std::mem::replace(&mut self.inactive, true),
            Delta::Deferred => !std::mem::replace(&mut self.deferred, true),
        }
    }
}

/// All actual home anchors reachable through the checked caller graph, and the subset reachable
/// using only selected callers. Selection is fixed only for the current lift planning iteration.
struct HomeReadiness {
    anchors: Vec<Site>,
    facts: HashMap<SymbolId, InvocationFacts>,
    calls: HashMap<SymbolId, Vec<(Site, Invocation)>>,
}

struct SelectedRoute {
    functions: Vec<SymbolId>,
    calls: HashMap<ReferenceId, Invocation>,
}

struct EnumPrefixes {
    anchors: HashMap<Site, usize>,
    invariant: Option<usize>,
}

impl HomeReadiness {
    fn enum_prefixes(
        &self,
        census: &Census<'_>,
        target: SymbolId,
        query: &EnumReadQuery,
    ) -> Option<EnumPrefixes> {
        let facts = self.facts.get(&target)?;
        if facts.unknown || facts.deferred || facts.anchors.is_empty() {
            return None;
        }
        let fragments = census.enum_fragments.get(&query.symbol)?;
        let scope = census.scoping.symbol_scope_id(query.symbol);
        let mut proof = None;
        let mut varying = false;
        let mut anchors = HashMap::default();
        for &id in &facts.anchors {
            let site = self.anchors[id];
            if !census
                .scoping
                .scope_ancestors(site.scope)
                .any(|ancestor| ancestor == scope)
            {
                return None;
            }
            let mut prefix = 0usize;
            let mut reached_later = false;
            for fragment in fragments {
                match census
                    .order
                    .relative_to(fragment.position, site.position?)?
                {
                    std::cmp::Ordering::Greater
                        if !reached_later && site.callee.start >= fragment.span.end =>
                    {
                        prefix += 1
                    }
                    std::cmp::Ordering::Less if site.callee.end <= fragment.span.start => {
                        reached_later = true
                    }
                    _ => return None,
                }
            }
            let group = (*query.groups.get(prefix.checked_sub(1usize)?)?)?;
            if let Some((_, prior)) = proof {
                varying |= prior != group;
            } else {
                proof = Some((prefix, group));
            }
            anchors.insert(site, prefix);
        }
        Some(EnumPrefixes {
            anchors,
            invariant: if varying {
                None
            } else {
                proof.map(|(prefix, _)| prefix)
            },
        })
    }

    /// Every function in the selected caller closure must be selected, known,
    /// initialized through at least one anchored entrance, and not deferred.
    /// A selected-anchor subset alone is insufficient: the same home call
    /// could reach the reader through an unselected path that cannot forward.
    fn selected_route(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
        mut consume: impl FnMut(ReferenceId, Invocation) -> Option<()>,
    ) -> Option<Vec<SymbolId>> {
        let mut pending = vec![target];
        let mut functions = HashSet::default();
        while let Some(symbol) = pending.pop() {
            if !selected.contains(&symbol) {
                return None;
            }
            if !functions.insert(symbol) {
                continue;
            }
            let facts = self.facts.get(&symbol)?;
            if facts.unknown || facts.deferred || facts.anchors.is_empty() {
                return None;
            }
            for &(site, invocation) in self.calls.get(&symbol)? {
                match invocation {
                    Invocation::Anchor(_) => {}
                    Invocation::Caller(caller) => pending.push(caller),
                    Invocation::Unknown | Invocation::Inactive => return None,
                }
                consume(site.reference?, invocation)?;
            }
        }
        let mut functions: Vec<_> = functions.into_iter().collect();
        functions.sort_by_key(|symbol| symbol.index());
        Some(functions)
    }

    /// A value projected at a rewritten call needs exactly one argument
    /// source for each reference. A direct lexical call only needs the
    /// authenticated inner reference; its retained caller can have several
    /// separately proved outer execution anchors.
    fn selected_calls(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
    ) -> Option<SelectedRoute> {
        let mut calls = HashMap::default();
        let functions = self.selected_route(target, selected, |reference, invocation| {
            calls.insert(reference, invocation).is_none().then_some(())
        })?;
        Some(SelectedRoute { functions, calls })
    }

    fn direct_rewrite_route(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
        exact_calls: &HashSet<ReferenceId>,
    ) -> bool {
        self.selected_route(target, selected, |reference, _| {
            exact_calls.contains(&reference).then_some(())
        })
        .is_some()
    }

    fn observation_route(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
        prefixes: &EnumPrefixes,
        reference: ReferenceId,
    ) -> Option<ObservationRoute> {
        let route = self.selected_calls(target, selected)?;
        let arguments = route
            .calls
            .into_iter()
            .map(|(reference, invocation)| {
                let argument = match invocation {
                    Invocation::Anchor(anchor) => {
                        ObservationArgument::Prefix(*prefixes.anchors.get(&anchor)?)
                    }
                    Invocation::Caller(_) => ObservationArgument::Forward,
                    Invocation::Unknown | Invocation::Inactive => return None,
                };
                Some((reference, argument))
            })
            .collect::<Option<_>>()?;
        Some(ObservationRoute {
            reads: vec![reference],
            functions: route.functions,
            arguments,
        })
    }

    fn projection_route(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
        exact_calls: &HashSet<ReferenceId>,
    ) -> Option<ProjectionRoute> {
        let route = self.selected_calls(target, selected)?;
        if !route
            .calls
            .keys()
            .all(|reference| exact_calls.contains(reference))
        {
            return None;
        }
        let mut anchors: Vec<_> = route
            .calls
            .values()
            .filter_map(|invocation| match invocation {
                Invocation::Anchor(anchor) => Some(*anchor),
                _ => None,
            })
            .collect();
        if anchors.is_empty() || anchors.iter().any(|anchor| anchor.reference.is_none()) {
            return None;
        }
        anchors.sort_by_key(|anchor| (anchor.callee.start, anchor.callee.end));
        anchors.dedup();
        Some(ProjectionRoute {
            functions: route.functions,
            anchors,
        })
    }

    /// Every mutually recursive direct callable in this home whose actual
    /// selected route returns to it through another selected callable. The
    /// caller closure and projection validation are the existing selected-route
    /// authority; reversing its Caller edges inside that closure finds only the
    /// nontrivial component, never a one-way prefix or suffix.
    fn mutual_recursive_symbols(
        &self,
        target: SymbolId,
        selected: &HashSet<SymbolId>,
        exact_calls: &HashSet<ReferenceId>,
        ordinary: &HashMap<SymbolId, ScopeId>,
        home: ScopeId,
        decided: &mut HashSet<SymbolId>,
    ) -> Vec<SymbolId> {
        if decided.contains(&target) {
            return Vec::new();
        }
        let Some(route) = self.projection_route(target, selected, exact_calls) else {
            decided.insert(target);
            return Vec::new();
        };
        let ancestors: HashSet<SymbolId> = route.functions.iter().copied().collect();
        let mut callees: HashMap<SymbolId, Vec<SymbolId>> = HashMap::default();
        for &callee in &route.functions {
            let Some(entries) = self.calls.get(&callee) else {
                decided.insert(target);
                return Vec::new();
            };
            for &(_, invocation) in entries {
                // Why not an Anchor edge: a home entrance is not a call from
                // another declaration, so it cannot close a recursive cycle.
                if let Invocation::Caller(caller) = invocation
                    && ancestors.contains(&caller)
                {
                    callees.entry(caller).or_default().push(callee);
                }
            }
        }
        let mut component = HashSet::default();
        let mut pending = vec![target];
        while let Some(symbol) = pending.pop() {
            if !component.insert(symbol) {
                continue;
            }
            pending.extend(
                callees
                    .get(&symbol)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|callee| ancestors.contains(callee)),
            );
        }
        let mut component: Vec<_> = component.into_iter().collect();
        component.sort_by_key(|symbol| symbol.index());
        decided.extend(component.iter().copied());
        if component.len() < 2
            || component
                .iter()
                .any(|symbol| ordinary.get(symbol) != Some(&home) || !selected.contains(symbol))
        {
            return Vec::new();
        }
        component
    }

    fn initialized(
        &self,
        census: &Census<'_>,
        target: SymbolId,
        scope: ScopeId,
        initialization: Initialization,
        end: u32,
    ) -> Readiness {
        let facts = &self.facts[&target];
        let mut anchor = false;
        let mut unproved = facts.unknown;
        let mut not_selected = false;
        for &id in &facts.anchors {
            let site = self.anchors[id];
            let Some(initialized) = initialized_anchor(census, site, scope, initialization, end)
            else {
                unproved = true;
                continue;
            };
            if !initialized {
                if facts.selected_anchors.contains(&id) {
                    return Readiness::Early;
                }
                not_selected = true;
            }
            anchor = true;
        }
        if unproved || (!anchor && (!facts.inactive || facts.deferred)) {
            Readiness::Unproved
        } else if not_selected {
            Readiness::NotSelected
        } else {
            Readiness::Ready
        }
    }
}

/// A current access or invocation anchor uses the same lexical initialization
/// point, whether the capture is lifted or a cell has to exist earlier.
fn initialized_anchor(
    census: &Census<'_>,
    site: Site,
    scope: ScopeId,
    initialization: Initialization,
    end: u32,
) -> Option<bool> {
    let lexical = census
        .scoping
        .scope_ancestors(site.scope)
        .any(|ancestor| ancestor == scope);
    let ordered = match initialization {
        Initialization::Statement(position) | Initialization::GeneratedStatement(position) => site
            .position
            .map(|later| census.order.precedes(position, Some(later))),
        Initialization::Entry(position) => site.position.map(|later| {
            census.order.precedes(position, Some(later))
                || census.order.at_or_below(position, later)
        }),
        Initialization::Parameter => Some(true),
    }?;
    lexical.then_some(
        ordered
            && (matches!(initialization, Initialization::GeneratedStatement(_))
                || site.callee.start >= end),
    )
}

/// One grouped actual caller proof per execution home and selection.
/// Both retained and rejected candidates use this authority; neither can
/// infer initialization from the location of a written call.
#[derive(Default)]
struct InvocationQueries {
    targets: HashMap<ScopeId, HashSet<SymbolId>>,
    homes: HashMap<ScopeId, HomeReadiness>,
    observations: HashSet<ScopeId>,
}

impl InvocationQueries {
    fn register(&mut self, target: SymbolId, query: InitializationQuery) {
        if let InitializationQuery::Anchored { home, .. } = query {
            self.targets.entry(home).or_default().insert(target);
        }
    }

    fn observe(&mut self, home: ScopeId, target: SymbolId) {
        self.targets.entry(home).or_default().insert(target);
        self.observations.insert(home);
    }

    fn home(
        &mut self,
        callers: &Callers<'_>,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        home: ScopeId,
    ) -> &HomeReadiness {
        self.homes.entry(home).or_insert_with(|| {
            callers.home(
                census,
                selected,
                home,
                &self.targets[&home],
                self.observations.contains(&home),
            )
        })
    }

    fn initialized(
        &mut self,
        callers: &Callers<'_>,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        target: SymbolId,
        query: InitializationQuery,
        capture: bool,
    ) -> Readiness {
        match query {
            InitializationQuery::Unused => Readiness::Ready,
            InitializationQuery::MissingInitializer => Readiness::MissingInitializer,
            InitializationQuery::Anchored {
                home,
                scope,
                initialization,
                end,
            } => {
                let home = self.home(callers, census, selected, home);
                let readiness = home.initialized(census, target, scope, initialization, end);
                // Source registration already refuses captures across suspensions.
                // Transitive forwarding must not bypass that same requirement.
                if capture && home.facts[&target].deferred && matches!(readiness, Readiness::Ready)
                {
                    Readiness::Unproved
                } else {
                    readiness
                }
            }
        }
    }
}

impl Callers<'_> {
    fn early_read(
        &self,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        target: SymbolId,
        binding: SymbolId,
    ) -> bool {
        let Some(&end) = census.declared_end.get(&binding) else {
            return false;
        };
        let InitializationQuery::Anchored {
            home,
            scope,
            initialization,
            ..
        } = InitializationQuery::new(census, target, binding, end)
        else {
            return false;
        };
        let targets = std::iter::once(target).collect();
        let readiness = self.home(census, selected, home, &targets, false);
        matches!(
            readiness.initialized(census, target, scope, initialization, end),
            Readiness::Early
        )
    }

    /// A lexical transport failure cannot hide a real early observation by
    /// discarding its selected caller graph. Diagnose the exact capture through
    /// the same grouped home proof before recomputing the fixed point.
    fn refuse_dropped(
        &self,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        alive: &[&Candidate],
        needs: &HashMap<SymbolId, Vec<SymbolId>>,
        transport_blocked: &HashSet<SymbolId>,
        conflicting: &HashSet<SymbolId>,
    ) -> Result<(), LiftRefusal> {
        let retained: HashSet<_> = alive.iter().map(|candidate| candidate.symbol).collect();
        let mut homes = InvocationQueries::default();
        let mut queries = Vec::new();
        let mut representation = None;
        for candidate in census.candidates.iter().filter(|candidate| {
            selected.contains(&candidate.symbol) && !retained.contains(&candidate.symbol)
        }) {
            if conflicting.contains(&candidate.symbol) {
                representation.get_or_insert(LiftRefusal {
                    statement: candidate.statement,
                    reason: RefusalReason::CaptureRepresentation,
                });
            }
            for &binding in &needs[&candidate.symbol] {
                let Some(&end) = census.declared_end.get(&binding) else {
                    continue;
                };
                let query = InitializationQuery::new(census, candidate.symbol, binding, end);
                homes.register(candidate.symbol, query);
                queries.push((candidate, query));
            }
        }
        let mut transport = None;
        for (candidate, query) in queries {
            match homes.initialized(self, census, selected, candidate.symbol, query, true) {
                Readiness::Early => {
                    return Err(LiftRefusal {
                        statement: candidate.statement,
                        reason: RefusalReason::Early,
                    });
                }
                Readiness::Ready
                    if transport_blocked.contains(&candidate.symbol)
                        && query.written_before(census, candidate.symbol) =>
                {
                    transport.get_or_insert(LiftRefusal {
                        statement: candidate.statement,
                        reason: RefusalReason::Transport,
                    });
                }
                _ => {}
            }
        }
        representation.or(transport).map_or(Ok(()), Err)
    }

    /// Follow every exact entrance to the same grouped execution home.
    /// Closed held bodies unwind just like immediate wrappers, except there
    /// may be more than one entrance or an authenticated empty set.
    fn invocations(
        &self,
        census: &Census<'_>,
        home: ScopeId,
        mut site: Site,
        mut emit: impl FnMut(Invocation),
    ) {
        // An ordinary call or single immediate wrapper still allocates
        // nothing. Only a proved multi-entrance body needs a pending stack;
        // every such edge moves to its authenticated outer execution.
        let mut pending = Vec::new();
        loop {
            let invocation = loop {
                if site.execution == Some(home) {
                    break Invocation::Anchor(site);
                }
                let Some(execution) = site.execution else {
                    break Invocation::Unknown;
                };
                if let Some(&outer) = census.immediate.get(&execution) {
                    site = outer;
                } else if let Some(entries) = census.held_entries.get(&execution) {
                    let Some((first, rest)) = entries.split_first() else {
                        break Invocation::Inactive;
                    };
                    pending.extend(rest.iter().copied());
                    site = *first;
                } else {
                    break match self.actual.get(&execution) {
                        Some(&Some(caller)) => Invocation::Caller(caller),
                        _ => Invocation::Unknown,
                    };
                }
            };
            emit(invocation);
            let Some(next) = pending.pop() else {
                break;
            };
            site = next;
        }
    }

    fn home(
        &self,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        home: ScopeId,
        targets: &HashSet<SymbolId>,
        track_observations: bool,
    ) -> HomeReadiness {
        // Classify each caller site once for this execution home, reachable from the functions
        // that need the proof. The edges are reversed for the monotone propagation of anchors.
        let mut pending: Vec<_> = targets.iter().copied().collect();
        let mut seen = HashSet::default();
        let mut anchors = Vec::new();
        let mut anchor_ids: HashMap<Site, usize> = HashMap::default();
        let mut facts: HashMap<SymbolId, InvocationFacts> = HashMap::default();
        let mut dependents: HashMap<SymbolId, HashSet<SymbolId>> = HashMap::default();
        let mut work = Vec::new();
        let mut calls: HashMap<SymbolId, Vec<(Site, Invocation)>> = HashMap::default();
        while let Some(symbol) = pending.pop() {
            if !seen.insert(symbol) {
                continue;
            }
            let own = facts.entry(symbol).or_default();
            if self.deferred_symbols.contains(&symbol) && own.add(Delta::Deferred) {
                work.push((symbol, Delta::Deferred));
            }
            let mut edges = track_observations.then(|| calls.entry(symbol).or_default());
            for &site in &census.sites[&symbol] {
                self.invocations(census, home, site, |invocation| {
                    if let Some(edges) = &mut edges {
                        edges.push((site, invocation));
                    }
                    match invocation {
                        Invocation::Anchor(site) => {
                            // Several calls inside an immediate wrapper can unwind to this exact
                            // same home anchor. Share its identity, not merely its source offset.
                            let id = *anchor_ids.entry(site).or_insert_with(|| {
                                let id = anchors.len();
                                anchors.push(site);
                                id
                            });
                            for delta in [Delta::Anchor(id), Delta::SelectedAnchor(id)] {
                                if own.add(delta) {
                                    work.push((symbol, delta));
                                }
                            }
                        }
                        Invocation::Caller(caller) => {
                            dependents.entry(caller).or_default().insert(symbol);
                            pending.push(caller);
                        }
                        Invocation::Inactive => {
                            if own.add(Delta::Inactive) {
                                work.push((symbol, Delta::Inactive));
                            }
                        }
                        Invocation::Unknown => {
                            if own.add(Delta::Unknown) {
                                work.push((symbol, Delta::Unknown));
                            }
                        }
                    }
                });
            }
        }
        // Each newly learned anchor, selected-path anchor or unknown path goes to its dependents
        // once. A cycle without an anchor contributes no proof; a reachable anchor flows through
        // it just as it does through a chain. No binding re-walks the caller graph.
        while let Some((symbol, delta)) = work.pop() {
            if matches!(delta, Delta::SelectedAnchor(_)) && !selected.contains(&symbol) {
                continue;
            }
            for &target in dependents.get(&symbol).into_iter().flatten() {
                if facts
                    .get_mut(&target)
                    .expect("classified caller")
                    .add(delta)
                {
                    work.push((target, delta));
                }
            }
        }
        HomeReadiness {
            anchors,
            facts,
            calls,
        }
    }

    #[allow(clippy::type_complexity)]
    fn deferred(
        &self,
        census: &Census<'_>,
        selected: &HashSet<SymbolId>,
        alive: &[&Candidate],
        plans: &HashMap<SymbolId, Vec<SymbolId>>,
        erased: &HashMap<SymbolId, Vec<ReferenceId>>,
        forward: &HashSet<SymbolId>,
    ) -> Result<
        (
            HashSet<SymbolId>,
            HashMap<ReferenceId, usize>,
            Vec<ObservationRoute>,
            HashSet<SymbolId>,
            HashMap<SymbolId, ProjectionRoute>,
            HashSet<SymbolId>,
        ),
        LiftRefusal,
    > {
        // A caller body may be authored before or after the captured declaration;
        // only its current actual invocation anchors establish initialization.
        // Keep declaration and capture query order and share reachability per execution home.
        let mut queries = Vec::new();
        let mut homes = InvocationQueries::default();
        for &candidate in alive {
            let creation = !candidate.hoisted
                && (forward.contains(&candidate.symbol)
                    || !(candidate.module_initialized
                        && census.scoping.symbol_scope_id(candidate.symbol)
                            == census.scoping.root_scope_id()));
            for binding in plans[&candidate.symbol]
                .iter()
                .copied()
                .chain(creation.then_some(candidate.symbol))
            {
                let end = if binding == candidate.symbol {
                    candidate.statement.end
                } else {
                    census.declared_end[&binding]
                };
                let query = InitializationQuery::new(census, candidate.symbol, binding, end);
                homes.register(candidate.symbol, query);
                queries.push((
                    candidate,
                    candidate.symbol,
                    query,
                    binding != candidate.symbol,
                ));
            }
            for &name in &candidate.names {
                let query =
                    InitializationQuery::new(census, name, name, census.declared_end[&name]);
                homes.register(name, query);
                queries.push((candidate, name, query, false));
            }
        }
        let mut enum_queries = Vec::new();
        for &candidate in alive {
            for &reference in erased.get(&candidate.symbol).into_iter().flatten() {
                if let Some(query) = census.deferred_reads.get(&reference) {
                    let home = execution_scope(
                        census.scoping,
                        census.scoping.symbol_scope_id(query.symbol),
                    );
                    homes.observe(home, candidate.symbol);
                    enum_queries.push((candidate.symbol, reference, home, query));
                }
            }
        }
        let projection_queries: Vec<_> = alive
            .iter()
            .filter(|candidate| census.projection_routes.contains(&candidate.symbol))
            .map(|candidate| {
                let home = execution_scope(
                    census.scoping,
                    census.scoping.symbol_scope_id(candidate.symbol),
                );
                homes.observe(home, candidate.symbol);
                (candidate.symbol, home)
            })
            .collect();
        let ordinary: HashMap<SymbolId, ScopeId> = alive
            .iter()
            .filter(|candidate| candidate.selected)
            .map(|candidate| {
                (
                    candidate.symbol,
                    execution_scope(
                        census.scoping,
                        census.scoping.symbol_scope_id(candidate.symbol),
                    ),
                )
            })
            .collect();
        // A local lexical cycle has at least one authored forward edge,
        // whereas hoisted declarations can form one without such an edge.
        // Observe only these seeds; the selected caller closure supplies
        // the other members and reuses all existing readiness facts.
        let recursive_seeds: Vec<_> = alive
            .iter()
            .filter(|candidate| candidate.hoisted || forward.contains(&candidate.symbol))
            .map(|candidate| candidate.symbol)
            .collect();
        for &symbol in &recursive_seeds {
            homes.observe(ordinary[&symbol], symbol);
        }
        let mut deferred = HashSet::default();
        let mut transitive = HashSet::default();
        for (candidate, target, query, capture) in queries {
            let readiness = homes.initialized(self, census, selected, target, query, capture);
            match readiness {
                Readiness::Ready => {
                    if capture && query.written_before(census, candidate.symbol) {
                        transitive.insert(candidate.symbol);
                    }
                }
                Readiness::Early => {
                    return Err(LiftRefusal {
                        statement: candidate.statement,
                        reason: RefusalReason::Early,
                    });
                }
                Readiness::Unproved if census.final_phase => {
                    return Err(LiftRefusal {
                        statement: candidate.statement,
                        reason: RefusalReason::Unproved,
                    });
                }
                Readiness::Unproved | Readiness::NotSelected | Readiness::MissingInitializer => {
                    // An incomplete proof leaves the function where it is, possibly until the
                    // next phase. Recompute selection and the proof after removing it.
                    deferred.insert(candidate.symbol);
                }
            }
        }
        for &candidate in alive {
            if !forward.contains(&candidate.symbol) || deferred.contains(&candidate.symbol) {
                continue;
            }
            let home = ordinary[&candidate.symbol];
            if !homes
                .home(self, census, selected, home)
                .direct_rewrite_route(candidate.symbol, selected, &census.exact_calls)
            {
                deferred.insert(candidate.symbol);
            } else {
                // Eliminating the lexical callable must not bypass the same
                // exact generated capture-prefix receipt as other transitive moves.
                transitive.insert(candidate.symbol);
            }
        }
        let mut resolved = HashMap::default();
        let mut observations: Vec<ObservationRoute> = Vec::new();
        let mut by_member = HashMap::default();
        let mut by_target = HashMap::default();
        for (target, reference, home, query) in enum_queries {
            let readiness = homes.home(self, census, selected, home);
            let key = (query.symbol, query.member.as_str());
            let target_key = (target, key);
            if let Some(&index) = by_target.get(&target_key) {
                let route: &mut ObservationRoute = &mut observations[index];
                route.reads.push(reference);
                continue;
            }
            if let Some(prefixes) = readiness.enum_prefixes(census, target, query) {
                if let Some(prefix) = prefixes.invariant {
                    resolved.insert(reference, prefix);
                    continue;
                }
                if let Some(route) =
                    readiness.observation_route(target, selected, &prefixes, reference)
                {
                    let index = if let Some(&index) = by_member.get(&key) {
                        let shared: &mut ObservationRoute = &mut observations[index];
                        if !shared.merge(route) {
                            deferred.insert(target);
                            continue;
                        }
                        index
                    } else {
                        let index = observations.len();
                        by_member.insert(key, index);
                        observations.push(route);
                        index
                    };
                    by_target.insert(target_key, index);
                    continue;
                }
            }
            deferred.insert(target);
        }
        let projection_routes = projection_queries
            .into_iter()
            .filter_map(|(target, home)| {
                let route = homes.home(self, census, selected, home).projection_route(
                    target,
                    selected,
                    &census.exact_calls,
                )?;
                Some((target, route))
            })
            .collect();
        let mut mutual_recursive_symbols = HashSet::default();
        if deferred.is_empty() {
            let mut by_home: HashMap<ScopeId, Vec<SymbolId>> = HashMap::default();
            for symbol in recursive_seeds {
                by_home.entry(ordinary[&symbol]).or_default().push(symbol);
            }
            let mut homes_by_scope: Vec<_> = by_home.into_iter().collect();
            homes_by_scope.sort_by_key(|(home, _)| home.index());
            for (home, mut symbols) in homes_by_scope {
                symbols.sort_by_key(|symbol| symbol.index());
                let readiness = homes.home(self, census, selected, home);
                let mut decided = HashSet::default();
                for symbol in symbols {
                    mutual_recursive_symbols.extend(readiness.mutual_recursive_symbols(
                        symbol,
                        selected,
                        &census.exact_calls,
                        &ordinary,
                        home,
                        &mut decided,
                    ));
                }
            }
        }
        Ok((
            deferred,
            resolved,
            observations,
            transitive,
            projection_routes,
            mutual_recursive_symbols,
        ))
    }
}

/// The lifted functions that call each one: a call belongs to the innermost function around it.
fn callers<'a>(
    census: &Census<'_>,
    alive: &[&Candidate],
    actual: &'a HashMap<ScopeId, Option<SymbolId>>,
) -> Callers<'a> {
    // Statements nest or are apart, so one sweep in source order finds each call's caller.
    let mut functions: Vec<&Candidate> = alive.to_vec();
    functions.sort_by_key(|candidate| {
        (
            candidate.statement.start,
            u32::MAX - candidate.statement.end,
        )
    });
    let mut sites: Vec<(u32, SymbolId)> = alive
        .iter()
        .flat_map(|candidate| {
            census.sites[&candidate.symbol]
                .iter()
                .map(|site| (site.callee.start, candidate.symbol))
        })
        .collect();
    sites.sort_by_key(|(at, callee)| (*at, callee.index()));
    let mut callers: HashMap<SymbolId, Vec<SymbolId>> = HashMap::default();
    let mut enclosing: Vec<&Candidate> = Vec::new();
    let mut next = 0;
    for (at, callee) in sites {
        while next < functions.len() && functions[next].statement.start <= at {
            enclosing.push(functions[next]);
            next += 1;
        }
        // Why from the top: a function that ended before this call may sit under one that did not.
        while enclosing
            .last()
            .is_some_and(|candidate| candidate.statement.end <= at)
        {
            enclosing.pop();
        }
        if let Some(caller) = enclosing.last() {
            let list = callers.entry(callee).or_default();
            if list.last() != Some(&caller.symbol) {
                list.push(caller.symbol);
            }
        }
    }
    Callers {
        dependents: callers,
        actual,
        deferred_symbols: actual
            .iter()
            .filter_map(|(scope, symbol)| {
                census
                    .deferred_execution
                    .contains(scope)
                    .then_some(*symbol)
                    .flatten()
            })
            .collect(),
    }
}
