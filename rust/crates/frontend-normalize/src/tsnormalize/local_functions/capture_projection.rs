//! Authenticate checker capture receipts against retained declarations,
//! allocations and the guards or direct calls required by narrowed reads.
//! The source checker decides the type. This census never reconstructs it.
use super::super::lexical_identity::{LexicalDeclaration, resolved_read};
use super::super::retained_source::DependencyValue;
use super::*;
use crate::check::type_projection::{InitializedCapture, NarrowedCapture, ReturnedParameter};
use oxc_syntax::{node::NodeId, scope::ScopeFlags};
use typeudon_frontend_registration::{site::InstancePosition, statement_order::execution_scope};

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
struct Branch {
    guard: SourceSpan,
    body: SourceSpan,
    truth: bool,
}

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
struct Guard {
    branch: Branch,
    captured: SymbolId,
}

/// One actual source reader and all of its selected forwarding paths.
#[derive(Clone, Copy)]
struct ReaderReceipt<'p> {
    origin: SymbolId,
    proof: &'p NarrowedCapture,
}

struct Proposal<'p> {
    lift: usize,
    capture: usize,
    function: SymbolId,
    captured: SymbolId,
    receipts: std::vec::Vec<ReaderReceipt<'p>>,
}

impl Proposal<'_> {
    fn projection(&self) -> &crate::check::type_projection::PrintableType {
        &self.receipts[0].proof.projection
    }
}

fn guard_for(proof: &NarrowedCapture, captured: SymbolId) -> Guard {
    Guard {
        branch: Branch {
            guard: proof.guard,
            body: proof.branch,
            truth: proof.truth,
        },
        captured,
    }
}

#[derive(Clone)]
struct AllocationProposal<T = NarrowedCapture> {
    captured: SymbolId,
    proof: T,
    reads: HashSet<SourceSpan>,
}

/// Shared ordinary immutable allocation identity and exact source type contract.
/// Each producer still establishes its own entry/placement proof before use.
fn plain_allocation_proposal<T: Clone>(
    function: &crate::check::ClosureFunction,
    captured: SymbolId,
    declaration: InstancePosition,
    projection: &crate::check::type_projection::PrintableType,
    proof: &T,
    count: usize,
) -> Option<AllocationProposal<T>> {
    let mut captures = function
        .captures
        .iter()
        .filter(|c| c.declaration == declaration);
    let capture = captures.next()?;
    if captures.next().is_some()
        || function.owner.is_some()
        || function.resolver.is_some()
        || capture.cell
        || capture.deferred
        || capture.printable.is_some()
        || capture.reads.is_empty()
        || capture.reads.iter().any(|r| r.start.instance != 0)
        || !projection.compatible_with(capture.ty)
        || count != 1
    {
        return None;
    }
    Some(AllocationProposal {
        captured,
        proof: proof.clone(),
        reads: capture.reads.iter().map(|r| r.oxc_source_span()).collect(),
    })
}

type AllocationTypes =
    HashMap<(InstanceSpan, InstancePosition), crate::check::type_projection::PrintableType>;

fn capture_symbols(
    scoping: &Scoping,
    wanted: &HashSet<InstancePosition>,
) -> HashMap<InstancePosition, Option<SymbolId>> {
    let mut symbols = HashMap::default();
    for symbol in scoping.symbol_ids() {
        let position = InstancePosition::from_oxc(scoping.symbol_span(symbol).start);
        if wanted.contains(&position) {
            symbols
                .entry(position)
                .and_modify(|known| *known = None)
                .or_insert(Some(symbol));
        }
    }
    symbols
}

/// Reuse the retained declaration/initializer census before an exact direct
/// source domain participates in any selected directional entry. If a pass changed
/// that authored identity, fall back to the previous unprojected reader.
pub(super) fn retain_direct_entries<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    facts: &mut HashMap<InstanceSpan, LocalFunction>,
) {
    use crate::check::type_projection::PrintableType;
    let wanted: HashSet<_> = facts
        .values()
        .flat_map(|f| &f.captures)
        .filter(|capture| matches!(capture.printable, Some(PrintableType::DirectEntry(_))))
        .map(|capture| capture.declaration)
        .collect();
    if wanted.is_empty() {
        return;
    }
    let symbols = capture_symbols(scoping, &wanted);
    let mut inventory = Inventory::new(allocator, program, scoping, checked);
    for capture in facts.values().flat_map(|f| &f.captures) {
        let Some(PrintableType::DirectEntry(proof)) = &capture.printable else {
            continue;
        };
        let Some(Some(symbol)) = symbols.get(&capture.declaration) else {
            continue;
        };
        if capture.declaration != proof.declaration() {
            inventory.repeated_declarations.insert(*symbol);
            continue;
        }
        if let Some(aliases) = proof.aliases() {
            inventory.aliases.register(aliases);
        }
        let expected = (
            proof.declaration(),
            Some(proof.annotation()),
            Some(proof.initializer()),
        );
        if inventory
            .declarations
            .insert(*symbol, expected)
            .is_some_and(|old| old != expected)
        {
            inventory.repeated_declarations.insert(*symbol);
        }
    }
    inventory.visit_program(program);
    for capture in facts.values_mut().flat_map(|f| &mut f.captures) {
        if let Some(PrintableType::DirectEntry(proof)) = &capture.printable
            && (!proof
                .aliases()
                .is_none_or(|aliases| inventory.aliases.authenticates(aliases))
                || !symbols.get(&capture.declaration).is_some_and(|symbol| {
                    symbol.is_some_and(|symbol| {
                        inventory.retained_declarations.contains(&symbol)
                            && !inventory.repeated_declarations.contains(&symbol)
                    })
                }))
        {
            capture.printable = None;
        }
    }
}

/// Held closures snapshot their immutable capture at the actual allocation, not
/// at a later call. The same retained guard/declaration census used by direct
/// lifts checks that allocation and the exact lexical captured reads.
pub(in crate::tsnormalize) fn allocations<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> AllocationTypes {
    let facts = &checked.function_tags;
    if facts.closure_capture_projections.is_empty()
        && facts.returned_parameters.is_empty()
        && facts.initialized_capture_projections.is_empty()
    {
        return HashMap::default();
    }
    let wanted: HashSet<_> = facts
        .closure_capture_projections
        .values()
        .flatten()
        .map(|p| p.declaration)
        .chain(
            facts
                .returned_parameters
                .values()
                .flatten()
                .map(|p| p.declaration),
        )
        .chain(
            facts
                .initialized_capture_projections
                .values()
                .flatten()
                .map(|p| p.declaration),
        )
        .collect();
    let symbols = capture_symbols(scoping, &wanted);
    let mut inventory = Inventory::new(allocator, program, scoping, checked);
    for (&site, receipts) in &facts.closure_capture_projections {
        let Some(function) = facts.closure_functions.get(&site) else {
            continue;
        };
        for proof in receipts {
            if receipts
                .iter()
                .filter(|other| other.declaration == proof.declaration)
                .count()
                != 1
            {
                continue;
            }
            let Some(Some(captured)) = symbols.get(&proof.declaration) else {
                continue;
            };
            let mut captures = function
                .captures
                .iter()
                .filter(|capture| capture.declaration == proof.declaration);
            let Some(capture) = captures.next() else {
                continue;
            };
            if captures.next().is_some()
                || !proof.calls.is_empty()
                || !capture.followed(site.start, &checked.captured_narrowed_reads)
                || !proof.projection.compatible_with(capture.ty)
                || capture.reads.iter().any(|r| r.start.instance != 0)
            {
                continue;
            }
            let proposal = AllocationProposal {
                captured: *captured,
                proof: proof.clone(),
                reads: capture
                    .reads
                    .iter()
                    .map(|r| SourceSpan {
                        start: r.start.offset,
                        end: r.end,
                    })
                    .collect(),
            };
            inventory.register(guard_for(proof, *captured), proof);
            inventory
                .allocation_targets
                .entry(site)
                .or_default()
                .push(proposal);
        }
    }
    inventory.register_returns(checked, &symbols);
    inventory.register_initialized(checked, &symbols);
    if inventory.allocation_targets.is_empty()
        && inventory.returns.is_empty()
        && inventory.initialized.is_empty()
    {
        return HashMap::default();
    }
    inventory.visit_program(program);
    let mut result = inventory.return_types();
    result.extend(inventory.initialized_types());
    for (&site, proposals) in &inventory.allocation_targets {
        for proposal in proposals {
            let guard = guard_for(&proposal.proof, proposal.captured);
            if inventory.retains_entry(guard)
                && inventory.aliases.authenticates(&proposal.proof.aliases)
                && inventory.allocations.contains(&(guard, site))
                && !inventory.repeated_allocation_sites.contains(&site)
            {
                result.insert(
                    (site, proposal.proof.declaration),
                    proposal.proof.projection.clone(),
                );
            }
        }
    }
    result
}

/// A narrowed type is published only if every function in the final capture
/// plan which transports the same binding has an agreeing retained proof.
pub(super) fn promote(
    plan: &mut [(SymbolId, Captures)],
    finder: &Finder<'_, '_>,
    program: &Program<'_>,
    routes: &HashMap<SymbolId, lift_plan::ProjectionRoute>,
    components: &ProjectionComponents,
) -> HashSet<(SymbolId, InstancePosition)> {
    let facts = &finder.checked.function_tags.narrowed_capture_projections;
    if facts.is_empty() {
        return HashSet::default();
    }
    let direct = finder
        .candidates
        .iter()
        .filter_map(|candidate| Some((candidate.symbol, finder.facts.get(&candidate.key)?)))
        .collect::<HashMap<_, _>>();
    let transported: HashSet<_> = plan
        .iter()
        .flat_map(|(function, captures)| {
            captures
                .iter()
                .map(|(_, capture)| (*function, capture.declaration))
        })
        .collect();
    let mut available =
        HashMap::<(SymbolId, InstancePosition), std::vec::Vec<ReaderReceipt<'_>>>::default();
    for candidate in &finder.candidates {
        let Some(receipts) = facts.get(&candidate.key) else {
            continue;
        };
        if candidate.key.start.instance != 0 {
            continue;
        }
        for proof in receipts {
            let functions = if proof.home_calls.is_some() {
                let Some(route) = routes.get(&candidate.symbol) else {
                    continue;
                };
                route.functions.as_slice()
            } else {
                std::slice::from_ref(&candidate.symbol)
            };
            // Every actual route receiver must carry the same declaration.
            let slot = (candidate.symbol, proof.declaration);
            let component = components.slots.get(&slot);
            let guarded = components.guarded.contains(&slot);
            if functions.iter().any(|&function| {
                !transported.contains(&(function, proof.declaration))
                    || !direct.contains_key(&function)
                    || (!guarded
                        && components.slots.get(&(function, proof.declaration)) != component)
            }) {
                continue;
            }
            for &function in functions.iter().filter(|&&function| {
                components.slots.get(&(function, proof.declaration)) == component
            }) {
                available
                    .entry((function, proof.declaration))
                    .or_default()
                    .push(ReaderReceipt {
                        origin: candidate.symbol,
                        proof,
                    });
            }
        }
    }
    let mut totals = HashMap::<(InstancePosition, Option<SymbolId>), usize>::default();
    let mut proposals =
        HashMap::<(InstancePosition, Option<SymbolId>), std::vec::Vec<Proposal>>::default();
    for (lift, (function, captures)) in plan.iter().enumerate() {
        for (capture, (_, fact)) in captures.iter().enumerate() {
            let group = (
                fact.declaration,
                components
                    .slots
                    .get(&(*function, fact.declaration))
                    .copied(),
            );
            *totals.entry(group).or_default() += 1;
            if fact.printable.is_some()
                || fact.cell
                || fact.deferred
                || fact.declaration.instance != 0
            {
                continue;
            }
            let Some((captured, _)) = finder.bindings.get(&fact.declaration.oxc_offset()) else {
                continue;
            };
            let Some(receipts) = available.remove(&(*function, fact.declaration)) else {
                continue;
            };
            let Some(first) = receipts.first() else {
                continue;
            };
            let projection = &first.proof.projection;
            let mut origins = HashSet::default();
            if !projection.compatible_with(fact.ty)
                || !receipts.iter().all(|receipt| {
                    origins.insert(receipt.origin) && receipt.proof.projection == *projection
                })
            {
                continue;
            }
            // Transporting another reader's value does not establish the
            // helper's own independent read type. Require its separate actual
            // checker receipt and intersect it with every routed reader.
            let Some(local) = direct.get(function) else {
                continue;
            };
            if local
                .captures
                .iter()
                .any(|capture| capture.declaration == fact.declaration)
                && !origins.contains(function)
            {
                continue;
            }
            proposals.entry(group).or_default().push(Proposal {
                lift,
                capture,
                function: *function,
                captured: *captured,
                receipts,
            });
        }
    }
    proposals.retain(|declaration, group| {
        group.len() == totals[declaration]
            && group
                .iter()
                .all(|p| p.projection() == group[0].projection())
    });
    if proposals.is_empty() {
        return HashSet::default();
    }
    let inventory = Inventory::of(program, finder, proposals.values().flatten());
    let mut promoted = HashSet::default();
    for group in proposals.into_values() {
        if inventory.authenticates_group(&group, finder, routes) {
            for p in group {
                let capture = &mut plan[p.lift].1[p.capture].1;
                capture.printable = Some(p.projection().clone());
                promoted.insert((p.function, capture.declaration));
            }
        }
    }
    promoted
}

struct Inventory<'s, 'a> {
    allocator: &'a Allocator,
    source: &'a str,
    scoping: &'s Scoping,
    checked: &'s CheckedSource,
    aliases: super::super::retained_source::ScalarAliasInventory,
    branches: HashMap<Branch, std::vec::Vec<SymbolId>>,
    guard_reads: HashMap<Guard, std::vec::Vec<(SourceSpan, InstancePosition)>>,
    declarations: HashMap<SymbolId, (InstancePosition, Option<SourceSpan>, Option<SourceSpan>)>,
    candidates: HashSet<SymbolId>,
    active: std::vec::Vec<Guard>,
    scopes: std::vec::Vec<Option<ScopeId>>,
    guards: HashSet<Guard>,
    repeated_guards: HashSet<Guard>,
    retained_declarations: HashSet<SymbolId>,
    repeated_declarations: HashSet<SymbolId>,
    bindings: HashSet<(Guard, SymbolId)>,
    repeated_bindings: HashSet<(Guard, SymbolId)>,
    calls: HashSet<(Guard, ReferenceId)>,
    guard_execution: HashMap<Guard, ScopeId>,
    returns: HashMap<InstanceSpan, std::vec::Vec<AllocationProposal<ReturnedParameter>>>,
    return_sites: HashSet<(InstanceSpan, SymbolId)>,
    initialized: HashMap<InstanceSpan, std::vec::Vec<AllocationProposal<InitializedCapture>>>,
    initialized_sites: HashSet<(InstanceSpan, SymbolId)>,
    parameters: HashMap<SymbolId, Option<SourceSpan>>,
    allocation_targets: HashMap<InstanceSpan, std::vec::Vec<AllocationProposal>>,
    allocations: HashSet<(Guard, InstanceSpan)>,
    observed_allocation_sites: HashSet<InstanceSpan>,
    repeated_allocation_sites: HashSet<InstanceSpan>,
}

impl<'s, 'a> Inventory<'s, 'a> {
    fn new(
        allocator: &'a Allocator,
        program: &Program<'a>,
        scoping: &'s Scoping,
        checked: &'s CheckedSource,
    ) -> Self {
        Self {
            allocator,
            source: program.source_text,
            scoping,
            checked,
            aliases: Default::default(),
            branches: HashMap::default(),
            guard_reads: HashMap::default(),
            declarations: HashMap::default(),
            candidates: HashSet::default(),
            active: std::vec::Vec::new(),
            scopes: std::vec::Vec::new(),
            guards: HashSet::default(),
            repeated_guards: HashSet::default(),
            retained_declarations: HashSet::default(),
            repeated_declarations: HashSet::default(),
            bindings: HashSet::default(),
            repeated_bindings: HashSet::default(),
            calls: HashSet::default(),
            guard_execution: HashMap::default(),
            returns: HashMap::default(),
            return_sites: HashSet::default(),
            initialized: HashMap::default(),
            initialized_sites: HashSet::default(),
            parameters: HashMap::default(),
            allocation_targets: HashMap::default(),
            allocations: HashSet::default(),
            observed_allocation_sites: HashSet::default(),
            repeated_allocation_sites: HashSet::default(),
        }
    }

    fn register_returns(
        &mut self,
        checked: &CheckedSource,
        symbols: &HashMap<InstancePosition, Option<SymbolId>>,
    ) {
        let facts = &checked.function_tags;
        for (&site, proofs) in &facts.returned_parameters {
            let Some(function) = facts.closure_functions.get(&site) else {
                continue;
            };
            for proof in proofs {
                let Some(&Some(captured)) = symbols.get(&proof.declaration) else {
                    continue;
                };
                let Some(proposal) = plain_allocation_proposal(
                    function,
                    captured,
                    proof.declaration,
                    &proof.projection,
                    proof,
                    proofs
                        .iter()
                        .filter(|p| p.declaration == proof.declaration)
                        .count(),
                ) else {
                    continue;
                };
                self.returns.entry(site).or_default().push(proposal);
                self.declarations.entry(captured).or_insert((
                    proof.declaration,
                    Some(proof.annotation),
                    None,
                ));
            }
        }
    }

    /// The actual holder must follow its initialized immutable source.
    /// Delayed materialization also satisfies this same declaration and
    /// lexical-read census; source offsets alone do not prove readiness.
    fn register_initialized(
        &mut self,
        checked: &CheckedSource,
        symbols: &HashMap<InstancePosition, Option<SymbolId>>,
    ) {
        let facts = &checked.function_tags;
        for (&site, proofs) in &facts.initialized_capture_projections {
            let Some(function) = facts.closure_functions.get(&site) else {
                continue;
            };
            for proof in proofs {
                let Some(&Some(captured)) = symbols.get(&proof.declaration) else {
                    continue;
                };
                let Some(proposal) = plain_allocation_proposal(
                    function,
                    captured,
                    proof.declaration,
                    &proof.projection,
                    proof,
                    proofs
                        .iter()
                        .filter(|p| p.declaration == proof.declaration)
                        .count(),
                ) else {
                    continue;
                };
                if let crate::check::type_projection::PrintableType::DirectEntry(entry) =
                    &proof.projection
                    && let Some(aliases) = entry.aliases()
                {
                    self.aliases.register(aliases);
                }
                self.initialized.entry(site).or_default().push(proposal);
                let declaration = (proof.declaration, proof.annotation, Some(proof.initializer));
                if self
                    .declarations
                    .insert(captured, declaration)
                    .is_some_and(|prior| prior != declaration)
                {
                    self.repeated_declarations.insert(captured);
                }
            }
        }
    }

    fn initialized_types(&self) -> AllocationTypes {
        let mut result = HashMap::default();
        for (&site, targets) in &self.initialized {
            for target in targets {
                if self.initialized_sites.contains(&(site, target.captured))
                    && !self.repeated_allocation_sites.contains(&site)
                    && self.retained_declarations.contains(&target.captured)
                    && !self.repeated_declarations.contains(&target.captured)
                    && match &target.proof.projection {
                        crate::check::type_projection::PrintableType::DirectEntry(entry) => entry
                            .aliases()
                            .is_none_or(|aliases| self.aliases.authenticates(aliases)),
                        _ => true,
                    }
                {
                    result.insert(
                        (site, target.proof.declaration),
                        target.proof.projection.clone(),
                    );
                }
            }
        }
        result
    }

    fn return_types(&self) -> AllocationTypes {
        let mut result = HashMap::default();
        for (&site, proposals) in &self.returns {
            for target in proposals {
                if self.observed_allocation_sites.contains(&site)
                    && !self.repeated_allocation_sites.contains(&site)
                    && self.return_sites.contains(&(site, target.captured))
                    && self.parameters.get(&target.captured) == Some(&Some(target.proof.annotation))
                {
                    result.insert(
                        (site, target.proof.declaration),
                        target.proof.projection.clone(),
                    );
                }
            }
        }
        result
    }

    fn register(&mut self, guard: Guard, proof: &NarrowedCapture) {
        self.aliases.register(&proof.aliases);
        let symbols = self.branches.entry(guard.branch).or_default();
        if !symbols.contains(&guard.captured) {
            symbols.push(guard.captured);
        }
        if self
            .guard_reads
            .insert(guard, proof.guard_reads.clone())
            .is_some_and(|prior| prior != proof.guard_reads)
        {
            self.repeated_guards.insert(guard);
        }
        let declaration = (proof.declaration, Some(proof.annotation), proof.initializer);
        if self
            .declarations
            .insert(guard.captured, declaration)
            .is_some_and(|prior| prior != declaration)
        {
            self.repeated_declarations.insert(guard.captured);
        }
    }

    fn of<'p, 'r: 'p>(
        program: &Program<'a>,
        finder: &'s Finder<'_, 'a>,
        proposals: impl Iterator<Item = &'p Proposal<'r>>,
    ) -> Self {
        let mut this = Self::new(finder.allocator, program, finder.scoping, finder.checked);
        let mut registered = HashSet::default();
        for proposal in proposals {
            this.candidates.insert(proposal.function);
            for receipt in &proposal.receipts {
                // An origin may be transported by many helpers. The same
                // checked guard/declaration receipt is registered only once.
                if registered.insert((receipt.origin, receipt.proof.declaration, proposal.captured))
                {
                    this.register(guard_for(receipt.proof, proposal.captured), receipt.proof);
                }
                this.candidates.insert(receipt.origin);
            }
        }
        this.visit_program(program);
        this
    }

    fn retains_entry(&self, guard: Guard) -> bool {
        self.guards.contains(&guard)
            && !self.repeated_guards.contains(&guard)
            && self.retained_declarations.contains(&guard.captured)
            && !self.repeated_declarations.contains(&guard.captured)
    }

    fn authenticates_group(
        &self,
        group: &[Proposal<'_>],
        finder: &Finder<'_, '_>,
        routes: &HashMap<SymbolId, lift_plan::ProjectionRoute>,
    ) -> bool {
        let mut authenticated = HashSet::default();
        for proposal in group {
            for receipt in &proposal.receipts {
                let guard = guard_for(receipt.proof, proposal.captured);
                if !self.retains_entry(guard)
                    || !self.aliases.authenticates(&receipt.proof.aliases)
                    || !self.bindings.contains(&(guard, proposal.function))
                    || self.repeated_bindings.contains(&(guard, proposal.function))
                    || (authenticated.insert(receipt.origin)
                        && !self.authenticates_reader(*receipt, guard, finder, routes))
                {
                    return false;
                }
            }
        }
        true
    }

    fn authenticates_reader(
        &self,
        receipt: ReaderReceipt<'_>,
        guard: Guard,
        finder: &Finder<'_, '_>,
        routes: &HashMap<SymbolId, lift_plan::ProjectionRoute>,
    ) -> bool {
        let Some(sites) = finder.sites.get(&receipt.origin) else {
            return false;
        };
        let execution = execution_scope(self.scoping, self.scoping.symbol_scope_id(receipt.origin));
        let mut actual = std::vec::Vec::new();
        for site in sites {
            let Some(reference) = site.reference else {
                return false;
            };
            if (receipt.proof.home_calls.is_none() && site.execution != Some(execution))
                || !self.calls.contains(&(guard, reference))
            {
                return false;
            }
            actual.push(source_span(site.callee));
        }
        actual.sort_by_key(|site| (site.start, site.end));
        if actual != receipt.proof.calls {
            return false;
        }
        let Some(approved) = &receipt.proof.home_calls else {
            return true;
        };
        let Some(route) = routes.get(&receipt.origin) else {
            return false;
        };
        route.anchors.iter().all(|anchor| {
            anchor.execution == Some(execution)
                && anchor
                    .reference
                    .is_some_and(|reference| self.calls.contains(&(guard, reference)))
                && approved.contains(&source_span(anchor.callee))
        })
    }

    fn authenticates_allocation(
        &self,
        expression: &Expression<'a>,
        guard: Guard,
        target: &AllocationProposal,
    ) -> bool {
        let Some(scope) = self.scopes.last().copied().flatten() else {
            return false;
        };
        if !self.active.contains(&guard)
            || self.guard_execution.get(&guard) != Some(&execution_scope(self.scoping, scope))
        {
            return false;
        }
        self.same_reads(expression, scope, target.captured, &target.reads)
    }

    fn same_reads(
        &self,
        expression: &Expression<'a>,
        scope: ScopeId,
        captured: SymbolId,
        expected: &HashSet<SourceSpan>,
    ) -> bool {
        if self
            .scoping
            .find_binding(scope, self.scoping.symbol_name(captured).into())
            != Some(captured)
        {
            return false;
        }
        let mut reads = AllocationReads {
            scoping: self.scoping,
            captured,
            expected,
            seen: HashSet::default(),
            valid: true,
            scopes: vec![Some(scope)],
        };
        reads.visit_expression(expression);
        reads.valid && reads.seen == *reads.expected
    }

    fn same_condition(&self, expression: &Expression<'a>, guard: Guard) -> bool {
        if !super::super::retained_source::expression_matches(
            self.allocator,
            self.source,
            guard.branch.guard,
            expression,
        ) {
            return false;
        }
        let mut reads = ConditionReads {
            scoping: self.scoping,
            captured: guard.captured,
            expected: &self.guard_reads[&guard],
            count: 0,
            valid: true,
            scopes: vec![self.scopes.last().copied().flatten()],
        };
        reads.visit_expression(expression);
        reads.valid
            && reads.count != 0
            && (reads.expected.is_empty() || reads.count == reads.expected.len())
    }

    fn record_candidate_binding(&mut self, symbol: SymbolId) {
        for guard in &self.active {
            if !self.bindings.insert((*guard, symbol)) {
                self.repeated_bindings.insert((*guard, symbol));
            }
        }
    }

    fn exact_declaration(&self, symbol: SymbolId, node: NodeId) -> bool {
        if symbol.index() >= self.scoping.symbols_len()
            || node == NodeId::DUMMY
            || self.scopes.last().copied().flatten() != Some(self.scoping.symbol_scope_id(symbol))
        {
            return false;
        }
        let mut declarations = self.scoping.symbol_declarations(symbol);
        declarations.next() == Some(node) && declarations.next().is_none()
    }

    fn same_annotation(&self, annotation: &TSType<'a>, span: SourceSpan) -> bool {
        self.aliases.annotation_matches(
            self.allocator,
            self.source,
            span,
            annotation,
            self.scoping,
            self.checked,
        )
    }

    fn branch(&mut self, test: &Expression<'a>, body: &Statement<'a>, truth: bool) {
        let key = Branch {
            guard: source_span(test.span()),
            body: source_span(body.span()),
            truth,
        };
        let symbols = self.branches.get(&key).cloned().unwrap_or_default();
        let before = self.active.len();
        for captured in symbols {
            let guard = Guard {
                branch: key,
                captured,
            };
            if self.same_condition(test, guard) {
                if !self.guards.insert(guard) {
                    self.repeated_guards.insert(guard);
                }
                if let Some(scope) = self.scopes.last().copied().flatten() {
                    self.guard_execution
                        .insert(guard, execution_scope(self.scoping, scope));
                }
                self.active.push(guard);
            }
        }
        self.visit_statement(body);
        self.active.truncate(before);
    }
}

impl<'a> Visit<'a> for Inventory<'_, 'a> {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        self.aliases
            .reference(identifier, self.scoping, self.checked);
    }

    fn visit_ts_type_reference(&mut self, reference: &TSTypeReference<'a>) {
        self.aliases.application(
            reference,
            self.allocator,
            self.source,
            self.scoping,
            self.checked,
        );
        walk::walk_ts_type_reference(self, reference);
    }
    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        self.aliases.query(query, self.scoping, self.checked);
        walk::walk_ts_type_query(self, query);
    }
    fn visit_ts_type_alias_declaration(&mut self, alias: &TSTypeAliasDeclaration<'a>) {
        self.aliases.declaration(
            alias,
            self.allocator,
            self.source,
            self.scoping,
            self.checked,
        );
        walk::walk_ts_type_alias_declaration(self, alias);
    }

    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_formal_parameter(&mut self, param: &FormalParameter<'a>) {
        if let BindingPattern::BindingIdentifier(name) = &param.pattern {
            self.aliases.value(
                DependencyValue {
                    name,
                    node: param.node_id.get(),
                    span: param.span,
                    annotation: param.type_annotation.as_deref(),
                    initializer: param.initializer.as_deref(),
                    immutable: !param.optional && param.initializer.is_none(),
                },
                self.allocator,
                self.source,
                self.scoping,
                self.checked,
            );
        }
        if let BindingPattern::BindingIdentifier(name) = &param.pattern
            && let Some(symbol) = name.symbol_id.get()
            && let Some(&(position, annotation, _)) = self.declarations.get(&symbol)
        {
            let retained = !param.optional
                && param.initializer.is_none()
                && self.exact_declaration(symbol, param.node_id.get())
                && !self.scoping.symbol_is_mutated(symbol)
                && InstancePosition::from_oxc(name.span.start) == position
                && annotation.is_some_and(|span| {
                    param
                        .type_annotation
                        .as_ref()
                        .is_some_and(|a| self.same_annotation(&a.type_annotation, span))
                });
            self.parameters
                .entry(symbol)
                .and_modify(|known| *known = None)
                .or_insert(annotation.filter(|_| retained));
        }
        walk::walk_formal_parameter(self, param);
    }

    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        if let Some(expression) = &statement.argument
            && matches!(
                expression,
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
            )
            && let Some(scope) = self.scopes.last().copied().flatten()
            && super::super::retained_source::expression_matches(
                self.allocator,
                self.source,
                source_span(expression.span()),
                expression,
            )
            && let Some(site) = InstanceSpan::from_oxc(expression.span())
            && let Some(targets) = self.returns.get(&site)
        {
            for target in targets {
                if execution_scope(self.scoping, scope)
                    == self.scoping.symbol_scope_id(target.captured)
                    && self.same_reads(expression, scope, target.captured, &target.reads)
                {
                    self.return_sites.insert((site, target.captured));
                }
            }
        }
        walk::walk_return_statement(self, statement);
    }

    fn visit_if_statement(&mut self, statement: &IfStatement<'a>) {
        self.visit_expression(&statement.test);
        self.branch(&statement.test, &statement.consequent, true);
        if let Some(alternate) = &statement.alternate {
            self.branch(&statement.test, alternate, false);
        }
    }

    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        for declarator in &declaration.declarations {
            let BindingPattern::BindingIdentifier(name) = &declarator.id else {
                continue;
            };
            self.aliases.value(
                DependencyValue {
                    name,
                    node: declarator.node_id.get(),
                    span: declarator.span,
                    annotation: declarator.type_annotation.as_deref(),
                    initializer: declarator.init.as_ref(),
                    immutable: declaration.kind == VariableDeclarationKind::Const,
                },
                self.allocator,
                self.source,
                self.scoping,
                self.checked,
            );
            let Some(symbol) = name.symbol_id.get() else {
                continue;
            };
            let Some(&(position, span, initializer)) = self.declarations.get(&symbol) else {
                continue;
            };
            if declaration.kind != VariableDeclarationKind::Const
                || !declarator.init.as_ref().is_some_and(|init| {
                    initializer.is_none_or(|site| {
                        source_span(init.span()) == site
                            && super::super::retained_source::expression_matches(
                                self.allocator,
                                self.source,
                                site,
                                init,
                            )
                    })
                })
                || !self.exact_declaration(symbol, declarator.node_id.get())
                || self.scoping.symbol_is_mutated(symbol)
                || InstancePosition::from_oxc(name.span.start) != position
                || !match (declarator.type_annotation.as_ref(), span) {
                    (Some(a), Some(span)) => self.same_annotation(&a.type_annotation, span),
                    (None, None) => true,
                    _ => false,
                }
            {
                self.repeated_declarations.insert(symbol);
                continue;
            }
            if !self.retained_declarations.insert(symbol) {
                self.repeated_declarations.insert(symbol);
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        // The AST visitor enters the function execution scope before visiting its
        // identifier. A declaration's binding belongs to the actual outer home.
        if let Some(symbol) = function
            .id
            .as_ref()
            .and_then(|id| id.symbol_id.get())
            .filter(|symbol| self.candidates.contains(symbol))
            && let Some(scope) = self.scopes.last().copied().flatten()
            && LexicalDeclaration::of_function_in_scope(function, scope, self.scoping).is_some()
        {
            self.record_candidate_binding(symbol);
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        self.aliases.binding(identifier, self.scoping);
        if let Some(symbol) = identifier
            .symbol_id
            .get()
            .filter(|symbol| self.candidates.contains(symbol))
            && symbol.index() < self.scoping.symbols_len()
            && self.scopes.last().copied().flatten() == Some(self.scoping.symbol_scope_id(symbol))
        {
            self.record_candidate_binding(symbol);
        }
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if matches!(
            expression,
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
        ) && let Some(site) = InstanceSpan::from_oxc(expression.span())
        {
            if (self.returns.contains_key(&site)
                || self.allocation_targets.contains_key(&site)
                || self.initialized.contains_key(&site))
                && !self.observed_allocation_sites.insert(site)
            {
                self.repeated_allocation_sites.insert(site);
            }
            if let Some(targets) = self.initialized.get(&site)
                && let Some(scope) = self.scopes.last().copied().flatten()
            {
                for target in targets {
                    if self.retained_declarations.contains(&target.captured)
                        && execution_scope(self.scoping, scope)
                            == execution_scope(
                                self.scoping,
                                self.scoping.symbol_scope_id(target.captured),
                            )
                        && self.same_reads(expression, scope, target.captured, &target.reads)
                    {
                        self.initialized_sites.insert((site, target.captured));
                    }
                }
            }
            if let Some(targets) = self.allocation_targets.get(&site).cloned() {
                for target in targets {
                    let guard = guard_for(&target.proof, target.captured);
                    if self.authenticates_allocation(expression, guard, &target) {
                        self.allocations.insert((guard, site));
                    }
                }
            }
        }
        walk::walk_expression(self, expression);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !call.optional
            && let Expression::Identifier(callee) = &call.callee
            && let Some(reference) = callee.reference_id.get()
            && let Some(scope) = self.scopes.last().copied().flatten()
            && resolved_read(callee, reference, scope, self.scoping).is_some()
        {
            self.calls
                .extend(self.active.iter().map(|guard| (*guard, reference)));
        }
        walk::walk_call_expression(self, call);
    }
}

struct ConditionReads<'s> {
    scoping: &'s Scoping,
    captured: SymbolId,
    expected: &'s [(SourceSpan, InstancePosition)],
    count: usize,
    valid: bool,
    scopes: std::vec::Vec<Option<ScopeId>>,
}
impl<'a> Visit<'a> for ConditionReads<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        self.count += 1;
        let read = identifier
            .reference_id
            .get()
            .zip(self.scopes.last().copied().flatten())
            .and_then(|(reference, scope)| {
                resolved_read(identifier, reference, scope, self.scoping)
            });
        self.valid &= read.is_some_and(|read| {
            if self.expected.is_empty() {
                return read.symbol == self.captured;
            }
            let Some(&(site, declaration)) = self.expected.get(self.count - 1) else {
                return false;
            };
            let position =
                |symbol| InstancePosition::from_oxc(self.scoping.symbol_span(symbol).start);
            source_span(identifier.span) == site
                && if declaration == position(self.captured) {
                    read.symbol == self.captured
                } else {
                    position(read.symbol) == declaration
                        && self.scoping.symbol_flags(read.symbol).is_const_variable()
                        && !self.scoping.symbol_is_mutated(read.symbol)
                }
        });
    }
}

struct AllocationReads<'s> {
    scoping: &'s Scoping,
    captured: SymbolId,
    expected: &'s HashSet<SourceSpan>,
    seen: HashSet<SourceSpan>,
    valid: bool,
    scopes: std::vec::Vec<Option<ScopeId>>,
}

impl<'a> Visit<'a> for AllocationReads<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let site = source_span(identifier.span);
        let read = identifier
            .reference_id
            .get()
            .zip(self.scopes.last().copied().flatten())
            .and_then(|(reference, scope)| {
                resolved_read(identifier, reference, scope, self.scoping)
            });
        let captured = read.is_some_and(|read| read.symbol == self.captured);
        if self.expected.contains(&site) {
            self.valid &= captured && self.seen.insert(site);
        } else if captured
            || identifier.reference_id.get().is_some_and(|id| {
                id.index() < self.scoping.references_len()
                    && self.scoping.get_reference(id).symbol_id() == Some(self.captured)
            })
        {
            self.valid = false;
        }
    }
}

fn source_span(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}
