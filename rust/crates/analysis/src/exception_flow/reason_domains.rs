//! Actual rejection payload domains and their owned lexical carriers. The same escaping-exception equations and
//! anchored Promise-cell producers used by Error member admission answer which kinds can reach
//! a writable lexical reason. A source annotation or a possible thenable is not a receipt.
use super::{
    Analysis, Raises, cell_read,
    cells::{Cells, RejectionRoot},
    lifted_error_members::Errors,
};
use crate::hir::{
    self, flow,
    visit::{self},
    *,
};

mod computed;
use computed::Computed;
use typeudon_hir_passes::lift_promise_handlers::{read_only_rejection_claim, started_settlement};

fn started(program: &Program, value: &Expr) -> Option<ValueType> {
    started_settlement(value, |id| {
        let function = program.functions.get(&id)?;
        function.is_async.then_some(function.return_kind)
    })
    .filter(|ty| Kinds::from_type(*ty).is_some_and(|k| k.0 != 0))
}

/// Actual normal primitive results at checked call sites. A producer's
/// synchronous returns and its closed entrances are independent premises:
/// even a constant branch cannot establish a dispatch or a caller.
pub fn direct_primitive_results(index: &flow::Index<'_>) -> HashMap<ExprId, ValueType> {
    let program = index.program();
    let computed = Computed::new(program);
    let mut results = HashMap::default();
    for (id, calls) in hir::call_graph::fixed_parameter_body_entries(index) {
        let ReturnKind::Value(ty) = program.functions[&id].return_kind else {
            continue;
        };
        if ty.payload != Some(PayloadKind::Unknown) {
            continue;
        }
        // All checked sites select the same body. Computed joins every
        // entrance and store, and excludes async and dispatched returns.
        if let Some((call, _)) = calls.first()
            && let Some(result) = computed.result(call)
        {
            results.extend(calls.into_iter().map(|(site, _)| (site.id, result)));
        }
    }
    results
}

pub(super) trait ReasonFilter {
    fn admits(
        &self,
        value: &Expr,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool;
}

impl ReasonFilter for Errors<'_> {
    fn admits(
        &self,
        value: &Expr,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        Errors::admits(self, value, cells, raises)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Kinds(u8);
impl Kinds {
    const NUMBER: Self = Self(1);
    const STRING: Self = Self(2);
    const BOOLEAN: Self = Self(4);
    const NULL: Self = Self(8);
    const UNDEFINED: Self = Self(16);
    const ALL: Self = Self(31);
    const ERROR: Self = Self(32);
    const PLAIN: Self = Self(64);
    const PACKET: Self = Self(127);
    const EACH: [Self; 5] = [
        Self::NUMBER,
        Self::STRING,
        Self::BOOLEAN,
        Self::NULL,
        Self::UNDEFINED,
    ];
    fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
    fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
    fn scalar(kind: ScalarKind) -> Option<Self> {
        Some(match kind {
            ScalarKind::Number => Self::NUMBER,
            ScalarKind::String => Self::STRING,
            ScalarKind::Boolean => Self::BOOLEAN,
            _ => return None,
        })
    }
    fn from_type(ty: ValueType) -> Option<Self> {
        let mut result = Self::default();
        match ty.payload {
            None => {}
            Some(PayloadKind::Scalar(kind)) => result = Self::scalar(kind)?,
            Some(PayloadKind::Mixed(kinds)) => {
                for kind in kinds.kinds() {
                    result = result.union(Self::scalar(kind)?);
                }
            }
            _ => return None,
        }
        if ty.null {
            result = result.union(Self::NULL);
        }
        if ty.undefined {
            result = result.union(Self::UNDEFINED);
        }
        Some(result)
    }
    fn carrier(self) -> Option<ValueType> {
        let choices = [
            (Self::NUMBER, ValueType::plain(ScalarKind::Number)),
            (Self::STRING, ValueType::plain(ScalarKind::String)),
            (Self::BOOLEAN, ValueType::plain(ScalarKind::Boolean)),
            (Self::NULL, ValueType::NULL),
            (Self::UNDEFINED, ValueType::UNDEFINED),
        ];
        let mut result: Option<ValueType> = None;
        for (kind, ty) in choices {
            if self.contains(kind) {
                result = Some(match result {
                    Some(previous) => previous.join(ty).ok()?,
                    None => ty,
                });
            }
        }
        result
    }
}

struct ReasonValues<'a, 'p> {
    computed: &'a Computed<'p>,
    allowed: Kinds,
    started: Option<ValueType>,
    program: &'a Program,
}
impl ReasonValues<'_, '_> {
    fn value(
        &self,
        value: &Expr,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
        seen: &mut HashSet<BindingId>,
    ) -> bool {
        if let Some(ty) = started(self.program, value) {
            return self.started == Some(ty);
        }
        match &value.kind {
            ExprKind::Literal(Literal::Unset(_)) => false,
            ExprKind::Literal(literal) => Kinds::from_type(literal.value_type())
                .is_some_and(|kind| self.allowed.contains(kind)),
            ExprKind::Conditional { yes, no, .. } => {
                self.value(yes, cells, raises, seen) && self.value(no, cells, raises, seen)
            }
            ExprKind::Logical { left, right, .. } => {
                self.value(left, cells, raises, seen) && self.value(right, cells, raises, seen)
            }
            ExprKind::Local(binding) => {
                if !seen.insert(*binding) {
                    return false;
                }
                let answer = if let Some(declaration) = self.computed.definition(*binding) {
                    self.value(&declaration.initializer, cells, raises, seen)
                } else {
                    self.computed
                        .result(value)
                        .and_then(Kinds::from_type)
                        .is_some_and(|kind| self.allowed.contains(kind))
                };
                seen.remove(binding);
                answer
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellReason),
                receiver: Some(cell),
                ..
            } => !cells.may_reject(cell, raises),
            ExprKind::New {
                target: NewTarget::Builtin(BuiltinKind::Error, _),
                ..
            } => self.allowed.contains(Kinds::ERROR),
            ExprKind::Record { shape, .. } => {
                self.allowed.contains(Kinds::PLAIN) && self.program.is_plain_object(*shape)
            }
            ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Template { .. }
            | ExprKind::Call { .. } => self
                .computed
                .result(value)
                .and_then(Kinds::from_type)
                .is_some_and(|kind| self.allowed.contains(kind)),
            ExprKind::Await(_)
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Array { .. }
            | ExprKind::PromiseThen { .. } => false,
        }
    }
}
impl ReasonFilter for ReasonValues<'_, '_> {
    fn admits(
        &self,
        value: &Expr,
        cells: &Cells,
        raises: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        self.value(value, cells, raises, &mut HashSet::default())
    }
}

/// The actual rejection roots of a cell. Immediate rejection payloads remain
/// tied to their real expression identity through the same closed source graph.
#[derive(Default)]
struct ReasonRoots {
    functions: Vec<FunctionId>,
    immediate: Vec<ExprId>,
}

fn rejection_roots(program: &Program, cells: &Cells, receiver: &Expr) -> Option<ReasonRoots> {
    if let Some((_, function, _, _)) = flow::direct_async_project_call(program, receiver) {
        return Some(ReasonRoots {
            functions: vec![function],
            immediate: Vec::new(),
        });
    }
    let cell = cell_read(receiver).unwrap_or(receiver);
    let mut functions = HashSet::default();
    let mut immediate = HashSet::default();
    cells
        .all_rejection_roots(cell, &mut |root| {
            match root {
                RejectionRoot::Function(function) => {
                    functions.insert(function);
                }
                RejectionRoot::Immediate(id) => {
                    immediate.insert(id);
                }
            }
            true
        })
        .then(|| {
            let mut functions: Vec<_> = functions.into_iter().collect();
            let mut immediate: Vec<_> = immediate.into_iter().collect();
            functions.sort();
            immediate.sort();
            ReasonRoots {
                functions,
                immediate,
            }
        })
}

/// Existing function-only consumers cannot infer an immediate payload.
fn producers(program: &Program, cells: &Cells, receiver: &Expr) -> Option<Vec<FunctionId>> {
    let roots = rejection_roots(program, cells, receiver)?;
    roots.immediate.is_empty().then_some(roots.functions)
}

fn packet_observation(host: &HostCall) -> bool {
    [
        HostCall::ReasonPacketIsError,
        HostCall::ReasonPacketIsPromise,
        HostCall::ReasonPacketValue(ValueType::builtin(BuiltinKind::Promise)),
        HostCall::ReasonPacketText,
        HostCall::ReasonPacketValue(ValueType::OPAQUE_NON_THENABLE),
    ]
    .contains(host)
}

enum ReasonSite<'p> {
    Handler(BindingId, &'p Expr),
    ReadOnly(BindingId, &'p Expr, Option<ValueType>),
    Projection(ExprId, Origin, RejectionEntry, Option<&'p Expr>, bool),
}
struct Requests<'p> {
    program: &'p Program,
    settlements: HashSet<ValueType>,
    sites: Vec<ReasonSite<'p>>,
    packets: HashSet<BindingId>,
    boxes: HashMap<BindingId, &'p Expr>,
    immediate: HashMap<ExprId, Option<&'p Expr>>,
    observations: Vec<(Origin, Option<BindingId>, HostCall)>,
    caught_object_reads: bool,
    claims: Option<&'p HashMap<BindingId, ValueType>>,
    deferred_projections: HashMap<BindingId, ExprId>,
    invalid_claim: bool,
}
impl<'p> Requests<'p> {
    fn child(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Stmt(stmt) => {
                match &stmt.kind {
                    StmtKind::Declare(declarations) => {
                        self.packets.extend(
                            declarations
                                .iter()
                                .filter(|declaration| {
                                    declaration.binding.declared
                                        == ValueType::builtin(BuiltinKind::ReasonPacket)
                                })
                                .map(|declaration| declaration.binding.id),
                        );
                        if let Some(claims) = self.claims {
                            for declaration in declarations {
                                let Some(&ty) = claims.get(&declaration.binding.id) else {
                                    continue;
                                };
                                let exact = declaration.binding.declared == ty;
                                if !exact
                                    || self
                                        .deferred_projections
                                        .insert(declaration.binding.id, declaration.initializer.id)
                                        .is_some()
                                {
                                    self.invalid_claim = true;
                                }
                            }
                        }
                    }
                    StmtKind::Block(_)
                    | StmtKind::Eval(_)
                    | StmtKind::Empty
                    | StmtKind::If { .. }
                    | StmtKind::While { .. }
                    | StmtKind::DoWhile { .. }
                    | StmtKind::For { .. }
                    | StmtKind::ForOf { .. }
                    | StmtKind::Switch { .. }
                    | StmtKind::Break
                    | StmtKind::Continue
                    | StmtKind::Return(_)
                    | StmtKind::Throw(_)
                    | StmtKind::Try { .. } => {}
                }
                visit::for_each_stmt_child(stmt, |child| self.child(child));
            }
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.child(child))
            }
            visit::Child::Expr(expr) => {
                if let Some(ty) = started(self.program, expr) {
                    self.settlements.insert(ty);
                }
                match &expr.kind {
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseReject),
                        arguments,
                        ..
                    } => {
                        self.immediate.insert(expr.id, arguments.first());
                    }
                    ExprKind::PromiseThen {
                        promise,
                        rejected: Some(handler),
                        ..
                    } => {
                        if let Some(parameter) = handler.parameters.first() {
                            if !hir::catch_mutations::rejection_parameter_requires_storage(handler)
                            {
                                if parameter.declared == ValueType::UNKNOWN {
                                    self.boxes.insert(parameter.id, promise);
                                }
                                if let Some((binding, claim)) = read_only_rejection_claim(handler) {
                                    self.sites
                                        .push(ReasonSite::ReadOnly(binding, promise, claim));
                                }
                            } else {
                                let body = &handler.body;
                                let dead = flow::dead_entry_domain(
                                    body.into(),
                                    parameter.id,
                                    |_| Some(()),
                                    |(), ()| Some(()),
                                );
                                if dead.is_none()
                                    && flow::live_entry_domain(
                                        body.into(),
                                        parameter.id,
                                        (),
                                        |_| Some(()),
                                        |(), ()| Some(()),
                                    )
                                    .is_some()
                                {
                                    self.sites.push(ReasonSite::Handler(parameter.id, promise));
                                }
                            }
                        }
                    }
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::ReasonPacketValue(ty)),
                        ..
                    } if matches!(ty.payload, Some(PayloadKind::Object(_))) => {
                        self.caught_object_reads = true;
                    }
                    ExprKind::Call {
                        target: CallTarget::Host(host),
                        receiver,
                        arguments,
                    } if packet_observation(host) => self.observations.push((
                        expr.origin,
                        receiver
                            .as_deref()
                            .filter(|_| arguments.is_empty())
                            .and_then(Expr::direct_local),
                        *host,
                    )),
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseCellStartedReasonPacket(settled)),
                        receiver,
                        arguments,
                    } => self.sites.push(ReasonSite::Projection(
                        expr.id,
                        expr.origin,
                        RejectionEntry::Started(*settled),
                        receiver.as_deref().filter(|_| arguments.is_empty()),
                        false,
                    )),
                    ExprKind::Call {
                        target:
                            CallTarget::Host(
                                host @ (HostCall::PromiseCellReasonValue(ty)
                                | HostCall::PromiseCellReasonPacket(ty)),
                            ),
                        receiver,
                        arguments,
                    } => {
                        self.sites.push(ReasonSite::Projection(
                            expr.id,
                            expr.origin,
                            RejectionEntry::Value(*ty),
                            receiver.as_deref().filter(|_| arguments.is_empty()),
                            *host == HostCall::PromiseCellReasonValue(*ty),
                        ));
                    }
                    ExprKind::Await(_)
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
                    | ExprKind::Assign { .. }
                    | ExprKind::Update { .. }
                    | ExprKind::Call { .. }
                    | ExprKind::New { .. }
                    | ExprKind::Get { .. }
                    | ExprKind::Index(_)
                    | ExprKind::Record { .. }
                    | ExprKind::Array { .. }
                    | ExprKind::Template { .. }
                    | ExprKind::PromiseThen { .. } => {}
                }
                visit::for_each_expr_child(expr, |child| self.child(child));
            }
        }
    }
    fn of(program: &'p Program, claims: Option<&'p HashMap<BindingId, ValueType>>) -> Self {
        let mut found = Self {
            program,
            settlements: HashSet::default(),
            sites: Vec::new(),
            packets: HashSet::default(),
            boxes: HashMap::default(),
            immediate: HashMap::default(),
            observations: Vec::new(),
            caught_object_reads: false,
            claims,
            deferred_projections: HashMap::default(),
            invalid_claim: false,
        };
        for value in
            visit::entry_initializers(program).filter_map(visit::EntryInitializer::expression)
        {
            found.child(visit::Child::Expr(value));
        }
        for function in program.functions.values() {
            for value in visit::function_initializers(function) {
                found.child(visit::Child::Expr(value));
            }
            for statement in &function.body.statements {
                found.child(visit::Child::Stmt(statement));
            }
        }
        found
    }
}
fn allowed_functions(
    program: &Program,
    effects: &Analysis,
    computed: &Computed<'_>,
    order: &[FunctionId],
    allowed: Kinds,
    started: Option<ValueType>,
) -> HashSet<FunctionId> {
    let filter = ReasonValues {
        computed,
        allowed,
        program,
        started,
    };
    let equations = Raises {
        program,
        effects,
        errors: Some(&filter),
    };
    let solution = flow::solve(&equations, order);
    order
        .iter()
        .copied()
        .filter(|function| solution.get(*function).is_some_and(|reach| !reach.raises))
        .collect()
}
fn covered(producers: &[FunctionId], allowed: &HashSet<FunctionId>) -> bool {
    !producers.is_empty() && producers.iter().all(|id| allowed.contains(id))
}
fn covered_roots(
    roots: &ReasonRoots,
    allowed: &HashSet<FunctionId>,
    immediate: &HashMap<ExprId, Option<&Expr>>,
    filter: &ReasonValues<'_, '_>,
    cells: &Cells,
) -> bool {
    !(roots.functions.is_empty() && roots.immediate.is_empty())
        && roots.functions.iter().all(|id| allowed.contains(id))
        && roots.immediate.iter().all(|id| {
            immediate
                .get(id)
                .and_then(|reason| *reason)
                .is_some_and(|reason| filter.admits(reason, cells, &mut |_| true))
        })
}

fn order_of<'a>(producers: impl Iterator<Item = &'a Vec<FunctionId>>) -> Vec<FunctionId> {
    let mut order: Vec<_> = producers.flat_map(|p| p.iter().copied()).collect();
    order.sort();
    order.dedup();
    order
}

/// Proposal prior to lifting: use only a closed actual cell producer and actual escaping reasons.
/// The finite exclusions use one shared solver per primitive kind, seeded only with the requested
/// producers. Any implicit/unknown/non-primitive failure prevents an ordinary carrier receipt.
pub fn rejection_entry_domains(
    program: &Program,
    deferred: &HashMap<BindingId, ValueType>,
) -> HashMap<BindingId, RejectionEntry> {
    let Requests {
        sites,
        settlements,
        immediate,
        ..
    } = Requests::of(program, None);
    let mut handlers = Vec::new();
    let mut read_only = Vec::new();
    for site in sites {
        match site {
            ReasonSite::Handler(id, receiver) => handlers.push((id, receiver)),
            ReasonSite::ReadOnly(id, receiver, claim) => read_only.push((id, receiver, claim)),
            ReasonSite::Projection(..) => {}
        }
    }
    if handlers.is_empty() && read_only.is_empty() {
        return HashMap::default();
    }
    let effects = Analysis::unproven(program);
    let requests: Vec<_> = handlers
        .into_iter()
        .filter_map(|(parameter, receiver)| {
            Some((parameter, producers(program, &effects.cells, receiver)?))
        })
        .collect();
    let read_only: Vec<_> = read_only
        .into_iter()
        .filter_map(|(parameter, receiver, claim)| {
            Some((
                parameter,
                rejection_roots(program, &effects.cells, receiver)?,
                claim,
            ))
        })
        .collect();
    let order = order_of(
        requests
            .iter()
            .map(|(_, p)| p)
            .chain(read_only.iter().map(|(_, p, _)| &p.functions)),
    );
    if requests.is_empty() && read_only.is_empty() {
        return HashMap::default();
    }
    let computed = Computed::new(program);
    let broad = allowed_functions(program, &effects, &computed, &order, Kinds::ALL, None);
    let mut domains: HashMap<BindingId, Kinds> = requests
        .iter()
        .filter(|(_, p)| covered(p, &broad))
        .map(|(id, _)| (*id, Kinds::default()))
        .collect();
    let mut packets: HashMap<_, _> = if requests.iter().any(|(id, _)| !domains.contains_key(id)) {
        let allowed = allowed_functions(program, &effects, &computed, &order, Kinds::PACKET, None);
        requests
            .iter()
            .filter(|(id, p)| !domains.contains_key(id) && covered(p, &allowed))
            .map(|(id, _)| {
                (
                    *id,
                    RejectionEntry::Value(ValueType::builtin(BuiltinKind::ReasonPacket)),
                )
            })
            .collect()
    } else {
        HashMap::default()
    };
    // A read-only selected result cannot borrow an arbitrary settlement from a
    // non-rejecting source. The same Raises filter establishes that negative.
    let no_rejection = if read_only
        .iter()
        .any(|(_, roots, _)| !roots.functions.is_empty())
    {
        allowed_functions(program, &effects, &computed, &order, Kinds::default(), None)
    } else {
        HashSet::default()
    };
    // The checked ordinary result is only a request. Immediate roots prove
    // their actual payload. A function root may supply the same domain only
    // to an exact deferred checked source occurrence, never by result type alone.
    let mut ordinary = HashMap::default();
    let empty = HashSet::default();
    for (id, roots, claim) in &read_only {
        let Some(ty) = claim else { continue };
        let Some(kinds) = Kinds::from_type(*ty).filter(|k| k.0 != 0) else {
            continue;
        };
        let allowed = if roots.functions.is_empty() {
            if deferred.contains_key(id) {
                continue;
            }
            &empty
        } else {
            if deferred.get(id) != Some(ty)
                || !roots.immediate.is_empty()
                || roots.functions.iter().all(|id| no_rejection.contains(id))
            {
                continue;
            }
            ordinary.entry(kinds).or_insert_with(|| {
                allowed_functions(program, &effects, &computed, &order, kinds, None)
            })
        };
        let filter = ReasonValues {
            computed: &computed,
            allowed: kinds,
            started: None,
            program,
        };
        if covered_roots(roots, allowed, &immediate, &filter, &effects.cells) {
            packets.insert(*id, RejectionEntry::Value(*ty));
        }
    }
    let mut read_only_packets: HashMap<BindingId, Option<ValueType>> = HashMap::default();
    // A cell must have the same physical read type at every actual source.
    // Candidate settlements merely bound the search. Only Raises grants a receipt.
    if packets.len() + domains.len() < requests.len() || !read_only.is_empty() {
        for ty in settlements {
            let allowed = allowed_functions(
                program,
                &effects,
                &computed,
                &order,
                Kinds::default(),
                Some(ty),
            );
            for (id, p) in &requests {
                if !domains.contains_key(id) && covered(p, &allowed) {
                    packets.insert(*id, RejectionEntry::Started(ty));
                }
            }
            let filter = ReasonValues {
                computed: &computed,
                allowed: Kinds::default(),
                started: Some(ty),
                program,
            };
            for (id, roots, _) in &read_only {
                if roots.immediate.is_empty()
                    && roots.functions.iter().all(|id| no_rejection.contains(id))
                {
                    continue;
                }
                if covered_roots(roots, &allowed, &immediate, &filter, &effects.cells) {
                    let selected = read_only_packets.entry(*id).or_insert(Some(ty));
                    if selected.is_some_and(|old| old != ty) {
                        *selected = None;
                    }
                }
            }
        }
    }
    packets.extend(
        read_only_packets
            .into_iter()
            .filter_map(|(binding, ty)| Some((binding, RejectionEntry::Started(ty?)))),
    );
    if domains.is_empty() {
        return packets;
    }
    for kind in Kinds::EACH {
        let excluded = allowed_functions(
            program,
            &effects,
            &computed,
            &order,
            Kinds::ALL.without(kind),
            None,
        );
        for (id, p) in &requests {
            if let Some(domain) = domains.get_mut(id)
                && !covered(p, &excluded)
            {
                *domain = domain.union(kind);
            }
        }
    }
    domains
        .into_iter()
        .filter_map(|(id, kinds)| Some((id, RejectionEntry::Value(kinds.carrier()?))))
        .chain(packets)
        .collect()
}

/// Validate the proposed primitive domain against the *actual* resolved generated cell, not
/// the pre-lift callable name or a detached annotation. Copies/late receiver resolution cannot
/// borrow another cell's receipt. A missing producer or implicit/unknown reason remains typed.
pub fn verify_rejection_reason_reads(
    program: &Program,
    deferred: &HashMap<BindingId, ValueType>,
) -> anyhow::Result<bool> {
    let found = Requests::of(program, Some(deferred));
    hir::ensure_supported!(
        !found.invalid_claim && found.deferred_projections.len() == deferred.len(),
        "a deferred rejection reason claim lacks its exact actual retained reason projection"
    );
    let claimed: HashMap<_, _> = found
        .deferred_projections
        .iter()
        .map(|(binding, id)| (*id, deferred[binding]))
        .collect();
    hir::ensure_supported!(
        claimed.len() == deferred.len(),
        "ambiguous deferred rejection reason projection"
    );
    let caught_object_reads = found.caught_object_reads;
    let mut verified = HashSet::default();
    let mut requests = Vec::new();
    for site in found.sites {
        if let ReasonSite::Projection(id, origin, ty, cell, ordinary) = site {
            let claim = if let Some(&expected) = claimed.get(&id) {
                hir::ensure_supported!(
                    ordinary && ty == RejectionEntry::Value(expected) && verified.insert(id),
                    "a deferred rejection reason claim lacks its exact actual retained reason projection"
                );
                true
            } else {
                false
            };
            requests.push((origin, Some(ty), cell, claim));
        }
    }
    hir::ensure_supported!(
        verified.len() == claimed.len(),
        "a deferred rejection reason claim lost its actual retained reason projection"
    );
    // A retained lexical packet supports every verified packet operation.
    // Direct dispatch delivers only a box and presence tag. The Error test
    // alone can consume that representation, and only on the original binding.
    for (origin, binding, host) in found.observations {
        if binding.is_some_and(|id| found.packets.contains(&id)) {
            continue;
        }
        let receiver = binding
            .filter(|_| host == HostCall::ReasonPacketIsError)
            .and_then(|id| found.boxes.get(&id).copied());
        requests.push((origin, None, receiver, false));
    }
    if requests.is_empty() {
        return Ok(caught_object_reads);
    }
    requests.sort_by_key(|(origin, _, _, _)| (origin.start, origin.end));
    let effects = Analysis::unproven(program);
    let computed = Computed::new(program);
    let missing = |origin, dispatched| {
        Unsupported::reject(if dispatched {
            "Error instanceof requires the binding of a catch clause"
        } else {
            "a writable rejection reason requires a proven actual payload domain"
        })
        .context(At {
            what: "Promise rejection handler",
            origin,
        })
    };
    let mut grouped: HashMap<_, Vec<(Origin, bool, ReasonRoots, bool)>> = HashMap::default();
    for (origin, ty, cell, claim) in requests {
        let dispatched = ty.is_none();
        let cell = cell.ok_or_else(|| missing(origin, dispatched))?;
        let kinds = match ty {
            None => {
                if let Some(reason) = found.immediate.get(&cell.id) {
                    // Only normal argument completion registers this handler.
                    let filter = ReasonValues {
                        computed: &computed,
                        allowed: Kinds::PACKET,
                        program,
                        started: None,
                    };
                    if reason
                        .is_some_and(|value| !filter.admits(value, &effects.cells, &mut |_| true))
                    {
                        return Err(missing(origin, true));
                    }
                    continue;
                }
                (Kinds::PACKET, None)
            }
            Some(RejectionEntry::Started(settles)) => (Kinds::default(), Some(settles)),
            Some(RejectionEntry::Value(ty))
                if ty == ValueType::builtin(BuiltinKind::ReasonPacket) =>
            {
                (Kinds::PACKET, None)
            }
            Some(RejectionEntry::Value(ty)) => (
                Kinds::from_type(ty)
                    .filter(|k| k.0 != 0)
                    .ok_or_else(|| missing(origin, false))?,
                None,
            ),
        };
        let roots = if kinds.1.is_some() || (!dispatched && Kinds::ALL.contains(kinds.0)) {
            rejection_roots(program, &effects.cells, cell)
        } else {
            producers(program, &effects.cells, cell).map(|functions| ReasonRoots {
                functions,
                immediate: Vec::new(),
            })
        }
        .ok_or_else(|| missing(origin, dispatched))?;
        if claim && (roots.functions.is_empty() || !roots.immediate.is_empty()) {
            return Err(missing(origin, dispatched));
        }
        grouped
            .entry(kinds)
            .or_default()
            .push((origin, dispatched, roots, claim));
    }
    let claim_order = order_of(grouped.values().flat_map(|requests| {
        requests
            .iter()
            .filter(|(_, _, _, claim)| *claim)
            .map(|(_, _, roots, _)| &roots.functions)
    }));
    let no_rejection = if claim_order.is_empty() {
        HashSet::default()
    } else {
        allowed_functions(
            program,
            &effects,
            &computed,
            &claim_order,
            Kinds::default(),
            None,
        )
    };
    let mut groups: Vec<_> = grouped.into_iter().collect();
    groups.sort_by_key(|(_, requests)| (requests[0].0.start, requests[0].0.end));
    for ((kinds, started), requests) in groups {
        let order = order_of(requests.iter().map(|(_, _, p, _)| &p.functions));
        let allowed = allowed_functions(program, &effects, &computed, &order, kinds, started);
        let filter = ReasonValues {
            computed: &computed,
            allowed: kinds,
            started,
            program,
        };
        if let Some((origin, dispatched, _, _)) = requests
            .iter()
            .filter(|(_, _, roots, claim)| {
                (*claim && roots.functions.iter().all(|id| no_rejection.contains(id)))
                    || !covered_roots(roots, &allowed, &found.immediate, &filter, &effects.cells)
            })
            .min_by_key(|(origin, ..)| (origin.start, origin.end))
        {
            return Err(missing(*origin, *dispatched));
        }
    }
    Ok(caught_object_reads)
}
