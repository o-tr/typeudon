//! Which typed calls of another behaviour hand a local over, so the callee may keep or change it.
//!
//! The lowering writes such a call with the copying spelling and records a candidate naming the
//! owning one (`HandoverCandidate`). Here the call is retargeted to the owning spelling when each
//! argument is a tree of objects and arrays that this invocation alone reaches and that nothing
//! uses afterwards under any of the names it has (`liveness`). Why this is decided here and
//! not while lowering: the lowering chooses the spelling of the call as it lowers it, before the
//! uses that follow the call exist.
use crate::hir::call_graph::CallScopes;
use crate::{
    call_graph,
    escape::{self, Escape, EscapePlan},
    hir::{
        visit::{self, Visit},
        visit_mut::{self, VisitMut},
        *,
    },
    liveness,
};
use typeudon_hir::{HashMap, HashSet};

/// A call of a candidate's copying function, found by the origin of the call written in the source.
struct Found {
    function: FunctionId,
    call: ExprId,
    owner: FunctionId,
    /// Each handed argument, with the local it names if it names one and the type of the
    /// parameter it is handed to.
    arguments: Vec<(Option<BindingId>, ValueType, Expr)>,
    /// Every argument of the call.
    all: Vec<Expr>,
}

/// Which provisional copying exports keep or change what they receive, so that the copy would
/// show. Each entry of `received` is the method as exported, the function that runs it, and the
/// positions of the parameters that cross as records or arrays; the answer lists exported methods.
pub fn kept_parameters(
    program: &Program,
    received: &[(FunctionId, FunctionId, Vec<usize>)],
    export_wrappers: &HashSet<FunctionId>,
    export_roots: &HashSet<FunctionId>,
) -> Vec<FunctionId> {
    if received.is_empty() {
        return Vec::new();
    }
    let (owners, parameters): (Vec<(FunctionId, FunctionId)>, Vec<&Parameter>) = received
        .iter()
        .flat_map(|(method, function, positions)| {
            positions.iter().map(move |&position| {
                (
                    (*method, *function),
                    &program.functions[function].parameters[position],
                )
            })
        })
        .unzip();
    // As for a returned tree, the methods are analysed as callable from outside, and the
    // transport that writes their arguments is not: it is what the question is about.
    let reachable = program
        .functions
        .keys()
        .copied()
        .filter(|id| !export_wrappers.contains(id) && !program.behaviour_call_helpers.contains(id))
        .collect();
    let mut external = call_graph::open_functions(program);
    external.extend(export_roots);
    let shapes = tracked_shapes(program);
    let (escape, trees) = Escape::analyze_received(
        program,
        &escape::Config {
            reachable: &reachable,
            shapes: &shapes,
            external: &external,
            unknown_inputs: None,
            handed: &HashSet::default(),
            aliasing: true,
            array_members: escape::ArrayMembers::Private,
            private_statics: false,
        },
        &parameters,
    );
    let scopes = CallScopes::new(program);
    let mut kept: Vec<FunctionId> = owners
        .iter()
        .zip(&trees)
        .filter(|((_, function), tree)| {
            // Why the whole scope: a call that reaches outside it can raise an event of this
            // behaviour, which may write the original.
            tree.as_ref().is_none_or(|tree| {
                escape.keeps_or_changes(*function, tree)
                    || scopes
                        .closed_call(*function)
                        .is_none_or(|scope| escape.writes_shared(&scope, tree))
            })
        })
        .map(|((method, _), _)| *method)
        .collect();
    kept.sort_by_key(|id| id.0);
    kept.dedup();
    kept
}

/// Determine which provisional copying exports cannot carry their returned tree.
pub fn refused_returns(
    program: &Program,
    candidates: &HashSet<FunctionId>,
    export_wrappers: &HashSet<FunctionId>,
    export_roots: &HashSet<FunctionId>,
    assumed_ends: &HashSet<StmtId>,
) -> Vec<FunctionId> {
    if candidates.is_empty() {
        return Vec::new();
    }
    // The export wrappers themselves write the copied result to wire variables.
    // Analyse the actual methods as externally callable instead, not the transport.
    let reachable = program
        .functions
        .keys()
        .copied()
        .filter(|id| !export_wrappers.contains(id) && !program.behaviour_call_helpers.contains(id))
        .collect();
    let mut external = call_graph::open_functions(program);
    external.extend(export_roots);
    let shapes = tracked_shapes(program);
    let (escape, completion, cloned) = EscapePlan::new(program).analyze_exclusive_returns(
        &escape::Config {
            reachable: &reachable,
            shapes: &shapes,
            external: &external,
            unknown_inputs: None,
            handed: &HashSet::default(),
            // Include field and module initializers: a call there can keep a result.
            aliasing: true,
            array_members: escape::ArrayMembers::Private,
            private_statics: false,
        },
        candidates,
        assumed_ends,
    );
    struct Returns<'a> {
        escape: &'a Escape,
        completion: &'a completion_flow::LiteralIfCompletion,
        function: FunctionId,
        ty: ValueType,
        nullable: bool,
        exclusive: bool,
    }
    impl Visit for Returns<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            if self.completion.is_dead(self.function, stmt) {
                return;
            }
            if let StmtKind::Return(value) = &stmt.kind {
                self.exclusive &= value.as_ref().is_some_and(|value| {
                    let present = |value: &Expr| {
                        self.escape
                            .exclusive_return_tree(self.function, value, self.ty)
                    };
                    if self.nullable {
                        typeudon_hir::literals::null_or_present_alternatives(value, &present)
                    } else {
                        present(value)
                    }
                });
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut rejected = Vec::new();
    for &function in candidates {
        let declaration = &cloned.functions[&function];
        let ReturnKind::Value(ty) = declaration.return_kind else {
            continue;
        };
        let mut returns = Returns {
            escape: &escape,
            completion: &completion,
            function,
            ty,
            nullable: ty.null && !ty.undefined,
            exclusive: true,
        };
        for stmt in &declaration.body.statements {
            returns.stmt(stmt);
        }
        if !returns.exclusive {
            rejected.push(function);
        }
    }
    rejected.sort_by_key(|id| id.0);
    rejected
}

pub fn choose(program: &mut Program) {
    let candidates = std::mem::take(&mut program.handover_candidates);
    if candidates.is_empty() {
        return;
    }
    retarget(program, &candidates);
    // Why the functions are dropped here: a wrapper no call names would still be checked and
    // emitted with the program, and the lowering made both spellings of every candidate.
    let mut named = HashSet::default();
    visit::program(&mut visit::ExplicitProjectCalls(&mut named), program);
    for candidate in &candidates {
        for function in [candidate.copy, candidate.owner] {
            if !named.contains(&function) {
                program.functions.remove(&function);
                program.behaviour_call_helpers.remove(&function);
                program.behaviour_call_abis.remove(&function);
                program.checked_results.remove(&function);
            }
        }
    }
}

fn retarget(program: &mut Program, candidates: &[HandoverCandidate]) {
    let found = find_calls(program, candidates);
    // Why the call helpers are left out: their bodies write the arguments to the other behaviour's
    // variables, which a followed callee would count as the argument escaping, and that is
    // exactly what a handed call does without anyone else keeping the object.
    let reachable: HashSet<FunctionId> = program
        .functions
        .keys()
        .copied()
        .filter(|id| !program.behaviour_call_helpers.contains(id))
        .collect();
    // Why the view members are not entered from anywhere here: the views are lowered, so the bodies
    // that dispatch call them and their arguments are followed.
    let mut external = call_graph::open_functions(program);
    let dispatched = call_graph::analyze(program)
        .closed_lowered_dispatch_members(program, |id| reachable.contains(&id));
    external.retain(|id| !dispatched.contains(id));
    let mut starts = call_graph::open_functions_following_dispatch(program);
    starts.extend(call_graph::indirect_view_functions(program));
    let found = handing_over(program, &reachable, &external, &starts, found);
    let chosen: HashMap<ExprId, FunctionId> =
        found.iter().map(|call| (call.call, call.owner)).collect();
    if chosen.is_empty() {
        return;
    }
    struct Retarget<'a>(&'a HashMap<ExprId, FunctionId>);
    impl VisitMut for Retarget<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            if let (Some(owner), ExprKind::Call { target, .. }) =
                (self.0.get(&expr.id), &mut expr.kind)
                && let CallTarget::Project { function, .. } = target
            {
                *function = *owner;
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    visit_mut::program(&mut Retarget(&chosen), program);
}

/// Both ends of a transfer use the same direct callee and positional operands.
fn project_call(expr: &Expr) -> Option<(&FunctionId, &[Expr])> {
    if let ExprKind::Call {
        target: CallTarget::Project { function, .. },
        arguments,
        ..
    } = &expr.kind
    {
        Some((function, arguments))
    } else {
        None
    }
}

/// Entry presence may describe a borrowed descriptor only while no holder can
/// change it. Reuse the export retention and closed-call proof without granting
/// ownership or changing the reference ABI.
pub fn record_borrowed_inputs(
    program: &mut Program,
    wrappers: &HashSet<FunctionId>,
    roots: &HashSet<FunctionId>,
) {
    let fields: HashSet<_> = program
        .fields
        .iter()
        .filter(|f| program.receives_descriptor(f))
        .map(|f| f.identity)
        .collect();
    if fields.is_empty() {
        return;
    }
    struct Reads<'a> {
        fields: &'a HashSet<FieldId>,
        roots: &'a HashSet<FunctionId>,
        reads: Vec<(FunctionId, usize, ExprId, ExprId)>,
    }
    impl Visit for Reads<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let Some((handler, arguments)) = project_call(expr)
                && self.roots.contains(handler)
            {
                for (position, arg) in arguments.iter().enumerate() {
                    let Some((target, None)) = arg.direct_field_get() else {
                        continue;
                    };
                    let field = match target {
                        FieldTarget::Behavior(field) => field,
                        FieldTarget::Builtin(_)
                        | FieldTarget::MapSize(_)
                        | FieldTarget::Object { .. }
                        | FieldTarget::ObjectPresence { .. }
                        | FieldTarget::Native(_)
                        | FieldTarget::ArrayLength
                        | FieldTarget::StringLength => continue,
                    };
                    if self.fields.contains(&field) {
                        self.reads.push((*handler, position, arg.id, expr.id));
                    }
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut candidates = Vec::new();
    let mut by_label = HashMap::default();
    for entry in &program.entries {
        if !wrappers.contains(&entry.method) {
            continue;
        }
        let mut scan = Reads {
            fields: &fields,
            roots,
            reads: Vec::new(),
        };
        visit::function(&mut scan, &program.functions[&entry.method]);
        for &(handler, position, _, _) in &scan.reads {
            candidates.push((entry.method, handler, vec![position]));
        }
        by_label.insert(entry.label.name().to_owned(), (entry.method, scan.reads));
    }
    let kept = kept_parameters(program, &candidates, wrappers, roots);
    // An array descriptor is read in the wrapper. Its enclosing record,
    // however, is projected inside the handler. A projection describes
    // entry storage only when every entrance has the same checked contract
    // and the receiver cannot be reassigned, retained or written.
    let mut entrances = HashMap::default();
    let mut records = Vec::new();
    let mut inputs = HashMap::default();
    for (label, (wrapper, reads)) in by_label {
        if kept.contains(&wrapper) {
            continue;
        }
        for (handler, position, read, call) in reads {
            let f = &program.functions[&handler];
            let param = &f.parameters[position];
            if let Some(PayloadKind::Object(_)) = param.ty.payload {
                if !f.is_async && matches!(param.initialization, ParameterInit::Required) {
                    entrances
                        .entry((handler, param.binding))
                        .or_insert_with(HashSet::default)
                        .insert(call);
                    records.push((label.clone(), handler, param.binding));
                }
            } else {
                inputs
                    .entry(label.clone())
                    .or_insert_with(Vec::new)
                    .push(read);
            }
        }
    }
    if !records.is_empty() {
        let index = flow::Index::build(program);
        let unique = exclusive_receipts(&index, &call_graph::open_functions(program), entrances);
        struct Children<'a>(BindingId, &'a mut Vec<ExprId>);
        impl Visit for Children<'_> {
            fn expr(&mut self, expr: &Expr) {
                if let Some((target, Some(owner))) = expr.direct_field_get()
                    && owner.direct_local() == Some(self.0)
                {
                    match target {
                        FieldTarget::Object { .. } => self.1.push(expr.id),
                        FieldTarget::Behavior(_)
                        | FieldTarget::Builtin(_)
                        | FieldTarget::MapSize(_)
                        | FieldTarget::ObjectPresence { .. }
                        | FieldTarget::Native(_)
                        | FieldTarget::ArrayLength
                        | FieldTarget::StringLength => {}
                    }
                }
                visit::walk_expr(self, expr);
            }
        }
        for (label, handler, binding) in records {
            if unique.contains(&binding) {
                visit::function(
                    &mut Children(binding, inputs.entry(label).or_default()),
                    &program.functions[&handler],
                );
            }
        }
    }
    if let Some(abi) = &mut program.behaviour_export_abi {
        for method in &mut abi.methods {
            if let Some(reads) = inputs.get(&method.label) {
                method.received_arrays.extend(reads.iter().copied());
            }
        }
    }
}

/// Only the receiving wrapper constructs the wire copy. Another invocation of
/// the same method can pass a value its caller still reaches, even if that
/// value happens to be private in the caller.
fn owned_receipts(index: &flow::Index<'_>, external: &HashSet<FunctionId>) -> HashSet<BindingId> {
    let program = index.program();
    let Some(abi) = &program.behaviour_export_abi else {
        return HashSet::default();
    };
    struct Receipts<'a, 'p> {
        index: &'a flow::Index<'p>,
        method: &'a BehaviourMethodAbi,
        unit: flow::UnitId,
        received: &'a mut HashMap<(FunctionId, BindingId), HashSet<ExprId>>,
    }
    impl Visit for Receipts<'_, '_> {
        fn expr(&mut self, expr: &Expr) {
            if let Some((function, arguments)) = project_call(expr)
                && self.index.expr_unit(expr.id) == Some(self.unit)
                && let Some(handler) = self.index.program().functions.get(function)
                && !handler.is_async
                && handler.parameters.len() == arguments.len()
            {
                for (parameter, actual) in handler.parameters.iter().zip(arguments) {
                    match parameter.initialization {
                        ParameterInit::Required => {}
                        ParameterInit::Optional | ParameterInit::Default(_) => continue,
                    }
                    if self.method.received_arrays.contains(&actual.id)
                        && actual.direct_construction().is_some_and(|(target, _)| {
                            target.scalar_array_transfer() == Some(ScalarArrayTransfer::Received)
                        })
                    {
                        self.received
                            .entry((*function, parameter.binding))
                            .or_default()
                            .insert(expr.id);
                    }
                }
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut received = HashMap::default();
    for method in &abi.methods {
        if !method.requires_ownership || method.received_arrays.is_empty() {
            continue;
        }
        for entry in program
            .entries
            .iter()
            .filter(|entry| entry.label.name() == method.label)
        {
            let Some(unit) = index.function_unit(entry.method) else {
                continue;
            };
            visit::function(
                &mut Receipts {
                    index,
                    method,
                    unit,
                    received: &mut received,
                },
                &program.functions[&entry.method],
            );
        }
    }
    exclusive_receipts(index, external, received)
}

fn exclusive_receipts(
    index: &flow::Index<'_>,
    external: &HashSet<FunctionId>,
    mut received: HashMap<(FunctionId, BindingId), HashSet<ExprId>>,
) -> HashSet<BindingId> {
    let program = index.program();
    if received.is_empty() || !index.repeated().is_empty() {
        return HashSet::default();
    }
    // The indexed entrances include defaults, module and storage initializers,
    // and promise bodies. An implicit or unaccounted entrance vetoes the slot.
    for call in index.project_calls() {
        for parameter in &program.functions[&call.callee].parameters {
            let key = (call.callee, parameter.binding);
            if let Some(calls) = received.get_mut(&key)
                && (call.kind != flow::CallKind::Call || !calls.remove(&call.expr))
            {
                received.remove(&key);
            }
        }
    }
    received
        .into_iter()
        .filter_map(|((handler, binding), calls)| {
            let mentions = index.mentions(binding);
            (calls.is_empty()
                && !external.contains(&handler)
                && mentions.writes.is_empty()
                && mentions
                    .reads
                    .iter()
                    .all(|read| Some(read.unit) == index.function_unit(handler)))
            .then_some(binding)
        })
        .collect()
}

/// The calls of `found` that hand their arguments over: no two arguments share an object, each is a
/// tree this invocation alone reaches, and nothing uses a name of it once the call has started.
/// `reachable` leaves the callees out, so that only the caller's names are judged. A call from a
/// function it leaves out is not judged: nothing is known of what that body holds.
/// `external` are the functions whose parameters hold anything, `starts` those that something other
/// than a call expression runs.
fn handing_over(
    program: &Program,
    reachable: &HashSet<FunctionId>,
    external: &HashSet<FunctionId>,
    starts: &HashSet<FunctionId>,
    found: Vec<Found>,
) -> Vec<Found> {
    let index = flow::Index::build(program);
    // Async admission also uses this solve, without a receiving wire contract.
    let receipts = if found
        .iter()
        .any(|call| program.behaviour_call_helpers.contains(&call.owner))
    {
        owned_receipts(&index, &call_graph::open_functions(program))
    } else {
        HashSet::default()
    };
    let mut frames = Frames::new(&index, reachable);
    // A call that never runs hands over whatever its function is given. Why it is not left copying:
    // the program would still ask the other behaviour for the copying method.
    let (idle, mut found): (Vec<_>, Vec<_>) = found.into_iter().partition(|call| {
        reachable.contains(&call.function) && frames.never_runs(call.function, starts)
    });
    found.retain(|call| {
        let function = &program.functions[&call.function];
        reachable.contains(&call.function)
            && call.arguments.iter().all(|(binding, _, _)| {
                binding.is_none_or(|binding| {
                    last_use(function, call, binding, &receipts)
                        || !external.contains(&call.function)
                            && frames.receives(binding)
                            && handed_once(&call.all, binding)
                            && frames.dead(call, binding, None)
                })
            })
    });
    // The analysis follows a handed call no further, so a call that turns out not to hand over
    // changes what the others can reach: the answer is taken again without it until none drops.
    let shapes = tracked_shapes(program);
    let plan = EscapePlan::new(program);
    let scopes = CallScopes::from_index(&index);
    let values = flow::LocalValues::new(&index);
    // Asked again in each round for the same names, and each answer walks the program.
    let mut returned: HashMap<(FunctionId, BindingId), bool> = HashMap::default();
    loop {
        let handed: HashSet<ExprId> = found.iter().map(|call| call.call).collect();
        let config = escape::Config {
            reachable,
            shapes: &shapes,
            external,
            unknown_inputs: None,
            handed: &handed,
            aliasing: false,
            array_members: escape::ArrayMembers::Private,
            private_statics: false,
        };
        let escape = plan.analyze_trees(&config);
        let before = found.len();
        let mut proven = HashSet::default();
        let mut demanded: HashMap<FunctionId, HashSet<FunctionId>> = HashMap::default();
        for call in &found {
            if hands_tree(
                &values,
                &escape,
                &scopes,
                &mut returned,
                &mut frames,
                call,
                &receipts,
            ) {
                proven.insert(call.call);
            } else {
                for (_, _, argument) in &call.arguments {
                    for producer in escape.result_producers(call.function, argument) {
                        demanded.entry(call.function).or_default().insert(producer);
                        // The result may have been built for a caller that passed it down.
                        for caller in frames.reaching(call.function).into_iter().flatten() {
                            demanded.entry(*caller).or_default().insert(producer);
                        }
                    }
                }
            }
        }
        if let Some((escape, cloned)) = plan.analyze_selected_result_trees(&config, &demanded) {
            let index = flow::Index::build(&cloned);
            let scopes = CallScopes::from_index(&index);
            let values = flow::LocalValues::new(&index);
            let receipts = if receipts.is_empty() {
                HashSet::default()
            } else {
                owned_receipts(&index, &call_graph::open_functions(&cloned))
            };
            let mut returned = HashMap::default();
            let mut frames = Frames::new(&index, reachable);
            for call in &found {
                if demanded.contains_key(&call.function)
                    && !proven.contains(&call.call)
                    && hands_tree(
                        &values,
                        &escape,
                        &scopes,
                        &mut returned,
                        &mut frames,
                        call,
                        &receipts,
                    )
                {
                    proven.insert(call.call);
                }
            }
        }
        found.retain(|call| proven.contains(&call.call));
        if found.len() == before {
            break;
        }
    }
    found.extend(idle);
    found
}

/// Which names in the frames below a call are dead when the call hands over a value that the frames
/// passed down as an argument.
struct Frames<'a, 'p> {
    index: &'a flow::Index<'p>,
    reachable: &'a HashSet<FunctionId>,
    closed_dispatch: std::cell::OnceCell<HashSet<FunctionId>>,
    /// The function that declares each parameter.
    parameters: HashMap<BindingId, FunctionId>,
    /// The functions of the units.
    functions: HashMap<flow::UnitId, FunctionId>,
    /// The function of each project call, by its callee; `None` for a call from outside a function.
    callers: HashMap<FunctionId, Vec<Option<FunctionId>>>,
    /// For each function asked about, itself and the functions whose calls lead to it; `None` when
    /// one of them is async or is called from outside a function.
    reaching: HashMap<FunctionId, Option<HashSet<FunctionId>>>,
}
impl<'a, 'p> Frames<'a, 'p> {
    fn new(index: &'a flow::Index<'p>, reachable: &'a HashSet<FunctionId>) -> Self {
        let program = index.program();
        let functions: HashMap<_, _> = program
            .functions
            .keys()
            .filter_map(|&id| Some((index.function_unit(id)?, id)))
            .collect();
        let mut callers: HashMap<FunctionId, Vec<Option<FunctionId>>> = HashMap::default();
        for call in index.project_calls() {
            callers
                .entry(call.callee)
                .or_default()
                .push(functions.get(&call.unit).copied());
        }
        Self {
            index,
            reachable,
            closed_dispatch: Default::default(),
            parameters: program
                .functions
                .values()
                .flat_map(|function| {
                    function
                        .parameters
                        .iter()
                        .map(|parameter| (parameter.binding, function.id))
                })
                .collect(),
            functions,
            callers,
            reaching: HashMap::default(),
        }
    }

    fn receives(&self, binding: BindingId) -> bool {
        self.parameters.contains_key(&binding)
    }

    fn reaching(&mut self, function: FunctionId) -> Option<&HashSet<FunctionId>> {
        let (index, callers) = (self.index, &self.callers);
        self.reaching
            .entry(function)
            .or_insert_with(|| {
                let mut reaching = HashSet::from_iter([function]);
                let mut pending = vec![function];
                while let Some(id) = pending.pop() {
                    if index.program().functions[&id].is_async {
                        return None;
                    }
                    for caller in callers.get(&id).into_iter().flatten() {
                        let caller = (*caller)?;
                        if reaching.insert(caller) {
                            pending.push(caller);
                        }
                    }
                }
                Some(reaching)
            })
            .as_ref()
    }

    /// Whether no call chain from anything that starts the program's code leads to `function`.
    fn never_runs(&mut self, function: FunctionId, starts: &HashSet<FunctionId>) -> bool {
        self.reaching(function)
            .is_some_and(|reaching| reaching.is_disjoint(starts))
    }

    /// Whether no frame can name through `binding` what `call` hands over, once it has started.
    /// An unshared object travels to the calling function only as an argument, so a frame that
    /// still holds it is suspended at a call that leads there, and `binding` must be dead after
    /// each such call. Every other frame that held it has returned.
    fn dead(
        &mut self,
        call: &Found,
        binding: BindingId,
        transfer: Option<(&flow::LocalValues<'_, '_>, &Escape, &Expr)>,
    ) -> bool {
        let index = self.index;
        if !index.repeated().is_empty() {
            return false;
        }
        let Some(reaching) = self.reaching(call.function).cloned() else {
            return false;
        };
        let mentions = index.mentions(binding);
        let received = self.parameters.get(&binding).copied();
        let units: HashSet<_> = mentions
            .reads
            .iter()
            .map(|read| read.unit)
            .chain(mentions.writes.iter().map(|write| write.unit))
            .collect();
        let mut holders: HashSet<FunctionId> = received.into_iter().collect();
        for unit in units {
            let Some(&function) = self.functions.get(&unit) else {
                return false;
            };
            holders.insert(function);
        }
        let mut declared = HashSet::default();
        if let Some(function) = received {
            let required =
                index.program().functions[&function]
                    .parameters
                    .iter()
                    .any(|parameter| {
                        parameter.binding == binding
                            && matches!(parameter.initialization, ParameterInit::Required)
                    });
            if !required || !mentions.writes.is_empty() {
                return false;
            }
            declared.insert(binding);
        }
        let mut holders = holders.into_iter();
        let (Some(holder), None) = (holders.next(), holders.next()) else {
            return false;
        };
        let function = &index.program().functions[&holder];
        !function.is_async
            && liveness::frame_local(function, binding, &declared)
            && index
                .calls(holder)
                .iter()
                .filter(|site| reaching.contains(&site.callee))
                .all(|site| {
                    liveness::dead_after_call(function, site.expr, binding, &declared)
                        || transfer.is_some_and(|transfer| {
                            self.disjoint_dispatch_site(
                                call, holder, binding, site, &reaching, transfer,
                            )
                        })
                })
            && (holder != call.function
                || liveness::dead_after_call(function, call.call, binding, &declared))
    }

    /// A failed historical-name test at a different actual dispatch entrance
    /// may be irrelevant to this transfer, but only when the complete known
    /// argument tree at that entrance excludes the name. Follow a unique
    /// ordinary closed dispatch route, not all compatible callable types.
    fn disjoint_dispatch_site(
        &self,
        call: &Found,
        holder: FunctionId,
        binding: BindingId,
        site: &flow::CallSite,
        reaching: &HashSet<FunctionId>,
        transfer: (&flow::LocalValues<'_, '_>, &Escape, &Expr),
    ) -> bool {
        let (values, escape, argument) = transfer;
        let index = self.index;
        let graph = index.project_call_graph();
        let closed = self.closed_dispatch.get_or_init(|| {
            graph
                .closed_lowered_dispatch_members(index.program(), |id| self.reachable.contains(&id))
        });
        if holder == call.function
            || graph.recursive(holder)
            || site.kind != flow::CallKind::Call
            || index.function_unit(holder) != Some(site.unit)
        {
            return false;
        }
        let Some(entrance) = index.fixed_lowered_project_call(site.expr) else {
            return false;
        };
        if entrance.function != site.callee {
            return false;
        }

        // Each dispatch body forwards the same required input along its
        // unique route to the transfer. Map the actual operand back to the
        // entrance, never infer an argument from the declared type.
        let mut function = site.callee;
        let mut seen = HashSet::default();
        let mut route = Vec::new();
        while function != call.function {
            if !closed.contains(&function) || graph.recursive(function) || !seen.insert(function) {
                return false;
            }
            let mut sites = index
                .calls(function)
                .iter()
                .filter(|s| reaching.contains(&s.callee));
            let (Some(edge), None) = (sites.next(), sites.next()) else {
                return false;
            };
            if edge.kind != flow::CallKind::Call || index.function_unit(function) != Some(edge.unit)
            {
                return false;
            }
            let Some(invocation) = index.fixed_lowered_project_call(edge.expr) else {
                return false;
            };
            if invocation.function != edge.callee {
                return false;
            }
            route.push((function, invocation));
            function = edge.callee;
        }
        if !closed.contains(&function) || graph.recursive(function) {
            return false;
        }
        let Some(transfer) = index.fixed_lowered_project_call(call.call) else {
            return false;
        };
        let Some(value) = transfer
            .arguments
            .iter()
            .find(|value| value.id == argument.id)
        else {
            return false;
        };
        let Some(mut position) = liveness::unchanged_parameter_input(index, function, value) else {
            return false;
        };
        for (function, invocation) in route.into_iter().rev() {
            let Some(argument) = invocation.arguments.get(position) else {
                return false;
            };
            let Some(input) = liveness::unchanged_parameter_input(index, function, argument) else {
                return false;
            };
            position = input;
        }
        entrance.arguments.get(position).is_some_and(|actual| {
            escape.disjoint_binding_from_tree(values, holder, actual, binding)
        })
    }
}

/// The same complete tree, pairwise alias and returned-frame liveness proof
/// applies to ordinary and context-separated facts.
fn hands_tree(
    values: &flow::LocalValues<'_, '_>,
    escape: &Escape,
    scopes: &CallScopes,
    returned: &mut HashMap<(FunctionId, BindingId), bool>,
    frames: &mut Frames<'_, '_>,
    call: &Found,
    receipts: &HashSet<BindingId>,
) -> bool {
    let program = values.index().program();
    let function = &program.functions[&call.function];
    // Each argument is judged alone: two names for one object must not pass.
    let distinct = call
        .arguments
        .iter()
        .enumerate()
        .all(|(index, (_, _, first))| {
            call.arguments[index + 1..]
                .iter()
                .all(|(_, _, second)| !escape.may_alias(call.function, first, second))
        });
    distinct
        && call.arguments.iter().all(|(_, ty, argument)| {
            let Some(tree) = escape.exclusive_tree(call.function, argument, *ty) else {
                return false;
            };
            // Why every name is asked this way as soon as one is a parameter: the object then comes
            // from a frame below, so a name in any frame that is still running can be of use.
            if tree
                .names
                .iter()
                .any(|name| frames.receives(*name) && !receipts.contains(name))
            {
                return tree.names.iter().all(|name| {
                    frames.dead(call, *name, Some((values, escape, argument)))
                        && handed_once(&call.all, *name)
                });
            }
            let mut dead = |name: BindingId| {
                last_use(function, call, name, receipts)
                    || *returned.entry((call.function, name)).or_insert_with(|| {
                        liveness::dead_in_returned_frames(program, scopes, call.function, name)
                    })
            };
            if tree.names.iter().copied().all(&mut dead) {
                return true;
            }
            // Only the failed historical-name proof demands the actual
            // reaching local value; all pooled escape facts still apply.
            escape
                .exclusive_tree_at_read(values, call.function, argument, *ty)
                .is_some_and(|selected| {
                    selected.names.iter().copied().all(|name| {
                        dead(name)
                            || handed_once(&call.all, name)
                                && liveness::dead_after_disjoint_replacement(
                                    values.index(),
                                    function,
                                    call.call,
                                    name,
                                    |value| {
                                        escape.disjoint_replacement(
                                            values,
                                            call.function,
                                            value,
                                            &selected,
                                        )
                                    },
                                )
                    })
                })
        })
}

/// Whether nothing of `function` uses `binding` once the call has started, and the call hands it
/// over once.
fn last_use(
    function: &Function,
    call: &Found,
    binding: BindingId,
    receipts: &HashSet<BindingId>,
) -> bool {
    liveness::dead_after_call(function, call.call, binding, receipts)
        && handed_once(&call.all, binding)
}

/// The direct calls of the functions in `callees` that hand every argument that may name an object
/// over to the callee (see `handing_over`). A call out of one of `callees` hands nothing over.
pub fn calls_handing_over(program: &Program, callees: &HashSet<FunctionId>) -> HashSet<ExprId> {
    let found = calls_where(program, |_, callee, arguments| {
        if !callees.contains(&callee) {
            return None;
        }
        let parameters = &program.functions[&callee].parameters;
        let references: Vec<_> = arguments
            .iter()
            .enumerate()
            .filter(|(index, _)| {
                parameters
                    .get(*index)
                    .is_none_or(|parameter| escape::names_objects(&parameter.ty))
            })
            .collect();
        (!references.is_empty()).then_some((callee, references))
    });
    let reachable = program
        .functions
        .keys()
        .copied()
        .filter(|id| !callees.contains(id) && !program.behaviour_call_helpers.contains(id))
        .collect();
    let open = call_graph::open_functions(program);
    handing_over(program, &reachable, &open, &open, found)
        .into_iter()
        .map(|call| call.call)
        .collect()
}

fn find_calls(program: &Program, candidates: &[HandoverCandidate]) -> Vec<Found> {
    calls_where(program, |origin, callee, arguments| {
        let candidate = candidates
            .iter()
            .find(|candidate| candidate.copy == callee && candidate.origin == origin)?;
        let handed: Option<Vec<_>> = candidate
            .positions
            .iter()
            .map(|position| {
                arguments
                    .get(*position)
                    .map(|argument| (*position, argument))
            })
            .collect();
        Some((candidate.owner, handed?))
    })
}

/// The direct project calls `choose` picks, each with the function to call if it hands over and
/// the arguments it then hands.
fn calls_where(
    program: &Program,
    choose: impl for<'a> Fn(
        Origin,
        FunctionId,
        &'a [Expr],
    ) -> Option<(FunctionId, Vec<(usize, &'a Expr)>)>,
) -> Vec<Found> {
    struct Scan<'p, F> {
        program: &'p Program,
        choose: F,
        function: FunctionId,
        found: Vec<Found>,
    }
    impl<F> Visit for Scan<'_, F>
    where
        F: for<'a> Fn(
            Origin,
            FunctionId,
            &'a [Expr],
        ) -> Option<(FunctionId, Vec<(usize, &'a Expr)>)>,
    {
        fn expr(&mut self, expr: &Expr) {
            if let Some((function, arguments)) = project_call(expr)
                && let Some((owner, handed)) = (self.choose)(expr.origin, *function, arguments)
                // A call with an argument that has no parameter is judged by nobody, so it
                // hands nothing over.
                && let Some(handed) = handed
                    .into_iter()
                    .map(|(position, argument)| {
                        let parameter =
                            self.program.functions[function].parameters.get(position)?;
                        let binding = match argument.kind {
                            ExprKind::Local(binding) => Some(binding),
                            _ => None,
                        };
                        Some((binding, parameter.ty, argument.clone()))
                    })
                    .collect::<Option<Vec<_>>>()
            {
                self.found.push(Found {
                    function: self.function,
                    call: expr.id,
                    owner,
                    all: arguments.to_vec(),
                    arguments: handed,
                });
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    let mut scan = Scan {
        program,
        choose,
        function: ids.first().copied().unwrap_or(FunctionId(0)),
        found: Vec::new(),
    };
    for id in ids {
        scan.function = id;
        visit::function(&mut scan, &program.functions[&id]);
    }
    scan.found
}

/// Whether the call hands `binding` over at most once and reads it no other way: only as an
/// argument, or as a value written into a record or array literal that is an argument. Why only
/// these places: they put the object into the transferred value, where a read of a field of it
/// (`x.f`) could tell the call from a copy, and two places would give the callee two names for one
/// object.
fn handed_once(arguments: &[Expr], binding: BindingId) -> bool {
    fn handed(expr: &Expr, binding: BindingId) -> usize {
        match &expr.kind {
            ExprKind::Local(id) => usize::from(*id == binding),
            ExprKind::Record { fields, .. } => fields
                .iter()
                .map(|field| match field {
                    RecordItem::Field(_, value) => handed(value, binding),
                    _ => 0,
                })
                .sum(),
            ExprKind::Array { items, .. } => items
                .iter()
                .map(|item| match item {
                    ArrayItem::Element(value) => handed(value, binding),
                    ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => 0,
                })
                .sum(),
            _ => 0,
        }
    }
    struct Mentions(BindingId, usize);
    impl Visit for Mentions {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Local(id) = expr.kind {
                self.1 += usize::from(id == self.0);
            }
            visit::walk_expr(self, expr);
        }
        fn place(&mut self, place: &Place) {
            if let Place::Local(id) = place {
                self.1 += usize::from(*id == self.0);
            }
            visit::walk_place(self, place);
        }
    }
    let mut mentions = Mentions(binding, 0);
    arguments
        .iter()
        .for_each(|argument| mentions.expr(argument));
    let handed: usize = arguments
        .iter()
        .map(|argument| handed(argument, binding))
        .sum();
    handed <= 1 && mentions.1 == handed
}

/// The shapes of every object the program builds, flat or not: a tree of records is carried
/// whole, so its inner nodes must be followed too.
pub(crate) fn tracked_shapes(program: &Program) -> HashSet<ShapeId> {
    struct Shapes(HashSet<ShapeId>);
    impl Visit for Shapes {
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                ExprKind::Record { shape, .. } => {
                    self.0.insert(*shape);
                }
                ExprKind::New {
                    target:
                        NewTarget::Ready(shape)
                        | NewTarget::Constructor {
                            shape: Some(shape), ..
                        },
                    ..
                } => {
                    self.0.insert(*shape);
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut shapes = Shapes(program.objects.shapes.keys().copied().collect());
    visit::program(&mut shapes, program);
    shapes.0
}
