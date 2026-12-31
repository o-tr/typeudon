//! Closed-world strongly connected components. Dead edges still count: execution
//! proofs must never turn a recursive frame into an unprotected fixed frame.
use crate::*;

#[derive(Default, PartialEq)]
pub struct Analysis {
    components: HashMap<FunctionId, usize>,
    recursive: HashSet<FunctionId>,
    entry_reachable: HashSet<FunctionId>,
    /// Explicit runtime field/persistent initializer entrances. These run
    /// outside a function and are not event or module initializer roots.
    initialiser_roots: Vec<FunctionId>,
    reentering: HashSet<FunctionId>,
    reenterable: HashSet<FunctionId>,
    callees: HashMap<FunctionId, Vec<FunctionId>>,
    /// Functions whose bodies the array origin/density proof must cover: every function reachable
    /// from a program entry or module initializer, and every function reachable from an authored
    /// behaviour instance method (which another behaviour can call without a call expression here).
    retained: HashSet<FunctionId>,
    /// Functions reachable from an authored behaviour instance method, including each method.
    method_reachable: HashSet<FunctionId>,
    /// Functions called from a retained function in another strongly connected component.
    called_outside_component: HashSet<FunctionId>,
}
impl Analysis {
    pub fn entry_reachable(&self, function: FunctionId) -> bool {
        self.entry_reachable.contains(&function)
    }
    pub fn retained(&self, function: FunctionId) -> bool {
        self.retained.contains(&function)
    }
    pub fn method_reachable(&self, function: FunctionId) -> bool {
        self.method_reachable.contains(&function)
    }
    pub fn called_outside_component(&self, function: FunctionId) -> bool {
        self.called_outside_component.contains(&function)
    }
    pub fn component(&self, function: FunctionId) -> usize {
        self.components[&function]
    }
    pub fn recursive(&self, function: FunctionId) -> bool {
        self.recursive.contains(&function)
    }
    pub fn saves(&self, caller: FunctionId, callee: FunctionId) -> bool {
        self.recursive(caller) && self.components.get(&caller) == self.components.get(&callee)
    }
    /// Whether an engine call made while `function` runs, by itself or through what it calls, may
    /// run an event of this program before it returns. Whatever `visit::leaves_call_graph` cannot
    /// rule out may.
    pub fn may_reenter(&self, function: FunctionId) -> bool {
        self.reentering.contains(&function)
    }
    /// Whether an event run that way may call `function` again while it is active: it is reachable
    /// from an entry other than `Start`, which Unity runs once and not from inside another call.
    pub fn reenterable(&self, function: FunctionId) -> bool {
        self.reenterable.contains(&function)
    }
    /// The functions `function` calls directly.
    pub fn callees(&self, function: FunctionId) -> &[FunctionId] {
        self.callees.get(&function).map_or(&[], Vec::as_slice)
    }
    pub fn reachable_from(
        &self,
        roots: impl IntoIterator<Item = FunctionId>,
    ) -> HashSet<FunctionId> {
        self.reachable_from_in(roots, |_| true)
    }

    /// The runtime field and persistent bootstrap call closure within the
    /// bodies a consumer actually follows. An omitted caller cannot prove
    /// that a callee's arguments are supplied by the program.
    pub fn reachable_from_initialisers(
        &self,
        included: impl Fn(FunctionId) -> bool,
    ) -> HashSet<FunctionId> {
        self.reachable_from_in(self.initialiser_roots.iter().copied(), included)
    }

    /// Every body the array origin/density proof covers: entry/module/behaviour-method
    /// reachability and the actual runtime field/persistent initializer call closure.
    /// Why composed here: constructors and their callees can execute from entry initializers
    /// without a call expression inside an event, while uncalled constructors stay outside.
    pub fn retained_with_initialisers(&self) -> HashSet<FunctionId> {
        let mut bodies = self.retained.clone();
        bodies.extend(self.reachable_from_initialisers(|_| true));
        bodies
    }

    /// The lowered dispatch members whose incoming invocations a consumer actually follows.
    ///
    /// A view's metadata names possible dispatch targets, not an extra host entry, after
    /// lowering has materialized ordinary dispatch as project calls. Indirect callable
    /// storage is a separate origin boundary: following the apparent body cannot prove
    /// its captured receiver identity. Other implicit entries, constructors and uncalled
    /// targets stay open. A missing body anywhere on an incoming
    /// path cannot establish that all of a member's arguments were seen.
    pub fn closed_lowered_dispatch_members(
        &self,
        program: &Program,
        included: impl Fn(FunctionId) -> bool,
    ) -> HashSet<FunctionId> {
        let members = view_functions(program);
        if members.is_empty() {
            return HashSet::default();
        }
        let mut open = open_functions_following_dispatch(program);
        open.extend(indirect_view_functions(program));
        let initials = self.reachable_from_initialisers(|_| true);
        // Keep the actual event/module/retained callers, initializer callers and
        // implicit entrances. A dead body which cannot run is not an additional
        // incoming invocation; an omitted body on any real path is.
        let implicit = self.reachable_from(
            open.iter()
                .copied()
                .filter(|id| program.functions.contains_key(id)),
        );
        let omitted = self.reachable_from(program.functions.keys().copied().filter(|id| {
            !included(*id) && (self.retained(*id) || initials.contains(id) || implicit.contains(id))
        }));
        members
            .into_iter()
            .filter(|id| {
                !open.contains(id)
                    && included(*id)
                    && (self.entry_reachable(*id) || initials.contains(id))
                    && !omitted.contains(id)
            })
            .collect()
    }

    fn reachable_from_in(
        &self,
        roots: impl IntoIterator<Item = FunctionId>,
        included: impl Fn(FunctionId) -> bool,
    ) -> HashSet<FunctionId> {
        let mut seen = HashSet::default();
        let mut pending: Vec<_> = roots.into_iter().collect();
        while let Some(id) = pending.pop() {
            if included(id) && seen.insert(id) {
                pending.extend(self.callees[&id].iter().copied());
            }
        }
        seen
    }
}
/// Borrowed program and its exact indexed graph. Scoped queries cannot use a different generation's
/// bodies with this graph.
pub struct CallScopes<'p> {
    program: &'p Program,
    graph: std::sync::Arc<Analysis>,
    /// What `visit::leaves_call_graph` answered for each body already asked about.
    leaves: std::cell::RefCell<HashMap<FunctionId, bool>>,
}

impl<'p> CallScopes<'p> {
    pub fn new(program: &'p Program) -> Self {
        Self::from_index(&flow::Index::build(program))
    }

    pub fn from_index(index: &flow::Index<'p>) -> Self {
        Self {
            program: index.program(),
            graph: index.project_call_graph(),
            leaves: Default::default(),
        }
    }

    pub fn entry_reachable(&self, function: FunctionId) -> bool {
        self.graph.entry_reachable(function)
    }

    /// The functions reached by a call whose indexed bodies stay in the known call graph, using
    /// the existing `visit::leaves_call_graph` predicate. This is a callable scope: it does not
    /// cover storage initialization that a host entry performs before invoking its wrapper, and
    /// says nothing about native faults or whether a body has other effects.
    pub fn closed_call(&self, function: FunctionId) -> Option<HashSet<FunctionId>> {
        self.program.functions.get(&function)?;
        let reached = self.graph.reachable_from([function]);
        reached
            .iter()
            .all(|id| !self.leaves(*id))
            .then_some(reached)
    }

    /// Whether the body of `function` leaves the call graph, or there is no body to read.
    fn leaves(&self, function: FunctionId) -> bool {
        *self.leaves.borrow_mut().entry(function).or_insert_with(|| {
            self.program
                .functions
                .get(&function)
                .is_none_or(visit::leaves_call_graph)
        })
    }
}

/// Functions proved to run only while the modules are evaluated. Module calls alone do not
/// distinguish a function that an entry, a field initializer or a later promise reaction also
/// enters. Keep every other body as a possible entrance, even a dormant one, and keep bodies
/// that may leave the known graph and their callees: their writes can outlive initialization.
pub fn module_initialization_only(index: &flow::Index<'_>) -> HashSet<FunctionId> {
    let program = index.program();
    let graph = index.project_call_graph();
    let roots: Vec<_> = index
        .module_calls()
        .iter()
        .filter(|site| index.unit(site.unit).kind == flow::UnitKind::ModuleInitialisers)
        .map(|site| site.callee)
        .collect();
    // An initializer whose entrance has no indexed body cannot prove a closed phase.
    if roots.iter().any(|id| !program.functions.contains_key(id)) {
        return HashSet::default();
    }
    let initializing = graph.reachable_from(roots);
    let mut outside = open_functions(program);
    outside.extend(
        program
            .functions
            .values()
            .filter(|function| {
                !initializing.contains(&function.id)
                    || function.is_async
                    || graph.may_reenter(function.id)
            })
            .map(|function| function.id),
    );
    outside.extend(
        index
            .initialiser_calls()
            .iter()
            .chain(index.ready_calls())
            .map(|site| site.callee),
    );
    outside.extend(
        index
            .project_calls()
            .filter(|site| matches!(index.unit(site.unit).kind, flow::UnitKind::Handler { .. }))
            .map(|site| site.callee),
    );
    // An open identity without an indexed body cannot prove a closed initialization phase.
    if outside.iter().any(|id| !program.functions.contains_key(id)) {
        return HashSet::default();
    }
    let outside = graph.reachable_from(outside);
    initializing.difference(&outside).copied().collect()
}

/// The existing complete direct-call census excludes open/implicit and unproved
/// entries. It is built only on demand for authenticated capture parameter reads.
pub struct CaptureEntries<'p> {
    owners: crate::HashMap<crate::BindingId, Option<(crate::FunctionId, usize)>>,
    entries: crate::HashMap<crate::FunctionId, Vec<(&'p Expr, &'p [Expr])>>,
}

impl<'p> CaptureEntries<'p> {
    pub fn of(program: &'p crate::Program) -> Self {
        Self::from_index(&crate::flow::Index::build(program))
    }

    pub fn from_index(index: &crate::flow::Index<'p>) -> Self {
        let program = index.program();
        let entries = fixed_body_entries(
            index,
            |kind| kind == CallableKind::FreeFunction,
            BodyEntrance::RequiredSync,
        );
        let mut owners = crate::HashMap::default();
        for function in program
            .functions
            .values()
            .filter(|function| entries.contains_key(&function.id))
        {
            for (position, parameter) in function.parameters.iter().enumerate() {
                if program.capture_parameters.contains_key(&parameter.binding)
                    && !program.source_parameters.contains(&parameter.binding)
                {
                    owners
                        .entry(parameter.binding)
                        .and_modify(|old| *old = None)
                        .or_insert(Some((function.id, position)));
                }
            }
        }
        Self { owners, entries }
    }
    /// Complete checked fixed calls of an ordinary closed body. Capture and
    /// ordinary argument observers share these exact actual argument arrays;
    /// the body need not itself own a selected capture.
    pub fn fixed_body_calls(&self, function: FunctionId) -> Option<&[(&'p Expr, &'p [Expr])]> {
        self.entries.get(&function).map(Vec::as_slice)
    }

    /// All real fixed direct arguments for the unique capture parameter owner.
    pub fn arguments(
        &self,
        binding: BindingId,
    ) -> Option<(FunctionId, impl Iterator<Item = Option<&'p Expr>> + '_)> {
        let (function, entries) = self.call_arguments(binding)?;
        Some((function, entries.map(|(_, argument)| argument)))
    }

    /// Each actual fixed direct call and the argument at this exact capture slot.
    pub fn call_arguments(
        &self,
        binding: BindingId,
    ) -> Option<(
        FunctionId,
        impl Iterator<Item = (&'p Expr, Option<&'p Expr>)> + '_,
    )> {
        let &(function, position) = self.owners.get(&binding)?.as_ref()?;
        let calls = self.fixed_body_calls(function)?;
        Some((
            function,
            calls
                .iter()
                .map(move |(call, arguments)| (*call, arguments.get(position))),
        ))
    }
}

/// Every indexed entrance of an ordinary synchronous free function must be observed before the
/// callee can depend on a fact about its parameters. The values here are the real call nodes; no
/// fact follows just because the site's target or type looks like the declaration.
pub fn ordinary_body_entries<'p>(index: &flow::Index<'p>) -> HashMap<FunctionId, Vec<&'p Expr>> {
    body_entries(
        index,
        |kind| kind == CallableKind::FreeFunction,
        BodyEntrance::RequiredSync,
    )
}

/// The complete checked fixed-argument entrance census for direct result
/// producers. Static calls have a separate checked declaration anchor; this
/// does not extend the free-only capture-parameter domain.
pub fn fixed_result_body_entries<'p>(index: &flow::Index<'p>) -> FixedBodyEntries<'p> {
    fixed_body_entries(
        index,
        |kind| {
            matches!(
                kind,
                CallableKind::FreeFunction | CallableKind::StaticMethod
            )
        },
        BodyEntrance::Result,
    )
}

/// Fixed actual required parameter entrances. Unlike a synchronous result
/// or capture query, an async body also has ordinary input storage on its
/// initial call; this does not assert anything about the Promise it returns.
pub fn fixed_parameter_body_entries<'p>(index: &flow::Index<'p>) -> FixedBodyEntries<'p> {
    fixed_body_entries(
        index,
        |kind| {
            matches!(
                kind,
                CallableKind::FreeFunction
                    | CallableKind::StaticMethod
                    | CallableKind::InstanceMethod
            )
        },
        BodyEntrance::RequiredInputs,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyEntrance {
    RequiredSync,
    Result,
    RequiredInputs,
}

pub type FixedBodyEntries<'p> = HashMap<FunctionId, Vec<(&'p Expr, &'p [Expr])>>;

fn fixed_body_entries<'p>(
    index: &flow::Index<'p>,
    allowed: impl Fn(CallableKind) -> bool,
    entrance: BodyEntrance,
) -> FixedBodyEntries<'p> {
    let program = index.program();
    body_entries(index, allowed, entrance)
        .into_iter()
        .filter_map(|(function, calls)| {
            let declaration = program.functions.get(&function)?;
            let arguments = calls
                .iter()
                .map(|call| {
                    index
                        .checked_fixed_project_arguments(
                            call.id,
                            function,
                            declaration.kind,
                            declaration.parameters.len(),
                        )
                        .map(|arguments| (*call, arguments))
                })
                .collect::<Option<Vec<_>>>()?;
            Some((function, arguments))
        })
        .collect()
}

fn body_entries<'p>(
    index: &flow::Index<'p>,
    allowed: impl Fn(CallableKind) -> bool,
    entrance: BodyEntrance,
) -> HashMap<FunctionId, Vec<&'p Expr>> {
    let program = index.program();
    let mut excluded = open_functions(program);
    let mut entries: HashMap<FunctionId, Vec<&Expr>> = HashMap::default();
    let ordinary_body = |function: &Function| {
        (entrance == BodyEntrance::RequiredInputs || !function.is_async)
            && function.object_fields.is_none()
    };
    let plain_body = |function: &Function| {
        ordinary_body(function)
            && function
                .parameters
                .iter()
                .all(|p| matches!(p.initialization, ParameterInit::Required))
    };
    for site in index.project_calls() {
        if excluded.contains(&site.callee) {
            continue;
        }
        let caller = match index.unit(site.unit).kind {
            flow::UnitKind::Function(caller) => program.functions.get(&caller),
            _ => None,
        };
        let callee = program.functions.get(&site.callee);
        // Result producers need fixed supplied operands at their actual
        // invocation, not required formals on the enclosing caller. A call
        // during caller initialization does not enter the ordinary body.
        let caller_expression = caller.and_then(|caller| match entrance {
            BodyEntrance::Result if ordinary_body(caller) => {
                index.checked_body_project_call(caller.id, site.expr)
            }
            BodyEntrance::RequiredSync | BodyEntrance::RequiredInputs if plain_body(caller) => {
                index.checked_direct_project_call(site.expr)
            }
            _ => None,
        });
        if site.kind == flow::CallKind::Call
            && callee.is_some_and(|f| allowed(f.kind) && plain_body(f))
            && let Some(expression) = caller_expression
            && matches!(
                &expression.kind,
                ExprKind::Call { target: CallTarget::Project { kind, .. }, arguments, .. }
                    if callee.is_some_and(|f| f.kind == *kind && f.parameters.len() == arguments.len())
            )
        {
            entries.entry(site.callee).or_default().push(expression);
        } else {
            excluded.insert(site.callee);
            entries.remove(&site.callee);
        }
    }
    entries
}

/// The functions that something other than a direct `CallTarget::Project` call can enter, so that
/// no list of call sites gives their arguments: an event the host raises, a constructor (reached
/// by `new`), a member a view dispatches to, a helper the emitter calls without a call
/// expression in the IR, and a behaviour call helper, whose values the other behaviour chooses.
pub fn open_functions(program: &Program) -> HashSet<FunctionId> {
    let mut open = open_functions_following_new(program);
    open.extend(program.objects.constructors.values().copied());
    open.extend(
        program
            .functions
            .values()
            .filter(|function| function.kind == CallableKind::Constructor)
            .map(|function| function.id),
    );
    open
}
/// A body has an actual possible entrance when the program enters it without a
/// direct call, or any indexed call (including a dead caller or an initializer)
/// names it. This is deliberately not transitive reachability: a nominally dormant
/// caller cannot prove that a body it names will never execute.
pub fn entered_functions(index: &flow::Index<'_>) -> HashSet<FunctionId> {
    let mut entered = open_functions(index.program());
    entered.extend(index.project_calls().map(|site| site.callee));
    entered
}

/// An authenticated private body with no possible named entrance has no global effects only
/// while the remaining program is closed to other host/reaction entrances. Public/default
/// visibility remains a possible method entry even in a selected-method compilation.
pub fn unentered_private_methods(index: &flow::Index<'_>) -> HashSet<FunctionId> {
    let program = index.program();
    if program.private_instance_methods.is_empty() {
        return HashSet::default();
    }
    let entered = entered_functions(index);
    let candidates: HashSet<_> = program
        .private_instance_methods
        .difference(&entered)
        .copied()
        .filter(|id| {
            program
                .functions
                .get(id)
                .is_some_and(|f| f.kind == CallableKind::InstanceMethod)
        })
        .collect();
    if candidates.is_empty() {
        return candidates;
    }
    let graph = index.project_call_graph();
    if entered.iter().any(|id| !program.functions.contains_key(id))
        || program
            .functions
            .keys()
            .any(|id| !candidates.contains(id) && graph.may_reenter(*id))
        || visit::initializers_leave_call_graph(program)
    {
        return HashSet::default();
    }
    candidates
}

/// `open_functions` for an analysis of a lowered program that reads the arguments of every call
/// expression: the helpers a view dispatches through are functions whose bodies call the
/// implementations, so their calls give a view member its arguments as a direct call does.
pub fn open_functions_following_dispatch(program: &Program) -> HashSet<FunctionId> {
    let mut open = entered_without_call(program);
    open.extend(program.objects.constructors.values().copied());
    open.extend(
        program
            .functions
            .values()
            .filter(|function| function.kind == CallableKind::Constructor)
            .map(|function| function.id),
    );
    open
}
/// `open_functions` for an analysis that reads the arguments of `new` itself
/// (`NewTarget::Constructor` and `NewTarget::Ready`), which are the only ways a constructor is
/// entered: such an analysis treats a constructor like any function a call names.
pub fn open_functions_following_new(program: &Program) -> HashSet<FunctionId> {
    let mut open = entered_without_call(program);
    open.extend(view_functions(program));
    open
}
/// `open_functions_following_new` without the view members: what keeps a body as it is. A direct
/// call of a view member can still be given a copy of it.
pub fn entered_without_call(program: &Program) -> HashSet<FunctionId> {
    let mut entered: HashSet<FunctionId> = program.entry_ids().collect();
    entered.extend(implicit_functions(program));
    entered.extend(&program.behaviour_call_helpers);
    entered.extend(&program.checked_results);
    entered
}
/// Every function a call names, in the program and in the texts that may be written into it.
pub fn named_calls(
    program: &Program,
    json_this: &HashMap<(u32, u32), Vec<(ShapeId, ExprKind)>>,
) -> HashSet<FunctionId> {
    let mut named = flow::named_calls(program);
    let mut visitor = visit::ExplicitProjectCalls(&mut named);
    for (_, text) in json_this.values().flatten() {
        visit::Visit::expr(
            &mut visitor,
            &Expr {
                id: ExprId(0),
                origin: Origin::default(),
                kind: text.clone(),
            },
        );
    }
    named
}

fn ordinary_view_demand(program: &Program) -> HashSet<FunctionId> {
    let mut demand = named_calls(program, &program.objects.json_this);
    demand.extend(open_functions_following_dispatch(program));
    demand.extend(indirect_view_functions(program));
    demand
}

/// Leave storage dispatch and optional presence intact. A plain method with no
/// named helper use has no dispatch branch, even when its layout is constructed.
/// Keep the layout itself: downcasts and header tests still refer to it.
pub fn retain_demanded_methods(program: &mut Program, adoption: &HashSet<FunctionId>) {
    if program.objects.views.is_empty() {
        return;
    }
    let mut demand = ordinary_view_demand(program);
    demand.extend(adoption.iter().copied());
    for view in program.objects.views.values_mut() {
        view.members.retain(|_, member| match member {
            ViewMember::Method {
                function,
                present: None,
                ..
            } => demand.contains(function),
            ViewMember::Method {
                present: Some(_), ..
            }
            | ViewMember::Field { .. } => true,
        });
        for targets in view.implementations.values_mut() {
            targets.retain(|id, _| view.members.contains_key(id));
        }
    }
}

pub fn pre_dispatch_entries(
    program: &Program,
    adoption: &HashSet<FunctionId>,
) -> HashSet<FunctionId> {
    if adoption.is_empty() {
        let mut entered = open_functions(program);
        entered.extend(named_calls(program, &program.objects.json_this));
        return entered;
    }
    // An adoption-only retained helper is not an ordinary callable entrance.
    // All other existing named/implicit/indirect entrances remain ordinary.
    let ordinary = ordinary_view_demand(program);
    let mut entered = ordinary.clone();
    for view in program.objects.views.values() {
        collect_view_functions(
            view,
            |id| match view.members.get(&id) {
                Some(ViewMember::Method {
                    function, present, ..
                }) => {
                    present.is_some() || !adoption.contains(function) || ordinary.contains(function)
                }
                Some(ViewMember::Field { .. }) | None => true,
            },
            &mut entered,
        );
    }
    entered
}

/// The functions a view names: the members it dispatches through and the implementations of them.
pub fn view_functions(program: &Program) -> HashSet<FunctionId> {
    let mut named = HashSet::default();
    for view in program.objects.views.values() {
        collect_view_functions(view, |_| true, &mut named);
    }
    named
}

/// Function-value dispatch and view members backed by a function-valued field have
/// an indirect callable-storage entrance, even when lowering names a concrete body.
pub fn indirect_view_functions(program: &Program) -> HashSet<FunctionId> {
    let mut named = HashSet::default();
    for view in program.objects.views.values() {
        let mut indirect: HashSet<_> = view
            .members
            .iter()
            .filter_map(|(id, member)| {
                matches!(
                    member,
                    ViewMember::Method {
                        function_value: true,
                        ..
                    }
                )
                .then_some(*id)
            })
            .collect();
        indirect.extend(
            view.implementations
                .values()
                .flat_map(|members| members.iter())
                .filter_map(|(id, target)| {
                    matches!(target, ViewTarget::FieldCall(_)).then_some(*id)
                }),
        );
        collect_view_functions(view, |id| indirect.contains(&id), &mut named);
    }
    named
}

fn collect_view_functions(
    view: &crate::View,
    included: impl Fn(crate::ViewMemberId) -> bool,
    named: &mut HashSet<FunctionId>,
) {
    for (id, member) in &view.members {
        if !included(*id) {
            continue;
        }
        match member {
            ViewMember::Field { get, set, .. } => named.extend(std::iter::once(*get).chain(*set)),
            ViewMember::Method {
                function, present, ..
            } => {
                named.insert(*function);
                named.extend(*present);
            }
        }
    }
    for (id, target) in view
        .implementations
        .values()
        .flat_map(|members| members.iter())
    {
        if !included(*id) {
            continue;
        }
        match target {
            ViewTarget::Field(_) | ViewTarget::FieldCall(_) | ViewTarget::Absent => {}
            ViewTarget::Method(function)
            | ViewTarget::Getter(function)
            | ViewTarget::Setter(function) => {
                named.insert(*function);
            }
            ViewTarget::Accessors { getter, setter } => named.extend([*getter, *setter]),
        }
    }
}
/// Calls emitted by the backend without a direct project-call expression in HIR.
pub fn implicit_functions(program: &Program) -> impl Iterator<Item = FunctionId> + '_ {
    [
        program.number_text,
        program.number_integer_text,
        program.number_fixed,
        program.number_exponential,
        program.number_precision,
        program.string_chars,
        program.number_parse,
        program.number_from_string,
    ]
    .into_iter()
    .flatten()
    .chain(
        program
            .bigint_helpers
            .into_iter()
            .flat_map(crate::BigIntHelpers::functions),
    )
}
/// The functions the backend calls without a call expression, whose parameters take any value in
/// the analysis: the Number printer only where the backend has found a call of that kind.
pub fn unconstrained_functions(program: &Program) -> impl Iterator<Item = FunctionId> + '_ {
    implicit_functions(program)
        .filter(|function| program.implicit_number_text || Some(*function) != program.number_text)
}

pub fn analyze(program: &Program) -> Analysis {
    view(program, &flow::Index::build(program))
}

/// The call graph of `program` as the index of `program` sees it.
pub fn view(program: &Program, index: &flow::Index<'_>) -> Analysis {
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    let mut result = Analysis {
        initialiser_roots: index
            .initialiser_calls()
            .iter()
            .map(|site| site.callee)
            .filter(|id| program.functions.contains_key(id))
            .collect(),
        ..Analysis::default()
    };
    result.initialiser_roots.sort_unstable();
    result.initialiser_roots.dedup();
    for id in &ids {
        result.callees.insert(*id, index.callees(*id).to_vec());
        result.components.insert(*id, index.component(*id));
        if index.recursive(*id) {
            result.recursive.insert(*id);
        }
    }
    let mut callers: HashMap<FunctionId, Vec<FunctionId>> = HashMap::default();
    for id in &ids {
        for callee in index.callees(*id) {
            callers.entry(*callee).or_default().push(*id);
        }
    }
    let mut pending: Vec<FunctionId> = ids
        .iter()
        .copied()
        .filter(|id| visit::leaves_call_graph(&program.functions[id]))
        .collect();
    while let Some(function) = pending.pop() {
        if result.reentering.insert(function) {
            pending.extend(callers.get(&function).into_iter().flatten().copied());
        }
    }
    let mut pending: Vec<FunctionId> = program
        .entries
        .iter()
        .filter(|entry| entry.label != EntryLabel::Event(Event::START))
        .map(|entry| entry.method)
        .collect();
    while let Some(function) = pending.pop() {
        if result.reenterable.insert(function) {
            pending.extend(index.callees(function).iter().copied());
        }
    }
    let mut pending: Vec<FunctionId> = program.entry_ids().collect();
    pending.extend(index.module_calls().iter().map(|call| call.callee));
    while let Some(function) = pending.pop() {
        if result.entry_reachable.insert(function) {
            pending.extend(index.callees(function).iter().copied());
        }
    }
    let methods: Vec<FunctionId> = program
        .functions
        .values()
        .filter(|function| function.kind == CallableKind::InstanceMethod)
        .map(|function| function.id)
        .collect();
    result.method_reachable = result.reachable_from(methods.iter().copied());
    result.retained = result.entry_reachable.clone();
    result.retained.extend(&result.method_reachable);
    let mut called_outside_component = HashSet::default();
    for caller in &result.retained {
        let component = result.components.get(caller);
        for &callee in result.callees(*caller) {
            if result.components.get(&callee) != component {
                called_outside_component.insert(callee);
            }
        }
    }
    result.called_outside_component = called_outside_component;
    result
}
