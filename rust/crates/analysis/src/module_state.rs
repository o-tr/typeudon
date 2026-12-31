//! Which module variables and static fields can hold something else after their initializer ran.
//! Every program evaluates the modules it links for itself, so such state is not the one object
//! that ECMAScript gives the behaviours that import the module.
use crate::effects::{CacheProof, CacheValue, OperandWrite, cache_receipt, host_written_operands};
use crate::escape::{Escape, NO_FUNCTION, Site};
use crate::hir::{
    flow,
    visit::{self, Visit},
    *,
};
use crate::host_effects::{computes_only, host_effect};
use typeudon_hir::actions::{Action, action_with};
use typeudon_hir::budget::{CompilationBudget, Resource};
use typeudon_hir::{HashMap, HashSet};

/// How the value of a module variable can differ from what its initializer left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// The variable itself is assigned.
    Assigned,
    /// Something writes an object, array or map it holds.
    Written,
    /// It holds an object that goes where the writes and comparisons of it cannot be followed.
    Unfollowed,
}

/// A module variable the program's running code names, directly or through the initializer of
/// another one it names.
#[derive(Debug)]
pub struct Use {
    pub binding: BindingId,
    pub change: Option<Change>,
    /// Whether two evaluations of the modules can give it different values.
    pub varies: bool,
    /// Concrete lazy provider value, equal in every normal unfilled/filled invocation.
    /// Other programs must provide the same receipt, and escape/publication still applies.
    pub lazy_value: Option<CacheValue>,
    /// The module code beside its own declaration that wrote it, or wrote what it was computed
    /// from, by where that code starts and in the order it runs. A program that links other
    /// code, or links it in another order, can hold another value.
    pub initialized_by: Vec<u32>,
}

/// What one body does with module variables and storage.
#[derive(Default)]
struct Body {
    named: HashSet<BindingId>,
    /// The locals the code declares, reads or assigns.
    locals: HashSet<BindingId>,
    assigned: HashSet<BindingId>,
    /// Direct readers and writers of each module slot; a caller of a provider
    /// is not a direct observer of its unfilled value.
    module_users: HashMap<BindingId, HashSet<FunctionId>>,
    /// The receivers of the writes, with the function that writes; `None` is its `this`.
    written: Vec<(FunctionId, Option<Expr>, OperandWrite)>,
    maps: Vec<MapWrite>,
    /// The functions of the program the code calls.
    entered: Vec<FunctionId>,
    /// Whether it asks the host for something that another run answers differently.
    varies: bool,
}

struct MapWrite {
    kind: MapType,
    function: FunctionId,
    receiver: Option<Expr>,
}

/// Map identity lives outside ordinary array/object storage sites.
struct MapOrigins {
    kind: MapType,
    owners: Vec<ExprId>,
    closed: bool,
}

impl MapOrigins {
    fn new(kind: MapType, (owners, closed): (Vec<ExprId>, bool)) -> Self {
        Self {
            kind,
            closed: closed && !owners.is_empty(),
            owners,
        }
    }

    fn may_alias(&self, other: &Self) -> bool {
        // Even a mixed receiver can name a known allocation. For unknown
        // alternatives retain the conservative type fallback.
        self.owners.iter().any(|owner| other.owners.contains(owner))
            || (self.kind == other.kind && !(self.closed && other.closed))
    }
}

#[derive(Default)]
struct ScalarMaps<'a> {
    escape: Option<&'a Escape>,
    bindings: Vec<(BindingId, MapOrigins)>,
}

impl<'a> ScalarMaps<'a> {
    fn collect(program: &Program, semantic: impl Fn() -> &'a Escape) -> Self {
        let mut maps = Self::default();
        for module in &program.modules {
            if let Some(PayloadKind::Map(kind)) = module.binding.declared.payload
                && scalar_map(kind)
            {
                let id = module.binding.id;
                let escape = *maps.escape.get_or_insert_with(&semantic);
                maps.bindings
                    .push((id, MapOrigins::new(kind, escape.module_map_owners(id))));
            }
        }
        maps
    }

    fn written_by(&self, body: &Body) -> HashSet<BindingId> {
        let mut touched = HashSet::default();
        let Some(escape) = self.escape else {
            return touched;
        };
        for write in &body.maps {
            let owners = write
                .receiver
                .as_ref()
                .map(|receiver| escape.map_owners(write.function, receiver))
                .unwrap_or_default();
            let targets = MapOrigins::new(write.kind, owners);
            for (id, origins) in &self.bindings {
                if origins.may_alias(&targets) {
                    touched.insert(*id);
                }
            }
        }
        touched
    }
}

impl Body {
    fn writes(&self) -> bool {
        !(self.assigned.is_empty() && self.written.is_empty() && self.maps.is_empty())
    }
}

struct Inventory<'p> {
    constructors: &'p HashMap<ShapeId, FunctionId>,
    lazy_slots: HashSet<BindingId>,
}

struct Collect<'p> {
    inventory: &'p Inventory<'p>,
    /// `NO_FUNCTION` for an initializer.
    function: FunctionId,
    constructor: bool,
    body: &'p mut Body,
}

impl Collect<'_> {
    fn record_module_user(&mut self, binding: BindingId) {
        if self.inventory.lazy_slots.contains(&binding) {
            self.body
                .module_users
                .entry(binding)
                .or_default()
                .insert(self.function);
        }
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Module(binding) => {
                self.body.named.insert(*binding);
                self.body.assigned.insert(*binding);
                self.record_module_user(*binding);
            }
            Place::Index { array, .. } => self.write(Some(array)),
            Place::Field { receiver, .. } => {
                // A constructor writes the object it is building, which no one holds yet.
                let receiver = receiver.as_deref();
                if !(self.constructor
                    && receiver.is_none_or(|receiver| matches!(receiver.kind, ExprKind::This)))
                {
                    self.write(receiver);
                }
            }
            Place::Local(binding) => {
                self.body.locals.insert(*binding);
            }
        }
    }
    fn host(&mut self, host: &HostCall, call: &Expr) {
        let effect = host_effect(host);
        // A member of the engine computed from its operands answers alike wherever it runs.
        self.body.varies |=
            effect.varies && !matches!(host, HostCall::Native(member) if computes_only(*member));
        let map_write = matches!(
            effect.map_iteration,
            MapIteration::Sets | MapIteration::Removes
        );
        if let ExprKind::Call { receiver, .. } = &call.kind {
            // A Map is no array, so `array_change` does not name it.
            if map_write {
                if let HostCall::Map(kind, _) = host {
                    self.body.maps.push(MapWrite {
                        kind: *kind,
                        function: self.function,
                        receiver: receiver.as_deref().cloned(),
                    });
                }
                receiver
                    .iter()
                    .for_each(|receiver| self.write(Some(receiver)));
            }
            // Why not where the call only leaves others possible: the code of the program it runs
            // is read where that code is.
            for (operand, write) in host_written_operands(call, host) {
                self.body
                    .written
                    .push((self.function, Some(operand.clone()), write));
            }
        }
    }
    fn write(&mut self, receiver: Option<&Expr>) {
        self.body
            .written
            .push((self.function, receiver.cloned(), OperandWrite::Direct));
    }
}

impl Visit for Collect<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                let declared = declarations.iter().map(|declared| declared.binding.id);
                self.body.locals.extend(declared);
            }
            StmtKind::ForOf { binding, .. } => {
                self.body.locals.insert(binding.id);
            }
            StmtKind::Block(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        if let Some(binding) = module_read(expr) {
            self.body.named.insert(binding);
            self.record_module_user(binding);
        }
        self.body.locals.extend(local_read(expr));
        match action_with(expr, self.inventory.constructors) {
            Action::Write(target) => self.place(target),
            Action::Host(host) => self.host(host, expr),
            Action::Enter(function, _) => self.body.entered.push(function),
            Action::NativeRead(member) => self.body.varies |= !computes_only(member),
            Action::Nothing
            | Action::Construct(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => {}
        }
        visit::walk_expr(self, expr);
    }
}

/// What one declaration or module statement does when it is evaluated, through what it calls.
struct Root {
    /// The variable a declaration initializes; a statement initializes none.
    declares: Option<BindingId>,
    start: u32,
    body: Body,
    /// `Body::locals` of the code itself, which carry values from one statement of a run to the
    /// next.
    locals: HashSet<BindingId>,
}

fn root(
    program: &Program,
    inventory: &Inventory<'_>,
    graph: &typeudon_hir::call_graph::Analysis,
    declares: Option<BindingId>,
    start: u32,
    function: FunctionId,
    visit: impl FnOnce(&mut Collect),
) -> Root {
    let mut body = Body::default();
    visit(&mut Collect {
        inventory,
        function,
        constructor: false,
        body: &mut body,
    });
    let locals = std::mem::take(&mut body.locals);
    for id in graph.reachable_from(std::mem::take(&mut body.entered)) {
        let function = &program.functions[&id];
        visit::function(
            &mut Collect {
                inventory,
                function: id,
                constructor: function.kind == CallableKind::Constructor,
                body: &mut body,
            },
            function,
        );
    }
    Root {
        declares,
        start,
        body,
        locals,
    }
}

/// The declarations and statements of the modules, in the order they are evaluated.
fn roots(
    program: &Program,
    inventory: &Inventory<'_>,
    initializing: &HashSet<FunctionId>,
    graph: &typeudon_hir::call_graph::Analysis,
) -> Vec<Root> {
    let mut roots = Vec::new();
    for module in &program.modules {
        // A run of statements is one function, which can hold the statements of several files.
        match module_call(&module.initializer).filter(|id| initializing.contains(id)) {
            Some(id) => {
                for statement in &program.functions[&id].body.statements {
                    roots.push(root(
                        program,
                        inventory,
                        graph,
                        None,
                        statement.origin.start,
                        id,
                        |collect| collect.stmt(statement),
                    ));
                }
            }
            None => roots.push(root(
                program,
                inventory,
                graph,
                Some(module.binding.id),
                module.initializer.origin.start,
                NO_FUNCTION,
                |collect| collect.expr(&module.initializer),
            )),
        }
    }
    roots
}

/// The function `expr` calls directly.
fn module_call(expr: &Expr) -> Option<FunctionId> {
    if let ExprKind::Call {
        target: CallTarget::Project { function, .. },
        ..
    } = &expr.kind
    {
        Some(*function)
    } else {
        None
    }
}

/// The local `expr` reads.
fn local_read(expr: &Expr) -> Option<BindingId> {
    if let ExprKind::Local(binding) = &expr.kind {
        Some(*binding)
    } else {
        None
    }
}

/// What module evaluation leaves in each variable, as far as programs can differ in it.
#[derive(Default)]
struct Evaluated {
    /// The variables that another evaluation can leave with another value.
    varying: HashSet<BindingId>,
    /// `Use::initialized_by`, of each variable that has one.
    history: HashMap<BindingId, Vec<u32>>,
}

fn extend_unique(into: &mut Vec<u32>, from: impl IntoIterator<Item = u32>) {
    for start in from {
        if !into.contains(&start) {
            into.push(start);
        }
    }
}

fn evaluated(
    program: &Program,
    roots: &[Root],
    objects: Option<&Objects>,
    maps: &ScalarMaps,
) -> Evaluated {
    let held: Vec<(BindingId, HashSet<Site>)> = objects.map_or_else(Vec::new, |objects| {
        program
            .modules
            .iter()
            .filter(|module| holds_objects(module.binding.declared))
            .map(|module| {
                let id = module.binding.id;
                (id, objects.escape.module_sites(id))
            })
            .collect()
    });
    let mut evaluated = Evaluated::default();
    for root in roots {
        let mut touched = root.body.assigned.clone();
        touched.extend(maps.written_by(&root.body));
        touched.extend(
            root.body
                .written
                .iter()
                .filter_map(|(_, receiver, _)| receiver.as_ref().and_then(module_read)),
        );
        if let Some(objects) = objects {
            let written = objects.written_by(&root.body);
            touched.extend(
                held.iter()
                    .filter(|(_, sites)| !sites.is_disjoint(&written))
                    .map(|(binding, _)| *binding),
            );
        }
        let read = || root.body.named.iter().chain(&root.locals);
        let mut inherited = Vec::new();
        for named in read() {
            if let Some(history) = evaluated.history.get(named) {
                extend_unique(&mut inherited, history.iter().copied());
            }
        }
        // Why sorted: the order a set names them in is not the program's.
        inherited.sort_unstable();
        if root.body.varies || read().any(|named| evaluated.varying.contains(named)) {
            evaluated.varying.extend(root.locals.iter().copied());
            evaluated.varying.extend(root.declares);
            evaluated.varying.extend(touched.iter().copied());
            // Which of them it writes the value into is not followed.
            if root.body.writes() {
                evaluated.varying.extend(root.body.named.iter().copied());
            }
        }
        for binding in touched {
            // Every program that has a variable runs its own declaration.
            if root.declares != Some(binding) {
                let history = evaluated.history.entry(binding).or_default();
                extend_unique(history, inherited.iter().copied());
                extend_unique(history, [root.start]);
            }
        }
        if !inherited.is_empty() {
            for binding in root.declares.iter().chain(&root.locals) {
                let history = evaluated.history.entry(*binding).or_default();
                extend_unique(history, inherited.iter().copied());
            }
        }
    }
    evaluated
}

/// The module variable `expr` reads.
fn module_read(expr: &Expr) -> Option<BindingId> {
    if let ExprKind::Module(binding) = &expr.kind {
        Some(*binding)
    } else {
        None
    }
}

fn inventory(program: &Program) -> Inventory<'_> {
    Inventory {
        constructors: &program.objects.constructors,
        lazy_slots: program
            .modules
            .iter()
            .filter(|module| {
                module.binding.mutable
                    && (module.binding.declared.null || module.binding.declared.undefined)
                    && matches!(
                        typeudon_hir::constant::closed(&module.initializer),
                        Some(
                            typeudon_hir::constant::Constant::Null
                                | typeudon_hir::constant::Constant::Undefined
                        )
                    )
            })
            .map(|module| module.binding.id)
            .collect(),
    }
}

struct Providers<'p, 'i> {
    index: &'i flow::Index<'p>,
    roots: &'i [Root],
    users: &'i HashMap<BindingId, HashSet<FunctionId>>,
    body: &'i Body,
    dispatched: HashSet<FunctionId>,
}

impl Providers<'_, '_> {
    /// All direct accesses must enter the same closed provider, including
    /// initializers. No direct observer may see another copy's unfilled state.
    fn closed(&self, id: BindingId) -> Option<FunctionId> {
        let users = self.users.get(&id)?;
        if users.len() != 1 {
            return None;
        }
        let provider = *users.iter().next()?;
        if provider == NO_FUNCTION
            || self.index.recursive(provider)
            || self.dispatched.contains(&provider)
            || self.roots.iter().any(|root| {
                root.body
                    .module_users
                    .get(&id)
                    .is_some_and(|users| users.iter().any(|user| *user != provider))
            })
        {
            return None;
        }
        Some(provider)
    }

    fn receipt(
        &self,
        program: &Program,
        module: &Declaration,
        objects: Option<&Objects<'_>>,
        certified: &HashMap<FunctionId, CacheProof>,
        meter: &mut typeudon_hir::budget::Meter,
    ) -> Option<CacheProof> {
        let id = module.binding.id;
        let provider = program.functions.get(&self.closed(id)?)?;
        let proof = cache_receipt(provider, module, Some(self.index), certified, meter)?;
        // A structural value is insufficient for objects; match the exact
        // prepublication writes to the existing escape/write authority.
        if holds_objects(module.binding.declared)
            && !objects.is_some_and(|objects| {
                objects.certifies_publication(
                    program,
                    &self.index.project_call_graph(),
                    self.body,
                    PublicationRequest {
                        binding: id,
                        provider: provider.id,
                        proof: &proof,
                    },
                )
            })
        {
            return None;
        }
        Some(proof)
    }
}

/// The uses of module variables by the functions other than `initializing`, which run only while
/// the modules are evaluated.
pub fn uses(
    program: &Program,
    initializing: &HashSet<FunctionId>,
    budget: &CompilationBudget,
) -> Vec<Use> {
    if program.modules.is_empty() {
        return Vec::new();
    }
    let inventory = inventory(program);
    let index = flow::Index::build(program);
    let graph = index.project_call_graph();
    let mut initialization_only = typeudon_hir::call_graph::module_initialization_only(&index);
    initialization_only.extend(initializing);
    let mut body = Body::default();
    for function in program.functions.values() {
        if initialization_only.contains(&function.id) {
            continue;
        }
        let mut collect = Collect {
            inventory: &inventory,
            function: function.id,
            constructor: function.kind == CallableKind::Constructor,
            body: &mut body,
        };
        visit::function(&mut collect, function);
    }
    // A behaviour's fields are initialized by the program that has them, and can hold what the
    // program then writes.
    let mut collect = Collect {
        inventory: &inventory,
        function: NO_FUNCTION,
        constructor: false,
        body: &mut body,
    };
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            collect.expr(value);
        }
    }
    for value in program
        .objects
        .persistent
        .iter()
        .filter_map(|object| object.initializer.as_ref())
    {
        collect.expr(value);
    }
    // What a used variable was initialized from is used too: the two can hold one object, and
    // what its initializer calls can count on the others it names.
    // Only the original synthetic statement functions are split into statement roots. An ordinary
    // helper called by a declaration is part of that declaration's evaluation.
    let roots = roots(program, &inventory, initializing, &graph);
    let mut by_binding: HashMap<BindingId, &Root> = HashMap::default();
    for root in &roots {
        if let Some(binding) = root.declares {
            by_binding.insert(binding, root);
        }
    }
    let mut named = body.named.clone();
    let mut pending: Vec<BindingId> = named.iter().copied().collect();
    while let Some(binding) = pending.pop() {
        let Some(root) = by_binding.get(&binding) else {
            continue;
        };
        for &other in &root.body.named {
            if named.insert(other) {
                pending.push(other);
            }
        }
    }
    let mut objects = program
        .modules
        .iter()
        .any(|module| {
            holds_objects(module.binding.declared)
                && (named.contains(&module.binding.id)
                    || roots.iter().any(|root| root.body.writes()))
        })
        .then(|| Objects::of(program, &initialization_only, &body));
    // A variable that holds an object a used one holds is used too: a module statement can have
    // put it there, where no initializer names it.
    if let Some(objects) = &objects {
        let held: Vec<(BindingId, HashSet<Site>)> = program
            .modules
            .iter()
            .filter(|module| holds_objects(module.binding.declared))
            .map(|module| {
                let sites = objects.escape.module_sites(module.binding.id);
                (module.binding.id, sites)
            })
            .collect();
        let mut reached: HashSet<Site> = held
            .iter()
            .filter(|(binding, _)| named.contains(binding))
            .flat_map(|(_, sites)| sites.iter().copied())
            .collect();
        let mut grew = true;
        while grew {
            grew = false;
            for (binding, sites) in &held {
                if !named.contains(binding) && sites.iter().any(|site| reached.contains(site)) {
                    named.insert(*binding);
                    reached.extend(sites.iter().copied());
                    grew = true;
                }
            }
        }
    }
    let used: Vec<&Declaration> = program
        .modules
        .iter()
        .filter(|module| named.contains(&module.binding.id))
        .collect();
    let maps = if let Some(objects) = &objects
        && (!body.maps.is_empty() || roots.iter().any(|root| !root.body.maps.is_empty()))
    {
        ScalarMaps::collect(program, || &objects.semantic(program, &graph, &body).escape)
    } else {
        ScalarMaps::default()
    };
    let evaluated = evaluated(program, &roots, objects.as_ref(), &maps);
    let written_maps = maps.written_by(&body);
    let mut meter = budget.meter(Resource::Work);
    let providers = Providers {
        index: &index,
        roots: &roots,
        users: &body.module_users,
        body: &body,
        dispatched: if body.module_users.is_empty() {
            HashSet::default()
        } else {
            crate::effects::dispatch_targets(program)
                .into_keys()
                .collect()
        },
    };
    // First certify independent producers, including their complete escape
    // trees. A consumer cannot justify its own source, even via a cycle.
    let mut certified = HashMap::default();
    for module in &used {
        let id = module.binding.id;
        if body.assigned.contains(&id)
            && let Some(provider) = providers.closed(id)
            && let Some(proof) = providers.receipt(
                program,
                module,
                objects.as_ref(),
                &HashMap::default(),
                &mut meter,
            )
        {
            certified.insert(provider, proof);
        }
    }
    used.into_iter()
        .map(|module| {
            let id = module.binding.id;
            let mut lazy_value = None;
            let change = if body.assigned.contains(&id) {
                lazy_value = providers.closed(id).and_then(|provider| {
                    if let Some(proof) = certified.get(&provider) {
                        return (proof.binding == id).then(|| proof.value.clone());
                    }
                    if certified.is_empty() || !holds_objects(module.binding.declared) {
                        return None;
                    }
                    providers
                        .receipt(program, module, objects.as_ref(), &certified, &mut meter)
                        .map(|proof| proof.value)
                });
                lazy_value.is_none().then_some(Change::Assigned)
            } else {
                match module.binding.declared.payload {
                    Some(PayloadKind::Map(map)) if scalar_map(map) => {
                        written_maps.contains(&id).then_some(Change::Written)
                    }
                    _ if let Some(storage) = module.binding.declared.sdk_struct_storage() => body
                        .written
                        .iter()
                        .any(|(_, receiver, write)| {
                            write.changes_struct(storage)
                                && receiver.as_ref().and_then(module_read) == Some(id)
                        })
                        .then_some(Change::Written),
                    _ if holds_objects(module.binding.declared) => {
                        objects.as_mut().and_then(|objects| objects.change(id))
                    }
                    _ => None,
                }
            };
            Use {
                binding: id,
                change,
                varies: evaluated.varying.contains(&id),
                lazy_value,
                initialized_by: evaluated.history.get(&id).cloned().unwrap_or_default(),
            }
        })
        .collect()
}

fn scalar_map(map: MapType) -> bool {
    [map.key, map.value]
        .into_iter()
        .all(|item| matches!(item, MapValueKind::Scalar(_) | MapValueKind::Mixed(_)))
}

fn holds_objects(ty: ValueType) -> bool {
    match ty.payload {
        None | Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_)) => false,
        Some(
            PayloadKind::Unknown
            | PayloadKind::OpaqueNonThenable
            | PayloadKind::View(_)
            | PayloadKind::Builtin(_)
            | PayloadKind::Map(_)
            | PayloadKind::Array(_)
            | PayloadKind::TypedArray(_)
            | PayloadKind::NativeArray(_)
            | PayloadKind::List(_)
            | PayloadKind::ExternalArray(..)
            | PayloadKind::Native(_)
            | PayloadKind::Object(_),
        ) => true,
    }
}

/// Which objects the writes of the program can reach.
type WrittenSites = HashMap<Site, HashSet<(FunctionId, Option<ExprId>)>>;

struct SemanticObjects {
    escape: Escape,
    written: WrittenSites,
}

struct PublicationRequest<'a> {
    binding: BindingId,
    provider: FunctionId,
    proof: &'a CacheProof,
}

struct Objects<'i> {
    initializing: &'i HashSet<FunctionId>,
    escape: Escape,
    written: WrittenSites,
    semantic: std::cell::OnceCell<SemanticObjects>,
}

impl<'i> Objects<'i> {
    fn of(program: &Program, initializing: &'i HashSet<FunctionId>, body: &Body) -> Self {
        let escape = Escape::whole_program(program);
        let written = Self::written_sites(&escape, body);
        Self {
            initializing,
            escape,
            written,
            semantic: std::cell::OnceCell::new(),
        }
    }

    fn written_sites(escape: &Escape, body: &Body) -> WrittenSites {
        let mut written: WrittenSites = HashMap::default();
        for (function, receiver, _) in &body.written {
            let sites = match receiver {
                Some(receiver) => escape.sites(*function, receiver),
                None => escape.this_sites(*function),
            };
            for site in sites {
                written
                    .entry(site)
                    .or_default()
                    .insert((*function, receiver.as_ref().map(|receiver| receiver.id)));
            }
        }
        written
    }

    fn written_by(&self, body: &Body) -> HashSet<Site> {
        body.written
            .iter()
            .flat_map(|(function, receiver, _)| match receiver {
                Some(receiver) => self.escape.sites(*function, receiver),
                None => self.escape.this_sites(*function),
            })
            .collect()
    }

    fn certifies_publication(
        &self,
        program: &Program,
        calls: &crate::call_graph::Analysis,
        body: &Body,
        request: PublicationRequest<'_>,
    ) -> bool {
        if let Some(answer) = self.publication(&self.escape, &self.written, &request) {
            return answer;
        }
        let semantic = self.semantic(program, calls, body);
        self.publication(&semantic.escape, &semantic.written, &request)
            .unwrap_or(false)
    }

    // Share the solve that follows identified containers and constructors
    // between publication proofs and Map ownership.
    fn semantic(
        &self,
        program: &Program,
        calls: &crate::call_graph::Analysis,
        body: &Body,
    ) -> &SemanticObjects {
        self.semantic.get_or_init(|| {
            let escape = self.escape.container_values(program, calls);
            let written = Self::written_sites(&escape, body);
            SemanticObjects { escape, written }
        })
    }

    fn publication(
        &self,
        escape: &Escape,
        written: &WrittenSites,
        request: &PublicationRequest<'_>,
    ) -> Option<bool> {
        let PublicationRequest {
            binding,
            provider,
            proof,
        } = request;
        let tree = escape.module_tree(*binding)?;
        let sites: Option<HashSet<_>> = tree.iter().map(Escape::allocation_expression).collect();
        let Some(sites) = sites else {
            return Some(false);
        };
        if !proof.allocations.is_subset(&sites)
            || !sites
                .difference(&proof.allocations)
                .all(|id| proof.source_records.contains(id))
        {
            return Some(false);
        }
        Some(tree.iter().all(|site| {
            let Some(allocation) = Escape::allocation_expression(site) else {
                return false;
            };
            written.get(site).is_none_or(|writers| {
                writers.iter().all(|(function, receiver)| {
                    function == provider
                        && receiver.is_some_and(|receiver| {
                            proof.pushes.contains(&(allocation, receiver))
                                || proof.dead_pushes.contains(&receiver)
                        })
                })
            }) && (!escape.written_outside(site, self.initializing)
                || escape.prepublication_array_writes(
                    site,
                    *provider,
                    &proof.pushes,
                    &proof.dead_pushes,
                ))
        }))
    }

    fn change(&mut self, binding: BindingId) -> Option<Change> {
        match self.escape.module_tree(binding) {
            None => Some(Change::Unfollowed),
            Some(tree) => tree
                .iter()
                .any(|site| {
                    self.written.contains_key(site)
                        || self.escape.written_outside(site, self.initializing)
                })
                .then_some(Change::Written),
        }
    }
}
