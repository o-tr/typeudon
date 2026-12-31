//! Generate the transfer program for each statement, field initializer and parameter default
//! once. Execute a unit again only when state it read has changed.
//!
//! Why units and not whole functions: a chain `x1 = x2; x2 = x3; ...; xn = []` in one body takes
//! one pass per link when the function is the unit, and each pass reads the whole body again. A
//! unit that did not read what changed is not generated again, so the chain costs one generation
//! per link.
use super::*;
use crate::hir::flow;
use std::collections::BTreeSet;

/// A transfer program contains only HIR identities and operands; whether a transfer produces
/// a fact (and which one) is decided when the configuration executes it.
enum Step<'p> {
    Expr(&'p Expr),
    Bind(BindingId, &'p Expr),
    FieldInitializer(FieldId, &'p Expr),
    Initial(Static, &'p Expr, InitialResidence),
    ForOf(&'p Binding, &'p Expr),
    EndForOf(&'p Expr),
    Return(&'p Expr),
    Throw(&'p Expr),
    /// A `case` compares the discriminant of its `switch` with its test.
    Case(&'p Expr, &'p Expr),
    EnterHandler(&'p PromiseHandler, Option<&'p Expr>),
    HandlerValue(&'p Expr),
    LeaveHandler,
    EnterLoop(StmtId),
    LeaveLoop,
}

struct Unit<'p> {
    function: FunctionId,
    statement: Option<&'p Stmt>,
    /// The loops the root sits in, outermost first.
    loops: Vec<StmtId>,
    steps: Vec<Step<'p>>,
}

impl Unit<'_> {
    fn is_dead(&self, completion: &completion_flow::LiteralIfCompletion) -> bool {
        self.statement
            .is_some_and(|statement| completion.is_dead(self.function, statement))
    }
}

pub(super) fn retain_indexed_if_arms(
    completion: &mut completion_flow::LiteralIfCompletion,
    index: &flow::Index<'_>,
    duplicate_stmts: &HashSet<StmtId>,
) {
    completion.retain_dead_statements(|function, statement| {
        !duplicate_stmts.contains(&statement)
            && index.stmt_unit(statement).is_some_and(|unit| {
                matches!(index.unit(unit).kind, flow::UnitKind::Function(owner) if owner == function)
            })
    });
}

/// The traversal order is part of the transfer program: a declaration flows its initializer
/// after the initializer's effects, and a promise handler is entered between its captures and
/// its body. Nested ordinary statements are separate dependency units; handler statements are
/// part of the enclosing expression's unit.
#[derive(Default)]
struct Plan<'p> {
    steps: Vec<Step<'p>>,
    handlers: usize,
}

impl<'p> Plan<'p> {
    fn expr(&mut self, expr: &'p Expr) {
        self.steps.push(Step::Expr(expr));
        if let ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } = &expr.kind
        {
            self.expr(promise);
            for (handler, source) in [(fulfilled, Some(promise.as_ref())), (rejected, None)] {
                let Some(handler) = handler else { continue };
                self.steps.push(Step::EnterHandler(handler, source));
                self.handlers += 1;
                match &handler.body {
                    PromiseHandlerBody::Expression(value) => {
                        self.expr(value);
                        self.steps.push(Step::HandlerValue(value));
                    }
                    PromiseHandlerBody::Block(block) => {
                        for statement in &block.statements {
                            self.stmt(statement);
                        }
                    }
                }
                self.handlers -= 1;
                self.steps.push(Step::LeaveHandler);
            }
        } else {
            // The shared HIR walker supplies the child order for all ordinary expressions.
            self.children(expr);
        }
    }

    fn declaration(&mut self, declaration: &'p Declaration) {
        self.expr(&declaration.initializer);
        self.steps
            .push(Step::Bind(declaration.binding.id, &declaration.initializer));
    }

    fn statement(&mut self, stmt: &'p Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.declaration(declaration);
                }
            }
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                test,
                update,
                body,
            } => {
                for declaration in declarations {
                    self.declaration(declaration);
                }
                for expr in test.iter().chain(update) {
                    self.expr(expr);
                }
                self.stmt(body);
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.steps.push(Step::ForOf(binding, iterable));
                self.expr(iterable);
                self.steps.push(Step::EndForOf(iterable));
                self.stmt(body);
            }
            StmtKind::Return(Some(value)) => {
                self.expr(value);
                self.steps.push(Step::Return(value));
            }
            StmtKind::Throw(value) => {
                self.expr(value);
                self.steps.push(Step::Throw(value));
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.statement_children(stmt);
                for test in cases.iter().filter_map(|case| case.test.as_ref()) {
                    self.steps.push(Step::Case(discriminant, test));
                }
            }
            _ => self.statement_children(stmt),
        }
    }

    fn stmt(&mut self, stmt: &'p Stmt) {
        if self.handlers == 0 {
            return;
        }
        let looped = is_loop(stmt);
        if looped {
            self.steps.push(Step::EnterLoop(stmt.id));
        }
        self.statement(stmt);
        if looped {
            self.steps.push(Step::LeaveLoop);
        }
    }

    fn child(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Expr(expr) => self.expr(expr),
            visit::Child::Stmt(stmt) => self.stmt(stmt),
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.child(child))
            }
        }
    }

    fn children(&mut self, expr: &'p Expr) {
        visit::for_each_expr_child(expr, |child| self.child(child));
    }

    fn statement_children(&mut self, stmt: &'p Stmt) {
        visit::for_each_stmt_child(stmt, |child| self.child(child));
    }
}

fn is_loop(stmt: &Stmt) -> bool {
    matches!(
        stmt.kind,
        StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
    )
}

fn plan_statement<'p>(
    function: FunctionId,
    stmt: &'p Stmt,
    loops: &mut Vec<StmtId>,
    units: &mut Vec<Unit<'p>>,
) {
    let looped = is_loop(stmt);
    if looped {
        loops.push(stmt.id);
    }
    let mut plan = Plan::default();
    plan.statement(stmt);
    units.push(Unit {
        function,
        statement: Some(stmt),
        loops: loops.clone(),
        steps: plan.steps,
    });
    for child in visit::child_statements(stmt) {
        plan_statement(function, child, loops, units);
    }
    if looped {
        loops.pop();
    }
}

fn plan_function<'p>(id: FunctionId, function: &'p Function, units: &mut Vec<Unit<'p>>) {
    let mut loops = Vec::new();
    if let Some(fields) = &function.object_fields {
        for field in fields {
            if let Some(initializer) = &field.initializer {
                let mut plan = Plan::default();
                plan.expr(initializer);
                plan.steps
                    .push(Step::FieldInitializer(field.identity, initializer));
                units.push(Unit {
                    function: id,
                    statement: None,
                    loops: Vec::new(),
                    steps: plan.steps,
                });
            }
        }
    }
    for parameter in &function.parameters {
        if let ParameterInit::Default(default) = &parameter.initialization {
            let mut plan = Plan::default();
            plan.expr(default);
            plan.steps.push(Step::Bind(parameter.binding, default));
            units.push(Unit {
                function: id,
                statement: None,
                loops: Vec::new(),
                steps: plan.steps,
            });
        }
    }
    for statement in &function.body.statements {
        plan_statement(id, statement, &mut loops, units);
    }
}

fn plan_initializers(program: &Program) -> Vec<Unit<'_>> {
    let mut units = Vec::new();
    fn initial(place: Static, value: &Expr, residence: InitialResidence) -> Unit<'_> {
        let mut plan = Plan::default();
        plan.expr(value);
        plan.steps.push(Step::Initial(place, value, residence));
        Unit {
            function: NO_FUNCTION,
            statement: None,
            loops: Vec::new(),
            steps: plan.steps,
        }
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            let residence = if field.host_writable() {
                InitialResidence::Host
            } else {
                InitialResidence::Kept
            };
            units.push(initial(Static::Field(field.identity), value, residence));
        }
    }
    for object in &program.objects.persistent {
        if let Some(value) = &object.initializer {
            // A constructed persistent receiver is an internal bootstrap
            // slot, not an Inspector or synchronized field. Its initializer
            // has the same own-program extent as an ordinary kept field.
            // Consumers that refuse shared state still use private_statics=false;
            // foreign field reads and explicit publication still consume it.
            let residence = if object.child_slots.is_empty()
                && object.direct_ready_construction(&program.objects).is_some()
            {
                InitialResidence::ReadyRoot
            } else {
                InitialResidence::Kept
            };
            units.push(initial(Static::Field(object.identity), value, residence));
        }
    }
    for module in &program.modules {
        units.push(initial(
            Static::Module(module.binding.id),
            &module.initializer,
            InitialResidence::Kept,
        ));
    }
    units
}

/// The configuration-independent structure of one immutable HIR snapshot. The borrow prevents
/// reuse across rewrites; only requested functions are planned.
pub struct EscapePlan<'p> {
    program: &'p Program,
    functions: HashMap<FunctionId, std::sync::OnceLock<Vec<Unit<'p>>>>,
    initializers: std::sync::OnceLock<Vec<Unit<'p>>>,
}

impl<'p> EscapePlan<'p> {
    pub fn new(program: &'p Program) -> Self {
        Self {
            program,
            functions: program
                .functions
                .keys()
                .map(|id| (*id, std::sync::OnceLock::new()))
                .collect(),
            initializers: std::sync::OnceLock::new(),
        }
    }

    pub fn analyze(&self, config: &Config<'_>) -> Escape {
        Escape::build(self.program, config, false, Some(self))
    }

    /// Only the returned-tree ownership lane needs a checked invocation's fresh result.
    pub(crate) fn analyze_exclusive_returns(
        &self,
        config: &Config<'_>,
        roots: &HashSet<FunctionId>,
        assumed_ends: &HashSet<StmtId>,
    ) -> (Escape, completion_flow::LiteralIfCompletion, Program) {
        let mut cloned = self.program.clone();
        let clone_sites = typeudon_hir_passes::context_clones::per_call_site(&mut cloned, roots);
        let mut reachable = config.reachable.clone();
        reachable.extend(clone_sites.keys().copied());
        let config = &Config {
            reachable: &reachable,
            ..*config
        };
        let plan = EscapePlan::new(&cloned);
        let mut completion = completion_flow::literal_if_completion(&cloned, assumed_ends);
        let index = (completion.has_dead_statements() || cloned.checked_direct_calls.has_direct())
            .then(|| flow::Index::build(&cloned));
        if completion.has_dead_statements()
            && let Some(index) = &index
        {
            let duplicate_stmts: HashSet<_> = index
                .repeated()
                .iter()
                .filter_map(|repeated| match repeated {
                    flow::Repeated::Stmt(statement) => Some(*statement),
                    _ => None,
                })
                .collect();
            retain_indexed_if_arms(&mut completion, index, &duplicate_stmts);
        }
        let mut escape = Escape::seed(&cloned, config, false, None);
        escape.ownership_mode = OwnershipMode::ExclusiveTree;
        escape.clone_sites = clone_sites;
        escape.solve_units(&cloned, &plan.units(config, Some(&completion)));
        drop(plan);
        drop(index);
        escape.carried = carried::Carried::of(&cloned, &escape, &call_graph::analyze(&cloned));
        (escape, completion, cloned)
    }

    /// Solve the configurations over one transfer program and one tagged fact arena. The
    /// dependency agenda groups ready units by mask without changing their order in a lane.
    pub fn analyze_many(&self, configs: &[Config<'_>]) -> Vec<Escape> {
        configs
            .chunks(tagged::Mask::BITS as usize)
            .flat_map(|chunk| self.solve_batch(chunk))
            .collect()
    }

    fn solve_batch(&self, configs: &[Config<'_>]) -> Vec<Escape> {
        let kinds = Kinds::new(self.program);
        let mut facts = tagged::TaggedFacts::default();
        let mut states = Vec::with_capacity(configs.len());
        let mut units = Vec::new();
        let mut identities = HashMap::default();
        let mut agenda = Agenda::new(configs.len());
        for (index, config) in configs.iter().enumerate() {
            let bit = 1 << index;
            let lane = tagged::Lane { bit, facts };
            let mut state = Escape::seed(self.program, config, false, Some(lane));
            facts = state.lane.take().unwrap().facts;
            state.dirty.clear();
            state.recording = true;
            states.push(state);
            for unit in self.units(config, None) {
                let id = *identities
                    .entry(std::ptr::from_ref(unit))
                    .or_insert_with(|| {
                        let id = units.len();
                        units.push(unit);
                        agenda.add_unit();
                        id
                    });
                agenda.enqueue(index, id);
            }
        }
        while let Some((unit, mask)) = agenda.next() {
            for (index, state) in states.iter_mut().enumerate() {
                let bit = 1 << index;
                if mask & bit == 0 {
                    continue;
                }
                state.lane = Some(tagged::Lane { bit, facts });
                let reads = state.execute_unit(self.program, units[unit], &kinds);
                facts = state.lane.take().unwrap().facts;
                agenda.record(unit, bit, reads);
                agenda.wake(index, std::mem::take(&mut state.dirty));
            }
        }
        for (index, state) in states.iter_mut().enumerate() {
            state.recording = false;
            facts.project(1 << index, state);
        }
        states
    }

    /// `whole_program` where returning one of `ends_with_return` ends every name for it.
    pub(super) fn whole_program_ending(
        &self,
        ends_with_return: HashSet<(FunctionId, BindingId)>,
    ) -> Escape {
        let whole = WholeProgram::of(self.program);
        let config = whole.config();
        let mut escape = Escape::seed(self.program, &config, false, None);
        escape.ends_with_return = ends_with_return;
        self.solve(&mut escape, &config);
        escape
    }

    fn function_units(&self, id: FunctionId) -> &[Unit<'p>] {
        self.functions[&id].get_or_init(|| {
            let mut units = Vec::new();
            plan_function(id, &self.program.functions[&id], &mut units);
            units
        })
    }

    fn units(
        &self,
        config: &Config<'_>,
        completion: Option<&completion_flow::LiteralIfCompletion>,
    ) -> Vec<&Unit<'p>> {
        let mut units: Vec<&Unit<'p>> = Vec::new();
        for &id in config.reachable {
            let body = self.function_units(id);
            if let Some(completion) = completion.filter(|c| c.has_dead_in(id)) {
                units.extend(body.iter().filter(|unit| !unit.is_dead(completion)));
            } else {
                units.extend(body);
            }
        }
        if config.aliasing {
            units.extend(
                self.initializers
                    .get_or_init(|| plan_initializers(self.program)),
            );
        }
        units
    }

    /// `analyze` that also answers, for a handed tree, which stores can receive an object again.
    pub fn analyze_trees(&self, config: &Config<'_>) -> Escape {
        self.analyze_trees_with_sites(config, HashMap::default())
    }

    /// Separate precisely the demanded result producers with complete checked
    /// ordinary entries. One bounded context-copy pass serves this entire
    /// ownership round, never a separate program analysis for each argument.
    pub(crate) fn analyze_selected_result_trees(
        &self,
        config: &Config<'_>,
        demanded: &HashMap<FunctionId, HashSet<FunctionId>>,
    ) -> Option<(Escape, Program)> {
        if demanded.is_empty() {
            return None;
        }
        let index = flow::Index::build(self.program);
        let entries = call_graph::fixed_result_body_entries(&index);
        let graph = call_graph::analyze(self.program);
        let producers: HashMap<_, _> = demanded.iter().filter_map(|(&root, selected)| {
            let eligible: HashSet<_> = selected.iter().copied().filter(|id| {
                config.reachable.contains(id)
                    // A root is rewritten in place. Never copy a body that may
                    // already contain another root's analysis-only call targets.
                    && !demanded.contains_key(id)
                    && !graph.recursive(*id)
                    && entries.get(id).is_some_and(|calls| !calls.is_empty())
                    && matches!(self.program.functions[id].return_kind, ReturnKind::Value(ty) if names_objects(&ty))
            }).collect();
            // A sole checked invocation already has an identity in the ordinary
            // solve. Separate contexts only if a demanded producer is pooled.
            eligible.iter().any(|id| entries.get(id).is_some_and(|calls| calls.len() > 1))
                .then_some((root, eligible))
        }).collect();
        if producers.is_empty() {
            return None;
        }
        let mut cloned = self.program.clone();
        let sites = context_clones::per_selected_call_site(&mut cloned, &producers);
        if sites.is_empty() {
            return None;
        }
        let mut reachable = config.reachable.clone();
        reachable.extend(sites.keys().copied());
        let plan = EscapePlan::new(&cloned);
        let escape = plan.analyze_trees_with_sites(
            &Config {
                reachable: &reachable,
                ..*config
            },
            sites,
        );
        Some((escape, cloned))
    }

    fn analyze_trees_with_sites(
        &self,
        config: &Config<'_>,
        sites: HashMap<FunctionId, context_clones::Site>,
    ) -> Escape {
        let mut escape = Escape::seed(self.program, config, false, None);
        // Both exclusive-return and hand-over proofs inspect every known stored
        // child and every historical local name before granting ownership.
        escape.ownership_mode = OwnershipMode::ExclusiveTree;
        let index = flow::Index::build(self.program);
        let entries = call_graph::fixed_result_body_entries(&index);
        let graph = call_graph::analyze(self.program);
        // An ordinary body with one checked entrance already has the same
        // invocation identity as a per-call copy. A recursive edge would
        // instead let lifting a context visit the same caller indefinitely.
        for &id in config.reachable {
            let Some([(call, _)]) = entries.get(&id).map(Vec::as_slice) else {
                continue;
            };
            let Some(unit) = index.expr_unit(call.id) else {
                continue;
            };
            let flow::UnitKind::Function(caller) = index.unit(unit).kind else {
                continue;
            };
            if config.reachable.contains(&caller) && !graph.recursive(id) {
                escape.clone_sites.insert(
                    id,
                    context_clones::Site {
                        caller,
                        call: call.id,
                        parameters: self.program.functions[&id]
                            .parameters
                            .iter()
                            .map(|p| p.binding)
                            .collect(),
                    },
                );
            }
        }
        escape.clone_sites.extend(sites);
        let units = self.units(config, None);
        let readers = escape.solve_units(self.program, &units);
        escape.carried = carried::Carried::of(self.program, &escape, &graph);
        escape.iteration_sites(&index, &units, &readers);
        escape
    }

    pub(super) fn solve(&self, escape: &mut Escape, config: &Config<'_>) {
        escape.solve_units(self.program, &self.units(config, None));
    }
}

/// Each unit is queued for a mask of configurations. Per-lane FIFO order is retained because
/// a rule can become less precise as facts grow (e.g. an array becomes field-held). Recording
/// each lane's reader registration order also preserves the independent solver's wake order.
struct Agenda {
    queues: Vec<VecDeque<usize>>,
    queued: Vec<tagged::Mask>,
    known: Vec<HashMap<Key, tagged::Mask>>,
    readers: HashMap<Key, Vec<(usize, tagged::Mask)>>,
    cursor: usize,
}

impl Agenda {
    fn new(lanes: usize) -> Self {
        Self {
            queues: vec![VecDeque::new(); lanes],
            queued: Vec::new(),
            known: Vec::new(),
            readers: HashMap::default(),
            cursor: 0,
        }
    }

    fn add_unit(&mut self) {
        self.queued.push(0);
        self.known.push(HashMap::default());
    }

    fn enqueue(&mut self, lane: usize, unit: usize) {
        let bit = 1 << lane;
        if self.queued[unit] & bit == 0 {
            self.queued[unit] |= bit;
            self.queues[lane].push_back(unit);
        }
    }

    fn next(&mut self) -> Option<(usize, tagged::Mask)> {
        let lanes = self.queues.len();
        let lane = (0..lanes)
            .map(|offset| (self.cursor + offset) % lanes)
            .find(|index| !self.queues[*index].is_empty())?;
        let unit = *self.queues[lane].front().unwrap();
        self.cursor = (lane + 1) % lanes;
        let mut mask = 0;
        for (index, queue) in self.queues.iter_mut().enumerate() {
            if queue.front() == Some(&unit) {
                queue.pop_front();
                mask |= 1 << index;
            }
        }
        self.queued[unit] &= !mask;
        Some((unit, mask))
    }

    fn record(&mut self, unit: usize, bit: tagged::Mask, reads: Vec<Key>) {
        for key in reads {
            let mask = self.known[unit].entry(key).or_default();
            if *mask & bit != 0 {
                continue;
            }
            *mask |= bit;
            let readers = self.readers.entry(key).or_default();
            // Merge only consecutive registrations. Merging across a different unit could
            // change the order in which a lane's readers are queued.
            if let Some((last, mask)) = readers.last_mut()
                && *last == unit
            {
                *mask |= bit;
            } else {
                readers.push((unit, bit));
            }
        }
    }

    fn wake(&mut self, lane: usize, dirty: Vec<Key>) {
        let bit = 1 << lane;
        for key in dirty {
            for (unit, mask) in self.readers.get(&key).into_iter().flatten() {
                if *mask & bit != 0 && self.queued[*unit] & bit == 0 {
                    self.queued[*unit] |= bit;
                    self.queues[lane].push_back(*unit);
                }
            }
        }
    }
}

/// The units still to run, each held once: in the order they were queued, or by key in sweeps
/// that alternate direction. A unit the sweep has passed waits for the next one, so what many
/// writers change reaches a reader once per sweep.
struct Queue {
    queued: Vec<bool>,
    order: VecDeque<usize>,
    ranked: Option<Sweeps>,
}

struct Sweeps {
    current: BTreeSet<(usize, usize)>,
    next: BTreeSet<(usize, usize)>,
    ascending: bool,
    /// The key of the unit the sweep is at.
    at: (usize, usize),
}

impl Queue {
    fn new(ranked: bool, keys: &[(usize, usize)]) -> Self {
        Self {
            queued: vec![true; keys.len()],
            order: if ranked {
                VecDeque::new()
            } else {
                (0..keys.len()).collect()
            },
            ranked: ranked.then(|| Sweeps {
                current: keys.iter().copied().collect(),
                next: BTreeSet::new(),
                ascending: true,
                at: (0, 0),
            }),
        }
    }

    fn push(&mut self, key: (usize, usize)) {
        let unit = key.1;
        if !self.queued[unit] {
            self.queued[unit] = true;
            match &mut self.ranked {
                Some(sweeps) => {
                    let ahead = if sweeps.ascending {
                        key > sweeps.at
                    } else {
                        key < sweeps.at
                    };
                    if ahead {
                        sweeps.current.insert(key);
                    } else {
                        sweeps.next.insert(key);
                    }
                }
                None => self.order.push_back(unit),
            }
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let unit = match &mut self.ranked {
            Some(sweeps) => {
                if sweeps.current.is_empty() {
                    std::mem::swap(&mut sweeps.current, &mut sweeps.next);
                    sweeps.ascending = !sweeps.ascending;
                }
                sweeps.at = if sweeps.ascending {
                    sweeps.current.pop_first()
                } else {
                    sweeps.current.pop_last()
                }?;
                sweeps.at.1
            }
            None => self.order.pop_front()?,
        };
        self.queued[unit] = false;
        Some(unit)
    }
}

/// A position for each function with callers before the functions they call, a cycle in the order
/// the search meets it.
fn caller_ranks(program: &Program) -> HashMap<FunctionId, usize> {
    let index = flow::Index::build(program);
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    let mut seen = HashSet::default();
    let mut finished = Vec::with_capacity(ids.len());
    for root in ids {
        if !seen.insert(root) {
            continue;
        }
        let mut stack = vec![(root, index.callees(root).iter())];
        while let Some((function, callees)) = stack.last_mut() {
            match callees.next() {
                Some(&callee) => {
                    if seen.insert(callee) {
                        stack.push((callee, index.callees(callee).iter()));
                    }
                }
                None => {
                    finished.push(*function);
                    stack.pop();
                }
            }
        }
    }
    finished.into_iter().rev().zip(1..).collect()
}

impl Generate<'_> {
    fn execute(&mut self, steps: &[Step<'_>]) {
        for step in steps {
            match *step {
                Step::Expr(expr) => self.expr(expr),
                Step::Bind(binding, value) => {
                    let value = self.points(value);
                    self.escape.flow_local(binding, &value);
                }
                Step::FieldInitializer(identity, initializer) => {
                    let value = self.points(initializer);
                    let owner = self.escape.this_points(self.function);
                    self.store(&owner, identity, &value, initializer.id);
                }
                Step::Initial(place, value, residence) => {
                    self.shared_initial(place, value, residence)
                }
                Step::ForOf(binding, iterable) => self.for_of(binding, iterable),
                Step::EndForOf(iterable) => self.end_for_of(iterable),
                Step::Case(discriminant, test) => {
                    self.compare(BinaryOperator::StrictEquality, discriminant, test);
                }
                Step::Return(value) => self.return_value(value),
                Step::Throw(value) => {
                    let points = self.points(value);
                    self.escape.consume(&points);
                    self.escape.pool_exception(&points);
                }
                Step::EnterHandler(handler, source) => self.enter_handler(handler, source),
                Step::HandlerValue(value) => {
                    self.consume(value);
                    let held = self.points(value);
                    self.escape.pool_promise(&held);
                }
                Step::LeaveHandler => self.handlers -= 1,
                Step::EnterLoop(id) => self.loops.push(id),
                Step::LeaveLoop => {
                    self.loops.pop();
                }
            }
        }
    }
}

impl Escape {
    /// The least fixed point of every unit's constraints. Each unit runs once in order; afterwards
    /// a unit runs again only when a key it read changed.
    pub(super) fn solve(&mut self, program: &Program, config: &Config<'_>) {
        let mut units = Vec::new();
        for id in config.reachable {
            plan_function(*id, &program.functions[id], &mut units);
        }
        if config.aliasing {
            units.extend(plan_initializers(program));
        }
        self.solve_units(program, &units);
    }

    fn solve_units<'p>(
        &mut self,
        program: &Program,
        units: &[impl std::borrow::Borrow<Unit<'p>>],
    ) -> HashMap<Key, Vec<usize>> {
        let kinds = Kinds::new(program);
        let mut readers: HashMap<Key, Vec<usize>> = HashMap::default();
        let mut known: Vec<HashSet<Key>> = vec![HashSet::default(); units.len()];
        // Why ranked sweeps: a site flows from an argument down a chain of calls and from a
        // return up it, and in an arbitrary order each new site reruns the rest of the chain. A
        // sweep runs callers first, the next one callees first. Only the origins solve takes this
        // order: the other configurations solve in step with the batched lanes, whose order is
        // per lane.
        let ranks = self.origins.then(|| caller_ranks(program));
        let keys: Vec<(usize, usize)> = units
            .iter()
            .enumerate()
            .map(|(index, unit)| {
                let function = unit.borrow().function;
                // An initializer belongs to no function: its sites are sources, so it runs first.
                let rank = ranks
                    .as_ref()
                    .and_then(|ranks| ranks.get(&function).copied());
                (rank.unwrap_or(0), index)
            })
            .collect();
        let mut queue = Queue::new(self.origins, &keys);
        self.dirty.clear();
        self.recording = true;
        while let Some(index) = queue.pop() {
            let unit = units[index].borrow();
            let reads = self.execute_unit(program, unit, &kinds);
            for key in reads {
                if known[index].insert(key) {
                    readers.entry(key).or_default().push(index);
                }
            }
            self.wake(&readers, &keys, &mut queue);
        }
        self.recording = false;
        readers
    }

    /// An earlier instance can flow back to a repeating store through a
    /// persistent name or a slot read. Use the solve's dependencies, including
    /// indirect reads, so every expression uses the same transfer rules.
    fn iteration_sites(
        &mut self,
        index: &flow::Index<'_>,
        units: &[&Unit<'_>],
        readers: &HashMap<Key, Vec<usize>>,
    ) {
        let mut fresh: HashSet<_> = self
            .stores
            .iter()
            .filter_map(|(&site, stores)| {
                let (_, loops) = stores.values().next()?;
                (stores.len() == 1 && !loops.is_empty()).then_some(site)
            })
            .collect();
        if fresh.is_empty() {
            return;
        }
        let mut declarations = HashMap::default();
        for unit in units {
            for step in &unit.steps {
                if let Step::Bind(binding, value) = step
                    && self
                        .locals
                        .get(binding)
                        .is_some_and(|held| !held.sites.is_disjoint(&fresh))
                    && index
                        .sole_local_initialization(*binding, value.id, unit.function)
                        .is_some()
                {
                    // A for initializer runs once. Only enclosing loops
                    // repeat it, never the loop statement itself.
                    let mut loops = unit.loops.clone();
                    if let Some(stmt) = unit.statement {
                        loops.retain(|id| *id != stmt.id);
                    }
                    declarations.insert(*binding, self.lifted(&(unit.function, loops)));
                }
            }
        }
        for &key in readers.keys() {
            if matches!(key, Key::Escaped(_) | Key::Fields) {
                continue;
            }
            let Some(points) = self.read_points(key) else {
                continue;
            };
            if points.sites.is_disjoint(&fresh) {
                continue;
            }
            // A result slot is renewed only at its own checked call.
            // Slots in the heap can still yield an earlier instance.
            let renewed = match key {
                Key::Local(id) => declarations.get(&id).cloned(),
                Key::Return(id) => self
                    .clone_sites
                    .get(&id)
                    .and_then(|entry| self.contexts.get(&entry.call))
                    .map(|context| self.lifted(context)),
                _ => None,
            };
            for site in &points.sites {
                if !fresh.contains(site) {
                    continue;
                }
                let stored = self.stores[site].values().next().unwrap();
                let (function, loops) = self.lifted(stored);
                if !renewed.as_ref().is_some_and(|(owner, repeated)| {
                    *owner == function && loops.iter().all(|id| repeated.contains(id))
                }) {
                    fresh.remove(site);
                }
            }
        }
        self.carried.iteration = fresh;
    }

    fn execute_unit(&mut self, program: &Program, unit: &Unit<'_>, kinds: &Kinds) -> Vec<Key> {
        self.runs += 1;
        let mut generate = Generate::new(program, self, unit.function, kinds);
        generate.loops = unit.loops.clone();
        generate.execute(&unit.steps);
        let reads = std::mem::take(
            &mut *self
                .reads
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
        );
        // The independent solver registers reads before waking, but closing does not
        // depend on the reader index.
        self.close();
        reads
    }

    /// Queues the units that read state that changed since the last call.
    fn wake(
        &mut self,
        readers: &HashMap<Key, Vec<usize>>,
        keys: &[(usize, usize)],
        queue: &mut Queue,
    ) {
        for key in std::mem::take(&mut self.dirty) {
            for reader in readers.get(&key).into_iter().flatten() {
                queue.push(keys[*reader]);
            }
        }
    }

    /// How many unit executions were needed, counting every rerun.
    pub fn unit_runs(&self) -> usize {
        self.runs
    }
}
