//! How often the program runs each project call, as an upper bound.
//!
//! The bound of a call is the number of times its function runs, times the trips of every loop
//! the call sits in. The trips come from the walk of the ranges (`Analysis::trip_bound`, the body
//! count of each loop in one entry of its function), and the runs of a function are the sum of the
//! bounds of the calls that name it. A function that the host, a constructor or a view can enter, a function in
//! a cycle of calls, and a call that runs inside a promise handler have no bound, which only
//! loses what the bound would prove.
//!
//! An externally callable event has no lifetime invocation bound, including lifecycle events.
//! The per-object constructor bound is separate: a constructor builds its object once.
use super::*;

/// Where a loop sits relative to a call: the test and the update run once more than the body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Body,
    Head,
}

struct Site {
    caller: Option<FunctionId>,
    callee: FunctionId,
    on_this: bool,
    loops: Vec<(StmtId, Part)>,
    /// Whether the call runs in a promise handler, which may run at any later time.
    deferred: bool,
}

/// A call of a function: who makes it and how often it runs for one object.
struct Call {
    caller: Option<FunctionId>,
    on_this: bool,
    runs: Option<u64>,
}

#[derive(Default)]
pub(super) struct Executions {
    sites: HashMap<ExprId, Option<u64>>,
    /// The most times each store of a field runs.
    stores: HashMap<ExprId, Option<u64>>,
    callers: HashMap<FunctionId, Vec<ExprId>>,
    /// Per function, the times the host enters it itself, and each call of it.
    entered: HashMap<FunctionId, Option<u64>>,
    called: HashMap<FunctionId, Vec<Call>>,
}

impl Executions {
    /// The most times the function runs with one object as `this` for a reason other than a call
    /// on its own `this` from a function `followed` accepts: the host entering it and the other
    /// calls. Why the caller decides: the summary of a followed caller already includes what
    /// such a call does, and nothing about another object. A constructor has none, so its calls
    /// are counted here.
    pub(super) fn runs_outside(
        &self,
        function: FunctionId,
        followed: impl Fn(FunctionId) -> bool,
    ) -> Option<u64> {
        let mut total = self.entered.get(&function).copied().flatten()?;
        for call in self.called.get(&function).into_iter().flatten() {
            if !(call.on_this && call.caller.is_some_and(&followed)) {
                total = total.checked_add(call.runs?)?;
            }
        }
        Some(total)
    }
    /// The most times the store of a field runs in the whole program, or `None` where nothing
    /// bounds it.
    pub(super) fn of_store(&self, store: ExprId) -> Option<u64> {
        self.stores.get(&store).copied().flatten()
    }
}

struct Collect {
    function: Option<FunctionId>,
    loops: Vec<(StmtId, Part)>,
    deferred: usize,
    sites: Vec<(ExprId, Site)>,
    stores: Vec<(ExprId, StoreSite)>,
}

/// Where a store of a field sits, as `Site` says of a call.
struct StoreSite {
    caller: Option<FunctionId>,
    loops: Vec<(StmtId, Part)>,
    deferred: bool,
}

impl Collect {
    fn within(&mut self, id: StmtId, part: Part, visit: impl FnOnce(&mut Self)) {
        self.loops.push((id, part));
        visit(self);
        self.loops.pop();
    }
}

impl Visit for Collect {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::While { test, body } => {
                self.within(stmt.id, Part::Head, |this| this.expr(test));
                self.within(stmt.id, Part::Body, |this| this.stmt(body));
            }
            StmtKind::DoWhile { body, test } => self.within(stmt.id, Part::Body, |this| {
                this.stmt(body);
                this.expr(test);
            }),
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        for declaration in declarations {
                            self.expr(&declaration.initializer);
                        }
                    }
                    Some(ForInit::Expression(expr)) => self.expr(expr),
                    None => {}
                }
                self.within(stmt.id, Part::Head, |this| {
                    test.iter().chain(update).for_each(|expr| this.expr(expr));
                });
                self.within(stmt.id, Part::Body, |this| this.stmt(body));
            }
            StmtKind::ForOf { iterable, body, .. } => {
                self.expr(iterable);
                self.within(stmt.id, Part::Body, |this| this.stmt(body));
            }
            _ => visit::walk_stmt(self, stmt),
        }
    }
    fn expr(&mut self, expr: &Expr) {
        let deferred = matches!(expr.kind, ExprKind::PromiseThen { .. });
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver,
            ..
        } = &expr.kind
        {
            self.sites.push((
                expr.id,
                Site {
                    caller: self.function,
                    callee: *function,
                    on_this: matches!(
                        receiver.as_deref().map(|receiver| &receiver.kind),
                        Some(ExprKind::This)
                    ),
                    loops: self.loops.clone(),
                    deferred: self.deferred > 0,
                },
            ));
        }
        if let ExprKind::Assign {
            target: Place::Field { .. },
            ..
        }
        | ExprKind::Update {
            target: Place::Field { .. },
            ..
        } = &expr.kind
        {
            self.stores.push((
                expr.id,
                StoreSite {
                    caller: self.function,
                    loops: self.loops.clone(),
                    deferred: self.deferred > 0,
                },
            ));
        }
        self.deferred += usize::from(deferred);
        visit::walk_expr(self, expr);
        self.deferred -= usize::from(deferred);
    }
}

/// The bound of every project call of `program`; `trips` is the body count of a loop.
pub(super) fn analyze(program: &Program, trips: impl Fn(StmtId) -> Option<u64>) -> Executions {
    analyze_entries(program, trips, false)
}

/// A count for one invocation of each external entry, not a bound on the
/// number of times the host can invoke them. Only reset-bounded storage may
/// consume this count.
pub(super) fn each_entry(program: &Program, trips: impl Fn(StmtId) -> Option<u64>) -> Executions {
    analyze_entries(program, trips, true)
}

fn analyze_entries(
    program: &Program,
    trips: impl Fn(StmtId) -> Option<u64>,
    each_entry: bool,
) -> Executions {
    let mut collect = Collect {
        function: None,
        loops: Vec::new(),
        deferred: 0,
        sites: Vec::new(),
        stores: Vec::new(),
    };
    // Why a call outside a function has no function: it runs at load time, once, but nothing here
    // proves what runs it, so it stays unbounded.
    visit::initializers(&mut collect, program);
    for function in program.functions.values() {
        collect.function = Some(function.id);
        visit::function(&mut collect, function);
    }
    let open = call_graph::open_functions(program);
    let graph = call_graph::analyze(program);
    let mut result = Executions::default();
    let mut callers: HashMap<FunctionId, Vec<usize>> = HashMap::default();
    for (index, (id, site)) in collect.sites.iter().enumerate() {
        callers.entry(site.callee).or_default().push(index);
        result.callers.entry(site.callee).or_default().push(*id);
    }
    let mut state = Runs {
        program,
        open: &open,
        graph: &graph,
        trips: &trips,
        sites: &collect.sites,
        callers: &callers,
        runs: HashMap::default(),
        pending: HashSet::default(),
        per_object: HashMap::default(),
        each_entry,
    };
    if !each_entry {
        for (index, (id, _)) in collect.sites.iter().enumerate() {
            result.sites.insert(*id, state.executions(index));
        }
    }
    for (id, place) in &collect.stores {
        let runs = place
            .caller
            .and_then(|caller| state.runs_of(caller))
            .and_then(|total| state.repeated_in(&place.loops, place.deferred, total));
        result.stores.insert(*id, runs);
    }
    if each_entry {
        return result;
    }
    for id in program.functions.keys() {
        result.entered.insert(*id, state.entered(*id));
    }
    for (index, (_, site)) in collect.sites.iter().enumerate() {
        let runs = state.for_one_object(index);
        result.called.entry(site.callee).or_default().push(Call {
            caller: site.caller,
            on_this: site.on_this,
            runs,
        });
    }
    result
}

struct Runs<'a, F: Fn(StmtId) -> Option<u64>> {
    program: &'a Program,
    open: &'a HashSet<FunctionId>,
    graph: &'a call_graph::Analysis,
    trips: &'a F,
    sites: &'a [(ExprId, Site)],
    callers: &'a HashMap<FunctionId, Vec<usize>>,
    runs: HashMap<FunctionId, Option<u64>>,
    pending: HashSet<FunctionId>,
    per_object: HashMap<FunctionId, Option<u64>>,
    each_entry: bool,
}

impl<F: Fn(StmtId) -> Option<u64>> Runs<'_, F> {
    fn executions(&mut self, index: usize) -> Option<u64> {
        let caller = self.sites[index].1.caller?;
        let runs = self.runs_of(caller)?;
        self.repeated(index, runs)
    }
    /// The times the call runs where its caller runs `total` times.
    fn repeated(&self, index: usize, total: u64) -> Option<u64> {
        let (_, site) = &self.sites[index];
        self.repeated_in(&site.loops, site.deferred, total)
    }
    fn repeated_in(&self, loops: &[(StmtId, Part)], deferred: bool, mut total: u64) -> Option<u64> {
        if deferred {
            return None;
        }
        for (looped, part) in loops {
            let body = (self.trips)(*looped)?;
            let factor = match part {
                Part::Body => body,
                Part::Head => body.checked_add(1)?,
            };
            total = total.checked_mul(factor)?;
        }
        Some(total)
    }
    fn runs_of(&mut self, function: FunctionId) -> Option<u64> {
        if let Some(known) = self.runs.get(&function) {
            return *known;
        }
        // Why a function that is being measured gives none: it calls itself through the sites
        // it sums over, which no number bounds.
        if !self.pending.insert(function) {
            return None;
        }
        let runs = self.sum(function);
        self.pending.remove(&function);
        self.runs.insert(function, runs);
        runs
    }
    /// A constructor runs once for the object it builds. Any other function runs for one object
    /// at most as often as the host enters it and its calls run for that object. Why a
    /// constructor's own calls on `this` then run once: it builds its object once, however
    /// often the program runs `new`.
    fn runs_per_object(&mut self, function: FunctionId) -> Option<u64> {
        if let Some(known) = self.per_object.get(&function) {
            return *known;
        }
        let constructor = self
            .program
            .functions
            .get(&function)
            .is_some_and(|function| function.kind == CallableKind::Constructor);
        if constructor {
            return Some(1);
        }
        // Why a function that is being measured gives none: as in `runs_of`.
        if !self.pending.insert(function) {
            return None;
        }
        let runs = self.sum_per_object(function);
        self.pending.remove(&function);
        self.per_object.insert(function, runs);
        runs
    }
    fn sum_per_object(&mut self, function: FunctionId) -> Option<u64> {
        let mut total = self.entered(function)?;
        let callers = self.callers.get(&function).cloned().unwrap_or_default();
        for index in callers {
            total = total.checked_add(self.for_one_object(index)?)?;
        }
        Some(total)
    }
    /// The times the call runs for any one object it acts on: on `this`, once for each run of
    /// its caller on that object; otherwise as often as it runs in the whole program.
    fn for_one_object(&mut self, index: usize) -> Option<u64> {
        let site = &self.sites[index].1;
        match (site.on_this, site.caller) {
            (true, Some(caller)) => {
                let runs = self.runs_per_object(caller)?;
                self.repeated(index, runs)
            }
            (true, None) | (false, _) => self.executions(index),
        }
    }
    /// The times the host enters the function itself: zero for a closed function and no
    /// finite bound for an external or recursive entry. An event label does not prevent reentry.
    fn entered(&self, function: FunctionId) -> Option<u64> {
        if self.graph.recursive(function) {
            None
        } else if self.open.contains(&function) {
            self.each_entry.then_some(1)
        } else {
            Some(0)
        }
    }
    fn sum(&mut self, function: FunctionId) -> Option<u64> {
        let mut total = self.entered(function)?;
        let callers = self.callers.get(&function).cloned().unwrap_or_default();
        for index in callers {
            total = total.checked_add(self.executions(index)?)?;
        }
        Some(total)
    }
}
