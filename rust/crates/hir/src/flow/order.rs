//! Which of some values may already exist when a node writes. A pass that may treat a value as
//! another until something is written asks this instead of walking the program in order itself.
use crate::actions::{Action, action_with, runs_no_code};
use crate::flow::Index;
use crate::visit::{self, Visit};
use crate::*;
use std::collections::VecDeque;

#[derive(Clone, Default)]
struct Set(Vec<u64>);
impl Set {
    fn insert(&mut self, index: usize) {
        let word = index / 64;
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << (index % 64);
    }
    fn contains(&self, index: usize) -> bool {
        self.0
            .get(index / 64)
            .is_some_and(|word| word & (1 << (index % 64)) != 0)
    }
    /// Whether `other` added anything.
    fn join(&mut self, other: &Self) -> bool {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        let mut grew = false;
        for (word, more) in self.0.iter_mut().zip(&other.0) {
            grew |= *more & !*word != 0;
            *word |= more;
        }
        grew
    }
}

/// The answer of [`order`].
pub struct Order {
    made: HashMap<ExprId, usize>,
    /// The values that may exist when each asked node of a function has run.
    at: HashMap<ExprId, Set>,
    /// The values that code outside the order of the program may meet.
    anytime: Set,
}
impl Order {
    /// Whether `write` may run when `value`, one of those asked about, already exists. A node
    /// or value that the walk did not meet has no place in the order, so it may.
    pub fn may_follow(&self, write: ExprId, value: ExprId) -> bool {
        let Some(&index) = self.made.get(&value) else {
            return true;
        };
        self.anytime.contains(index) || self.at.get(&write).is_none_or(|set| set.contains(index))
    }
}

struct Walk<'a> {
    program: &'a Program,
    made: HashMap<ExprId, usize>,
    asked: &'a HashSet<ExprId>,
    at: HashMap<ExprId, Set>,
    anytime: Set,
    met: Set,
    entry: HashMap<FunctionId, Set>,
    exit: HashMap<FunctionId, Set>,
    /// The values made in each loop so far, which exist when its next trip starts.
    loops: HashMap<StmtId, Set>,
    live: Set,
    /// The functions and loops whose start grew, to be walked again.
    grown: Vec<FunctionId>,
    repeat: bool,
    before_action: bool,
}

/// Which observations cannot follow any of the supplied effects in one
/// invocation. Observe after evaluating all operands and just before the
/// action itself, so the call on a previous loop trip still counts. The caller must summarize callees (including reentry) at
/// their call expressions. This answers only for invocation-local values,
/// never for storage surviving a return. Unknown observations get no proof.
pub fn before_effects(
    index: &Index<'_>,
    function: FunctionId,
    effects: &HashSet<ExprId>,
    observations: &HashSet<ExprId>,
) -> HashSet<ExprId> {
    let program = index.program();
    let Some(body) = program.functions.get(&function) else {
        return HashSet::default();
    };
    if !index.repeated().is_empty() || body.is_async {
        return HashSet::default();
    }
    // One bit suffices: once any effect has happened the observation
    // needs the full lifetime proof. Use the same loop fixed point as order.
    let made = effects.iter().map(|&id| (id, 0)).collect();
    let mut walk = Walk::new(program, made, observations);
    walk.before_action = true;
    loop {
        walk.repeat = false;
        walk.function(body);
        if !walk.repeat {
            break;
        }
    }
    walk.at
        .into_iter()
        .filter_map(|(id, set)| (!set.contains(0)).then_some(id))
        .collect()
}

impl<'a> Walk<'a> {
    fn new(program: &'a Program, made: HashMap<ExprId, usize>, asked: &'a HashSet<ExprId>) -> Self {
        Self {
            program,
            made,
            asked,
            at: HashMap::default(),
            anytime: Set::default(),
            met: Set::default(),
            entry: HashMap::default(),
            exit: HashMap::default(),
            loops: HashMap::default(),
            live: Set::default(),
            grown: Vec::new(),
            repeat: false,
            before_action: false,
        }
    }
}

impl Walk<'_> {
    fn function(&mut self, function: &Function) {
        self.live = self.entry.get(&function.id).cloned().unwrap_or_default();
        for parameter in &function.parameters {
            match &parameter.initialization {
                ParameterInit::Default(value) => self.expr(value),
                ParameterInit::Required | ParameterInit::Optional => {}
            }
        }
        // Why the field initializers on both sides of the body: they run after the `super()` call
        // that the body starts with, and before the rest of it.
        self.fields(function);
        for statement in &function.body.statements {
            self.stmt(statement);
        }
        self.fields(function);
    }
    fn fields(&mut self, function: &Function) {
        for field in function.object_fields.iter().flatten() {
            if let Some(value) = &field.initializer {
                self.expr(value);
            }
        }
    }
    fn enter(&mut self, function: FunctionId) {
        if self.entry.entry(function).or_default().join(&self.live) {
            self.grown.push(function);
        }
        if let Some(exit) = self.exit.get(&function) {
            self.live.join(exit);
        }
    }
    fn trips(&mut self, statement: &Stmt) {
        if let Some(made) = self.loops.get(&statement.id) {
            self.live.join(made);
        }
        visit::walk_stmt(self, statement);
        self.repeat |= self.loops.entry(statement.id).or_default().join(&self.live);
    }
}

impl Visit for Walk<'_> {
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. } => self.trips(statement),
            // Every test that is tried runs before the body chosen, a `default` written ahead
            // of a case included.
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant);
                for test in cases.iter().filter_map(|case| case.test.as_ref()) {
                    self.expr(test);
                }
                for statement in cases.iter().flat_map(|case| &case.body) {
                    self.stmt(statement);
                }
            }
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => visit::walk_stmt(self, statement),
        }
    }
    fn expr(&mut self, expr: &Expr) {
        visit::walk_expr(self, expr);
        if visit::expr_leaves_call_graph(expr) {
            self.anytime.join(&self.live);
        }
        match action_with(expr, &self.program.objects.constructors) {
            Action::Enter(function, _) => self.enter(function),
            // The store follows the operands, and may itself run code of the program.
            Action::Write(place) => {
                if visit::place_leaves_call_graph(place) {
                    self.anytime.join(&self.live);
                }
            }
            Action::Nothing
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => {}
        }
        if self.before_action && self.asked.contains(&expr.id) {
            self.at.entry(expr.id).or_default().join(&self.live);
        }
        if let Some(&index) = self.made.get(&expr.id) {
            self.live.insert(index);
            self.met.insert(index);
        }
        if !self.before_action && self.asked.contains(&expr.id) {
            self.at.entry(expr.id).or_default().join(&self.live);
        }
    }
}

/// Answers, for each node of `writes`, which values of `values` may exist when it has run. A
/// value of `kept` is one that the program holds past the run of an entry, so any write may
/// follow it. Returns `None` for a program that suspends: what resumes runs at a point that the
/// call graph does not name.
pub fn order(
    index: &Index<'_>,
    values: &[ExprId],
    writes: &HashSet<ExprId>,
    kept: &HashSet<ExprId>,
) -> Option<Order> {
    let program = index.program();
    struct Suspends(bool);
    impl Visit for Suspends {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= visit::expr_leaves_call_graph(expr)
                && !visit::expr_runs_outside_code_inside_it(expr);
            visit::walk_expr(self, expr);
        }
    }
    let mut suspends = Suspends(false);
    visit::program(&mut suspends, program);
    if suspends.0 {
        return None;
    }
    // The initializers of a shape run where an object of it is made, which the walk does not
    // follow, so one that runs or writes anything has no place in the order either.
    let inert = program
        .objects
        .shapes
        .values()
        .flatten()
        .all(|field| match field {
            ReadyField::Object(field) => field
                .initializer
                .as_ref()
                .is_none_or(|value| runs_no_code(value, &|_| false)),
            ReadyField::Scalar(..) | ReadyField::ConstructedValue { .. } => true,
        });
    if !inert {
        return None;
    }
    let made: HashMap<ExprId, usize> = values.iter().copied().zip(0..).collect();
    let mut walk = Walk::new(program, made, writes);
    let mut callers: HashMap<FunctionId, Vec<FunctionId>> = HashMap::default();
    let mut pending: VecDeque<FunctionId> = index.callee_first().collect();
    for &function in &pending {
        for &callee in index.callees(function) {
            callers.entry(callee).or_default().push(function);
        }
    }
    let mut queued: HashSet<FunctionId> = pending.iter().copied().collect();
    // The values the initializers of the modules and fields have made. They are walked as a loop,
    // so that no order between them is assumed.
    let mut initialized = Set::default();
    loop {
        walk.live = initialized.clone();
        visit::initializers(&mut walk, program);
        let mut again = std::mem::take(&mut walk.grown);
        if !initialized.join(&walk.live) && again.is_empty() && pending.is_empty() {
            break;
        }
        loop {
            for function in again.drain(..) {
                if queued.insert(function) {
                    pending.push_back(function);
                }
            }
            let Some(id) = pending.pop_front() else {
                break;
            };
            queued.remove(&id);
            walk.repeat = false;
            walk.function(&program.functions[&id]);
            again = std::mem::take(&mut walk.grown);
            if walk.repeat {
                again.push(id);
            }
            if walk.exit.entry(id).or_default().join(&walk.live) {
                again.extend(callers.get(&id).into_iter().flatten().copied());
            }
        }
    }
    for (value, &index) in &walk.made {
        if kept.contains(value) || !walk.met.contains(index) {
            walk.anytime.insert(index);
        }
    }
    Some(Order {
        made: walk.made,
        at: walk.at,
        anytime: walk.anytime,
    })
}
