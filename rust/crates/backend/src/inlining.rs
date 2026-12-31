use super::*;
use hir::visit::{self, Visit};
use std::sync::Arc;
use typeudon_analysis::effects::may_raise_event;
use typeudon_externs::host_effects::{host_effect, member_store_runs_no_project_code};
use typeudon_hir::actions::{Action, action};
use typeudon_hir::flow::CallKind;
use typeudon_hir::{NativeConstructor, NativeMember};

const MAX_FUNCTION_NODES: usize = 128;
const MAX_EXPANSION_NODES: usize = 8192;
const MAX_INLINE_DEPTH: usize = 4;
/// The largest sliced callee that is expanded at each of its calls.
const MAX_SLICED_INLINE_NODES: usize = 128;
/// The longest array or object literal a callee can return and still count as a small value.
const MAX_RETURNED_ITEMS: usize = 8;

/// Slot-independent call facts required by the expansion policy.
#[derive(Clone, Copy)]
pub(super) struct CallSite {
    pub outlined: bool,
    pub optimize: bool,
    pub slicing: bool,
    pub caller: Option<FunctionId>,
    pub callee: FunctionId,
}

/// One selected expansion's charge and region disposition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Expansion {
    nodes: usize,
    sliced_region: bool,
}
impl Expansion {
    pub(super) fn sliced_region(self) -> bool {
        self.sliced_region
    }
}

/// The cumulative node allowance stays charged after each expansion. Only
/// the nesting depth is restored when returning to the caller.
#[derive(Clone, Copy, Default)]
pub(super) struct ExpansionState {
    remaining: usize,
    depth: usize,
}
impl ExpansionState {
    pub(super) fn new() -> Self {
        Self {
            remaining: MAX_EXPANSION_NODES,
            depth: 0,
        }
    }

    /// Select the expansion from the actual caller and callee; no physical
    /// frame, heap slot or code is needed.
    pub(super) fn plan(
        self,
        program: &Program,
        facts: &ProgramFacts<'_>,
        site: CallSite,
    ) -> Option<Expansion> {
        if !site.outlined || !site.optimize {
            return None;
        }
        let sliced = facts.inlined_sliced.contains(&site.callee);
        let caller = site.caller?;
        if (!sliced && facts.suspending_functions.contains(&site.callee))
            || (!sliced && site.slicing && program.functions[&caller].is_async)
            || facts.call_graph.recursive(site.callee)
            || facts.call_graph.recursive(caller)
        {
            return None;
        }
        self.eligible(sliced, facts.inlining.get(&site.callee).copied())
    }

    fn eligible(self, sliced: bool, cost: Option<usize>) -> Option<Expansion> {
        if !sliced
            && (self.depth >= MAX_INLINE_DEPTH || cost.is_none_or(|cost| cost > self.remaining))
        {
            return None;
        }
        Some(Expansion {
            nodes: cost.unwrap_or(0),
            sliced_region: sliced,
        })
    }

    pub(super) fn enter(&mut self, expansion: Expansion) {
        self.remaining = self.remaining.saturating_sub(expansion.nodes);
        self.depth += 1;
    }

    pub(super) fn leave(&mut self) {
        self.depth -= 1;
    }

    pub(super) fn active(self) -> bool {
        self.depth > 0
    }
}

/// Whether the body returns, and only ever returns, a small literal built on the spot. Expanding
/// such a callee lets scalar replacement drop the allocation each call would otherwise make.
fn returns_fresh_literal(body: &Block) -> bool {
    #[derive(Default)]
    struct Returns {
        literal: bool,
        other: bool,
    }
    impl Visit for Returns {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Return(value) = &stmt.kind {
                let small = value.as_ref().is_some_and(|value| match &value.kind {
                    ExprKind::Array { items, .. } => {
                        items.len() <= MAX_RETURNED_ITEMS
                            && items
                                .iter()
                                .all(|item| matches!(item, hir::ArrayItem::Element(_)))
                    }
                    ExprKind::Record { fields, .. } => {
                        fields.len() <= MAX_RETURNED_ITEMS
                            && fields
                                .iter()
                                .all(|item| matches!(item, hir::RecordItem::Field(..)))
                    }
                    _ => false,
                });
                self.literal |= small;
                self.other |= !small;
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut returns = Returns::default();
    for statement in &body.statements {
        returns.stmt(statement);
    }
    returns.literal && !returns.other
}

struct Shape {
    nodes: usize,
    unsupported: bool,
    has_loop: bool,
    project_calls: Vec<FunctionId>,
    /// The record shapes it lays out, one with a constructor runs it.
    ready: Vec<ShapeId>,
}
impl Shape {
    fn small_leaf(&self) -> bool {
        !self.unsupported && !self.has_loop && self.nodes <= 32
    }
}
impl Visit for Shape {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        // Code of the program could re-enter while the inline slots are live.
        self.unsupported |= match action(expr) {
            Action::Host(call) => host_effect(call).runs_project_code,
            Action::Enter(function, CallKind::Call) => {
                self.project_calls.push(function);
                false
            }
            Action::Enter(_, CallKind::New) => true,
            Action::Construct(NewTarget::Ready(shape)) => {
                self.ready.push(*shape);
                false
            }
            Action::Construct(NewTarget::Native(NativeConstructor::External(member))) => {
                may_raise_event(NativeMember::External(member))
            }
            Action::NativeRead(member) => may_raise_event(member),
            // `place` answers for a write.
            Action::Construct(_)
            | Action::Write(_)
            | Action::Nothing
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => false,
        };
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &hir::Place) {
        if let hir::Place::Field {
            target: FieldTarget::Native(member),
            ..
        } = place
        {
            self.unsupported |= match member {
                NativeMember::External(member) => !member_store_runs_no_project_code(member),
                member => may_raise_event(*member),
            };
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        self.nodes += 1;
        self.has_loop |= matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        self.unsupported |= matches!(stmt.kind, StmtKind::Try { .. });
        visit::walk_stmt(self, stmt);
    }
}

/// The sliced callees every call of which is expanded in place: those the inline plan admits.
/// A loop in the expansion is cut with the caller's region, so a loop is no reason to keep the
/// call protocol. Why every call and not most: a callee with one call left outlined keeps its
/// frame, its snapshot and its save, so the expansions would only add code.
pub(super) fn sliced_expandable(
    program: &Program,
    plan: &HashMap<FunctionId, usize>,
    recursive: impl Fn(FunctionId) -> bool,
) -> HashSet<FunctionId> {
    #[derive(Default)]
    struct Callers(HashMap<FunctionId, HashSet<FunctionId>>, Option<FunctionId>);
    impl Visit for Callers {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } = expr.kind
            {
                self.0.entry(function).or_default().insert(self.1.unwrap());
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut callers = Callers::default();
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    for id in ids {
        callers.1 = Some(id);
        for statement in &program.functions[&id].body.statements {
            callers.stmt(statement);
        }
    }
    let mut result = HashSet::default();
    for id in &program.sliced_callees {
        let Some(&nodes) = plan.get(id) else {
            continue;
        };
        let sites = callers.0.get(id).map_or(0, HashSet::len);
        if recursive(*id)
            || sites == 0
            || callers.0[id].iter().any(|caller| recursive(*caller))
            || nodes > MAX_SLICED_INLINE_NODES
        {
            continue;
        }
        result.insert(*id);
    }
    result
}

pub(super) fn analyze(
    program: &Program,
    budget: &typeudon_hir::budget::CompilationBudget,
    has_throws: impl Fn(FunctionId) -> bool,
) -> HashMap<FunctionId, usize> {
    #[derive(Default)]
    struct Calls {
        counts: HashMap<FunctionId, usize>,
        in_loop: HashSet<FunctionId>,
        depth: usize,
    }
    impl Visit for Calls {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } = expr.kind
            {
                *self.counts.entry(function).or_default() += 1;
                if self.depth > 0 {
                    self.in_loop.insert(function);
                }
            }
            visit::walk_expr(self, expr);
        }
        fn stmt(&mut self, stmt: &Stmt) {
            let is_loop = matches!(
                stmt.kind,
                StmtKind::While { .. }
                    | StmtKind::DoWhile { .. }
                    | StmtKind::For { .. }
                    | StmtKind::ForOf { .. }
            );
            self.depth += usize::from(is_loop);
            visit::walk_stmt(self, stmt);
            self.depth -= usize::from(is_loop);
        }
    }
    let mut calls = Calls::default();
    visit::program(&mut calls, program);
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    let mut shapes = HashMap::default();
    for id in &ids {
        let function = &program.functions[id];
        let mut shape = Shape {
            nodes: 0,
            unsupported: function.kind == CallableKind::Constructor
                || function.object_fields.is_some()
                || function
                    .parameters
                    .iter()
                    .any(|p| !matches!(p.initialization, ParameterInit::Required)),
            has_loop: false,
            project_calls: Vec::new(),
            ready: Vec::new(),
        };
        for statement in &program.functions[id].body.statements {
            shape.stmt(statement);
        }
        shape.unsupported |= shape
            .ready
            .iter()
            .any(|ready| program.objects.constructors.contains_key(ready));
        shapes.insert(*id, shape);
    }
    let unsafe_functions = propagate_unsupported(&shapes, budget);
    let mut hot = calls.in_loop;
    let mut pending: Vec<_> = hot.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if let Some(shape) = shapes.get(&id) {
            for callee in &shape.project_calls {
                if hot.insert(*callee) {
                    pending.push(*callee);
                }
            }
        }
    }
    let literal_returns: HashSet<FunctionId> = ids
        .iter()
        .copied()
        .filter(|id| {
            let function = &program.functions[id];
            !function.is_async && returns_fresh_literal(&function.body)
        })
        .collect();
    // Why loop bodies first: the budget should go to what runs most often.
    ids.sort_by_key(|id| (!(shapes[id].has_loop || hot.contains(id)), *id));
    // This estimates duplicated HIR work; target instruction sizes vary.
    let mut budget = MAX_EXPANSION_NODES;
    let mut result = HashMap::default();
    for id in ids {
        let function = &program.functions[&id];
        if function.kind == CallableKind::Constructor
            || function.object_fields.is_some()
            || function
                .parameters
                .iter()
                .any(|p| !matches!(p.initialization, ParameterInit::Required))
        {
            continue;
        }
        let shape = &shapes[&id];
        let sites = calls.counts.get(&id).copied().unwrap_or(0);
        let cost = shape.nodes.saturating_mul(sites);
        // A tiny synchronous body that raises what it throws is cheap to expand.
        let throwing_leaf = shape.small_leaf() && has_throws(id);
        let wrapper = !shape.project_calls.is_empty()
            && !shape.has_loop
            && shape.nodes <= 48
            && function.body.statements.iter().all(|stmt| {
                matches!(
                    stmt.kind,
                    StmtKind::Declare(_) | StmtKind::Eval(_) | StmtKind::Return(_)
                )
            });
        // Why a sliced callee counts as hot: the call protocol of a sliced callee costs more
        // than a small body, and the cut places the guards of an expanded loop in the caller.
        let hot_function =
            shape.has_loop || hot.contains(&id) || program.sliced_callees.contains(&id);
        // Why only its own body is checked for a sliced callee: its calls stay calls (to sliced
        // callees, which suspend as before), so what a callee holds cannot enter the expansion.
        let sliced = program.sliced_callees.contains(&id) && !shape.has_loop && !shape.unsupported;
        // Why only a lone call: a second expansion copies the body, and saves nothing where the
        // caller keeps the value.
        let literal_return = sites == 1 && literal_returns.contains(&id);
        if (wrapper || hot_function || throwing_leaf || literal_return)
            && (sliced || !unsafe_functions.contains(&id))
            && shape.nodes <= MAX_FUNCTION_NODES
            && sites > 0
            && cost <= budget
        {
            budget -= cost;
            result.insert(id, shape.nodes);
        }
    }
    result
}

/// cannot carry. Every function starts as clean, which only weakens.
struct Unsupported<'a>(&'a HashMap<FunctionId, Shape>);
impl flow::Equations for Unsupported<'_> {
    type Key = FunctionId;
    type Value = bool;
    fn start(&self, _: FunctionId) -> bool {
        false
    }
    /// A function whose shape was not settled may hold what an inlined copy cannot carry,
    /// so it is not inlined.
    fn weakest(&self, _: FunctionId) -> Arc<bool> {
        Arc::new(true)
    }
    fn compute(&self, key: FunctionId, get: &mut dyn FnMut(FunctionId) -> Arc<bool>) -> bool {
        self.0.get(&key).is_some_and(|shape| {
            shape.unsupported || shape.project_calls.iter().any(|callee| *get(*callee))
        })
    }
}

fn propagate_unsupported(
    shapes: &HashMap<FunctionId, Shape>,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> HashSet<FunctionId> {
    let order: Vec<FunctionId> = shapes.keys().copied().collect();
    let solution = flow::solve_within(&Unsupported(shapes), &order, budget);
    order
        .into_iter()
        .filter(|id| solution.get(*id).copied().unwrap_or(false))
        .collect()
}
