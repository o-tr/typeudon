//! Whether an expression of a function may run after the function has suspended.
//!
//! Why a fact of the program and not a state of the emitter: once a function has awaited, every
//! other event may have run and shrunk an array that a local still aliases, so a bound proved
//! before the await does not hold after it. The emitter and the element presence query have to
//! agree on where that point lies, so both ask here; code before the first `await` of a
//! function keeps its bounds.
//!
//! The answer follows the numbering of the flow index, which enters the operands of a node in
//! the order they are evaluated. A read is after a suspension when an `await` ended before the
//! read does; a loop that holds an `await` or a call of a sliced callee counts as suspended from
//! its head, because its back edge returns from one, and so does the body of a promise handler,
//! which runs once the promise settles. An operand that is evaluated before a later operand
//! suspends is suspended too, as the value it produced is used after the suspension.
use crate::hir::{Expr, Function, Program, Stmt, StmtKind};
use typeudon_hir::actions::{Action, action};
use typeudon_hir::flow::{CallKind, Index};
use typeudon_hir::visit::{self, Child, Visit};
use typeudon_hir::{ExprId, FunctionId, HashMap, HashSet, ParameterInit, StmtId};

/// The `try` statements whose body, catch or cleanup may wait or call a sliced callee.
pub(crate) fn suspending_tries(program: &Program) -> HashSet<StmtId> {
    struct Tries<'a> {
        program: &'a Program,
        stack: Vec<StmtId>,
        found: HashSet<StmtId>,
    }
    impl Visit for Tries<'_> {
        fn expr(&mut self, expr: &Expr) {
            let waits = match action(expr) {
                Action::Wait => true,
                Action::Enter(function, CallKind::Call)
                    if self.program.sliced_callees.contains(&function) =>
                {
                    true
                }
                _ => false,
            };
            if waits {
                self.found.extend(self.stack.iter().copied());
            }
            visit::walk_expr(self, expr);
        }
        fn stmt(&mut self, stmt: &Stmt) {
            let is_try = matches!(stmt.kind, StmtKind::Try { .. });
            if is_try {
                self.stack.push(stmt.id);
            }
            visit::walk_stmt(self, stmt);
            if is_try {
                self.stack.pop();
            }
        }
    }
    let mut tries = Tries {
        program,
        stack: Vec::new(),
        found: HashSet::default(),
    };
    for function in program.functions.values() {
        visit::function(&mut tries, function);
    }
    tries.found
}

/// The loops, `switch`es and `try`s that other events may run in the middle of: one the job may
/// wait in, and any of a sliced callee, all of which counts as after a wait.
pub(crate) fn suspending_statements(program: &Program) -> HashSet<StmtId> {
    struct Compound<'a, 'p> {
        index: &'a Index<'p>,
        whole: bool,
        found: HashSet<StmtId>,
    }
    impl visit::Visit for Compound<'_, '_> {
        fn stmt(&mut self, stmt: &Stmt) {
            if matches!(
                stmt.kind,
                StmtKind::While { .. }
                    | StmtKind::DoWhile { .. }
                    | StmtKind::For { .. }
                    | StmtKind::ForOf { .. }
                    | StmtKind::Switch { .. }
                    | StmtKind::Try { .. }
            ) {
                let span = self.index.stmt_span(stmt.id);
                if self.whole || self.index.waits_in(span) {
                    self.found.insert(stmt.id);
                }
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let index = Index::build(program);
    let mut compound = Compound {
        index: &index,
        whole: false,
        found: HashSet::default(),
    };
    for function in program.functions.values() {
        compound.whole = index.callee_waits(function.id);
        visit::function(&mut compound, function);
    }
    compound.found
}

#[derive(Default)]
struct Suspensions {
    /// The functions whose every expression counts as suspended: a sliced callee is inlined
    /// into the region of a caller that may have suspended already.
    whole: bool,
    /// The number after the first `await` of the function, which every later read has passed.
    first_end: Option<u32>,
    /// The spans of the loops and promise handlers that count as suspended from their start.
    regions: Vec<(u32, u32)>,
    /// The operands that a later operand of the same node awaits after.
    poisoned: HashSet<ExprId>,
}

pub struct Analysis {
    functions: HashMap<FunctionId, Suspensions>,
    /// The spans of every promise handler, for the code emitted while no function is current.
    handlers: Vec<(u32, u32)>,
}

impl Analysis {
    pub fn build(program: &Program, index: &Index<'_>) -> Self {
        let mut handlers = Vec::new();
        let functions = program
            .functions
            .iter()
            .map(|(id, function)| {
                let mut walker = Walker {
                    index,
                    found: Suspensions {
                        whole: index.callee_waits(*id),
                        ..Suspensions::default()
                    },
                    handlers: Vec::new(),
                };
                walker.function(function);
                handlers.extend(walker.handlers);
                (*id, walker.found)
            })
            .collect();
        Self {
            functions,
            handlers,
        }
    }

    /// Whether the expression lies in the body of a promise handler, which the emitter reaches
    /// from the job drain, where no function is current.
    pub fn in_handler(&self, index: &Index<'_>, expression: ExprId) -> bool {
        let span = index.expr_span(expression);
        span.is_unknown()
            || self
                .handlers
                .iter()
                .any(|(start, end)| *start <= span.start() && span.end() <= *end)
    }

    /// The same suspension decision at an indexed occurrence, without a separately
    /// supplied function. Handler or unknown units cannot certify an unsuspended read.
    pub(crate) fn after_expression(&self, index: &Index<'_>, expression: ExprId) -> bool {
        index
            .expr_unit(expression)
            .is_none_or(|unit| match index.unit(unit).kind {
                typeudon_hir::flow::UnitKind::Function(function) => {
                    self.after(index, function, expression)
                }
                _ => true,
            })
    }

    /// Whether the expression of `function` may run after the function suspended.
    pub fn after(&self, index: &Index<'_>, function: FunctionId, expression: ExprId) -> bool {
        let Some(found) = self.functions.get(&function) else {
            return false;
        };
        if found.whole {
            return true;
        }
        if found.first_end.is_none() && found.regions.is_empty() {
            return false;
        }
        if found.poisoned.contains(&expression) {
            return true;
        }
        let span = index.expr_span(expression);
        span.is_unknown()
            || found.first_end.is_some_and(|end| end <= span.end())
            || found
                .regions
                .iter()
                .any(|(start, end)| *start <= span.start() && span.end() <= *end)
    }
}

struct Walker<'a, 'p> {
    index: &'a Index<'p>,
    found: Suspensions,
    handlers: Vec<(u32, u32)>,
}

impl Walker<'_, '_> {
    fn function(&mut self, function: &Function) {
        if let Some(fields) = &function.object_fields {
            for field in fields {
                if let Some(value) = &field.initializer {
                    self.expr(value);
                }
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                self.expr(value);
            }
        }
        for statement in &function.body.statements {
            self.stmt(statement);
        }
    }

    /// A suspension that ends where the expression ends.
    fn event(&mut self, expr: &Expr) {
        let span = self.index.expr_span(expr.id);
        let end = if span.is_unknown() { 0 } else { span.end() };
        self.found.first_end = Some(self.found.first_end.map_or(end, |e| e.min(end)));
    }

    fn region(&mut self, span: typeudon_hir::flow::Span) {
        if span.is_unknown() {
            self.found.first_end = Some(0);
        } else {
            self.found.regions.push((span.start(), span.end()));
        }
    }

    /// Whether the expression contains an `await` or a call of a sliced callee.
    fn expr(&mut self, expr: &Expr) -> bool {
        let mut awaits = false;
        match action(expr) {
            Action::Wait => {
                awaits = true;
                self.event(expr);
            }
            // Why a call and not only a loop head: the callee yields at a budget guard, so what
            // follows the call runs after other events, loop or not.
            Action::Enter(function, CallKind::Call) if self.index.callee_waits(function) => {
                awaits = true;
                self.event(expr);
            }
            Action::Register => {
                let span = self.index.expr_span(expr.id);
                self.region(span);
                if !span.is_unknown() {
                    self.handlers.push((span.start(), span.end()));
                }
            }
            Action::Nothing
            | Action::Write(_)
            | Action::Enter(..)
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::ReplaceCaught(_) => {}
        }
        let mut children = Vec::new();
        visit::for_each_expr_child(expr, |child| children.push(child));
        awaits | self.children(children).1
    }

    fn stmt(&mut self, stmt: &Stmt) -> bool {
        if matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        ) {
            let span = self.index.stmt_span(stmt.id);
            if self.index.waits_in(span) {
                self.region(span);
            }
        }
        let mut children = Vec::new();
        visit::for_each_stmt_child(stmt, |child| children.push(child));
        self.children(children).1
    }

    /// The expressions the children name directly and whether any of them awaits. The operands
    /// before the last one that awaits are poisoned.
    fn children(&mut self, children: Vec<Child<'_>>) -> (Vec<ExprId>, bool) {
        let mut seen: Vec<(Vec<ExprId>, bool)> = Vec::new();
        for child in children {
            seen.push(match child {
                Child::Expr(expr) => {
                    let awaits = self.expr(expr);
                    (vec![expr.id], awaits)
                }
                Child::Stmt(stmt) => (Vec::new(), self.stmt(stmt)),
                Child::Place(place) => {
                    let mut inner = Vec::new();
                    visit::for_each_place_child(place, |child| inner.push(child));
                    self.children(inner)
                }
            });
        }
        if let Some(last) = seen.iter().rposition(|(_, awaits)| *awaits) {
            for (ids, _) in &seen[..last] {
                self.found.poisoned.extend(ids.iter().copied());
            }
        }
        let awaits = seen.iter().any(|(_, awaits)| *awaits);
        (seen.into_iter().flat_map(|(ids, _)| ids).collect(), awaits)
    }
}
