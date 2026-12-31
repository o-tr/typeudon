//! A synchronous callee keeps its source-level return and call semantics. Its suspendable
//! implementation has a distinct identity so that synchronous entry paths retain the atomic body.
use super::{
    specialise_calls::pinned,
    split_entries::{Next, copy_sliced_function},
};
use anyhow::Result;
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

#[derive(Default)]
struct Calls {
    targets: Vec<FunctionId>,
    loops: bool,
    starts_job: bool,
}

impl Visit for Calls {
    fn expr(&mut self, expr: &Expr) {
        self.starts_job |= typeudon_hir::actions::starts_job(expr);
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                self.targets.push(*function);
            }
            ExprKind::PromiseThen { promise, .. } => {
                self.expr(promise);
                // Handler bodies are separate jobs and must retain their synchronous call targets.
                return;
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        self.loops |= matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        visit::walk_stmt(self, stmt);
    }
}

fn calls(function: &Function) -> Calls {
    let mut calls = Calls::default();
    visit::function(&mut calls, function);
    calls
}

struct Redirect<'a>(&'a HashMap<FunctionId, FunctionId>);
impl VisitMut for Redirect<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                if let Some(copy) = self.0.get(function) {
                    *function = *copy;
                }
            }
            ExprKind::PromiseThen { promise, .. } => {
                self.expr(promise);
                return;
            }
            _ => {}
        }
        visit_mut::walk_expr(self, expr);
    }
}

fn redirect(function: &mut Function, copies: &HashMap<FunctionId, FunctionId>) {
    let mut visitor = Redirect(copies);
    for parameter in &mut function.parameters {
        if let ParameterInit::Default(value) = &mut parameter.initialization {
            visitor.expr(value);
        }
    }
    for stmt in &mut function.body.statements {
        visitor.stmt(stmt);
    }
}

/// Remove only originals superseded by a sliced implementation, not unrelated unused
/// source functions. A recursive component with no remaining atomic caller must be removed
/// together: leaving it behind introduces standalone contracts with unknown array arguments.
fn remove_replaced_originals(
    program: &mut Program,
    copies: &HashMap<FunctionId, FunctionId>,
    pinned: &HashSet<FunctionId>,
) {
    // Unlike the slicing walk, this reference search includes handlers:
    // they are separate jobs with ordinary synchronous calls.
    let mut references = Vec::new();
    references.extend(pinned.iter().copied());
    // Constructors are never copied; retain view identities even if their only call has
    // been redirected, since the view metadata still names the ordinary implementation.
    for view in program.objects.views.values() {
        for member in view.members.values() {
            match member {
                ViewMember::Field { get, set, .. } => {
                    references.push(*get);
                    references.extend(set.iter().copied());
                }
                ViewMember::Method {
                    function, present, ..
                } => {
                    references.push(*function);
                    references.extend(present.iter().copied());
                }
            }
        }
        for implementation in view.implementations.values() {
            for target in implementation.values() {
                match target {
                    ViewTarget::Field(_) | ViewTarget::FieldCall(_) | ViewTarget::Absent => {}
                    ViewTarget::Method(function)
                    | ViewTarget::Getter(function)
                    | ViewTarget::Setter(function) => {
                        references.push(*function);
                    }
                    ViewTarget::Accessors { getter, setter } => {
                        references.extend([*getter, *setter]);
                    }
                }
            }
        }
    }
    for declaration in &program.modules {
        visit::ExplicitProjectCalls(&mut references).expr(&declaration.initializer);
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            visit::ExplicitProjectCalls(&mut references).expr(value);
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            visit::ExplicitProjectCalls(&mut references).expr(value);
        }
    }
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                visit::ExplicitProjectCalls(&mut references).expr(value);
            }
        }
    }
    for (&id, function) in &program.functions {
        if !copies.contains_key(&id) {
            visit::function(&mut visit::ExplicitProjectCalls(&mut references), function);
        }
    }
    let mut retained = HashSet::default();
    while let Some(id) = references.pop() {
        if copies.contains_key(&id) && retained.insert(id) {
            visit::function(
                &mut visit::ExplicitProjectCalls(&mut references),
                &program.functions[&id],
            );
        }
    }
    program
        .functions
        .retain(|id, _| !copies.contains_key(id) || retained.contains(id));
}

/// Select the direct synchronous call closure of async bodies. Eliminate the acyclic leaves that
/// contain no loop (and cannot reach a loop or recursion) before making one copy per target.
pub fn specialize(program: &mut Program, helpers: &HashSet<FunctionId>) -> Result<()> {
    let roots: Vec<_> = program
        .functions
        .values()
        .filter(|f| f.is_async)
        .map(|f| f.id)
        .collect();
    if roots.is_empty() {
        return Ok(());
    }
    let graph: HashMap<_, _> = program
        .functions
        .values()
        .map(|f| (f.id, calls(f)))
        .collect();
    let pinned = pinned(program, helpers);
    let mut internal = pinned.clone();
    for id in program.entry_ids() {
        internal.remove(&id);
    }
    let eligible = |id: FunctionId| {
        let f = &program.functions[&id];
        !f.is_async
            && !internal.contains(&id)
            && f.kind != CallableKind::Constructor
            && f.object_fields.is_none()
            && !graph[&id].starts_job
            && !program.behaviour_call_helpers.contains(&id)
    };
    let mut reachable = HashSet::default();
    let mut pending: Vec<_> = roots
        .iter()
        .flat_map(|id| graph[id].targets.iter().copied())
        .collect();
    while let Some(id) = pending.pop() {
        if eligible(id) && reachable.insert(id) {
            pending.extend(graph[&id].targets.iter().copied());
        }
    }
    let mut counts = HashMap::default();
    let mut callers: HashMap<_, Vec<_>> = HashMap::default();
    for &id in &reachable {
        let callees: Vec<_> = graph[&id]
            .targets
            .iter()
            .filter(|target| reachable.contains(target))
            .copied()
            .collect();
        counts.insert(id, callees.len());
        for callee in callees {
            callers.entry(callee).or_default().push(id);
        }
    }
    let mut leaves: Vec<_> = reachable
        .iter()
        .copied()
        .filter(|id| !graph[id].loops && counts[id] == 0)
        .collect();
    while let Some(id) = leaves.pop() {
        reachable.remove(&id);
        for caller in callers.get(&id).into_iter().flatten() {
            let count = counts.get_mut(caller).expect("caller in the closure");
            *count -= 1;
            if *count == 0 && !graph[caller].loops {
                leaves.push(*caller);
            }
        }
    }
    if reachable.is_empty() {
        return Ok(());
    }
    let mut ids: Vec<_> = reachable.into_iter().collect();
    ids.sort_unstable();
    let mut next = Next::after(program);
    let mut copies = HashMap::default();
    let mut implementations = Vec::new();
    for id in ids {
        let copy = copy_sliced_function(program, &mut next, id)?;
        copies.insert(id, copy.id);
        implementations.push(copy);
    }
    for id in roots {
        redirect(program.functions.get_mut(&id).expect("async root"), &copies);
    }
    for mut copy in implementations {
        redirect(&mut copy, &copies);
        program.sliced_callees.insert(copy.id);
        program.functions.insert(copy.id, copy);
    }
    remove_replaced_originals(program, &copies, &pinned);
    Ok(())
}
