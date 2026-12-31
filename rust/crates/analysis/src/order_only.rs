//! The functions a `sort` comparison calls only compute an order. V8 calls a comparison in
//! another order, and another number of times, than the sort loops do, which only a call that
//! leaves nothing behind cannot show. The footprint of `effects` answers the writes; this adds
//! what a footprint does not record: output, clock and random values, `throw` and suspension.
//! A write to an array that only the running call can name is dropped: nothing sees it.
use crate::effects::{self, Effects, Reference, dispatch_targets};
use crate::escape::Escape;
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use crate::host_effects::{Reach, host_effect};
use crate::private_arrays;
use typeudon_hir::call_graph::implicit_functions;
use typeudon_hir::{HashSet, Unsupported};

/// What one body does, and whom it calls.
struct Body<'a> {
    footprints: &'a effects::Analysis,
    /// The ends of paths the lowering wrote as a `throw` and the compile proves unreachable.
    dead_ends: &'a HashSet<StmtId>,
    /// The locals declared in what is walked whose arrays only locals declared there hold. Why
    /// only those: an array of the function that holds the sort outlives every comparison.
    own_arrays: HashSet<BindingId>,
    /// Whether this body dispatches a function value. The `throw` that ends one of a signature
    /// with no function is never run.
    dispatch: bool,
    effects: Effects,
    calls: Vec<FunctionId>,
    /// Set while a comparison itself is walked, to the locals it declares: it may assign no
    /// other.
    comparison: Option<HashSet<BindingId>>,
    observable: Option<&'static str>,
}

impl Body<'_> {
    fn own(&self, array: &Expr) -> bool {
        matches!(
            private_arrays::reference(array),
            Some(Reference::Local(id)) if self.own_arrays.contains(&id)
        )
    }

    /// Whether all that `expr` itself changes is an array of `own_arrays`.
    fn changes_own_array(&self, expr: &Expr) -> bool {
        match expr.written_place() {
            Some(Place::Index { array, .. }) => self.own(array),
            Some(Place::Field {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            }) => self.own(receiver),
            Some(_) => false,
            None => match &expr.kind {
                ExprKind::Call {
                    target: CallTarget::Host(host),
                    receiver: Some(receiver),
                    ..
                } => {
                    let effect = host_effect(host);
                    effect.reach == Reach::Contained
                        && effect.closed_graph_local
                        && !effect.runs_project_code
                        && !effect.may_abort
                        && !effect.emits
                        && !effect.native_container
                        && self.own(receiver)
                }
                _ => false,
            },
        }
    }
}

impl Visit for Body<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(own) = &self.comparison {
            match expr.written_place() {
                Some(Place::Local(id)) if !own.contains(id) => {
                    self.observable = Some("writes a variable");
                }
                // Every other write is in the footprint, which the caller reads.
                Some(
                    Place::Local(_) | Place::Module(_) | Place::Field { .. } | Place::Index { .. },
                )
                | None => {}
            }
        }
        if self.changes_own_array(expr) {
            visit::walk_expr(self, expr);
            return;
        }
        self.footprints.leaf(&mut self.effects, expr);
        if typeudon_hir::actions::suspends(expr) {
            self.observable = Some("suspends");
        }
        match &expr.kind {
            ExprKind::Call { target, .. } => match target {
                CallTarget::Project { function, .. } => self.calls.push(*function),
                CallTarget::Host(host) => {
                    let effect = host_effect(host);
                    if effect.emits {
                        self.observable = Some("writes output");
                    } else if !effect.computes_in_owned_storage() {
                        self.observable =
                            Some("calls a built-in that is not known to only compute a value");
                    }
                }
            },
            ExprKind::New { target, .. } if !effects::fresh(target) => {
                self.observable = Some("constructs an object");
            }
            ExprKind::Get {
                target: FieldTarget::Native(NativeMember::External(_)),
                ..
            } => self.observable = Some("reads an engine property"),
            _ => {}
        }
        visit::walk_expr(self, expr);
    }

    fn stmt(&mut self, statement: &Stmt) {
        if matches!(statement.kind, StmtKind::Throw(_))
            && !self.dispatch
            && !self.dead_ends.contains(&statement.id)
        {
            self.observable = Some("throws");
        }
        visit::walk_stmt(self, statement);
    }
}

/// The bindings the statements declare, those of nested statements included.
fn declared_in(statements: &[Stmt]) -> HashSet<BindingId> {
    struct Find(HashSet<BindingId>);
    impl Visit for Find {
        fn stmt(&mut self, statement: &Stmt) {
            if let StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } = &statement.kind
            {
                self.0.extend(declarations.iter().map(|d| d.binding.id));
            }
            visit::walk_stmt(self, statement);
        }
    }
    let mut find = Find(HashSet::default());
    for statement in statements {
        find.stmt(statement);
    }
    find.0
}

/// The statements of `program` that `sorts` names.
struct Loops<'s, 'p> {
    sorts: &'s HashSet<StmtId>,
    found: Vec<&'p Stmt>,
}

impl<'p> Loops<'_, 'p> {
    fn find(&mut self, statement: &'p Stmt) {
        if self.sorts.contains(&statement.id) {
            self.found.push(statement);
            return;
        }
        for child in visit::child_statements(statement) {
            self.find(child);
        }
    }
}

/// Refuses a `sort` loop of `sorts` whose comparison could be told apart by how often and in what
/// order it runs.
pub fn check(
    program: &Program,
    sorts: &HashSet<StmtId>,
    comparisons: &[(StmtId, BindingId)],
    dead_ends: &HashSet<StmtId>,
    function_dispatches: &HashSet<FunctionId>,
) -> anyhow::Result<()> {
    if sorts.is_empty() && comparisons.is_empty() {
        return Ok(());
    }
    let footprints = effects::Analysis::of(program);
    let dispatched = dispatch_targets(program);
    let locals = program
        .functions
        .values()
        .flat_map(|function| declared_in(&function.body.statements))
        .collect();
    let holders = Escape::analyze_names(program).local_holders(&locals);
    // The compiler's own helpers, which only compute.
    let helpers: HashSet<FunctionId> = implicit_functions(program).collect();
    let body = |statements: &[Stmt]| {
        let declared = declared_in(statements);
        Body {
            footprints: &footprints,
            dead_ends,
            own_arrays: declared
                .iter()
                .filter(|local| {
                    holders
                        .get(local)
                        .is_some_and(|names| names.iter().all(|name| declared.contains(name)))
                })
                .copied()
                .collect(),
            dispatch: false,
            effects: Effects::default(),
            calls: Vec::new(),
            comparison: None,
            observable: None,
        }
    };

    let mut pending = Vec::new();
    for function in program.functions.values() {
        let mut loops = Loops {
            sorts,
            found: Vec::new(),
        };
        for statement in &function.body.statements {
            loops.find(statement);
        }
        // What a comparison does itself: the loop around it is the sort, whose stores are its
        // own, so the comparison is walked alone as well.
        let blocks = comparisons.iter().map(|&(block, _)| block).collect();
        let mut inlined = Loops {
            sorts: &blocks,
            found: Vec::new(),
        };
        for statement in &function.body.statements {
            inlined.find(statement);
        }
        for statement in inlined.found {
            let mut walked = body(std::slice::from_ref(statement));
            let mut own = declared_in(std::slice::from_ref(statement));
            // The local that holds the value is declared in front of the comparison.
            own.extend(
                comparisons
                    .iter()
                    .filter(|(block, _)| *block == statement.id)
                    .map(|&(_, value)| value),
            );
            walked.comparison = Some(own);
            walked.stmt(statement);
            if let Some(what) = walked.observable {
                return Err(refusal(what));
            }
            if walked.effects.writes_storage() {
                return Err(refusal("writes a field, a variable or an array"));
            }
            pending.append(&mut walked.calls);
        }
        for statement in loops.found {
            // The loop's own stores are the sort, so only its calls are read here.
            let mut walked = body(std::slice::from_ref(statement));
            walked.stmt(statement);
            if let Some(what) = walked.observable {
                return Err(refusal(what));
            }
            pending.append(&mut walked.calls);
        }
    }

    let mut seen = HashSet::default();
    while let Some(function) = pending.pop() {
        if helpers.contains(&function) || !seen.insert(function) {
            continue;
        }
        if let Some((targets, _)) = dispatched.get(&function) {
            pending.extend(targets.iter().copied());
        }
        let Some(called) = program.functions.get(&function) else {
            if dispatched.contains_key(&function) {
                continue;
            }
            return Err(refusal("calls a function whose body is unknown"));
        };
        let mut walked = body(&called.body.statements);
        walked.dispatch = function_dispatches.contains(&function);
        for parameter in &called.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                walked.expr(value);
            }
        }
        for statement in &called.body.statements {
            walked.stmt(statement);
        }
        if let Some(what) = walked.observable {
            return Err(refusal(what));
        }
        if walked.effects.writes_storage() {
            return Err(refusal("writes a field, a variable or an array"));
        }
        pending.append(&mut walked.calls);
    }
    Ok(())
}

fn refusal(what: &str) -> anyhow::Error {
    Unsupported::reject(format!(
        "a sort comparison may call only what computes an order: V8 calls it in another order than the compiled sort, and this one {what}"
    ))
}
