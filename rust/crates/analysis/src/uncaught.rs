//! Which errors the program raises explicitly can leave it with nothing catching them: a `throw`
//! that reaches an entry point, or a Promise that may reject and that nothing handles. This feeds
//! warnings only, so it follows direct calls and locals and takes a Promise that is stored in a
//! field, an array or an argument as handled.
use std::collections::{BTreeMap, BTreeSet};
use typeudon_hir::{
    BindingId, CallTarget, Expr, ExprKind, Function, FunctionId, HashMap, HashSet, HostCall,
    Origin, Place, Program, PromiseHandler, PromiseHandlerBody, Stmt, StmtKind, UnaryOperator,
    visit::{self, Visit},
};

/// The `throw`, `Promise.reject` or `reject` that raises the error, and the entry points it leaves.
#[derive(Debug, PartialEq, Eq)]
pub struct Uncaught {
    pub origin: Origin,
    /// It leaves as an unhandled rejection, not as an exception of the entry.
    pub rejection: bool,
    pub entries: Vec<String>,
}

type Sites = BTreeSet<(u32, u32)>;

#[derive(Clone, Default, PartialEq, Eq)]
struct Summary {
    /// Raised to the caller.
    thrown: Sites,
    /// What the Promise the call gives may reject with.
    rejects: Sites,
    /// Rejections nothing can handle any more.
    floating: Sites,
}

#[derive(Default)]
struct Walk<'a> {
    summaries: Option<&'a HashMap<FunctionId, Summary>>,
    found: Summary,
    /// What each local that holds a Promise may reject with.
    held: HashMap<BindingId, Sites>,
    read: HashSet<BindingId>,
}

impl Walk<'_> {
    /// Records what evaluating `expr` raises and returns what its value may reject with.
    fn value(&mut self, expr: &Expr) -> Sites {
        match &expr.kind {
            ExprKind::Unary {
                operator: UnaryOperator::Void,
                argument,
            } => self.dropped(argument),
            ExprKind::Local(id) => {
                self.read.insert(*id);
                self.held.get(id).cloned().unwrap_or_default()
            }
            ExprKind::Await(operand) => {
                let rejects = self.value(operand);
                self.found.thrown.extend(rejects);
                Sites::new()
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                let source = self.value(promise);
                let mut derived = match rejected {
                    Some(handler) => self.handler(handler),
                    None => source,
                };
                if let Some(handler) = fulfilled {
                    derived.extend(self.handler(handler));
                }
                derived
            }
            ExprKind::Assign { target, value, .. } if matches!(target, Place::Local(_)) => {
                let rejects = self.value(value);
                if let Place::Local(id) = target {
                    self.held.entry(*id).or_default().extend(rejects);
                }
                Sites::new()
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                if let CallTarget::Host(HostCall::PromiseExecutorSettle { rejected: true, .. }) =
                    target
                    && let Some(Expr {
                        kind: ExprKind::Local(cell),
                        ..
                    }) = receiver.as_deref()
                {
                    self.held
                        .entry(*cell)
                        .or_default()
                        .insert((expr.origin.start, expr.origin.end));
                }
                // Settling a cell is no use of the Promise.
                let received = receiver
                    .as_deref()
                    .filter(|_| {
                        !matches!(
                            target,
                            CallTarget::Host(HostCall::PromiseExecutorSettle { .. })
                        )
                    })
                    .map(|value| self.value(value));
                let passed: Vec<Sites> = arguments.iter().map(|value| self.value(value)).collect();
                match target {
                    CallTarget::Project { function, .. } => {
                        let Some(callee) = self.summaries.and_then(|all| all.get(function)) else {
                            return Sites::new();
                        };
                        self.found.thrown.extend(&callee.thrown);
                        self.found.floating.extend(&callee.floating);
                        callee.rejects.clone()
                    }
                    CallTarget::Host(HostCall::PromiseReject) => {
                        Sites::from([(expr.origin.start, expr.origin.end)])
                    }
                    CallTarget::Host(HostCall::PromiseStart | HostCall::PromiseCellValue(..)) => {
                        received.unwrap_or_default()
                    }
                    CallTarget::Host(
                        HostCall::PromiseResolve(_) | HostCall::PromiseCombinator { .. },
                    ) => passed.into_iter().flatten().collect(),
                    CallTarget::Host(_) => Sites::new(),
                }
            }
            _ => {
                let mut rejects = Sites::new();
                struct Parts<'w, 'a>(&'w mut Walk<'a>, &'w mut Sites);
                impl Visit for Parts<'_, '_> {
                    fn expr(&mut self, expr: &Expr) {
                        let found = self.0.value(expr);
                        self.1.extend(found);
                    }
                }
                visit::walk_expr(&mut Parts(self, &mut rejects), expr);
                // Only a choice between values hands a Promise on.
                if matches!(
                    expr.kind,
                    ExprKind::Conditional { .. } | ExprKind::Logical { .. }
                ) {
                    rejects
                } else {
                    Sites::new()
                }
            }
        }
    }

    /// What a value that is thrown away may reject with. Dropping a local is no use of it:
    /// what it holds stays unhandled unless something else reads it.
    fn dropped(&mut self, expr: &Expr) -> Sites {
        match &expr.kind {
            ExprKind::Local(_) => Sites::new(),
            ExprKind::Unary {
                operator: UnaryOperator::Void,
                argument,
            } => self.dropped(argument),
            _ => self.value(expr),
        }
    }

    /// What the Promise a `then` derives may reject with because of `handler`.
    fn handler(&mut self, handler: &PromiseHandler) -> Sites {
        let outer = std::mem::take(&mut self.found.thrown);
        let returned = std::mem::take(&mut self.found.rejects);
        let value = match &handler.body {
            PromiseHandlerBody::Expression(body) => self.value(body),
            PromiseHandlerBody::Block(block) => {
                for statement in &block.statements {
                    self.stmt(statement);
                }
                Sites::new()
            }
        };
        let mut derived = std::mem::replace(&mut self.found.thrown, outer);
        derived.extend(std::mem::replace(&mut self.found.rejects, returned));
        derived.extend(value);
        derived
    }
}

impl Visit for Walk<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.value(expr);
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Eval(expr) => {
                let dropped = self.dropped(expr);
                self.found.floating.extend(dropped);
            }
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    let rejects = self.value(&declaration.initializer);
                    if !rejects.is_empty() {
                        self.held
                            .entry(declaration.binding.id)
                            .or_default()
                            .extend(rejects);
                    }
                }
            }
            StmtKind::Return(Some(expr)) => {
                let rejects = self.value(expr);
                self.found.rejects.extend(rejects);
            }
            StmtKind::Throw(expr) => {
                self.value(expr);
                self.found
                    .thrown
                    .insert((stmt.origin.start, stmt.origin.end));
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                let outer = std::mem::take(&mut self.found.thrown);
                for statement in &body.statements {
                    self.stmt(statement);
                }
                if let Some(catch) = catch {
                    // `new Promise` rejects its cell with what its executor throws.
                    match catch.statements.iter().find_map(rejects_cell_with_caught) {
                        Some(cell) => {
                            let thrown = std::mem::take(&mut self.found.thrown);
                            self.held.entry(cell).or_default().extend(thrown);
                        }
                        None => self.found.thrown.clear(),
                    }
                }
                for block in catch.iter().chain(finalizer) {
                    for statement in &block.statements {
                        self.stmt(statement);
                    }
                }
                self.found.thrown.extend(outer);
            }
            _ => visit::walk_stmt(self, stmt),
        }
    }
}

/// The cell a statement rejects with the error just caught.
fn rejects_cell_with_caught(stmt: &Stmt) -> Option<BindingId> {
    let StmtKind::Eval(Expr {
        kind:
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseExecutorSettle { rejected: true, .. }),
                receiver: Some(receiver),
                arguments,
            },
        ..
    }) = &stmt.kind
    else {
        return None;
    };
    match (&receiver.kind, arguments.first().map(|value| &value.kind)) {
        (ExprKind::Local(cell), Some(ExprKind::Caught(_))) => Some(*cell),
        _ => None,
    }
}

fn summarize(function: &Function, summaries: &HashMap<FunctionId, Summary>) -> Summary {
    // A loop reads a local in front of the assignment that fills it, so walk until what the
    // locals hold stops growing.
    let mut known: HashMap<BindingId, Sites> = HashMap::default();
    let (mut found, held, read) = loop {
        let mut walk = Walk {
            summaries: Some(summaries),
            held: known.clone(),
            ..Walk::default()
        };
        for statement in &function.body.statements {
            walk.stmt(statement);
        }
        if walk.held == known {
            break (walk.found, walk.held, walk.read);
        }
        known = walk.held;
    };
    for (binding, rejects) in held {
        if !read.contains(&binding) {
            found.floating.extend(rejects);
        }
    }
    if function.is_async {
        let thrown = std::mem::take(&mut found.thrown);
        found.rejects.extend(thrown);
    }
    found
}

/// Sorted by source position, the thrown ones of a position first.
pub fn check(program: &Program) -> Vec<Uncaught> {
    // The functions the frontend generates raise their own errors.
    let mut ids: Vec<FunctionId> = program
        .functions
        .keys()
        .copied()
        .filter(|id| {
            !program.number_helpers.contains(id) && !program.behaviour_call_helpers.contains(id)
        })
        .collect();
    ids.sort();
    let mut summaries: HashMap<FunctionId, Summary> = HashMap::default();
    // The sets only grow, so this ends.
    loop {
        let mut changed = false;
        for id in &ids {
            let summary = summarize(&program.functions[id], &summaries);
            if summaries.get(id) != Some(&summary) {
                summaries.insert(*id, summary);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut left: BTreeMap<((u32, u32), bool), BTreeSet<&str>> = BTreeMap::new();
    // Whether another module handles a Promise held in a module binding is not followed.
    let mut loading = Walk {
        summaries: Some(&summaries),
        ..Walk::default()
    };
    for declaration in &program.modules {
        loading.value(&declaration.initializer);
    }
    let events = program.entries.iter().filter_map(|entry| {
        // An exported label encodes the class and the parameters around the author's name.
        let name = program
            .export_names
            .get(&entry.method)
            .map_or_else(|| entry.label.method_name(), String::as_str);
        Some((summaries.get(&entry.method)?, name))
    });
    for (summary, name) in events.chain([(&loading.found, "static initialization")]) {
        let thrown = summary.thrown.iter().map(|site| (*site, false));
        let rejected = summary
            .rejects
            .iter()
            .chain(&summary.floating)
            .map(|site| (*site, true));
        for key in thrown
            .chain(rejected)
            // A stage that rewrites the source writes its own `throw`, which the start of
            // the text stands for; no function can begin there.
            .filter(|(site, _)| site.0 != 0 && program.authored_raises.contains(site))
        {
            left.entry(key).or_default().insert(name);
        }
    }
    left.into_iter()
        .map(|(((start, end), rejection), entries)| Uncaught {
            origin: Origin { start, end },
            rejection,
            entries: entries.into_iter().map(str::to_owned).collect(),
        })
        .collect()
}
