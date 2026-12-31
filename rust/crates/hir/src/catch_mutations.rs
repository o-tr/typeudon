//! Proof of ownership for a writable, live lexical catch packet.
use crate::visit::{self, Visit};
use crate::{
    CatchId, Expr, ExprKind, HashSet, Program, PromiseHandler, PromiseHandlerBody, Stmt, StmtKind,
};

/// A rejection parameter names a mutable lexical binding in JavaScript. A dispatch-local
/// carrier may retain it, but a lowering which replaces it with a read-only catch identity
/// needs proof that the binding itself never changes. Writes to a field or index reached
/// through the parameter do not replace that binding.
pub fn rejection_parameter_requires_storage(handler: &PromiseHandler) -> bool {
    let Some(parameter) = handler.parameters.first() else {
        return false;
    };
    let mut assigned = crate::actions::AssignedLocals::default();
    match &handler.body {
        PromiseHandlerBody::Expression(value) => assigned.expr(value),
        PromiseHandlerBody::Block(block) => {
            for statement in &block.statements {
                assigned.stmt(statement);
            }
        }
    }
    assigned.0.contains(&parameter.id)
}

/// Reads the actual HIR stores, not the checker or source spellings. The result
/// invalidates facts even for a store whose RHS might throw before writing.
pub fn bindings(program: &Program) -> HashSet<CatchId> {
    #[derive(Default)]
    struct Stores(HashSet<CatchId>);
    impl Visit for Stores {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::SetCaughtScalar { binding, .. } = expr.kind {
                self.0.insert(binding);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut stores = Stores::default();
    visit::program(&mut stores, program);
    stores.0
}

/// Existing captures preserve a packet pointer by value rather than a writable
/// variable. A mutable catch is therefore initially limited to its synchronous
/// lexical activation, checked on lowered HIR before and after entry splitting.
pub fn validate(program: &Program) -> anyhow::Result<()> {
    #[derive(Default)]
    struct Owners {
        active: Vec<CatchId>,
        captured: HashSet<CatchId>,
        writes: HashSet<CatchId>,
        restricted: bool,
        bad_write: bool,
    }
    impl Visit for Owners {
        fn stmt(&mut self, stmt: &Stmt) {
            match &stmt.kind {
                StmtKind::Try {
                    body,
                    catch,
                    catch_binding,
                    finalizer,
                } => {
                    for statement in &body.statements {
                        self.stmt(statement);
                    }
                    if let Some(catch) = catch {
                        if let Some(binding) = catch_binding {
                            self.active.push(*binding);
                        }
                        for statement in &catch.statements {
                            self.stmt(statement);
                        }
                        if catch_binding.is_some() {
                            self.active.pop();
                        }
                    }
                    if let Some(finalizer) = finalizer {
                        for statement in &finalizer.statements {
                            self.stmt(statement);
                        }
                    }
                }
                _ => visit::walk_stmt(self, stmt),
            }
        }
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                ExprKind::SetCaughtScalar { binding, .. } => {
                    self.writes.insert(*binding);
                    self.bad_write |= self.restricted || !self.active.contains(binding);
                }
                ExprKind::Caught(binding) | ExprKind::CaughtIsError(binding)
                    if !self.active.contains(binding) =>
                {
                    self.captured.insert(*binding);
                }
                ExprKind::PromiseThen {
                    fulfilled,
                    rejected,
                    ..
                } => {
                    for handler in [fulfilled, rejected].into_iter().flatten() {
                        self.captured
                            .extend(handler.captures_caught.iter().copied());
                    }
                    let previous = std::mem::replace(&mut self.restricted, true);
                    visit::walk_expr(self, expr);
                    self.restricted = previous;
                    return;
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut owners = Owners {
        restricted: true,
        ..Default::default()
    };
    visit::initializers(&mut owners, program);
    for function in program.functions.values() {
        owners.restricted = function.is_async;
        visit::function(&mut owners, function);
    }
    crate::ensure_supported!(
        !owners.bad_write,
        "assignment to a catch binding is not supported outside its synchronous active handler"
    );
    crate::ensure_supported!(
        owners.writes.is_disjoint(&owners.captured),
        "assignment to a catch binding is not supported when the binding is captured"
    );
    Ok(())
}
