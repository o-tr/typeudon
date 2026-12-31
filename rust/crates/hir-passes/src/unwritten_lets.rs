//! A `let` local that nothing writes after its declaration is a `const`.
//!
//! `let i = i0; while (i < n) { ... }` with `i0` a `let` that no statement assigns holds the same
//! value as the `const` spelling, so the analyses that read a constant's initializer (loop
//! counters, array sizes, bounds) must see the same program for both. Why not teach each analysis
//! the unwritten `let`: each reads `Binding::mutable`, and one flag that is right everywhere is
//! cheaper than a rule in every reader. Module variables are not touched: a write to one may sit in
//! another behaviour entry that this program does not hold.
use typeudon_hir::HashSet;
use typeudon_hir::flow::Index;
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

struct Demote {
    written: HashSet<BindingId>,
}

impl Demote {
    fn binding(&self, binding: &mut Binding) {
        if binding.mutable && !self.written.contains(&binding.id) {
            binding.mutable = false;
        }
    }
    fn block(&self, block: &mut Block) {
        for binding in &mut block.bindings {
            self.binding(binding);
        }
    }
}

impl VisitMut for Demote {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &mut expr.kind
        {
            for handler in fulfilled.iter_mut().chain(rejected.iter_mut()) {
                if let PromiseHandlerBody::Block(block) = &mut handler.body {
                    self.block(block);
                }
            }
        }
        visit_mut::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    self.binding(&mut declaration.binding);
                }
            }
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.binding(&mut declaration.binding);
                }
            }
            StmtKind::ForOf { binding, .. } => self.binding(binding.storage_mut()),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(block);
                }
            }
            _ => {}
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

/// Marks every local that no assignment or update writes as not mutable.
pub fn demote(program: &mut Program) {
    let written: HashSet<BindingId> = Index::build(program)
        .locals_written_after_declaration()
        .collect();
    super::constant_copies::resolve(program, true);
    let mut pass = Demote { written };
    for function in program.functions.values_mut() {
        pass.block(&mut function.body);
        for statement in &mut function.body.statements {
            pass.stmt(statement);
        }
    }
}
