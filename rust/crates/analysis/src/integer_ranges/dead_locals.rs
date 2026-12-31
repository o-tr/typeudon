//! Forgets the element hull, the coverage and the definedness of a local once the statements that
//! follow it never name it again. The state keeps them for each local declared in a function until
//! the function ends, so with many locals each copy of the state a loop makes for its retries
//! carries all of the earlier ones, and the work and memory of a function grow with the square of
//! its length.
use super::*;
use std::collections::HashMap;
use typeudon_hir::visit::{self, Visit};

/// The locals a statement list declares, and the statement after which each is named for the last
/// time. A local that a promise handler captures is left out: the handler runs later. A local the
/// list does not declare is left out too: the statements around the list may name it again, such
/// as the next round of a loop whose body is the list.
pub(super) struct Finished {
    after: Vec<Vec<BindingId>>,
}

impl Finished {
    pub(super) fn of(statements: &[Stmt]) -> Self {
        let mut scan = Scan::default();
        for (index, statement) in statements.iter().enumerate() {
            scan.at = index;
            if let StmtKind::Declare(declarations) = &statement.kind {
                for declaration in declarations {
                    scan.declared.insert(declaration.binding.id);
                    scan.last.entry(declaration.binding.id).or_insert(index);
                }
            }
            scan.stmt(statement);
        }
        if scan.declared.is_empty() {
            return Self { after: Vec::new() };
        }
        let mut after = vec![Vec::new(); statements.len()];
        for binding in scan.declared {
            if !scan.captured.contains(&binding)
                && let Some(last) = scan.last.get(&binding)
            {
                after[*last].push(binding);
            }
        }
        Self { after }
    }

    /// The locals whose last mention is the statement at `index`.
    pub(super) fn after(&self, index: usize) -> &[BindingId] {
        self.after.get(index).map_or(&[], Vec::as_slice)
    }
}

#[derive(Default)]
struct Scan {
    last: HashMap<BindingId, usize>,
    declared: HashSet<BindingId>,
    captured: HashSet<BindingId>,
    at: usize,
}

impl Visit for Scan {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(id) => {
                self.last.insert(*id, self.at);
            }
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    self.captured.extend(handler.captures.iter().copied());
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(id) = place {
            self.last.insert(*id, self.at);
        }
        visit::walk_place(self, place);
    }
}

impl State {
    /// Why not `bind`: the relations that name the local stay, because a relation that goes through
    /// a local the code no longer names (`wanted = used + more`) still proves what follows from it.
    pub(super) fn forget_finished(&mut self, binding: BindingId) {
        self.drop_hulls(|reference| reference.uses_binding(binding));
        self.replaced
            .retain(|reference, _| !reference.uses_binding(binding));
        self.defined.remove(&binding);
        self.relations.finish(binding);
        if self.coverage.finish(binding) {
            self.end_uncovered();
        }
    }
}
