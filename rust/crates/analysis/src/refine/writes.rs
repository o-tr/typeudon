//! One lexical write index avoids rescanning every nested loop's subtree.
use super::Presence;
use crate::{
    effects::{self, Action},
    hir::{
        visit::{self, Visit},
        *,
    },
};
use std::ops::Range;
use typeudon_hir::HashMap;

#[derive(Default)]
pub(super) struct Writes {
    next: usize,
    bindings: HashMap<BindingId, Vec<Write>>,
    statements: HashMap<StmtId, Range<usize>>,
    /// Counts the statements entered, to order mentions of bindings against statement ends.
    clock: usize,
    last_mention: HashMap<BindingId, usize>,
    ends: HashMap<StmtId, usize>,
}
struct Write {
    position: usize,
    value: Option<ExprId>,
}
impl Writes {
    fn mention(&mut self, binding: BindingId) {
        self.last_mention.insert(binding, self.clock);
    }
    /// When `binding` is last declared or named, later than every end for one never seen.
    pub(super) fn last_mention(&self, binding: BindingId) -> usize {
        self.last_mention
            .get(&binding)
            .copied()
            .unwrap_or(usize::MAX)
    }
    /// The last mention a statement can hold, so that a binding of the enclosing block last
    /// mentioned no later than this is never named after the statement.
    pub(super) fn end(&self, statement: StmtId) -> usize {
        self.ends.get(&statement).copied().unwrap_or(0)
    }
    fn binding(&mut self, binding: BindingId, value: Option<ExprId>) {
        self.mention(binding);
        self.bindings.entry(binding).or_default().push(Write {
            position: self.next,
            value,
        });
        self.next += 1;
    }
    pub(super) fn function(function: &Function) -> Self {
        let mut writes = Self::default();
        for statement in &function.body.statements {
            writes.stmt(statement);
        }
        writes
    }
    fn in_statement(&self, statement: StmtId, binding: BindingId) -> &[Write] {
        let Some(positions) = self.bindings.get(&binding) else {
            return &[];
        };
        let interval = &self.statements[&statement];
        let start = positions.partition_point(|write| write.position < interval.start);
        let end = positions.partition_point(|write| write.position < interval.end);
        &positions[start..end]
    }
    pub(super) fn contains(&self, statement: StmtId, binding: BindingId) -> bool {
        !self.in_statement(statement, binding).is_empty()
    }
    /// A store may be skipped (including by a break or an exception), but a completed
    /// store must not introduce any presence outside the incoming invariant.
    pub(super) fn preserves(
        &self,
        statement: StmtId,
        binding: BindingId,
        presence: Presence,
        values: &HashMap<ExprId, Presence>,
    ) -> bool {
        self.in_statement(statement, binding).iter().all(|write| {
            write
                .value
                .and_then(|id| values.get(&id))
                .is_some_and(|value| presence.union(*value) == presence)
        })
    }
}
impl Writes {
    fn index(&mut self, statement: &Stmt) {
        // A `for` initializer runs once before the loop, so none of its writes belong to the
        // interval the loop invariant is asked about.
        if let StmtKind::For {
            init,
            test,
            update,
            body,
        } = &statement.kind
        {
            match init {
                Some(ForInit::Declarations(declarations)) => {
                    for declaration in declarations {
                        self.binding(declaration.binding.id, Some(declaration.initializer.id));
                        self.expr(&declaration.initializer);
                    }
                }
                Some(ForInit::Expression(value)) => self.expr(value),
                None => {}
            }
            let start = self.next;
            if let Some(test) = test {
                self.expr(test);
            }
            self.stmt(body);
            if let Some(update) = update {
                self.expr(update);
            }
            self.statements.insert(statement.id, start..self.next);
            return;
        }
        let start = self.next;
        for (binding, value) in effects::declared_values(statement) {
            self.binding(binding, value.map(|value| value.id));
        }
        visit::walk_stmt(self, statement);
        self.statements.insert(statement.id, start..self.next);
    }
}
impl Visit for Writes {
    fn stmt(&mut self, statement: &Stmt) {
        self.clock += 1;
        self.index(statement);
        self.ends.insert(statement.id, self.clock);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(binding) | Place::Module(binding) = place {
            self.mention(*binding);
        }
        visit::walk_place(self, place);
    }
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => self.mention(*binding),
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    for &binding in &handler.captures {
                        self.mention(binding);
                    }
                }
            }
            _ => {}
        }
        match effects::action(expr) {
            Action::Write(Place::Local(binding) | Place::Module(binding)) => {
                self.binding(*binding, Some(expr.id));
            }
            // A store into an object or array gives no binding a new value, and a callee's
            // stores are the footprint's to answer.
            Action::Write(Place::Field { .. } | Place::Index { .. })
            | Action::Nothing
            | Action::Enter(..)
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => {}
        }
        visit::walk_expr(self, expr);
    }
}
