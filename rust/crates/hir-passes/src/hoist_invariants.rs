//! A bitwise or shift expression over number locals that the enclosing loop never writes is computed
//! once before the loop: `table[next + (huff >>> drop) + fill]` in a loop that changes `fill` only.
//!
//! Why only number-typed locals: an operator over them that `typeudon_hir::operators` calls total reads
//! nothing but its operands, so computing it one iteration early (or once for a loop that never
//! runs) is unobservable. A local that a Promise handler captures may be
//! written by code the loop does not contain, so it is never an operand.
use anyhow::Result;
use typeudon_hir::HashSet;
use typeudon_hir::flow::{self, Event, Events};
use typeudon_hir::operators::{Declared, total_value};
use typeudon_hir::{
    visit_mut::{self, VisitMut},
    *,
};

use super::split_entries::Next;

struct Hoist<'a> {
    declared: &'a Declared,
    captured: &'a HashSet<BindingId>,
    variant: HashSet<BindingId>,
    next: &'a mut Next,
    found: Vec<(Binding, Expr)>,
    failed: Option<anyhow::Error>,
}
impl Hoist<'_> {
    /// Whether `expr` has one value through the loop and may be computed before it: the loop
    /// may take no trip, so it must neither halt nor throw, which `operators` answers.
    fn invariant(&self, expr: &Expr) -> bool {
        let number = ValueType::plain(ScalarKind::Number);
        total_value(expr, &|leaf| match &leaf.kind {
            ExprKind::Local(id) => (self.declared.get(*id) == Some(number)
                && !self.captured.contains(id)
                && !self.variant.contains(id))
            .then_some(number),
            _ => None,
        })
        .is_some()
            && only_bit_operations(expr)
    }
    fn candidate(&self, expr: &Expr) -> bool {
        // A lone literal or a pair of literals is already free.
        matches!(&expr.kind, ExprKind::Binary { left, right, .. }
            if self.invariant(expr) && !(literal(left) && literal(right)))
    }
}
fn literal(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Literal(_))
}
/// Why only bit operations, though others are as safe: the range proofs of arithmetic lean on
/// the guards inside the loop, which the hoisted copy no longer sees.
fn only_bit_operations(expr: &Expr) -> bool {
    use BinaryOperator as Op;
    match &expr.kind {
        ExprKind::Literal(_) | ExprKind::Local(_) => true,
        ExprKind::Binary {
            operator:
                Op::BitwiseAnd
                | Op::BitwiseOR
                | Op::BitwiseXor
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::ShiftRightZeroFill,
            left,
            right,
        } => only_bit_operations(left) && only_bit_operations(right),
        _ => false,
    }
}
impl VisitMut for Hoist<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if self.candidate(expr) {
            let binding = match self.next.binding_id() {
                Ok(id) => BindingId(id),
                Err(error) => {
                    self.failed.get_or_insert(error);
                    return;
                }
            };
            let id = match self.next.expression_id() {
                Ok(id) => id,
                Err(error) => {
                    self.failed.get_or_insert(error);
                    return;
                }
            };
            let read = Expr {
                id,
                origin: expr.origin,
                kind: ExprKind::Local(binding),
            };
            let mut value = std::mem::replace(expr, read);
            // The loop may reach `expr` only past a test that narrowed an operand.
            if let Err(error) = self.next.renew(&mut value) {
                self.failed.get_or_insert(error);
            }
            self.found.push((
                Binding {
                    id: binding,
                    name: format!("hoisted{}", binding.0),
                    declared: ValueType::plain(ScalarKind::Number),
                    mutable: false,
                    generated: true,
                    label_jump_flag: false,
                },
                value,
            ));
            return;
        }
        visit_mut::walk_expr(self, expr);
    }
}

struct Pass<'a> {
    declared: &'a Declared,
    events: &'a Events,
    captured: &'a HashSet<BindingId>,
    next: &'a mut Next,
    failed: Option<anyhow::Error>,
}
impl Pass<'_> {
    fn block(&mut self, block: &mut Block) {
        let statements = std::mem::take(&mut block.statements);
        let mut rebuilt = Vec::with_capacity(statements.len());
        for mut statement in statements {
            self.children(&mut statement);
            if matches!(
                statement.kind,
                StmtKind::While { .. } | StmtKind::DoWhile { .. } | StmtKind::For { .. }
            ) {
                for (binding, value) in self.hoist(&mut statement) {
                    rebuilt.push(Stmt {
                        id: self.statement_id(),
                        origin: value.origin,
                        kind: StmtKind::Declare(vec![Declaration {
                            binding: binding.clone(),
                            initializer: value,
                        }]),
                    });
                    block.bindings.push(binding);
                }
            }
            rebuilt.push(statement);
        }
        block.statements = rebuilt;
    }
    fn statement_id(&mut self) -> StmtId {
        match self.next.statement_id() {
            Ok(id) => id,
            Err(error) => {
                self.failed.get_or_insert(error);
                StmtId(0)
            }
        }
    }
    fn children(&mut self, statement: &mut Stmt) {
        match &mut statement.kind {
            StmtKind::Block(block) => self.block(block),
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
            StmtKind::If { yes, no, .. } => {
                self.children(yes);
                if let Some(no) = no {
                    self.children(no);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::DoWhile { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::ForOf { body, .. } => self.children(body),
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    for statement in &mut case.body {
                        self.children(statement);
                    }
                }
            }
            _ => {}
        }
    }
    fn hoist(&mut self, statement: &mut Stmt) -> Vec<(Binding, Expr)> {
        // Why a declaration counts as a write: the initialiser runs again on every iteration.
        let variant = self
            .events
            .within(statement.id)
            .iter()
            .filter_map(|event| match event {
                Event::Write { binding, .. } => Some(*binding),
                Event::Capture { .. } => None,
            })
            .collect();
        let mut hoist = Hoist {
            declared: self.declared,
            captured: self.captured,
            variant,
            next: self.next,
            found: Vec::new(),
            failed: None,
        };
        // The loop condition and update of a `for` run each iteration like the body, but a `for`
        // initializer runs once, so it is left alone.
        match &mut statement.kind {
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                hoist.expr(test);
                visit_mut::VisitMut::stmt(&mut hoist, body);
            }
            StmtKind::For {
                test, update, body, ..
            } => {
                if let Some(test) = test {
                    hoist.expr(test);
                }
                visit_mut::VisitMut::stmt(&mut hoist, body);
                if let Some(update) = update {
                    hoist.expr(update);
                }
            }
            _ => {}
        }
        if let Some(error) = hoist.failed {
            self.failed.get_or_insert(error);
        }
        hoist.found
    }
}

/// Hoists loop-invariant bitwise expressions out of the loops of every function.
pub fn hoist(program: &mut Program) -> Result<()> {
    let mut next = Next::after(program);
    let mut failed = None;
    // Why owned: the index borrows the program, which the pass rewrites. The rewrite adds
    // bindings that no operand test asks about and moves reads, never writes, so the log of the
    // unrewritten program answers for every loop.
    let events = flow::Index::build(program).events().clone();
    let captured: HashSet<BindingId> = events.captures().collect();
    let ids: Vec<_> = program.functions.keys().copied().collect();
    for id in ids {
        let mut declared = Declared::default();
        declared.function(&program.functions[&id]);
        let Some(function) = program.functions.get_mut(&id) else {
            continue;
        };
        let mut pass = Pass {
            declared: &declared,
            events: &events,
            captured: &captured,
            next: &mut next,
            failed: None,
        };
        pass.block(&mut function.body);
        if let Some(error) = pass.failed {
            failed.get_or_insert(error);
        }
    }
    failed.map_or(Ok(()), Err)
}
