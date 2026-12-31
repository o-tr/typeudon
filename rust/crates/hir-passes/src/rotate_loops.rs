//! `while (test) body` as `if (test) do body while (test)`, so the analyses read the first test
//! with what holds before the loop and not with what every iteration may have done since.
use super::split_entries::{Next, copy_statement};
use anyhow::Result;
use typeudon_hir::flow::{self, Events};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// The most nodes a test may have to be written out twice.
const MAX_TEST_NODES: usize = 32;

pub fn rotate(program: &mut Program) -> Result<()> {
    let mut next = Next::after(program);
    // Read before any loop is rewritten; a rewritten loop keeps the identity its events are under.
    let events = flow::Index::build(program).events().clone();
    let ids: Vec<_> = program.functions.keys().copied().collect();
    for id in ids {
        let Some(function) = program.functions.get_mut(&id) else {
            continue;
        };
        let mut statements = std::mem::take(&mut function.body.statements);
        let mut rotator = Rotator {
            program,
            next: &mut next,
            events: &events,
            failed: Ok(()),
        };
        for statement in &mut statements {
            rotator.stmt(statement);
        }
        rotator.failed?;
        if let Some(function) = program.functions.get_mut(&id) {
            function.body.statements = statements;
        }
    }
    Ok(())
}

struct Rotator<'a> {
    program: &'a mut Program,
    next: &'a mut Next,
    events: &'a Events,
    failed: Result<()>,
}

/// Whether a test is worth a second copy: a small one that reads an element at a position the loop
/// moves, where the first position is often known better than the later ones.
struct Test<'a> {
    written: &'a typeudon_hir::HashSet<BindingId>,
    nodes: usize,
    in_index: bool,
    indexes_written: bool,
    /// An expression the second copy is not written for: a call or anything that makes a value
    /// with an identity of its own.
    unsupported: bool,
}

impl Visit for Test<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        match &expr.kind {
            ExprKind::Local(id) if self.in_index => {
                self.indexes_written |= self.written.contains(id);
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.expr(array);
                let outer = std::mem::replace(&mut self.in_index, true);
                self.expr(index);
                self.in_index = outer;
                return;
            }
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Get { .. } => {}
            _ => self.unsupported = true,
        }
        visit::walk_expr(self, expr);
    }
}

fn worth_rotating(test: &Expr, written: &typeudon_hir::HashSet<BindingId>) -> bool {
    let mut shape = Test {
        written,
        nodes: 0,
        in_index: false,
        indexes_written: false,
        unsupported: false,
    };
    shape.expr(test);
    shape.indexes_written && !shape.unsupported && shape.nodes <= MAX_TEST_NODES
}

impl Rotator<'_> {
    fn rotated(&mut self, stmt: &Stmt, test: &Expr, body: &Stmt) -> Result<StmtKind> {
        let probe = Stmt {
            id: stmt.id,
            origin: stmt.origin,
            kind: StmtKind::Eval(test.clone()),
        };
        let StmtKind::Eval(again) = copy_statement(self.program, self.next, &probe)?.kind else {
            unreachable!("a copy keeps its kind");
        };
        let looped = Stmt {
            id: self.next.statement_id()?,
            origin: stmt.origin,
            kind: StmtKind::DoWhile {
                body: Box::new(body.clone()),
                test: again,
            },
        };
        Ok(StmtKind::If {
            test: test.clone(),
            yes: Box::new(looped),
            no: None,
        })
    }
}

impl VisitMut for Rotator<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        visit_mut::walk_stmt(self, stmt);
        let StmtKind::While { test, body } = &stmt.kind else {
            return;
        };
        let written = self
            .events
            .within(stmt.id)
            .iter()
            .map(|event| event.binding())
            .collect();
        if !worth_rotating(test, &written) {
            return;
        }
        match self.rotated(stmt, test, body) {
            Ok(kind) => stmt.kind = kind,
            Err(error) => self.failed = Err(error),
        }
    }
}
