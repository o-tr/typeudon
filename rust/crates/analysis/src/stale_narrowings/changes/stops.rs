//! What changes where a generator written out as a loop stops or goes on.
//!
//! The generator and the loop body take turns in one function, and the checker follows an
//! assignment only in the function it is written in. So where the body goes on, what the
//! generator's side writes may have changed, and where the generator goes on, what the body
//! writes. The walk takes an assignment as followed wherever it is written, which these points
//! correct; a write by a call is taken in where it stands, and again here because a test after
//! it narrows the place for the one side only.
//!
//! In a generator written out as a class, a `break` or `continue` ends the `try` it is in, and
//! the end of the `finally` it runs is such a point too. So is the start of what a throw out of a
//! `catch` enters, where the body of that `catch` is written outside its `try`.
use super::{Calls, Collect};
use crate::effects::{Analysis, Kinds, Slot};
use crate::hir::{
    visit_mut::{self, VisitMut},
    *,
};
use typeudon_hir::{HashMap, HashSet};

/// The changes at each point, by the value that marks it (`Program::suspensions`).
pub(super) type Stops = HashMap<ExprId, Calls>;

pub(super) fn written_across(
    program: &mut Program,
    writes: &Analysis,
    references: &HashMap<ExprId, u64>,
) -> Stops {
    let mut expansions = Expansions {
        literals: &program.literals,
        marks: &program.suspensions,
        writes,
        references,
        stops: Stops::default(),
    };
    if !program.suspensions.is_empty() {
        for function in program.functions.values_mut() {
            expansions.list(&mut function.body.statements);
            for statement in &mut function.body.statements {
                expansions.stmt(statement);
            }
        }
    }
    expansions.stops
}

/// The mark `statement` is.
fn mark_of(marks: &HashSet<ExprId>, statement: &Stmt) -> Option<(SuspensionMark, ExprId)> {
    let expr = statement.direct_eval()?;
    if !marks.contains(&expr.id) {
        return None;
    }
    let value = match expr.kind {
        ExprKind::Literal(Literal::Number(value)) => value,
        ExprKind::Literal(Literal::Int32(value)) => value.into(),
        _ => return None,
    };
    SuspensionMark::ALL
        .into_iter()
        .find(|mark| mark.value() == value)
        .map(|mark| (mark, expr.id))
}

/// The stretches of `statements` from an `open` mark to its `close` mark, outermost only: where
/// each starts and ends, with the ids of the two marks.
fn stretches(
    marks: &HashSet<ExprId>,
    statements: &[Stmt],
    open: SuspensionMark,
    close: SuspensionMark,
) -> Vec<(usize, ExprId, usize, ExprId)> {
    let mut found = Vec::new();
    let mut opened = Vec::new();
    for (at, statement) in statements.iter().enumerate() {
        match mark_of(marks, statement) {
            Some((mark, id)) if mark == open => opened.push((at, id)),
            Some((mark, id)) if mark == close => {
                if let Some((from, start)) = opened.pop()
                    && opened.is_empty()
                {
                    found.push((from, start, at, id));
                }
            }
            _ => {}
        }
    }
    found
}

/// The statement lists `statement` holds. Why all of them: lowering may join the block of an
/// expansion with any list around it, not only with a block statement's.
fn lists(statement: &mut Stmt) -> Vec<&mut [Stmt]> {
    match &mut statement.kind {
        StmtKind::Block(block) => vec![&mut block.statements[..]],
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => std::iter::once(body)
            .chain(catch)
            .chain(finalizer)
            .map(|block| &mut block.statements[..])
            .collect(),
        StmtKind::Switch { cases, .. } => cases.iter_mut().map(|case| &mut case.body[..]).collect(),
        _ => Vec::new(),
    }
}

struct Expansions<'a> {
    literals: &'a LiteralReads,
    marks: &'a HashSet<ExprId>,
    writes: &'a Analysis,
    references: &'a HashMap<ExprId, u64>,
    stops: Stops,
}

impl Expansions<'_> {
    /// Adds what `statements` may change.
    fn changes(&self, statements: &mut [Stmt], into: &mut Calls) {
        let none = Stops::default();
        let mut calls = Collect::new(self.writes, &none, self.references);
        let mut stored = Stored::default();
        for statement in statements {
            calls.stmt(statement);
            stored.stmt(statement);
        }
        into.join(&calls.calls);
        into.join(&stored.0);
    }

    /// Takes the expansions written among `statements`.
    fn list(&mut self, statements: &mut [Stmt]) {
        for (from, _, to, end) in stretches(
            self.marks,
            statements,
            SuspensionMark::Begin,
            SuspensionMark::End,
        ) {
            self.expansion(&mut statements[from + 1..to], end);
        }
        let jumped = |statement: &Stmt| match mark_of(self.marks, statement) {
            Some((SuspensionMark::JumpedThrough, id)) => Some(id),
            Some(_) | None => None,
        };
        let found = statements.iter().enumerate();
        let found = found.filter_map(|(at, statement)| Some((at, jumped(statement)?)));
        for (at, id) in found.collect::<Vec<_>>() {
            let none = Stops::default();
            let cleanup = Collect::new(self.writes, &none, self.references)
                .unfollowed(|collect| collect.statements(&mut statements[..at]));
            self.stops.entry(id).or_default().join(&cleanup);
        }
    }

    /// Takes the stores of `parts` as not followed where `entered` starts, if it is marked so.
    fn thrown_into(&mut self, parts: &mut [&mut Block], entered: Option<&mut Block>) {
        let Some(entered) = entered else {
            return;
        };
        let mut inner = Inner {
            marks: self.marks,
            only: Some(SuspensionMark::ThrownInto),
            found: Vec::new(),
        };
        for statement in &mut entered.statements {
            inner.stmt(statement);
        }
        if inner.found.is_empty() {
            return;
        }
        let none = Stops::default();
        let collect = Collect::new(self.writes, &none, self.references);
        for part in parts {
            let changed = collect.unfollowed_block(part);
            for id in &inner.found {
                self.stops.entry(*id).or_default().join(&changed);
            }
        }
    }

    /// Takes the expansion written in `statements`, after which the mark `end` stands.
    fn expansion(&mut self, statements: &mut [Stmt], end: ExprId) {
        let none = Stops::default();
        let mut sides = Sides {
            expansions: self,
            generator: Collect::new(self.writes, &none, self.references),
            body: Calls::default(),
            steps: Vec::new(),
            yielded: Vec::new(),
            narrows: false,
            nested: false,
        };
        sides.list(statements);
        let Sides {
            generator:
                Collect {
                    calls: mut generator,
                    ..
                },
            body,
            steps,
            yielded,
            narrows,
            nested,
            ..
        } = sides;
        // Why both sides at every point of a generator that runs another: the loop of the one
        // within it may hold a `yield` of this one, which nothing here tells apart.
        if nested {
            generator.join(&body);
            let mut inner = Inner {
                marks: self.marks,
                only: None,
                found: Vec::new(),
            };
            for statement in statements.iter_mut() {
                inner.stmt(statement);
            }
            for id in inner.found.into_iter().chain([end]) {
                self.stops.entry(id).or_default().join(&generator);
            }
            return;
        }
        for (resumed, stopped) in steps {
            self.stops.entry(resumed).or_default().join(&generator);
            // Why only where the generator reads a narrowing: the checker follows the body's
            // own assignments for what the body and the code after the loop read.
            if narrows {
                self.stops.entry(stopped).or_default().join(&body);
            }
        }
        for point in yielded.into_iter().chain([end]) {
            self.stops.entry(point).or_default().join(&generator);
        }
    }
}

impl VisitMut for Expansions<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        for statements in lists(stmt) {
            self.list(statements);
        }
        if let StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } = &mut stmt.kind
        {
            self.thrown_into(&mut [body], catch.as_mut());
            let parts: Vec<_> = std::iter::once(body).chain(catch).collect();
            self.thrown_into(&mut { parts }, finalizer.as_mut());
        }
        visit_mut::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &mut expr.kind
        {
            for handler in [fulfilled, rejected].into_iter().flatten() {
                if let PromiseHandlerBody::Block(block) = &mut handler.body {
                    self.list(&mut block.statements);
                }
            }
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// The two sides of one expansion.
struct Sides<'e, 'a> {
    expansions: &'e Expansions<'a>,
    generator: Collect<'e>,
    body: Calls,
    /// The marks before and after each copy of the loop body.
    steps: Vec<(ExprId, ExprId)>,
    /// The marks before the loop variable takes each yielded value.
    yielded: Vec<ExprId>,
    /// Whether the generator reads a narrowed union.
    narrows: bool,
    /// Whether the generator's side holds another expansion.
    nested: bool,
}

impl<'e, 'a: 'e> Sides<'e, 'a> {
    /// Takes `statements`, each copy of the loop body among them on the body's side.
    fn list(&mut self, statements: &mut [Stmt]) {
        let mut next = 0;
        for (from, resumed, to, stopped) in stretches(
            self.expansions.marks,
            statements,
            SuspensionMark::BodyStarts,
            SuspensionMark::BodyEnds,
        ) {
            for statement in &mut statements[next..from] {
                self.stmt(statement);
            }
            self.expansions
                .changes(&mut statements[from + 1..to], &mut self.body);
            self.steps.push((resumed, stopped));
            next = to + 1;
        }
        for statement in &mut statements[next..] {
            self.stmt(statement);
        }
    }
}

impl<'e, 'a: 'e> VisitMut for Sides<'e, 'a> {
    fn expr(&mut self, expr: &mut Expr) {
        // Why the literal reads too: they rest on a narrowing as a union's do, with no node of
        // their own.
        let literals = self.expansions.literals;
        self.narrows |= matches!(expr.kind, ExprKind::MixedNarrow { .. })
            || literals.relying.contains(&expr.id)
            || literals.narrowed_tests.contains(&expr.id);
        self.generator.node(expr);
        stored(expr, &mut self.generator.calls);
        visit_mut::walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match mark_of(self.expansions.marks, stmt) {
            Some((SuspensionMark::Begin, _)) => self.nested = true,
            Some((SuspensionMark::Yielded, point)) => self.yielded.push(point),
            _ => {}
        }
        if let StmtKind::Switch {
            discriminant,
            cases,
        } = &mut stmt.kind
        {
            self.expr(discriminant);
            for test in cases.iter_mut().filter_map(|case| case.test.as_mut()) {
                self.expr(test);
            }
        }
        if matches!(
            stmt.kind,
            StmtKind::Block(_) | StmtKind::Try { .. } | StmtKind::Switch { .. }
        ) {
            for statements in lists(stmt) {
                self.list(statements);
            }
        } else {
            visit_mut::walk_stmt(self, stmt);
        }
    }
}

/// The marks a block holds, however deep, or those of one kind.
struct Inner<'a> {
    marks: &'a HashSet<ExprId>,
    only: Option<SuspensionMark>,
    found: Vec<ExprId>,
}

impl VisitMut for Inner<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        if let Some((mark, id)) = mark_of(self.marks, stmt)
            && self.only.is_none_or(|only| only == mark)
        {
            self.found.push(id);
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

/// Adds the place `expr` itself assigns.
fn stored(expr: &mut Expr, into: &mut Calls) {
    match expr.written_place() {
        Some(Place::Module(binding)) => {
            into.hidden.wrote(Slot::Module(*binding), Kinds::ANY);
        }
        Some(Place::Field {
            target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
            ..
        }) => {
            into.hidden.wrote(Slot::Field(*field), Kinds::ANY);
        }
        Some(Place::Index { .. }) => {
            into.direct.arrays = true;
            into.direct.elements.any = true;
        }
        _ => {}
    }
}

/// The places a stretch of code assigns.
#[derive(Default)]
struct Stored(Calls);

impl VisitMut for Stored {
    fn expr(&mut self, expr: &mut Expr) {
        stored(expr, &mut self.0);
        visit_mut::walk_expr(self, expr);
    }
}
