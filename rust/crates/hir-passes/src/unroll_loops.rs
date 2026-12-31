//! Write out, or split, a loop whose trips are known before it runs.
//!
//! The caller says what the loop means: the values its counter takes, or the constant module array
//! it walks (`Trips`). What the loop looks like plays no part, so equal loops are treated alike.
//! Each trip's copy of the body has the counter and the known cells of unchanged module arrays
//! written in, and the tests those decide are removed.
//!
//! One cost rule then picks the form, from what the copies save and how large they are:
//! every trip written out, or the loop divided into the stretches of trips whose tests answer
//! alike, or the loop as it was. A copy per trip is worth its size when the copies read constant
//! data, which the loop read on every trip; a loop per stretch is worth it when only tests are
//! decided, as it decides the same tests in far less code.
use super::split_entries::{Next, copy_statement};
use anyhow::Result;
use typeudon_hir::flow::{self, loop_jumps};
use typeudon_hir::{
    HashMap, HashSet,
    constant::{self, Constant},
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// The most nodes the copies of one body may have together when they replace the loop.
const MAX_UNROLLED_NODES: usize = 600;
/// The most loops one loop is divided into, and the most nodes their bodies may have together.
const MAX_STRETCHES: usize = 5;
const MAX_SPLIT_NODES: usize = 400;

/// The trips of a loop statement, as the caller's loop summary reads them.
pub enum Trips {
    /// A Number counter that holds `values`, one per trip, and `end` after the last one. `step` is the
    /// expression that moves it. `outer` when the counter is declared before the loop, so that it
    /// is observable after it.
    Counted {
        counter: Binding,
        values: Vec<i64>,
        end: i64,
        step: ExprId,
        outer: bool,
        /// The header's assignment of the start to an outer counter.
        assigned: Option<ExprId>,
    },
    /// A `for...of` over a module array.
    Items { table: BindingId },
}

/// A constant of an unchanged module array: a primitive literal, or an array of constants.
#[derive(Clone)]
pub enum Cell {
    Value(Literal),
    Row(Vec<Cell>),
}

/// The module `const`s that are an array of constants. Whether their contents stay unchanged is
/// the caller's to certify.
pub fn tables(program: &Program) -> HashMap<BindingId, Cell> {
    fn cell(expr: &Expr) -> Option<Cell> {
        match &expr.kind {
            ExprKind::Array { items, .. } => items
                .iter()
                .map(|item| match item {
                    ArrayItem::Element(expr) => cell(expr),
                    ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => None,
                })
                .collect::<Option<_>>()
                .map(Cell::Row),
            ExprKind::Literal(Literal::Number(value)) if !value.is_finite() => None,
            ExprKind::Literal(literal) => Some(Cell::Value(literal.clone())),
            _ => constant::closed(expr)?
                .number()
                .filter(|value| value.is_finite())
                .map(|value| Cell::Value(Literal::Number(value))),
        }
    }
    program
        .modules
        .iter()
        .filter(|declaration| !declaration.binding.mutable)
        .filter_map(|declaration| {
            let cell = cell(&declaration.initializer)?;
            matches!(cell, Cell::Row(_)).then_some((declaration.binding.id, cell))
        })
        .collect()
}

/// Every local a statement declares, the ones a loop writes included.
pub fn declared(program: &Program) -> HashMap<BindingId, Binding> {
    struct Declared(HashMap<BindingId, Binding>);
    impl Visit for Declared {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Declare(declarations) = &stmt.kind {
                for declaration in declarations {
                    self.0
                        .insert(declaration.binding.id, declaration.binding.clone());
                }
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut declared = Declared(HashMap::default());
    for function in program.functions.values() {
        for statement in &function.body.statements {
            declared.stmt(statement);
        }
    }
    declared.0
}

/// Drops the declarations of the names in `rows` that nothing reads any more: naming a row of a
/// constant array has no effect, and each is a read of the array on every trip. A later name may
/// be what reads an earlier one, so the last goes first.
fn drop_unread_rows(statement: &mut Stmt, rows: &HashSet<BindingId>) {
    struct Reads(HashSet<BindingId>);
    impl Visit for Reads {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Local(id) = expr.kind {
                self.0.insert(id);
            }
            visit::walk_expr(self, expr);
        }
    }
    loop {
        let mut reads = Reads(HashSet::default());
        reads.stmt(statement);
        let StmtKind::Block(block) = &mut statement.kind else {
            return;
        };
        let mut dropped = HashSet::default();
        for inner in &mut block.statements {
            if let StmtKind::Declare(declarations) = &mut inner.kind {
                declarations.retain(|declaration| {
                    let id = declaration.binding.id;
                    let unread = rows.contains(&id) && !reads.0.contains(&id);
                    if unread {
                        dropped.insert(id);
                    }
                    !unread
                });
            }
        }
        if dropped.is_empty() {
            return;
        }
        block
            .bindings
            .retain(|binding| !dropped.contains(&binding.id));
        block.statements.retain(|inner| {
            !matches!(&inner.kind, StmtKind::Declare(declarations) if declarations.is_empty())
        });
    }
}

/// What one copy of a body knows.
struct Write<'a> {
    tables: &'a HashMap<BindingId, Cell>,
    /// The counter and the value it holds on this trip.
    counter: Option<(&'a Binding, i64)>,
    /// Immutable locals of the body that hold a row or a cell.
    locals: HashMap<BindingId, Cell>,
    /// Whether the known values replace the reads, or only decide the tests.
    substitute: bool,
    /// Every test that was decided with its answer, in order.
    decisions: Vec<(ExprId, bool)>,
    /// The literals that were read from a constant array, or computed from one.
    data: HashSet<ExprId>,
    /// Arguments of project calls that are such literals.
    arguments: usize,
}

impl Write<'_> {
    fn cell(&self, expr: &Expr) -> Option<&Cell> {
        match &expr.kind {
            ExprKind::Local(id) => self.locals.get(id),
            ExprKind::Module(id) => self.tables.get(id),
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                let Cell::Row(cells) = self.cell(array)? else {
                    return None;
                };
                let index = self.value(index)?.number()?;
                if index < 0.0 || index.fract() != 0.0 {
                    return None;
                }
                cells.get(index as usize)
            }
            _ => None,
        }
    }

    /// The value an expression has on this trip, when reading it has no effect.
    fn value(&self, expr: &Expr) -> Option<Constant> {
        constant::evaluate(expr, &mut |leaf| match &leaf.kind {
            ExprKind::Local(id) if self.counter.is_some_and(|(c, _)| c.id == *id) => self
                .counter
                .map(|(_, value)| Constant::Number(value as f64)),
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => match self.cell(receiver)? {
                Cell::Row(cells) => Some(Constant::Number(cells.len() as f64)),
                Cell::Value(_) => None,
            },
            ExprKind::Local(_) | ExprKind::Index(_) => match self.cell(leaf)? {
                Cell::Value(literal) => Constant::literal(literal),
                Cell::Row(_) => None,
            },
            _ => None,
        })
    }

    fn holds_data(&self, expr: &Expr) -> bool {
        struct Holds<'d>(&'d HashSet<ExprId>, bool);
        impl Visit for Holds<'_> {
            fn expr(&mut self, expr: &Expr) {
                self.1 |= self.0.contains(&expr.id);
                visit::walk_expr(self, expr);
            }
        }
        let mut holds = Holds(&self.data, false);
        holds.expr(expr);
        holds.1
    }

    fn literal(expr: &mut Expr, literal: Literal) {
        expr.kind = ExprKind::Literal(literal);
    }

    /// Learns the immutable locals of the body's top level that hold a known row or cell.
    fn declare(&mut self, body: &Stmt) {
        let StmtKind::Block(block) = &body.kind else {
            return;
        };
        for statement in &block.statements {
            let StmtKind::Declare(declarations) = &statement.kind else {
                continue;
            };
            for declaration in declarations {
                if !declaration.binding.mutable
                    && let Some(cell) = self.cell(&declaration.initializer).cloned()
                {
                    self.locals.insert(declaration.binding.id, cell);
                }
            }
        }
    }
}

impl VisitMut for Write<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Conditional { test, yes, no } = &mut expr.kind
            && let Some(answer) = self.value(test)
        {
            let answer = answer.truthy();
            self.decisions.push((test.id, answer));
            let arm = if answer { yes } else { no };
            let mut arm = (**arm).clone();
            self.expr(&mut arm);
            *expr = arm;
            return;
        }
        let literal_before = matches!(expr.kind, ExprKind::Literal(_));
        visit_mut::walk_expr(self, expr);
        if let ExprKind::Call {
            target: CallTarget::Project { .. },
            arguments,
            ..
        } = &expr.kind
        {
            self.arguments += arguments
                .iter()
                .filter(|argument| self.holds_data(argument))
                .count();
        }
        if !self.substitute || literal_before {
            return;
        }
        match &expr.kind {
            ExprKind::Local(id) if self.counter.is_some_and(|(c, _)| c.id == *id) => {
                if let Some((_, value)) = self.counter {
                    expr.kind = ExprKind::Literal(Literal::Number(value as f64));
                }
            }
            ExprKind::Local(id) => {
                if let Some(Cell::Value(literal)) = self.locals.get(id) {
                    let literal = literal.clone();
                    self.data.insert(expr.id);
                    Self::literal(expr, literal);
                }
            }
            ExprKind::Index(_) => {
                if let Some(Cell::Value(literal)) = self.cell(expr) {
                    let literal = literal.clone();
                    self.data.insert(expr.id);
                    Self::literal(expr, literal);
                }
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                ..
            } => {
                if let Some(value) = self.value(expr).and_then(|value| value.number()) {
                    Self::literal(expr, Literal::Number(value));
                }
            }
            ExprKind::Binary { left, right, .. }
                if matches!(left.kind, ExprKind::Literal(Literal::Number(_)))
                    && matches!(right.kind, ExprKind::Literal(Literal::Number(_))) =>
            {
                if self.data.contains(&left.id) || self.data.contains(&right.id) {
                    self.data.insert(expr.id);
                }
                match constant::closed(expr) {
                    Some(Constant::Number(value)) if value.is_finite() => {
                        Self::literal(expr, Literal::Number(value));
                    }
                    Some(Constant::Boolean(value)) => {
                        Self::literal(expr, Literal::Boolean(value));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        if let StmtKind::If { test, yes, no } = &mut stmt.kind
            && let Some(answer) = self.value(test)
        {
            let answer = answer.truthy();
            self.decisions.push((test.id, answer));
            let arm = if answer {
                Some(yes.as_ref())
            } else {
                no.as_deref()
            };
            match arm.cloned() {
                Some(arm) => *stmt = arm,
                None => stmt.kind = StmtKind::Empty,
            }
            self.stmt(stmt);
            return;
        }
        visit_mut::walk_stmt(self, stmt);
    }
}

#[derive(Default)]
struct Size {
    nodes: usize,
    calls: bool,
}

impl Visit for Size {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        self.calls |= matches!(
            expr.kind,
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            }
        );
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        self.nodes += 1;
        visit::walk_stmt(self, stmt);
    }
}

fn size(stmt: &Stmt) -> Size {
    let mut size = Size::default();
    size.stmt(stmt);
    size
}

struct Pass<'a> {
    tables: &'a HashMap<BindingId, Cell>,
    trips_of: &'a dyn Fn(&[Stmt], &Stmt) -> Option<Trips>,
    events: &'a flow::Events,
    /// The locals a closure captures.
    captured: HashSet<BindingId>,
    next: Next,
    changed: bool,
}

/// One trip written out, with what it decided.
struct Copy {
    statement: Stmt,
    /// The expressions that were read from a constant array, or computed from one.
    data: usize,
    /// Arguments of project calls that hold one.
    arguments: usize,
}

impl Pass<'_> {
    fn expression(&mut self, origin: Origin, kind: ExprKind) -> Result<Expr> {
        Ok(Expr {
            id: self.next.expression()?,
            origin,
            kind,
        })
    }

    /// The statements that replace the loop, or `None` when it is left as it is.
    fn replace(
        &mut self,
        program: &mut Program,
        preceding: &[Stmt],
        looped: &Stmt,
    ) -> Result<Option<Stmt>> {
        let Some(trips) = (self.trips_of)(preceding, looped) else {
            return Ok(None);
        };
        let body = match &looped.kind {
            StmtKind::For { body, .. } | StmtKind::ForOf { body, .. } => (**body).clone(),
            // The step is the body's last statement.
            StmtKind::While { body, .. } => {
                let mut body = (**body).clone();
                let StmtKind::Block(block) = &mut body.kind else {
                    return Ok(None);
                };
                block.statements.pop();
                body
            }
            _ => return Ok(None),
        };
        // Why the writes are asked of the flow events: the trips hold only while nothing but the
        // step moves the counter.
        if let Trips::Counted {
            counter,
            step,
            outer,
            assigned,
            ..
        } = &trips
            && (self
                .events
                .counter_writes_after(looped.id, counter.id, *assigned, Some(*step))
                != flow::CounterWrites::StepOnly
                || *outer && self.captured.contains(&counter.id))
        {
            return Ok(None);
        }
        let jumps = loop_jumps(std::slice::from_ref(&body));
        if jumps.may_break_early || jumps.may_continue {
            return Ok(None);
        }
        let (count, original) = match &trips {
            Trips::Counted { values, .. } => (values.len(), size(&body)),
            Trips::Items { table } => match self.tables.get(table) {
                Some(Cell::Row(cells)) => (cells.len(), size(&body)),
                _ => return Ok(None),
            },
        };
        if count < 2 || count.saturating_mul(2) > MAX_UNROLLED_NODES {
            return self.split(program, looped, &body, &trips);
        }
        let mut copies = Vec::with_capacity(count);
        for trip in 0..count {
            let Some(copy) = self.trip(program, looped, &body, &trips, trip)? else {
                return Ok(None);
            };
            copies.push(copy);
        }
        let nodes: usize = copies.iter().map(|copy| size(&copy.statement).nodes).sum();
        let read: usize = copies.iter().map(|copy| copy.data).sum();
        let arguments: usize = copies.iter().map(|copy| copy.arguments).sum();
        // Why a body that calls needs constant data as an argument: each copy is a call site of
        // its own, which the backend inlines less. A callee copied for data it is passed pays
        // that back.
        let worth = if original.calls {
            arguments > 0
        } else {
            read > 0 || matches!(trips, Trips::Items { .. })
        };
        if !worth || nodes > MAX_UNROLLED_NODES {
            return self.split(program, looped, &body, &trips);
        }
        let mut statements: Vec<_> = copies.into_iter().map(|copy| copy.statement).collect();
        if let Trips::Counted {
            counter,
            end,
            outer: true,
            values,
            ..
        } = &trips
        {
            // Why each value is stored too: a handler around the loop, or code after it, reads
            // the counter; a store that nothing reads is removed later.
            for (position, value) in values.iter().enumerate().rev() {
                statements.insert(position, self.store(looped, counter, *value)?);
            }
            statements.push(self.store(looped, counter, *end)?);
        }
        Ok(Some(Stmt {
            id: looped.id,
            origin: looped.origin,
            kind: StmtKind::Block(Block {
                bindings: Vec::new(),
                statements,
            }),
        }))
    }

    fn store(&mut self, looped: &Stmt, counter: &Binding, value: i64) -> Result<Stmt> {
        let value = self.expression(
            looped.origin,
            ExprKind::Literal(Literal::Number(value as f64)),
        )?;
        let assign = self.expression(
            looped.origin,
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Local(counter.id),
                value: Box::new(value),
            },
        )?;
        Ok(Stmt {
            id: self.next.statement_id()?,
            origin: looped.origin,
            kind: StmtKind::Eval(assign),
        })
    }

    /// The copy of the body for one trip.
    fn trip(
        &mut self,
        program: &mut Program,
        looped: &Stmt,
        body: &Stmt,
        trips: &Trips,
        trip: usize,
    ) -> Result<Option<Copy>> {
        let mut block = match &body.kind {
            StmtKind::Block(block) => block.clone(),
            _ => Block {
                bindings: Vec::new(),
                statements: vec![body.clone()],
            },
        };
        let mut write = Write {
            tables: self.tables,
            counter: None,
            locals: HashMap::default(),
            substitute: true,
            decisions: Vec::new(),
            data: HashSet::default(),
            arguments: 0,
        };
        match trips {
            Trips::Counted {
                counter, values, ..
            } => write.counter = Some((counter, values[trip])),
            Trips::Items { table } => {
                let (
                    StmtKind::ForOf {
                        binding, iterable, ..
                    },
                    Some(Cell::Row(cells)),
                ) = (&looped.kind, self.tables.get(table))
                else {
                    return Ok(None);
                };
                let cell = &cells[trip];
                // Why a row stays an element read: the row is an object the body may compare or
                // hand on, so only the cells read through it are written in.
                let initializer = match cell {
                    Cell::Value(literal) => ExprKind::Literal(literal.clone()),
                    Cell::Row(_) => {
                        let position = self.expression(
                            looped.origin,
                            ExprKind::Literal(Literal::Number(trip as f64)),
                        )?;
                        ExprKind::boundary_checked_index(
                            self.expression(looped.origin, iterable.kind.clone())?,
                            position,
                        )
                    }
                };
                // Why not a `let` item that holds a value: the body may write it.
                if !binding.mutable || matches!(cell, Cell::Row(_)) {
                    write.locals.insert(binding.id, cell.clone());
                }
                if binding.mutable && matches!(cell, Cell::Row(_)) {
                    return Ok(None);
                }
                let initializer = self.expression(looped.origin, initializer)?;
                block.bindings.push((**binding).clone());
                block.statements.insert(
                    0,
                    Stmt {
                        id: looped.id,
                        origin: looped.origin,
                        kind: StmtKind::Declare(vec![Declaration {
                            binding: (**binding).clone(),
                            initializer,
                        }]),
                    },
                );
            }
        }
        let mut statement = Stmt {
            id: looped.id,
            origin: looped.origin,
            kind: StmtKind::Block(block),
        };
        write.declare(&statement);
        write.stmt(&mut statement);
        let rows = write
            .locals
            .iter()
            .filter(|(_, cell)| matches!(cell, Cell::Row(_)))
            .map(|(id, _)| *id)
            .collect();
        drop_unread_rows(&mut statement, &rows);
        let (data, arguments) = (write.data.len(), write.arguments);
        let Ok(statement) = copy_statement(program, &mut self.next, &statement) else {
            return Ok(None);
        };
        Ok(Some(Copy {
            statement,
            data,
            arguments,
        }))
    }

    /// Divides a counted loop into the stretches of trips whose tests answer alike.
    fn split(
        &mut self,
        program: &mut Program,
        looped: &Stmt,
        body: &Stmt,
        trips: &Trips,
    ) -> Result<Option<Stmt>> {
        let Trips::Counted {
            counter,
            values,
            end,
            ..
        } = trips
        else {
            return Ok(None);
        };
        // Stretches as (first trip, answers).
        let mut stretches: Vec<(usize, Vec<(ExprId, bool)>)> = Vec::new();
        for (trip, value) in values.iter().enumerate() {
            let mut write = Write {
                tables: self.tables,
                counter: Some((counter, *value)),
                locals: HashMap::default(),
                substitute: false,
                decisions: Vec::new(),
                data: HashSet::default(),
                arguments: 0,
            };
            write.stmt(&mut body.clone());
            if stretches
                .last()
                .is_none_or(|(_, last)| *last != write.decisions)
            {
                stretches.push((trip, write.decisions));
                if stretches.len() > MAX_STRETCHES {
                    return Ok(None);
                }
            }
        }
        let original = size(body);
        // Why at least two trips a stretch on average: a loop of one trip pays for its own test
        // and saves none.
        if stretches.len() < 2
            || values.len() < stretches.len() * 2
            || original.calls
            || original.nodes.saturating_mul(stretches.len()) > MAX_SPLIT_NODES
        {
            return Ok(None);
        }
        let up = values.first() < Some(end);
        let mut loops = Vec::with_capacity(stretches.len());
        for (position, (first, _)) in stretches.iter().enumerate() {
            let limit = stretches
                .get(position + 1)
                .map_or(*end, |(next, _)| values[*next]);
            let Ok(mut copy) = copy_statement(program, &mut self.next, looped) else {
                return Ok(None);
            };
            let (test, inner, counter_id) = match &mut copy.kind {
                StmtKind::For {
                    init,
                    test: Some(test),
                    body,
                    ..
                } => {
                    let id = match init {
                        Some(ForInit::Declarations(declarations)) => {
                            let [declaration] = declarations.as_mut_slice() else {
                                return Ok(None);
                            };
                            declaration.initializer.kind =
                                ExprKind::Literal(Literal::Number(values[*first] as f64));
                            declaration.binding.id
                        }
                        Some(ForInit::Expression(Expr {
                            kind: ExprKind::Assign { value, .. },
                            ..
                        })) => {
                            value.kind = ExprKind::Literal(Literal::Number(values[*first] as f64));
                            counter.id
                        }
                        // The counter goes on from where the stretch before left it.
                        _ => counter.id,
                    };
                    (test, body, id)
                }
                StmtKind::While { test, body } => (test, body, counter.id),
                _ => return Ok(None),
            };
            let origin = test.origin;
            let left = self.expression(origin, ExprKind::Local(counter_id))?;
            let right =
                self.expression(origin, ExprKind::Literal(Literal::Number(limit as f64)))?;
            test.kind = ExprKind::Binary {
                operator: if up {
                    BinaryOperator::LessThan
                } else {
                    BinaryOperator::GreaterThan
                },
                left: Box::new(left),
                right: Box::new(right),
            };
            let copied_counter = Binding {
                id: counter_id,
                ..counter.clone()
            };
            let mut write = Write {
                tables: self.tables,
                counter: Some((&copied_counter, values[*first])),
                locals: HashMap::default(),
                substitute: false,
                decisions: Vec::new(),
                data: HashSet::default(),
                arguments: 0,
            };
            write.stmt(inner);
            loops.push(copy);
        }
        Ok(Some(Stmt {
            id: looped.id,
            origin: looped.origin,
            kind: StmtKind::Block(Block {
                bindings: Vec::new(),
                statements: loops,
            }),
        }))
    }

    /// Rewrites the loops of a statement list, inner loops first.
    fn statements(&mut self, program: &mut Program, statements: &mut [Stmt]) -> Result<()> {
        for position in 0..statements.len() {
            let (preceding, rest) = statements.split_at_mut(position);
            let statement = &mut rest[0];
            self.nested(program, statement)?;
            if let Some(replacement) = self.replace(program, preceding, statement)? {
                *statement = replacement;
                self.changed = true;
            }
        }
        Ok(())
    }

    fn nested(&mut self, program: &mut Program, statement: &mut Stmt) -> Result<()> {
        match &mut statement.kind {
            StmtKind::Block(block) => self.statements(program, &mut block.statements),
            StmtKind::If { yes, no, .. } => {
                self.nested(program, yes)?;
                match no {
                    Some(no) => self.nested(program, no),
                    None => Ok(()),
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::DoWhile { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::ForOf { body, .. } => self.nested(program, body),
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    self.statements(program, &mut case.body)?;
                }
                Ok(())
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.statements(program, &mut block.statements)?;
                }
                Ok(())
            }
            StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_) => Ok(()),
        }
    }
}

/// Rewrites every loop the cost rule picks, and says whether any was. `tables` are the module
/// arrays whose contents never change, and `trips_of` reads a loop that follows the given
/// statements in one block.
pub fn unroll(
    program: &mut Program,
    tables: &HashMap<BindingId, Cell>,
    events: &flow::Events,
    trips_of: &dyn Fn(&[Stmt], &Stmt) -> Option<Trips>,
) -> Result<bool> {
    // Why of every function: a closure's loop may count in a local of the function that made it,
    // which a call in the loop can then write.
    let captured = program
        .functions
        .values()
        .flat_map(|function| &function.body.statements)
        .flat_map(|statement| events.within(statement.id))
        .filter_map(|event| match event {
            flow::Event::Capture { binding, .. } => Some(*binding),
            _ => None,
        })
        .collect();
    let mut pass = Pass {
        tables,
        trips_of,
        events,
        captured,
        next: Next::after(program),
        changed: false,
    };
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    for id in ids {
        let Some(function) = program.functions.get_mut(&id) else {
            continue;
        };
        // Why taken out: the copies read the program's identity tables while they are made.
        let mut statements = std::mem::take(&mut function.body.statements);
        let result = pass.statements(program, &mut statements);
        if let Some(function) = program.functions.get_mut(&id) {
            function.body.statements = statements;
        }
        result?;
    }
    Ok(pass.changed)
}
