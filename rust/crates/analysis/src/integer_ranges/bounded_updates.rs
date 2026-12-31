//! Absolute Number bounds from a finite number of actual local writes.
//!
//! A counted nest need not introduce a relation between its counters. Each
//! execution of a syntactic additive write contributes at most its enclosing
//! loops' product of trips. Sum the negative and positive contributions
//! independently, including skipped branches, once per HIR generation.
//! No loop search or runtime trip is replayed here.
use super::trip_bounds::{self, Cap};
use super::*;
use typeudon_hir::budget::{CompilationBudget, Meter, Resource};
use typeudon_hir::flow::{Repeated, Role, Site, UnitKind, WriteKind};

pub(super) struct Work {
    meter: Meter,
    exhausted: bool,
}

impl Work {
    fn new(budget: &CompilationBudget) -> Self {
        Self {
            meter: budget.meter(Resource::Work),
            exhausted: false,
        }
    }

    pub(super) fn spend(&mut self, amount: u64) -> bool {
        self.exhausted |= !self.meter.spend(amount);
        !self.exhausted
    }
}

#[derive(Default)]
pub(super) struct Analysis {
    values: HashMap<BindingId, Range>,
}

#[derive(Default)]
struct Updates {
    initial: i64,
    negative: i128,
    positive: i128,
    expected: usize,
    seen: usize,
    nested: bool,
    unknown: bool,
}

impl Updates {
    fn record(&mut self, step: Option<i64>, visits: Option<u64>, depth: usize) {
        self.seen += 1;
        self.nested |= depth > 1;
        let contribution = step
            .zip(visits)
            .and_then(|(step, visits)| i128::from(step).checked_mul(i128::from(visits)));
        let Some(contribution) = contribution else {
            self.unknown = true;
            return;
        };
        let sum = if contribution < 0 {
            &mut self.negative
        } else {
            &mut self.positive
        };
        if let Some(next) = sum.checked_add(contribution) {
            *sum = next;
        } else {
            self.unknown = true;
        }
    }

    fn range(self) -> Option<Range> {
        if self.unknown || !self.nested || self.seen != self.expected {
            return None;
        }
        let low = i128::from(self.initial).checked_add(self.negative)?;
        let high = i128::from(self.initial).checked_add(self.positive)?;
        Range::new(low, high).filter(|range| range.fits_int32())
    }
}

struct Collect<'a, 'p> {
    index: &'a flow::Index<'p>,
    repeated: &'a HashSet<ExprId>,
    candidates: HashMap<BindingId, Updates>,
    visits: Option<u64>,
    depth: usize,
    enclosing: HashMap<BindingId, Range>,
    work: &'a mut Work,
}

impl Collect<'_, '_> {
    fn spend(&mut self, amount: u64) -> bool {
        self.work.spend(amount)
    }

    fn trip_census(&mut self, stmt: &Stmt) -> bool {
        // Charge even the whole indexed span when a counter proof would
        // stop early: nesting multiplies neither visits nor analysis work.
        self.spend(self.index.events().within(stmt.id).len() as u64)
    }

    fn within(&mut self, repeat: Option<u64>, visit: impl FnOnce(&mut Self)) {
        if self.work.exhausted {
            return;
        }
        let outer = self.visits;
        self.visits = outer.zip(repeat).and_then(|(a, b)| a.checked_mul(b));
        self.depth += 1;
        visit(self);
        self.depth -= 1;
        self.visits = outer;
    }
}

impl Collect<'_, '_> {
    fn sequence(&mut self, statements: &[Stmt]) {
        let mut previous = None;
        for stmt in statements {
            if self.work.exhausted {
                return;
            }
            self.statement(stmt, previous);
            previous = Some(stmt);
        }
    }

    fn body(&mut self, cap: Option<Cap>, visit: impl FnOnce(&mut Self)) {
        let previous = cap.and_then(|cap| self.enclosing.insert(cap.counter, cap.range));
        self.within(cap.map(|cap| cap.trips), visit);
        if let Some(cap) = cap {
            if let Some(previous) = previous {
                self.enclosing.insert(cap.counter, previous);
            } else {
                self.enclosing.remove(&cap.counter);
            }
        }
    }

    fn while_loop(&mut self, stmt: &Stmt, previous: Option<&Stmt>, test: &Expr, body: &Stmt) {
        let cap = if self.visits.is_some() && self.trip_census(stmt) {
            previous.and_then(|previous| {
                trip_bounds::while_after(previous, stmt, self.index, &self.enclosing, self.work)
            })
        } else {
            None
        };
        self.within(cap.and_then(|cap| cap.trips.checked_add(1)), |this| {
            this.expr(test)
        });
        self.body(cap, |this| this.stmt(body));
    }

    fn statement(&mut self, stmt: &Stmt, previous: Option<&Stmt>) {
        if !self.spend(1) {
            return;
        }
        match &stmt.kind {
            StmtKind::Block(block) => self.sequence(&block.statements),
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(ds)) => {
                        for declaration in ds {
                            self.expr(&declaration.initializer);
                        }
                    }
                    Some(ForInit::Expression(expr)) => self.expr(expr),
                    None => {}
                }
                let cap = if self.visits.is_some() && self.trip_census(stmt) {
                    trip_bounds::for_header(stmt, self.index, self.work)
                } else {
                    None
                };
                let head = cap.and_then(|cap| cap.trips.checked_add(1));
                self.within(head, |this| {
                    if let Some(test) = test {
                        this.expr(test);
                    }
                });
                self.body(cap, |this| {
                    this.stmt(body);
                    if let Some(update) = update {
                        this.expr(update);
                    }
                });
            }
            StmtKind::While { test, body } => self.while_loop(stmt, previous, test, body),
            StmtKind::DoWhile { .. } | StmtKind::ForOf { .. } => {
                self.within(None, |this| visit::walk_stmt(this, stmt));
            }
            StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => visit::walk_stmt(self, stmt),
        }
    }
}

impl Visit for Collect<'_, '_> {
    fn stmt(&mut self, stmt: &Stmt) {
        self.statement(stmt, None);
    }

    fn expr(&mut self, expr: &Expr) {
        if !self.spend(1) {
            return;
        }
        if let Some((id, step)) = crate::loop_summary::local_step(expr)
            && let Some(updates) = self.candidates.get_mut(&id)
        {
            updates.record(
                step.filter(|_| !self.repeated.contains(&expr.id)),
                self.visits,
                self.depth,
            );
        }
        visit::walk_expr(self, expr);
    }
}

fn candidate(
    index: &flow::Index<'_>,
    function: FunctionId,
    stmt: &Stmt,
    declaration: &Declaration,
    repeated: &HashSet<BindingId>,
) -> Option<Updates> {
    let id = declaration.binding.id;
    if !declaration.binding.mutable
        || declaration.binding.declared != ValueType::plain(ScalarKind::Number)
        || repeated.contains(&id)
    {
        return None;
    }
    let mentions = index.mentions(id);
    let (first, writes) = mentions.writes.split_first()?;
    let unit = index.function_unit(function)?;
    let after = index.stmt_span(stmt.id);
    if writes.is_empty()
        || after.is_unknown()
        || first.kind != WriteKind::Initialiser
        || first.site != Site::Stmt(stmt.id)
        || first.unit != unit
        || !matches!(index.unit(unit).kind, UnitKind::Function(_))
    {
        return None;
    }
    let follows = |expr: ExprId| {
        let span = index.expr_span(expr);
        !span.is_unknown() && span.start() >= after.end()
    };
    if mentions
        .reads
        .iter()
        .any(|read| read.unit != unit || matches!(read.role, Role::Captured) || !follows(read.expr))
        || writes.iter().any(|write| {
            write.unit != unit || !matches!(write.site, Site::Expr(expr) if follows(expr))
        })
    {
        return None;
    }
    let initial =
        Range::number(typeudon_hir::constant::closed(&declaration.initializer)?.number()?)?;
    Some(Updates {
        initial: initial.min,
        expected: writes.len(),
        ..Updates::default()
    })
}

impl Analysis {
    pub(super) fn new(index: &flow::Index<'_>, budget: &CompilationBudget) -> Self {
        let mut work = Work::new(budget);
        let repeated_bindings = index
            .repeated()
            .iter()
            .filter_map(|repeat| match repeat {
                Repeated::Binding(id) => Some(*id),
                _ => None,
            })
            .collect();
        let repeated_exprs = index
            .repeated()
            .iter()
            .filter_map(|repeat| match repeat {
                Repeated::Expr(id) => Some(*id),
                _ => None,
            })
            .collect();
        let mut loop_counts = HashMap::<flow::UnitId, usize>::default();
        for (_, unit) in index.loop_units() {
            if !work.spend(1) {
                return Self::default();
            }
            *loop_counts.entry(unit).or_default() += 1;
        }
        let mut values = HashMap::default();
        for function in index.program().functions.values() {
            if !work.spend(1) {
                return Self::default();
            }
            let Some(unit) = index.function_unit(function.id) else {
                continue;
            };
            if loop_counts.get(&unit).copied().unwrap_or(0) < 2 {
                continue;
            }
            let mut candidates = HashMap::default();
            for stmt in &function.body.statements {
                if !work.spend(1) {
                    return Self::default();
                }
                for declaration in stmt.direct_declarations() {
                    let mentions = index.mentions(declaration.binding.id);
                    let charge = 1_u64
                        .saturating_add(mentions.reads.len() as u64)
                        .saturating_add(mentions.writes.len() as u64);
                    if !work.spend(charge) {
                        return Self::default();
                    }
                    if let Some(found) =
                        candidate(index, function.id, stmt, declaration, &repeated_bindings)
                    {
                        candidates.insert(declaration.binding.id, found);
                    }
                }
            }
            if candidates.is_empty() {
                continue;
            }
            let mut collect = Collect {
                index,
                repeated: &repeated_exprs,
                candidates,
                visits: Some(1),
                depth: 0,
                enclosing: HashMap::default(),
                work: &mut work,
            };
            collect.sequence(&function.body.statements);
            if collect.work.exhausted {
                return Self::default();
            }
            values.extend(
                collect
                    .candidates
                    .into_iter()
                    .filter_map(|(id, steps)| Some((id, steps.range()?))),
            );
        }
        Self { values }
    }

    pub(super) fn read(&self, id: BindingId, held: Option<Range>) -> Option<Range> {
        narrow(held, self.values.get(&id).copied())
    }

    /// An actual additive write consumes its own displacement. Before it,
    /// that displacement has not been counted; afterwards it has. This
    /// distinction is needed for a postfix index at the last valid element.
    pub(super) fn write(
        &self,
        id: BindingId,
        expr: &Expr,
        held: Option<Range>,
        after: bool,
    ) -> Option<Range> {
        let Some(range) = self.values.get(&id) else {
            return held;
        };
        let proof = (|| {
            let (_, step) = crate::loop_summary::local_step(expr)?;
            let step = i128::from(step?);
            let (mut low, mut high) = (i128::from(range.min), i128::from(range.max));
            match (after, step >= 0) {
                (true, true) => low += step,
                (true, false) => high += step,
                (false, true) => high -= step,
                (false, false) => low -= step,
            }
            Range::new(low, high)
        })();
        narrow(held, proof)
    }
}

fn narrow(held: Option<Range>, proof: Option<Range>) -> Option<Range> {
    let Some(proof) = proof else {
        return held;
    };
    match held {
        Some(held) if held.kind == proof.kind => Range::new(
            i128::from(held.min.max(proof.min)),
            i128::from(held.max.min(proof.max)),
        )
        .or(Some(held)),
        Some(held) => Some(held),
        None => Some(proof),
    }
}
