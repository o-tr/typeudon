//! A typed summary of one loop, read once and queried by every consumer.
//!
//! The summary separates three questions that recognizers used to fuse into one header parse:
//! what the loop is written as (this module's syntax extraction: form, counter, start, step and
//! exit), whether its induction is proved (a named `Step::Literal`, a
//! `CounterWrites` verdict from the flow index), and whether acting on it is profitable or legal
//! for one lowering (the consumer's own gates, such as a count shape or a range proof). Unknown
//! is a value, never a proved fact waiting to be assumed: an unrecorded start, an expression
//! step, an effectful test and a `do` loop's missing pre-test each read back as themselves, so a
//! consumer that needs the proved form refuses and keeps the ordinary loop.
//!
//! Range exactness in Number semantics stays with the unified range domain. `trips` lists the
//! trips only of a counter that stays in Int32, from constants, where no rounding arises.
//!
//! One loop consumer is deliberately not folded into this query: `view_tag_search` is an
//! `if` chain over header tests, not a loop, so no summary describes it.
use self::header::Relation;
use typeudon_hir::constant::Constant;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::write::Operand;
mod entry;
mod header;
pub use crate::hir::flow::CounterWrites;
use crate::hir::flow::{Index, Span, loop_jumps};
use crate::hir::*;
pub use entry::{EnteredLoop, entered};
pub use header::{
    ascending_test, compared, conjunct_stepped_bound, counted_bound, counted_bound_with,
    counted_counter, expression_stepped_bound, increment, increment_with, unequal_counter,
    unequal_reaches_limit,
};
pub(crate) use header::{directionally_bounds, local_step};
use typeudon_hir_passes::unroll_loops::{Cell, Trips};

/// Which loop statement a summary was read from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopForm {
    For,
    While,
    DoWhile,
    ForOf,
}

/// How the counter moves between iterations. A literal is the only proved step; an expression is
/// read but not evaluated to a value, and `Unknown` gathers every other update shape.
#[derive(Clone, Copy, Debug)]
pub enum Step<'a> {
    Literal(i64),
    Expression(&'a Expr),
    Unknown,
}

impl PartialEq for Step<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Step::Literal(left), Step::Literal(right)) => left == right,
            (Step::Expression(left), Step::Expression(right)) => left.id == right.id,
            (Step::Unknown, Step::Unknown) => true,
            _ => false,
        }
    }
}

impl Eq for Step<'_> {}

impl<'a> Step<'a> {
    pub fn literal(self) -> Option<i64> {
        match self {
            Step::Literal(step) => Some(step),
            Step::Expression(_) | Step::Unknown => None,
        }
    }
}

/// How the counter is compared with the limit in the test, read as `counter <relation> limit`.
/// `Unknown` covers every test that is not one plain comparison of the counter: no test, a
/// conjunction, a call, a comparison of two other locals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitRelation {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    NotEqual,
    Unknown,
}

/// The loop's exit test as read against its counter.
#[derive(Clone, Debug)]
pub struct Exit<'a> {
    pub relation: ExitRelation,
    /// The other operand of the comparison. `None` exactly when `relation` is `Unknown`.
    pub limit: Option<&'a Expr>,
    /// Whether evaluating the test may write or call. An effectful test runs between the header
    /// and the body, so no consumer may read the limit as the value it held at entry.
    pub test_effectful: bool,
}

/// Where the counter's start was read. Only a declaration in the header itself makes the loop
/// scoped to its body, which is the subset the backend recognizers have always taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartSource {
    HeaderDeclaration,
    HeaderAssignment,
    Unknown,
}

/// One loop, summarised. See the module doc for what each field proves and what it leaves for
/// the consumer.
#[derive(Clone, Debug)]
pub struct LoopSummary<'a> {
    pub form: LoopForm,
    /// The local the step moves and the test compares. `None` when the step and the test name
    /// different locals (two counters), or neither names one: there is no induction variable to
    /// summarise, and every field that depends on the counter reads back as unknown.
    pub counter: Option<BindingId>,
    /// The counter's value read once before the loop, when the header reads it. `None` for a
    /// counter declared earlier (a `while`) and for a `do` loop: unknown, not zero.
    pub start: Option<&'a Expr>,
    pub start_source: StartSource,
    pub step: Step<'a>,
    /// The expression stepping the counter: the `for` update, or a trailing body step of a
    /// `while`/`do`. `None` when no step expression was identified.
    pub step_expr: Option<&'a Expr>,
    pub exit: Exit<'a>,
    /// The body's statements. For a `while` whose last statement steps the counter this excludes
    /// that statement, the step a `for` header would carry; every other form keeps its body whole.
    pub body: &'a [Stmt],
    pub test: Option<&'a Expr>,
    /// Whether a `continue` reaching this loop can skip the trailing step. Always false for a
    /// `for`, whose update runs on `continue`; the flag is what keeps a `while` with a continue
    /// from reading as a `for`.
    pub continue_skips_step: bool,
    /// Whether the body breaks out of this loop (a break of a nested loop or switch does not
    /// count). With this set the header only bounds the trips; it does not promise the loop runs
    /// them all.
    pub may_break_early: bool,
}

/// The statements of a loop body: a block's statements, or the one statement itself.
pub fn statements(body: &Stmt) -> &[Stmt] {
    match &body.kind {
        StmtKind::Block(block) => block.statements.as_slice(),
        _ => std::slice::from_ref(body),
    }
}

fn local_id(expression: &Expr) -> Option<BindingId> {
    match &expression.kind {
        ExprKind::Local(id) => Some(*id),
        _ => None,
    }
}

/// The locals one plain comparison names, whichever side each is on.
fn compared_locals(test: &Expr) -> Vec<BindingId> {
    let ExprKind::Binary {
        operator,
        left,
        right,
    } = &test.kind
    else {
        return Vec::new();
    };
    if !matches!(
        operator,
        BinaryOperator::LessThan
            | BinaryOperator::LessEqualThan
            | BinaryOperator::GreaterThan
            | BinaryOperator::GreaterEqualThan
            | BinaryOperator::StrictInequality
    ) {
        return Vec::new();
    }
    let mut locals = Vec::new();
    for side in [left.as_ref(), right.as_ref()] {
        if let Some(id) = local_id(side)
            && !locals.contains(&id)
        {
            locals.push(id);
        }
    }
    locals
}

/// The counter of a test/update pair: the local the step moves, when the test compares that same
/// local; otherwise the one local a step-less test compares. Two different locals is two
/// counters, which this summary does not fuse into one induction variable.
fn resolve_counter(test: Option<&Expr>, step_local: Option<BindingId>) -> Option<BindingId> {
    let compared = test.map_or_else(Vec::new, compared_locals);
    match step_local {
        Some(stepped) if compared.is_empty() || compared.contains(&stepped) => Some(stepped),
        Some(_) => None,
        None if compared.len() == 1 => compared.first().copied(),
        None => None,
    }
}

/// The integer an immutable local holds from its declaration on, when the caller knows it
/// (`immutable_integer_locals`). `step_of` reads a step through it.
pub type Literals<'f> = dyn Fn(BindingId) -> Option<i64> + 'f;

/// The local an update steps and how it steps it. A literal step comes only from
/// `header::increment`, which refuses a fractional or unsafe-integer literal, so a
/// `Step::Literal` is always an exact integer; every other stepping shape keeps its expression.
fn step_of<'a>(update: &'a Expr, literals: &Literals) -> (Option<BindingId>, Step<'a>) {
    if let Some((id, step)) = header::increment(update) {
        return (Some(id), Step::Literal(step));
    }
    let expression_step = |value: &'a Expr| match value.kind {
        // An immutable local that holds an integer literal steps as that literal does.
        ExprKind::Local(local) => literals(local).map_or(Step::Expression(value), Step::Literal),
        _ => Step::Expression(value),
    };
    let write = update.write();
    let Some((Place::Local(id), change)) = write.map(|write| (write.target, write.combined()))
    else {
        return (None, Step::Unknown);
    };
    match change {
        Some((BinaryOperator::Addition, Operand::Value(value))) => {
            (Some(*id), expression_step(value))
        }
        // A step `header::increment` declined, such as `--` of a bigint, still names its local.
        Some((_, Operand::One)) => (Some(*id), Step::Unknown),
        _ => (None, Step::Unknown),
    }
}

fn exit_of<'a>(test: Option<&'a Expr>, counter: Option<BindingId>) -> Exit<'a> {
    let Some(test) = test else {
        return Exit {
            relation: ExitRelation::Unknown,
            limit: None,
            test_effectful: false,
        };
    };
    let test_effectful = !crate::effects::reads_only(test);
    let Some(counter) = counter else {
        return Exit {
            relation: ExitRelation::Unknown,
            limit: None,
            test_effectful,
        };
    };
    if let Some((relation, limit)) = header::compared(test, counter) {
        let relation = match relation {
            Relation::Less => ExitRelation::Less,
            Relation::LessEqual => ExitRelation::LessEqual,
            Relation::Greater => ExitRelation::Greater,
            Relation::GreaterEqual => ExitRelation::GreaterEqual,
        };
        return Exit {
            relation,
            limit: Some(limit),
            test_effectful,
        };
    }
    if let Some(limit) = header::unequal_counter(test, counter) {
        return Exit {
            relation: ExitRelation::NotEqual,
            limit: Some(limit),
            test_effectful,
        };
    }
    Exit {
        relation: ExitRelation::Unknown,
        limit: None,
        test_effectful,
    }
}

/// The trailing step of a `while`/`do` body: its last statement, when that statement is one
/// evaluation stepping a local. The statements before it are the effective body.
fn trailing_step<'a>(body: &'a [Stmt]) -> (Option<&'a Expr>, Option<BindingId>, Step<'a>) {
    let Some(Stmt {
        kind: StmtKind::Eval(expression),
        ..
    }) = body.last()
    else {
        return (None, None, Step::Unknown);
    };
    let (stepped, step) = step_of(expression, &|_| None);
    if stepped.is_some() {
        (Some(expression), stepped, step)
    } else {
        (None, None, Step::Unknown)
    }
}

impl<'a> LoopSummary<'a> {
    /// The summary of a `for` header, whatever spelling the init takes. A counter declared
    /// before the loop (`for (i = 0; ...)`, `for (; ...; i++)`) is summarised with its start
    /// assigned or unknown; only a header declaration records `HeaderDeclaration`.
    pub fn for_header(
        init: Option<&'a ForInit>,
        test: Option<&'a Expr>,
        update: Option<&'a Expr>,
        body: &'a Stmt,
    ) -> Self {
        Self::for_header_with(init, test, update, body, &|_| None)
    }

    /// `for_header`, reading a step that names an immutable integer local as that integer.
    pub fn for_header_with(
        init: Option<&'a ForInit>,
        test: Option<&'a Expr>,
        update: Option<&'a Expr>,
        body: &'a Stmt,
        literals: &Literals,
    ) -> Self {
        let (step_local, step) =
            update.map_or((None, Step::Unknown), |update| step_of(update, literals));
        let counter = resolve_counter(test, step_local);
        let exit = exit_of(test, counter);
        let (start, start_source) = match init {
            Some(ForInit::Declarations(declarations))
                if declarations.len() == 1 && Some(declarations[0].binding.id) == counter =>
            {
                (
                    Some(&declarations[0].initializer),
                    StartSource::HeaderDeclaration,
                )
            }
            Some(ForInit::Expression(expression))
                if counter.is_some()
                    && matches!(&expression.kind, ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target: Place::Local(id),
                        ..
                    } if Some(*id) == counter) =>
            {
                let ExprKind::Assign { value, .. } = &expression.kind else {
                    unreachable!()
                };
                (Some(value.as_ref()), StartSource::HeaderAssignment)
            }
            _ => (None, StartSource::Unknown),
        };
        let body = statements(body);
        let flow = loop_jumps(body);
        Self {
            form: LoopForm::For,
            counter,
            start,
            start_source,
            step,
            step_expr: update,
            exit,
            body,
            test,
            continue_skips_step: false,
            may_break_early: flow.may_break_early,
        }
    }

    /// The summary of a `while` loop: the test is its header and a trailing body step, when the
    /// body's last statement steps the compared local, is its update. The start is always
    /// unknown here: no header reads it.
    pub fn while_loop(test: &'a Expr, body: &'a Stmt) -> Self {
        Self::test_first(LoopForm::While, test, body)
    }

    /// The summary of a `do` loop: the same extraction, with the form recording that the body
    /// runs before the test.
    pub fn do_while_loop(test: &'a Expr, body: &'a Stmt) -> Self {
        Self::test_first(LoopForm::DoWhile, test, body)
    }

    fn test_first(form: LoopForm, test: &'a Expr, body: &'a Stmt) -> Self {
        let statements = statements(body);
        let (step_expr, step_local, step) = trailing_step(statements);
        let counter = resolve_counter(Some(test), step_local);
        // The trailing step is the loop's update only when it steps the counter the test
        // compares; stepping any other local stays part of the effective body, unidentified.
        // Only a `while` sheds it from the body: a `do` loop's trailing step runs inside the
        // body, before its test, so the body keeps it whole and `step_expr` names it there.
        let (step, step_expr, effective) = if step_local.is_some() && step_local == counter {
            let effective = if form == LoopForm::While {
                &statements[..statements.len() - 1]
            } else {
                statements
            };
            (step, step_expr, effective)
        } else {
            (Step::Unknown, None, statements)
        };
        let flow = loop_jumps(effective);
        Self {
            form,
            counter,
            start: None,
            start_source: StartSource::Unknown,
            step,
            step_expr,
            exit: exit_of(Some(test), counter),
            body: effective,
            test: Some(test),
            continue_skips_step: flow.may_continue,
            may_break_early: flow.may_break_early,
        }
    }

    /// The summary of a `for...of`: there is no induction counter. A continue or break of this
    /// loop is recorded so a consumer that needs a complete trip count can refuse.
    pub fn for_of(body: &'a Stmt) -> Self {
        let body = statements(body);
        let flow = loop_jumps(body);
        Self {
            form: LoopForm::ForOf,
            counter: None,
            start: None,
            start_source: StartSource::Unknown,
            step: Step::Unknown,
            step_expr: None,
            exit: Exit {
                relation: ExitRelation::Unknown,
                limit: None,
                test_effectful: false,
            },
            body,
            test: None,
            // Why the continue flag: a `for...of` has no header step a continue would still run,
            // so a continue is an incomplete trip, the same as a `while` that skips its trailing
            // increment.
            continue_skips_step: flow.may_continue,
            may_break_early: flow.may_break_early,
        }
    }

    /// The summary of a loop statement, or `None` for every other statement.
    pub fn from_stmt(stmt: &'a Stmt) -> Option<Self> {
        match &stmt.kind {
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => Some(Self::for_header(
                init.as_ref(),
                test.as_ref(),
                update.as_ref(),
                body,
            )),
            StmtKind::While { test, body } => Some(Self::while_loop(test, body)),
            StmtKind::DoWhile { body, test } => Some(Self::do_while_loop(test, body)),
            StmtKind::ForOf { body, .. } => Some(Self::for_of(body)),
            _ => None,
        }
    }

    /// Whether only the header writes the counter inside `stmt`, from the flow index's ordered
    /// events: the counter's declaration initialiser in the header and its one step, nothing
    /// else, and no handler captures it.
    pub fn counter_writes(&self, index: &Index<'_>, stmt: &Stmt) -> CounterWrites {
        let Some(counter) = self.counter else {
            return CounterWrites::Unknown;
        };
        if index.stmt_span(stmt.id) == Span::UNKNOWN {
            return CounterWrites::Unknown;
        }
        index
            .events()
            .counter_writes(stmt.id, counter, self.step_expr.map(|step| step.id))
    }
}

/// The number of trips of an ascending Number counter that steps by one, with a literal start
/// and limit. The caller proves the header and that the body neither changes the counter nor
/// exits early. Both endpoints and the first value that fails an inclusive test must be exact
/// integers in the Number range domain: beyond it a unit increment may round or stop advancing.
pub fn unit_number_trip_count(start: f64, limit: f64, inclusive: bool) -> Option<u64> {
    use crate::integer_range::Range;
    let start = Range::number(start)?;
    let limit = Range::number(limit)?;
    let end = if inclusive {
        limit.binary(BinaryOperator::Addition, Range::number(1.0)?)?
    } else {
        limit
    };
    // Every integer between these endpoints is exact, so the header visits each once. The
    // difference of two safe integers fits i64 even when the trip count is not a safe Number.
    u64::try_from(end.min - start.min).ok()
}

/// The most trips a loop's counter values are listed for.
const MAX_TRIPS: usize = 512;

/// The trips of a loop statement that follows `preceding` in one block, when they are known before
/// it runs: a `for...of` over one of `tables`, or a counter compared with a constant and moved by
/// a constant step from a constant value, set in the header or before the loop. `locals` are the
/// immutable integer locals, and the length of a table is a constant too.
pub fn trips(
    preceding: &[Stmt],
    looped: &Stmt,
    locals: &HashMap<BindingId, i64>,
    tables: &HashMap<BindingId, Cell>,
    bindings: &HashMap<BindingId, Binding>,
) -> Option<Trips> {
    if let StmtKind::ForOf { iterable, .. } = &looped.kind {
        return match iterable.kind {
            ExprKind::Module(table) if tables.contains_key(&table) => Some(Trips::Items { table }),
            _ => None,
        };
    }
    let summary = LoopSummary::from_stmt(looped)?;
    let entry = entered(preceding, looped)?;
    // Why nothing but the counter's own start in the header: the copies replace the whole loop,
    // so anything else the header declares, assigns or runs would be lost or repeated.
    if matches!(looped.kind, StmtKind::For { init: Some(_), .. })
        && summary.start_source == StartSource::Unknown
    {
        return None;
    }
    let step = summary.step.literal().or_else(|| match summary.step {
        Step::Expression(value) => constant_integer(value, locals),
        Step::Literal(_) | Step::Unknown => None,
    })?;
    if summary.exit.test_effectful || step == 0 {
        return None;
    }
    let constant = |expression: &Expr| match &expression.kind {
        ExprKind::Get {
            target: FieldTarget::ArrayLength,
            receiver: Some(receiver),
        } => match receiver.kind {
            ExprKind::Module(table) => match tables.get(&table)? {
                Cell::Row(cells) => i64::try_from(cells.len()).ok(),
                Cell::Value(_) => None,
            },
            _ => None,
        },
        _ => constant_integer(expression, locals),
    };
    let limit = constant(summary.exit.limit?)?;
    let holds = |value: i64| match summary.exit.relation {
        ExitRelation::Less => Some(value < limit),
        ExitRelation::LessEqual => Some(value <= limit),
        ExitRelation::Greater => Some(value > limit),
        ExitRelation::GreaterEqual => Some(value >= limit),
        ExitRelation::NotEqual => Some(value != limit),
        ExitRelation::Unknown => None,
    };
    let mut value = constant(entry.start)?;
    let mut values = Vec::new();
    while holds(value)? {
        if values.len() >= MAX_TRIPS || i32::try_from(value).is_err() {
            return None;
        }
        values.push(value);
        value = value.checked_add(step)?;
    }
    if i32::try_from(value).is_err() {
        return None;
    }
    let declared = match &looped.kind {
        StmtKind::For {
            init: Some(ForInit::Declarations(declarations)),
            ..
        } => declarations
            .iter()
            .find(|declaration| declaration.binding.id == entry.counter),
        _ => None,
    };
    let outer = declared.is_none();
    let counter = match declared {
        Some(declaration) => declaration.binding.clone(),
        None => bindings.get(&entry.counter)?.clone(),
    };
    (counter.declared == ValueType::plain(ScalarKind::Number)).then_some(())?;
    let assigned = match &looped.kind {
        StmtKind::For {
            init: Some(ForInit::Expression(expression)),
            ..
        } => Some(expression.id),
        _ => None,
    };
    Some(Trips::Counted {
        assigned,
        counter,
        values,
        end: value,
        step: entry.step.id,
        outer,
    })
}

/// The unchanged Number locals and constants declared with an integer constant (a literal, or a
/// sum, difference or product of literals and earlier such locals), by the integer they hold.
pub fn immutable_integer_locals(program: &Program) -> HashMap<BindingId, i64> {
    Definitions::of(program).derive(|declaration, found| {
        (declaration.binding.declared == ValueType::plain(ScalarKind::Number))
            .then(|| constant_integer(&declaration.initializer, found))
            .flatten()
    })
}

/// The integer an expression has on every evaluation: [`constant`] over the immutable locals of
/// `locals`. A result of `-0` is none, which a split loop's literal counters would not keep.
pub fn constant_integer(expression: &Expr, locals: &HashMap<BindingId, i64>) -> Option<i64> {
    // Why a typed literal only alone: the sums and products of one wrap at its width.
    if let ExprKind::Literal(_) = expression.kind {
        return crate::hir::literals::integer_literal(expression);
    }
    typeudon_hir::constant::evaluate(expression, &mut |leaf| match leaf.kind {
        ExprKind::Local(binding) => locals
            .get(&binding)
            .map(|value| Constant::Number(*value as f64)),
        _ => None,
    })?
    .integer()
}
