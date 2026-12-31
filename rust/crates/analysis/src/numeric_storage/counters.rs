//! The counted `for` loops whose Number counter lives in an Int32 cell.
//!
//! A counter that only ever feeds array indices and comparisons never needs its Double view: its
//! Int32 cell is stepped and compared directly, and the consumers that want a Double read a
//! conversion the index and ordering sites bypass. The counter is legal when it starts at a
//! non-negative Int32, ends at a bound that keeps every test below `i32::MAX`, is written only by
//! the loop's own step, and is read only at those bypassing sites.
//!
//! Why the bound is classified by shape: the bound has to be re-evaluated per test (an array
//! length can change under `push`) or be known not to change, and each admitted shape states which
//! of the two holds. Why the enclosing Int32 locals count as bounds: a local the storage plan
//! proved an exact Int32 cannot exceed `i32::MAX` in whichever cell the backend keeps it.
use super::{RangeFacts, Storage};
use crate::effects::{assigned_by, assigns_within};
use crate::hir::literals::nonnegative_int32_value;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::loop_summary;
use typeudon_hir::{HashMap, HashSet};

/// A loop whose counter takes an Int32 cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CounterLoop {
    /// The literal the counter starts at; `None` when the start is the loop's initializer, proved a
    /// non-negative Int32 by the range facts and evaluated once before the loop.
    pub start: Option<i32>,
    /// The literal bound, `None` when the test is evaluated afresh at every iteration.
    pub limit: Option<i32>,
    /// The actual stable Number operand whose positive ordered ceiling fits Int32.
    /// It is evaluated once before the first test; NaN and nonpositive limits mean no trips.
    pub ordered_limit: Option<ExprId>,
}

pub(super) fn analyze(
    program: &Program,
    facts: &dyn RangeFacts,
    storage: &Storage,
    statement_facts: Option<&typeudon_hir::flow::StatementFacts<'_>>,
) -> HashMap<BindingId, CounterLoop> {
    let mut scan = Scan {
        program,
        statement_facts,
        facts,
        storage,
        types: HashMap::default(),
        enclosing: HashSet::default(),
        loops: HashMap::default(),
        literals: crate::loop_summary::immutable_integer_locals(program),
    };
    visit::initializers(&mut scan, program);
    for function in program.functions.values() {
        for parameter in &function.parameters {
            scan.types.insert(parameter.binding, parameter.ty);
        }
        visit::function(&mut scan, function);
    }
    scan.loops
}

/// A local array of a kind whose element reads convert the index through an exact Int32 and
/// whose length read keeps an Int32 view.
pub fn indexable_array(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(PayloadKind::NativeArray(_) | PayloadKind::TypedArray(_) | PayloadKind::Array(_))
    ) && !ty.nullable()
}

struct Scan<'a> {
    program: &'a Program,
    statement_facts: Option<&'a typeudon_hir::flow::StatementFacts<'a>>,
    facts: &'a dyn RangeFacts,
    storage: &'a Storage,
    /// The declared type of each local seen so far; a loop reads only locals declared before it.
    types: HashMap<BindingId, ValueType>,
    /// The counters of the planned loops around the statement being visited.
    enclosing: HashSet<BindingId>,
    loops: HashMap<BindingId, CounterLoop>,
    /// The immutable integer locals a loop step may name.
    literals: HashMap<BindingId, i64>,
}

impl Scan<'_> {
    fn record(&mut self, binding: &Binding) {
        self.types.insert(binding.id, binding.declared);
    }

    fn bounded_by_int32(&self, bound: &Expr) -> bool {
        self.facts
            .interval(bound)
            .is_some_and(|range| range.max <= i64::from(i32::MAX))
    }

    fn indexable_array(&self, expr: &Expr) -> bool {
        let ExprKind::Local(id) = expr.kind else {
            return false;
        };
        self.types.get(&id).is_some_and(|ty| indexable_array(*ty))
    }

    /// A local list that cannot be null: its length read keeps an Int32 view and its element
    /// access takes an Int32 index.
    fn indexable_list(&self, expr: &Expr) -> bool {
        let ExprKind::Local(id) = expr.kind else {
            return false;
        };
        self.types
            .get(&id)
            .is_some_and(|ty| matches!(ty.payload, Some(PayloadKind::List(_))) && !ty.nullable())
    }

    /// A local that is an exact Int32 whichever cell holds it: a loop counter planned around this
    /// one, or a local or parameter the storage plan proved exact.
    fn exact_int32(&self, id: BindingId) -> bool {
        self.enclosing.contains(&id) || self.storage.local(id).int32
    }

    fn plan(
        &self,
        init: Option<&ForInit>,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
    ) -> Option<(BindingId, CounterLoop)> {
        let Some(ForInit::Declarations(declarations)) = init else {
            return None;
        };
        let [declaration] = declarations.as_slice() else {
            return None;
        };
        let binding = &declaration.binding;
        let start = match declaration.initializer.kind {
            ExprKind::Literal(Literal::Number(start)) => Some(nonnegative_int32_value(start)?),
            // Any other initializer is evaluated once before the loop; the range proof keeps it an
            // exact non-negative Int32, so converting it loses nothing the counter's uses can see.
            _ => {
                let range = self.facts.interval(&declaration.initializer)?;
                (range.min >= 0 && range.fits_int32()).then_some(None)?
            }
        };
        if !binding.mutable || binding.declared != ValueType::plain(ScalarKind::Number) {
            return None;
        }
        let (counter, right, inclusive) =
            loop_summary::counted_bound_with(test?, update?, &|id| self.literals.get(&id).copied())
                .or_else(|| {
                    // `i !== 4` from a literal start stops where `i < 4` does.
                    let (counter, 1) = loop_summary::increment_with(update?, &|id| {
                        self.literals.get(&id).copied()
                    })?
                    else {
                        return None;
                    };
                    let limit = loop_summary::unequal_counter(test?, counter)?;
                    loop_summary::unequal_reaches_limit(&declaration.initializer, limit)
                        .then_some((counter, limit, false))
                })?;
        if counter != binding.id {
            return None;
        }
        // `i <= n - k` stops below `n` for a literal `k` of at least one, and `i <= 4` takes the
        // counter to five, which an Int32 holds when four is below the largest.
        let bound = match (&right.kind, inclusive) {
            (_, false) => right,
            (ExprKind::Literal(Literal::Number(limit)), true)
                if nonnegative_int32_value(*limit).is_some_and(|limit| limit < i32::MAX) =>
            {
                right
            }
            (
                ExprKind::Binary {
                    operator: BinaryOperator::Subtraction,
                    left: base,
                    right: offset,
                },
                true,
            ) if matches!(offset.kind, ExprKind::Literal(Literal::Number(k)) if k >= 1.0 && k.fract() == 0.0) => {
                base
            }
            _ => return None,
        };
        let mut ordered_limit = None;
        let limit = match &bound.kind {
            // The literal an Int32 counter compares below: one past an inclusive limit.
            ExprKind::Literal(Literal::Number(limit)) if std::ptr::eq(bound, right) => {
                Some(nonnegative_int32_value(*limit)? + i32::from(inclusive))
            }
            ExprKind::Literal(_) => return None,
            // The range proof bounds the widened value at every test, so the counter
            // cannot pass i32::MAX before the bound stops it. An array length is read by
            // every test rather than once before the loop, because `push`, `pop` and
            // reassignment in the body change it in Node. An Inspector array is not
            // admitted: its length keeps no Int32 view to compare against.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Number),
                ..
            } => self.bounded_by_int32(bound).then_some(None)?,
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } if self.indexable_array(array) => self.bounded_by_int32(bound).then_some(None)?,
            // A list never holds more than the largest Int32 items, so no range proof is needed.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::List(ListOp::Length)),
                receiver: Some(list),
                ..
            } if self.indexable_list(list) => None,
            // An exact Int32 in whichever cell holds it, even when the body writes it (every
            // write is an exact Int32), so no range proof is needed.
            ExprKind::Local(outer) if *outer != binding.id && self.exact_int32(*outer) => None,
            ExprKind::Local(outer)
                if *outer != binding.id
                    && !inclusive
                    && loop_summary::ascending_test(test?, binding.id).is_some()
                    && self.types.get(outer) == Some(&ValueType::plain(ScalarKind::Number))
                    && self.facts.ordered_counter_limit(bound)
                    && !assigned_by(*outer, body)
                    && !assigns_within(*outer, update?)
                    && !self.statement_facts.map_or_else(
                        || typeudon_hir::flow::statement_suspends(body),
                        |facts| facts.suspends(self.program, body),
                    ) =>
            {
                ordered_limit = Some(bound.id);
                None
            }

            ExprKind::Binary {
                operator: BinaryOperator::Subtraction,
                left: minuend,
                right: offset,
            } if length_minus_offset(minuend, offset)
                .is_some_and(|array| self.indexable_array(array)) =>
            {
                self.bounded_by_int32(bound).then_some(None)?
            }
            _ => return None,
        };
        if assigned_by(binding.id, body) || assigns_within(binding.id, right) {
            return None;
        }
        let mut uses = Uses {
            scan: self,
            counter: binding.id,
            friendly: true,
            body,
            nested: Default::default(),
        };
        uses.stmt(body);
        // The bound is the only part of the test that may mention the counter.
        if !matches!(right.kind, ExprKind::Literal(_)) {
            visit::walk_expr(&mut uses, right);
        }
        (uses.friendly || ordered_limit.is_some() && self.storage.local(binding.id).int32)
            .then_some((
                binding.id,
                CounterLoop {
                    start,
                    limit,
                    ordered_limit,
                },
            ))
    }
}

impl Visit for Scan<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => block.bindings.iter().for_each(|b| self.record(b)),
            StmtKind::Declare(declarations) => {
                declarations.iter().for_each(|d| self.record(&d.binding));
            }
            StmtKind::ForOf { binding, .. } => self.record(binding),
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(ForInit::Declarations(declarations)) = init {
                    declarations.iter().for_each(|d| self.record(&d.binding));
                }
                if let Some((counter, plan)) =
                    self.plan(init.as_ref(), test.as_ref(), update.as_ref(), body)
                {
                    self.loops.insert(counter, plan);
                    self.enclosing.insert(counter);
                    visit::walk_stmt(self, stmt);
                    self.enclosing.remove(&counter);
                    return;
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// `array.length - k` for a non-negative integral literal `k`: the array.
pub fn length_minus_offset<'e>(left: &'e Expr, right: &Expr) -> Option<&'e Expr> {
    match right.kind {
        ExprKind::Literal(Literal::Number(n)) if nonnegative_int32_value(n).is_some() => {}
        _ => return None,
    }
    match &left.kind {
        ExprKind::Get {
            target: FieldTarget::ArrayLength,
            receiver: Some(array),
        } => Some(array),
        _ => None,
    }
}

struct NestedCounters(HashSet<BindingId>);
impl Visit for NestedCounters {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::For {
            init: Some(ForInit::Declarations(declarations)),
            ..
        } = &stmt.kind
        {
            self.0.extend(
                declarations
                    .iter()
                    .map(|declaration| declaration.binding.id),
            );
        }
        visit::walk_stmt(self, stmt);
    }
}

struct Uses<'a, 'b> {
    scan: &'a Scan<'b>,
    counter: BindingId,
    friendly: bool,
    // Counters of loops nested in the body: each is an Int32 cell by the time the comparison runs
    // if its own loop qualifies, and an ordinary Double read if it does not, so ordering one
    // against this counter is correct either way.
    body: &'a Stmt,
    nested: std::cell::OnceCell<HashSet<BindingId>>,
}

impl Uses<'_, '_> {
    fn nested_header(&self, binding: BindingId) -> bool {
        self.scan
            .statement_facts
            .and_then(|facts| facts.nested_loop_header(self.scan.program, self.body, binding))
            .unwrap_or_else(|| {
                self.nested
                    .get_or_init(|| {
                        let mut nested = NestedCounters(HashSet::default());
                        nested.stmt(self.body);
                        nested.0
                    })
                    .contains(&binding)
            })
    }

    fn is_counter(&self, expr: &Expr) -> bool {
        matches!(expr.kind, ExprKind::Local(id) if id == self.counter)
    }
    fn comparable(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Host(HostCall::List(ListOp::Length)),
                receiver: Some(list),
                ..
            } => self.scan.indexable_list(list),
            ExprKind::Literal(Literal::Number(n)) => nonnegative_int32_value(*n).is_some(),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Number),
                ..
            } => true,
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } => self.scan.indexable_array(array),
            ExprKind::Binary {
                operator: BinaryOperator::Subtraction,
                left,
                right,
            } => length_minus_offset(left, right)
                .is_some_and(|array| self.scan.indexable_array(array)),
            // An enclosing loop's Int32 counter, or the counter of a loop nested in the body.
            ExprKind::Local(id) => {
                *id != self.counter && (self.scan.exact_int32(*id) || self.nested_header(*id))
            }
            _ => false,
        }
    }
}

impl Visit for Uses<'_, '_> {
    fn stmt(&mut self, stmt: &Stmt) {
        if self
            .scan
            .statement_facts
            .and_then(|facts| facts.loop_header_mentioned_in(self.scan.program, stmt, self.counter))
            == Some(false)
        {
            return;
        }
        visit::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. })
                if self.is_counter(index) && self.scan.indexable_array(array) =>
            {
                self.expr(array);
            }
            // `list.get(i)` and `list.set(i, value)` take the counter as an exact Int32 index.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::List(ListOp::Get | ListOp::Set)),
                receiver: Some(list),
                arguments,
            } if arguments
                .first()
                .is_some_and(|index| self.is_counter(index))
                && self.scan.indexable_list(list) =>
            {
                self.expr(list);
                for argument in &arguments[1..] {
                    self.expr(argument);
                }
            }
            ExprKind::Binary {
                operator:
                    BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan,
                left,
                right,
            } if (self.is_counter(left) && self.comparable(right))
                || (self.is_counter(right) && self.comparable(left)) =>
            {
                let other = if self.is_counter(left) { right } else { left };
                self.expr(other);
            }
            // `counter + k` is added in Int32 and viewed as a Double, which an index or an ordering
            // reads back as the Int32 sum.
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } if self.is_counter(left)
                && matches!(right.kind, ExprKind::Literal(Literal::Number(n)) if nonnegative_int32_value(n).is_some()) =>
                {}
            ExprKind::Local(id) if *id == self.counter => self.friendly = false,
            _ => visit::walk_expr(self, expr),
        }
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(id) if *id == self.counter => self.friendly = false,
            Place::Index { array, index }
                if self.is_counter(index) && self.scan.indexable_array(array) =>
            {
                self.expr(array);
            }
            _ => visit::walk_place(self, place),
        }
    }
}
