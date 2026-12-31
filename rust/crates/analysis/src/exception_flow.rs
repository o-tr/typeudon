//! Static language-exception effects, distinct from native VM faults.
use super::completion_flow::{NORMAL, sequence, through_finally};
use crate::hir::flow;
use crate::hir::literals::{NegativeZero, int32_value};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use anyhow::Result;
use std::sync::Arc;
use typeudon_hir::{HashMap, HashSet};

/// Whether the backend tests something before this primitive runs.
fn list_call_raises(operation: ListOp) -> bool {
    match operation {
        ListOp::Get
        | ListOp::Set
        | ListOp::Pop
        | ListOp::RemoveAt
        | ListOp::Insert
        | ListOp::Truncate
        | ListOp::Resize
        | ListOp::Reserve
        // Only a list of floating point numbers can hold the `NaN` a sort raises on; the kind
        // is not read here.
        | ListOp::Sort => true,
        ListOp::Length
        | ListOp::Push
        | ListOp::Clear
        | ListOp::Reverse
        | ListOp::IndexOf
        | ListOp::Includes
        | ListOp::Fill
        | ListOp::Slice
        | ListOp::Concat
        | ListOp::ToNative => false,
    }
}

/// The largest `repeat` count built without a check.
pub const REPEAT_LIMIT: i64 = 65536;
/// V8's `String::kMaxLength`, past which the Node oracle throws a `RangeError`.
pub const MAX_STRING_LENGTH: i64 = (1 << 29) - 24;

/// Both exception propagation and code generation consume the same guard.
/// A known native integer has exact bits even outside Number's safe range.
/// Every other input is checked on the executed path, after its evaluation.
pub fn integer_conversion_guard(
    call: ConvertCall,
    arguments: &[Expr],
) -> Option<typeudon_externs::fault_contracts::IntegerGuard> {
    use typeudon_externs::fault_contracts::{IntegerGuard, checked_narrowing};
    use typeudon_hir::constant::{TruthValue, literal_value};
    let guard = checked_narrowing(call)?.guard;
    if let [
        Expr {
            kind: ExprKind::Literal(literal),
            ..
        },
    ] = arguments
        && literal.value_type() == ValueType::plain(call.input)
        && let Some(TruthValue::Integer(value)) = literal_value(literal)
    {
        let fits = match guard {
            IntegerGuard::Signed { min, max } => {
                (i128::from(min)..=i128::from(max)).contains(&value)
            }
            IntegerGuard::Unsigned { max } => (0..=i128::from(max)).contains(&value),
        };
        if fits {
            return None;
        }
    }
    Some(guard)
}

/// Whether `numberToUdonLong` / `numberToUdonULong` of an argument with this range is the host's
/// own conversion: an exact integer cannot be non-finite, and a range within the Number's exact
/// integers is inside `Int64` (and, for the unsigned form, non-negative so inside `UInt64`). Any
/// other argument can throw the stub's `Error` for a value that is not finite.
pub fn number_to_long_is_proved(
    unsigned: bool,
    range: Option<super::integer_range::Range>,
) -> bool {
    range.is_some_and(|range| {
        range.kind == super::integer_range::IntegerKind::Number && (!unsigned || range.min >= 0)
    })
}

/// Whether `receiver.repeat(count)` cannot throw: a literal receiver and a count proved to be an
/// integer in `0..=REPEAT_LIMIT` whose largest result fits a string. Every other `repeat` is
/// checked at run time and may raise a `RangeError`. Why only a literal receiver: the backend
/// takes the unchecked path from this same decision, and only a literal's length is known here.
pub fn repeat_is_proved(receiver: &Expr, count: Option<super::integer_range::Range>) -> bool {
    let length = match &receiver.kind {
        ExprKind::Literal(Literal::String(text)) => text.encode_utf16().count() as i64,
        ExprKind::Literal(Literal::LoneSurrogateString(units)) => units.len() as i64,
        _ => return false,
    };
    count.is_some_and(|range| {
        range.kind == super::integer_range::IntegerKind::Number
            && range.min >= 0
            && range.max <= REPEAT_LIMIT
            && length * range.max <= MAX_STRING_LENGTH
    })
}

/// Whether `new Uint8Array(length)` cannot throw: the length is an integer in range, or a number
/// literal (possibly signed) that truncates to one. A fractional literal such as `1.5` is not an
/// integer range, yet the backend folds it to its truncation and never checks it at run time.
pub fn typed_array_length_is_proved(
    length: &Expr,
    range: Option<super::integer_range::Range>,
) -> bool {
    allocation_length_is_proved(length, true, &|_| range)
}

/// Ordinary Array requires a whole length. Only typed arrays truncate
/// fractions and convert NaN to zero. Query the solve after the literal path.
fn allocation_length_is_proved(length: &Expr, typed: bool, ranges: &LengthRanges<'_>) -> bool {
    let mut sign = 1.0;
    let mut expr = length;
    while let ExprKind::Unary { operator, argument } = &expr.kind {
        match operator {
            UnaryOperator::UnaryNegation => sign = -sign,
            UnaryOperator::UnaryPlus => {}
            _ => break,
        }
        expr = argument;
    }
    if let ExprKind::Literal(Literal::Number(n)) = expr.kind {
        let n = sign * n;
        return (typed && n.is_nan())
            || int32_value(if typed { n.trunc() } else { n }, NegativeZero::Zero)
                .is_some_and(|length| length >= 0);
    }
    ranges(length.id).is_some_and(super::integer_range::Range::array_length)
}

mod caught_objects;
mod cells;
mod lifted_error_members;
mod reason_domains;
pub use caught_objects::verify_caught_object_reads;
pub(crate) use cells::{CellTransfers, Fulfillment};
pub use cells::{
    local_read_cells, refine_adopted_fulfillment_reads, refine_held_fulfillment_reads,
};
pub use lifted_error_members::{error_only_catches, verify_lifted_error_members};
use reason_domains::ReasonFilter;
pub use reason_domains::{
    direct_primitive_results, rejection_entry_domains, verify_rejection_reason_reads,
};

use typeudon_hir_passes::lift_promise_handlers::cell_read;

#[derive(Default)]
pub struct Analysis {
    cells: cells::Cells,
    escaping: HashSet<FunctionId>,
    include_copy: bool,
    primitives: Primitives,
    dead_statements: HashSet<StmtId>,
    dead_expressions: HashSet<ExprId>,
    written_catches: HashSet<CatchId>,
    reaches: HashMap<FunctionId, Arc<Reach>>,
    /// The constructor of each class, which a `new` of a ready object runs.
    constructors: HashMap<ShapeId, FunctionId>,
}
/// What a region can raise.
#[derive(Clone, Default, PartialEq)]
struct Reach {
    /// Whether anything written there may raise, in a statement that runs or not.
    raises: bool,
    /// Whether a written `throw` reaches the end of the region.
    throws: bool,
}

impl Reach {
    fn unaccounted() -> Self {
        Self {
            raises: true,
            ..Self::default()
        }
    }

    fn unaccount(&mut self) {
        self.raises = true;
    }

    fn merge(&mut self, other: &Self) {
        self.raises |= other.raises;
        self.throws |= other.throws;
    }
}

/// What the walk of one region reads.
struct Walk<'a, 'b> {
    errors: Option<&'a dyn ReasonFilter>,
    callee: &'b mut dyn FnMut(FunctionId) -> Arc<Reach>,
    /// What reached each enclosing handler, which a `throw` of its binding raises again.
    rethrows: HashMap<CatchId, bool>,
}

impl Analysis {
    /// What can raise before any range is solved: nothing is taken for unreachable or in range,
    /// so every primitive that can raise counts.
    fn unproven(program: &Program) -> Self {
        Self::with_lengths(program, &|_| None)
    }

    fn with_lengths(program: &Program, lengths: &LengthRanges<'_>) -> Self {
        Self {
            cells: cells::Cells::of(program),
            written_catches: typeudon_hir::catch_mutations::bindings(program),
            primitives: raising_primitives(program, &Default::default(), lengths),
            include_copy: true,
            constructors: program.objects.constructors.clone(),
            ..Self::default()
        }
    }

    /// A statement the shared proof and range solution establish cannot execute.
    pub fn unreachable_statement(&self, statement: StmtId) -> bool {
        self.dead_statements.contains(&statement)
    }

    /// An expression proved unreachable, including descendants of a dead statement.
    pub fn unreachable_expression(&self, expression: ExprId) -> bool {
        self.dead_expressions.contains(&expression)
    }

    pub fn escapes(&self, function: FunctionId) -> bool {
        self.escaping.contains(&function)
    }
    /// Whether the Promise cell `expr` holds can be rejected.
    pub fn cell_may_reject(&self, expr: &Expr) -> bool {
        self.cells
            .may_reject(expr, &mut |function| self.escapes(function))
    }
    /// Why nothing for a function without a summary: no solve reached it.
    fn reach(&self, function: FunctionId) -> Arc<Reach> {
        self.reaches
            .get(&function)
            .cloned()
            .unwrap_or_else(|| Arc::new(Reach::unaccounted()))
    }
    pub fn expression(&self, expr: &Expr) -> bool {
        let mut walk = Walk {
            errors: None,
            callee: &mut |function| self.reach(function),
            rethrows: HashMap::default(),
        };
        let mut reach = Reach::default();
        self.expression_with(expr, &mut walk, &mut reach);
        reach.raises
    }
    /// `walk.callee` answers what a called function raises, so that the solver of `analyze` can
    /// ask for it by key while the summaries are still being computed.
    fn expression_with(&self, expr: &Expr, walk: &mut Walk<'_, '_>, reach: &mut Reach) {
        struct Calls<'a, 'b, 'c> {
            effects: &'a Analysis,
            walk: &'a mut Walk<'b, 'c>,
            reach: &'a mut Reach,
            // A cell that is the receiver of `then` or `catch`: its rejection goes to a handler.
            observed: Vec<ExprId>,
        }
        impl Visit for Calls<'_, '_, '_> {
            fn expr(&mut self, expr: &Expr) {
                if self.effects.dead_expressions.contains(&expr.id) {
                    return;
                }
                if self.effects.primitives.raising.contains(&expr.id) {
                    self.reach.unaccount();
                }
                // The started function's rejection settles its Promise instead of reaching the
                // caller, which only its operands can throw into.
                if let ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseStart),
                    receiver: Some(call),
                    ..
                } = &expr.kind
                    && let ExprKind::Call {
                        receiver,
                        arguments,
                        ..
                    } = &call.kind
                {
                    for operand in receiver.iter().map(|operand| &**operand).chain(arguments) {
                        self.expr(operand);
                    }
                    return;
                }
                match expr.kind {
                    // Whatever another behaviour's method threw is raised here.
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PropagateCompletion),
                        ..
                    } => self.reach.unaccount(),
                    ExprKind::Call {
                        target:
                            CallTarget::Host(HostCall::SystemArray(
                                SystemArrayCall::Copy | SystemArrayCall::CopyRange,
                            )),
                        ..
                    } => {
                        if self.effects.include_copy {
                            self.reach.unaccount();
                        }
                    }
                    ExprKind::PromiseThen { ref promise, .. } => {
                        if cell_read(promise).is_some() {
                            self.observed.push(promise.id);
                        }
                    }
                    // The cell that is awaited may be rejected, which raises its reason.
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseCellValue(..)),
                        receiver: Some(ref cell),
                        ..
                    } => {
                        let callee = &mut *self.walk.callee;
                        if !self.observed.contains(&expr.id)
                            && self
                                .effects
                                .cells
                                .may_reject(cell, &mut |function| callee(function).raises)
                        {
                            self.reach.unaccount();
                        }
                    }
                    ExprKind::Call {
                        target: CallTarget::Project { function, .. },
                        ..
                    } => self.reach.merge(&(self.walk.callee)(function)),
                    // A constructor is not expanded as a call is, so its throw sites do not
                    // account for what it raises.
                    ExprKind::New {
                        target: NewTarget::Constructor { function, .. },
                        ..
                    } if (self.walk.callee)(function).raises => self.reach.unaccount(),
                    ExprKind::New {
                        target: NewTarget::Ready(shape),
                        ..
                    } => {
                        if let Some(&function) = self.effects.constructors.get(&shape)
                            && (self.walk.callee)(function).raises
                        {
                            self.reach.unaccount();
                        }
                    }
                    _ => {}
                }
                visit::walk_expr(self, expr);
            }
        }
        Calls {
            effects: self,
            walk,
            reach,
            observed: Vec::new(),
        }
        .expr(expr);
    }
    /// With `walk.errors`, a `throw` of a reason it admits is not counted.
    fn statement(&self, stmt: &Stmt, walk: &mut Walk<'_, '_>, reach: &mut Reach) {
        // Only the same all-context certificate used by outlined emission can
        // remove an effect. A selected caller or missing proof cannot do so.
        if self.dead_statements.contains(&stmt.id) {
            return;
        }
        match &stmt.kind {
            StmtKind::Throw(value) => {
                let callee = &mut *walk.callee;
                let admitted = walk.errors.is_some_and(|errors| {
                    errors.admits(value, &self.cells, &mut |function| callee(function).raises)
                });
                self.expression_with(value, walk, reach);
                if admitted {
                    return;
                }
                reach.raises = true;
                // A rethrow sends on what reached its handler.
                reach.throws |= match value.kind {
                    ExprKind::Caught(binding) => {
                        walk.rethrows.get(&binding).copied().unwrap_or_default()
                    }
                    _ => true,
                };
            }
            StmtKind::Block(body) => self.block_with(body, walk, reach),
            StmtKind::Try {
                body,
                catch,
                catch_binding,
                finalizer,
            } => {
                let mut pending = Reach::default();
                self.block_with(body, walk, &mut pending);
                if let Some(catch) = catch {
                    let shadowed = catch_binding
                        .map(|binding| (binding, walk.rethrows.insert(binding, pending.throws)));
                    let mut handler = Reach::default();
                    self.block_with(catch, walk, &mut handler);
                    if let Some((binding, previous)) = shadowed {
                        match previous {
                            Some(previous) => walk.rethrows.insert(binding, previous),
                            None => walk.rethrows.remove(&binding),
                        };
                    }
                    pending = handler;
                }
                if let Some(finalizer) = finalizer {
                    let mut cleanup = Reach::default();
                    self.block_with(finalizer, walk, &mut cleanup);
                    let falls_through = sequence(&finalizer.statements) & NORMAL != 0;
                    pending =
                        through_finally(pending, cleanup, falls_through, |mut pending, abrupt| {
                            pending.merge(&abrupt);
                            pending
                        });
                }
                reach.merge(&pending);
            }
            _ => {
                struct Children<'a, 'b, 'c> {
                    effects: &'a Analysis,
                    walk: &'a mut Walk<'b, 'c>,
                    reach: &'a mut Reach,
                }
                impl Visit for Children<'_, '_, '_> {
                    fn stmt(&mut self, stmt: &Stmt) {
                        self.effects.statement(stmt, self.walk, self.reach);
                    }
                    fn expr(&mut self, expr: &Expr) {
                        self.effects.expression_with(expr, self.walk, self.reach);
                    }
                }
                let mut children = Children {
                    effects: self,
                    walk,
                    reach,
                };
                visit::walk_stmt(&mut children, stmt);
            }
        }
    }
    /// Whether a call of `function` can raise what a written `throw` raises.
    pub fn call_has_throws(&self, function: FunctionId) -> bool {
        self.reaches
            .get(&function)
            .is_some_and(|reach| reach.throws)
    }

    /// Whether the binding of a `catch` is assigned, after which the kind of the value it was
    /// given is not the kind it holds.
    pub fn catch_is_written(&self, binding: CatchId) -> bool {
        self.written_catches.contains(&binding)
    }

    pub fn block(&self, block: &Block) -> bool {
        let mut walk = Walk {
            errors: None,
            callee: &mut |function| self.reach(function),
            rethrows: HashMap::default(),
        };
        let mut reach = Reach::default();
        self.block_with(block, &mut walk, &mut reach);
        reach.raises
    }
    /// Whether `block` may raise, where a `throw` of a reason `errors` admits does not count.
    fn block_raises(
        &self,
        block: &Block,
        errors: &dyn ReasonFilter,
        callee: &mut dyn FnMut(FunctionId) -> Arc<Reach>,
    ) -> bool {
        let mut walk = Walk {
            errors: Some(errors),
            callee,
            rethrows: HashMap::default(),
        };
        let mut reach = Reach::default();
        self.block_with(block, &mut walk, &mut reach);
        reach.raises
    }
    fn block_with(&self, block: &Block, walk: &mut Walk<'_, '_>, reach: &mut Reach) {
        let mut live = true;
        for statement in &block.statements {
            if live {
                self.statement(statement, walk, reach);
                live = sequence(std::slice::from_ref(statement)) & NORMAL != 0;
            } else {
                let mut dead = Reach::default();
                self.statement(statement, walk, &mut dead);
                reach.raises |= dead.raises;
            }
        }
    }
}
/// What each function raises. Every function starts as raising nothing, and a throw, or a call
/// of a function that raises, adds to it, which only grows.
struct Raises<'a> {
    program: &'a Program,
    effects: &'a Analysis,
    errors: Option<&'a dyn ReasonFilter>,
}
impl flow::Equations for Raises<'_> {
    type Key = FunctionId;
    type Value = Reach;
    fn start(&self, _: FunctionId) -> Reach {
        Reach::default()
    }
    /// A function whose raising was not settled may raise, so a throwing initializer that
    /// calls it is still refused.
    fn weakest(&self, _: FunctionId) -> Arc<Reach> {
        Arc::new(Reach::unaccounted())
    }
    fn compute(&self, key: FunctionId, get: &mut dyn FnMut(FunctionId) -> Arc<Reach>) -> Reach {
        let mut reach = Reach::default();
        let Some(function) = self.program.functions.get(&key) else {
            return reach;
        };
        let effects = self.effects;
        let mut walk = Walk {
            errors: self.errors,
            callee: get,
            rethrows: HashMap::default(),
        };
        effects.block_with(&function.body, &mut walk, &mut reach);
        for parameter in &function.parameters {
            if let ParameterInit::Default(expr) = &parameter.initialization {
                effects.expression_with(expr, &mut walk, &mut reach);
            }
        }
        for field in function.object_fields.iter().flatten() {
            if let Some(expr) = &field.initializer {
                effects.expression_with(expr, &mut walk, &mut reach);
            }
        }
        reach
    }
}
/// What each function raises where no range is proved, for the checks that run before the solve.
pub fn analyze_unproven(program: &Program) -> Analysis {
    analyze_with_allocation_lengths(program, &|_| None)
}

/// Early checks can supply whole-program allocation length ranges without
/// assuming unreachable bodies, safe copies or proofs for other operations.
pub(crate) fn analyze_with_allocation_lengths(
    program: &Program,
    lengths: &LengthRanges<'_>,
) -> Analysis {
    let mut effects = Analysis::with_lengths(program, lengths);
    let order: Vec<FunctionId> = program.functions.keys().copied().collect();
    let equations = Raises {
        program,
        effects: &effects,
        errors: None,
    };
    let solution = flow::solve(&equations, &order);
    let reaches: HashMap<FunctionId, Arc<Reach>> = order
        .iter()
        .filter_map(|function| Some((*function, solution.get(*function)?.clone().into())))
        .collect();
    effects.escaping = order
        .iter()
        .copied()
        .filter(|function| reaches.get(function).is_none_or(|reach| reach.raises))
        .collect();
    effects.reaches = reaches;
    effects
}

/// Refuses the program if a statement between the marks of a quiet cleanup may raise. The
/// generator expansion marks the `finally` blocks it copied on the assumption that they cannot,
/// with whatever later expansions wrote into them.
pub fn verify_quiet_cleanups(program: &Program) -> anyhow::Result<()> {
    struct Cleanups<'a> {
        marks: &'a HashSet<ExprId>,
        /// Solved only for a program that has a quiet cleanup.
        effects: Option<Analysis>,
        program: &'a Program,
        depth: usize,
        raising: bool,
    }
    impl Cleanups<'_> {
        fn mark(&self, stmt: &Stmt) -> Option<SuspensionMark> {
            let StmtKind::Eval(expr) = &stmt.kind else {
                return None;
            };
            let value = match expr.kind {
                ExprKind::Literal(Literal::Number(value)) if self.marks.contains(&expr.id) => value,
                ExprKind::Literal(Literal::Int32(value)) if self.marks.contains(&expr.id) => {
                    value.into()
                }
                _ => return None,
            };
            SuspensionMark::ALL
                .into_iter()
                .find(|mark| mark.value() == value)
        }
    }
    impl Visit for Cleanups<'_> {
        fn expr(&mut self, expr: &Expr) {
            if self.depth > 0 {
                let program = self.program;
                let effects = self
                    .effects
                    .get_or_insert_with(|| analyze_unproven(program));
                self.raising |= effects.expression(expr);
            }
        }
        fn stmt(&mut self, stmt: &Stmt) {
            match self.mark(stmt) {
                Some(SuspensionMark::QuietStarts) => self.depth += 1,
                Some(SuspensionMark::QuietEnds) => self.depth = self.depth.saturating_sub(1),
                _ => {
                    self.raising |= self.depth > 0 && matches!(stmt.kind, StmtKind::Throw(_));
                    visit::walk_stmt(self, stmt);
                }
            }
        }
    }
    let mut cleanups = Cleanups {
        marks: &program.suspensions,
        effects: None,
        program,
        depth: 0,
        raising: false,
    };
    visit::program(&mut cleanups, program);
    if cleanups.raising {
        typeudon_hir::bail_unsupported!(
            "a generator is closed, or resumed, around a `finally` block that may raise"
        );
    }
    Ok(())
}

/// Inputs the decimal helpers cannot take.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BigintFault {
    ZeroDivisor,
    NegativeExponent,
}

impl BigintFault {
    fn of(operator: BinaryOperator) -> Option<Self> {
        match operator {
            BinaryOperator::Division | BinaryOperator::Remainder => Some(Self::ZeroDivisor),
            BinaryOperator::Exponential => Some(Self::NegativeExponent),
            _ => None,
        }
    }

    fn excluded(self, right: &Expr, ranges: &super::integer_ranges::Analysis) -> bool {
        use std::cmp::Ordering;
        let sign = typeudon_hir::literals::bigint_literal_sign(right);
        match self {
            Self::ZeroDivisor => {
                sign.is_some_and(|s| s != Ordering::Equal) || ranges.excludes_zero(right.id)
            }
            Self::NegativeExponent => {
                sign.is_some_and(|s| s != Ordering::Less) || ranges.never_negative(right.id)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BigintCheck {
    Unproved(BigintFault),
    Proved,
    Guarded(BigintFault),
}

#[derive(Default)]
struct Primitives {
    raising: HashSet<ExprId>,
    bigint: HashMap<ExprId, BigintCheck>,
}

impl Analysis {
    /// Only the operator at its own site can use a proof or an enclosing catch.
    pub fn bigint_check(&self, id: Option<ExprId>, operator: BinaryOperator) -> BigintCheck {
        let Some(fault) = BigintFault::of(operator) else {
            return BigintCheck::Proved;
        };
        id.and_then(|id| self.primitives.bigint.get(&id).copied())
            .unwrap_or(BigintCheck::Unproved(fault))
    }
}

type LengthRanges<'a> = dyn Fn(ExprId) -> Option<super::integer_range::Range> + 'a;

/// The primitives that may raise where the supplied ranges prove nothing about their operands.
fn raising_primitives(
    program: &Program,
    ranges: &super::integer_ranges::Analysis,
    lengths: &LengthRanges<'_>,
) -> Primitives {
    struct Checks<'a> {
        sites: Primitives,
        lengths: &'a LengthRanges<'a>,
        ranges: &'a super::integer_ranges::Analysis,
        program: &'a Program,
        payloads: Option<HashMap<ExprId, PayloadKind>>,
        caught: bool,
    }
    impl Checks<'_> {
        fn arithmetic(&mut self, id: ExprId, operator: BinaryOperator, right: &Expr) {
            let Some(fault) = BigintFault::of(operator) else {
                return;
            };
            if fault.excluded(right, self.ranges) {
                self.sites.bigint.insert(id, BigintCheck::Proved);
            } else if self.caught
                && self
                    .payloads
                    .get_or_insert_with(|| super::integer_ranges::expression_payloads(self.program))
                    .get(&right.id)
                    == Some(&PayloadKind::Scalar(ScalarKind::BigInt))
            {
                self.sites.bigint.insert(id, BigintCheck::Guarded(fault));
                self.sites.raising.insert(id);
            }
        }
    }
    impl Visit for Checks<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            // A handler protects its body only. Its catch and cleanup can still be
            // protected by an outer one. Inlining must not change admission.
            if !self.caught
                && let StmtKind::Try {
                    body,
                    catch: Some(handler),
                    finalizer,
                    ..
                } = &stmt.kind
            {
                self.caught = true;
                for child in &body.statements {
                    self.stmt(child);
                }
                self.caught = false;
                for block in std::iter::once(handler).chain(finalizer) {
                    for child in &block.statements {
                        self.stmt(child);
                    }
                }
                return;
            }
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            if let Some(write) = expr.write()
                && write.stored.is_none()
                && let Some((op, operand)) = write.combined()
                && let Some(right) = operand.value()
            {
                self.arithmetic(expr.id, op, right);
            }
            if let ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayLengthCheck),
                arguments,
                ..
            } = &expr.kind
                && !matches!(arguments.as_slice(), [length] if typed_array_length_is_proved(length, self.ranges.get(length.id)))
            {
                self.sites.raising.insert(expr.id);
            }
            // The backend skips the `RangeError` test of a `set` only when the offset and count are
            // proved in room and each given bound is a proved array length (an omitted one is
            // `undefined`); any other `set` raises.
            if let ExprKind::Call {
                target: CallTarget::Host(HostCall::TypedArraySet),
                arguments,
                ..
            } = &expr.kind
                && !(self.ranges.set_in_room(expr.id)
                    && arguments.iter().skip(1).all(|operand| {
                        matches!(operand.kind, ExprKind::Literal(Literal::Undefined))
                            || self
                                .ranges
                                .get(operand.id)
                                .is_some_and(|range| range.array_length())
                    }))
            {
                self.sites.raising.insert(expr.id);
            }
            // A push or concat raises nothing: no list reaches the Int32 limit.
            match &expr.kind {
                ExprKind::Binary {
                    operator, right, ..
                } => self.arithmetic(expr.id, *operator, right),
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::NumberToLong { unsigned }),
                    arguments,
                    ..
                } if !matches!(arguments.as_slice(), [argument] if number_to_long_is_proved(*unsigned, self.ranges.get(argument.id))) =>
                {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::StringSearch(StringSearch::Repeat)),
                    receiver: Some(receiver),
                    arguments,
                } if !matches!(arguments.as_slice(), [count] if repeat_is_proved(receiver, self.ranges.get(count.id))) =>
                {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::Convert(call)),
                    arguments,
                    ..
                } if integer_conversion_guard(*call, arguments).is_some() => {
                    self.sites.raising.insert(expr.id);
                }
                // The owner-bound transport checks the actual wire allocation and
                // owner before accessing it. Its language TypeError must reach the
                // shared completion packet, including through an exported wrapper.
                ExprKind::Call {
                    target:
                        CallTarget::Host(
                            HostCall::OwnerReference { .. }
                            | HostCall::OwnerReferenceReceive { .. }
                            | HostCall::OwnerReferenceReadOwner { .. }
                            | HostCall::OwnerReferenceReadToken { .. },
                        ),
                    ..
                } => {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::List(operation)),
                    ..
                } if list_call_raises(*operation) => {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::New {
                    target: NewTarget::Array(_),
                    arguments,
                } if !matches!(arguments.as_slice(), [length] if allocation_length_is_proved(length, false, self.lengths)) =>
                {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::New {
                    target: NewTarget::TypedArray(_),
                    arguments,
                } if !matches!(arguments.as_slice(), [length] if allocation_length_is_proved(length, true, self.lengths)) =>
                {
                    self.sites.raising.insert(expr.id);
                }
                ExprKind::New {
                    target: NewTarget::List(_),
                    arguments,
                } if matches!(arguments.as_slice(), [length] if !self.ranges.get(length.id).is_some_and(super::integer_range::Range::array_length)) =>
                {
                    self.sites.raising.insert(expr.id);
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut checks = Checks {
        sites: Primitives::default(),
        lengths,
        program,
        ranges,
        payloads: None,
        caught: false,
    };
    visit::program(&mut checks, program);
    checks.sites
}
pub fn analyze(
    program: &Program,
    proofs: &HashMap<FunctionId, super::proof::Analysis>,
    ranges: &super::integer_ranges::Analysis,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> Result<Analysis> {
    struct DeadBody<'a> {
        proof: &'a super::proof::Analysis,
        ranges: &'a super::integer_ranges::Analysis,
        effects: &'a mut Analysis,
    }
    impl Visit for DeadBody<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            if self.proof.unreachable_stmts.contains(&stmt.id) || self.ranges.unreachable(stmt.id) {
                self.effects.dead_statements.insert(stmt.id);
                // Nothing inside a statement that never runs can raise, so its allocations
                // do not count when a caught message is admitted.
                struct Inside<'a>(&'a mut HashSet<ExprId>);
                impl Visit for Inside<'_> {
                    fn expr(&mut self, expr: &Expr) {
                        self.0.insert(expr.id);
                        visit::walk_expr(self, expr);
                    }
                }
                visit::walk_stmt(&mut Inside(&mut self.effects.dead_expressions), stmt);
            }
            visit::walk_stmt(self, stmt);
        }
        fn expr(&mut self, expr: &Expr) {
            if self.proof.unreachable_exprs.contains(&expr.id) {
                self.effects.dead_expressions.insert(expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut effects = Analysis {
        written_catches: typeudon_hir::catch_mutations::bindings(program),
        cells: cells::Cells::of(program),
        constructors: program.objects.constructors.clone(),
        ..Analysis::default()
    };
    effects.primitives = raising_primitives(program, ranges, &|id| ranges.get(id));
    for function in program.functions.values() {
        if let Some(proof) = proofs.get(&function.id) {
            let mut dead = DeadBody {
                proof,
                ranges,
                effects: &mut effects,
            };
            // Default/bootstrap/field initialization protocols remain fail closed;
            // only callable bodies consume unreachable-effect certificates.
            for stmt in &function.body.statements {
                dead.stmt(stmt);
            }
        }
    }
    // Initializer admission keeps its existing non-Copy exception policy;
    // emission separately requires every initializer Copy to retain its old proof.
    for include_copy in [false, true] {
        effects.include_copy = include_copy;
        let order: Vec<FunctionId> = program.functions.keys().copied().collect();
        let reaches: HashMap<FunctionId, Arc<Reach>> = {
            let equations = Raises {
                program,
                effects: &effects,
                errors: None,
            };
            let solution = flow::solve_within(&equations, &order, budget);
            order
                .iter()
                .filter_map(|function| Some((*function, solution.get(*function)?.clone().into())))
                .collect()
        };
        effects.escaping = reaches
            .iter()
            .filter(|(_, reach)| reach.raises)
            .map(|(function, _)| *function)
            .collect();
        effects.reaches = reaches;

        if !include_copy {
            // Callable frame status is installed before defaults and object fields,
            // and callers consume a constructed result only after its normal status.
            for field in &program.fields {
                if let FieldInitializer::Runtime(expr) = &field.initializer {
                    typeudon_hir::ensure_supported!(
                        !effects.expression(expr),
                        "throwing field initializers are unsupported"
                    );
                }
            }
            for field in &program.objects.persistent {
                typeudon_hir::ensure_supported!(
                    !field
                        .initializer
                        .as_ref()
                        .is_some_and(|expr| effects.expression(expr)),
                    "throwing persistent initializers are unsupported"
                );
            }
        }
    }
    Ok(effects)
}
