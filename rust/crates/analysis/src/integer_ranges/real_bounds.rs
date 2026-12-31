//! The closed interval of the finite Numbers an expression can evaluate to, including the
//! fractional ones a `Range` cannot hold. It follows from the language: what a built-in returns,
//! and that IEEE rounding is monotonic, so an arithmetic operator applied to the ends of its
//! operands' intervals bounds every rounded result.
use super::*;
use oxc_ecmascript::ToInt32;

/// The largest Number below one, which is the largest `Math.random()` can be.
const BELOW_ONE: f64 = 1.0 - f64::EPSILON / 2.0;

/// The largest magnitude at which every integer is a Number.
const EXACT: i64 = 1 << 53;

/// Why a limit: a function that returns a call of itself has no interval.
const DEPTH: u32 = 4;

#[derive(Clone, Copy)]
pub(super) struct Bounds {
    pub(super) min: f64,
    pub(super) max: f64,
}

impl Bounds {
    fn new(min: f64, max: f64) -> Option<Self> {
        (min.is_finite() && max.is_finite()).then_some(Self { min, max })
    }
    fn join(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
        }
    }
}

impl Walk<'_> {
    /// The producing expression is a key into the facts at evaluation time. Looking up the
    /// operands in the current state would instead see writes made after the value was saved.
    pub(super) fn computed_number<'a>(&'a self, expr: &'a Expr) -> &'a Expr {
        if !self.carriers.number_payloads.contains(&expr.id) {
            return expr;
        }
        let definition = self.carriers.definitions.resolve(expr);
        if self.carriers.number_payloads.contains(&definition.id) {
            definition
        } else {
            expr
        }
    }
    pub(super) fn real_bounds(&self, expr: &Expr) -> Option<Bounds> {
        self.real_bounds_within(self.computed_number(expr), DEPTH)
    }
    fn real_bounds_within(&self, expr: &Expr, depth: u32) -> Option<Bounds> {
        let exact = self.analysis.get(expr.id).filter(|range| {
            range.min.unsigned_abs() <= EXACT as u64 && range.max.unsigned_abs() <= EXACT as u64
        });
        if let Some(range) = exact {
            return Bounds::new(range.min as f64, range.max as f64);
        }
        // Why only a Number: a single-precision result rounds again and can reach the next one.
        if !self.carriers.number_payloads.contains(&expr.id) {
            return None;
        }
        match &expr.kind {
            ExprKind::Literal(Literal::Number(value)) => Bounds::new(*value, *value),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Math(MathIntrinsic::Random)),
                ..
            } => Bounds::new(0.0, BELOW_ONE),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.returned_bounds(*function, depth.checked_sub(1)?),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary_bounds(*operator, left, right, depth),
            _ => None,
        }
    }
    fn binary_bounds(
        &self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        depth: u32,
    ) -> Option<Bounds> {
        use BinaryOperator as Op;
        if operator == Op::ShiftRightZeroFill {
            // The shift gives a `uint32` below `2^(32 - count)` whatever the left side is.
            let ExprKind::Literal(Literal::Number(count)) = right.kind else {
                return None;
            };
            let most = u32::MAX >> (count.to_int_32() & 31);
            return Bounds::new(0.0, f64::from(most));
        }
        if operator == Op::BitwiseAnd {
            // A mask with a clear sign bit leaves a result from zero up to the mask, whatever the
            // other side is.
            let mask = [left, right].into_iter().find_map(|side| match side.kind {
                ExprKind::Literal(Literal::Number(value)) => {
                    Some(value.to_int_32()).filter(|mask| *mask >= 0)
                }
                _ => None,
            })?;
            return Bounds::new(0.0, f64::from(mask));
        }
        let apply: fn(f64, f64) -> f64 = match operator {
            Op::Addition => |a, b| a + b,
            Op::Subtraction => |a, b| a - b,
            Op::Multiplication => |a, b| a * b,
            Op::Division => |a, b| a / b,
            _ => return None,
        };
        let a = self.real_bounds_within(left, depth)?;
        let b = self.real_bounds_within(right, depth)?;
        // Why: a divisor that can be zero gives an infinity or `NaN`.
        if operator == Op::Division && b.min <= 0.0 && b.max >= 0.0 {
            return None;
        }
        let corners = [
            apply(a.min, b.min),
            apply(a.min, b.max),
            apply(a.max, b.min),
            apply(a.max, b.max),
        ];
        Bounds::new(
            corners.into_iter().fold(f64::INFINITY, f64::min),
            corners.into_iter().fold(f64::NEG_INFINITY, f64::max),
        )
    }
    /// The join of the intervals of everything `function` returns, where every path returns one.
    fn returned_bounds(&self, function: FunctionId, depth: u32) -> Option<Bounds> {
        struct Returns<'a, 'w> {
            walk: &'a Walk<'w>,
            depth: u32,
            joined: Option<Bounds>,
            unknown: bool,
        }
        impl Visit for Returns<'_, '_> {
            fn stmt(&mut self, stmt: &Stmt) {
                if let StmtKind::Return(value) = &stmt.kind {
                    let bounds = value
                        .as_ref()
                        .and_then(|value| self.walk.real_bounds_within(value, self.depth));
                    match bounds {
                        Some(bounds) => {
                            self.joined =
                                Some(self.joined.map_or(bounds, |joined| joined.join(bounds)));
                        }
                        None => self.unknown = true,
                    }
                }
                visit::walk_stmt(self, stmt);
            }
        }
        let function = self.program?.functions.get(&function)?;
        if function.is_async
            || !matches!(function.return_kind, ReturnKind::Value(_))
            || !matches!(
                function.kind,
                CallableKind::InstanceMethod
                    | CallableKind::ObjectMethod
                    | CallableKind::StaticMethod
                    | CallableKind::FreeFunction
            )
            || !crate::completion_flow::no_fallthrough(&function.body.statements)
        {
            return None;
        }
        let mut returns = Returns {
            walk: self,
            depth,
            joined: None,
            unknown: false,
        };
        for statement in &function.body.statements {
            returns.stmt(statement);
        }
        returns.joined.filter(|_| !returns.unknown)
    }
}

/// Bounds on the ordered outcomes of a Number. NaN is always permitted; these
/// endpoints never certify that a Number is finite, integral or even ordered.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Ordered {
    min: f64,
    max: f64,
}

impl Ordered {
    const ANY: Self = Self {
        min: f64::NEG_INFINITY,
        max: f64::INFINITY,
    };

    fn known(self) -> Option<Self> {
        (self != Self::ANY && self.min <= self.max).then_some(self)
    }

    pub(super) fn from_range(range: Range) -> Option<Self> {
        if range.kind != IntegerKind::Number
            || range.min.unsigned_abs() > EXACT as u64
            || range.max.unsigned_abs() > EXACT as u64
        {
            return None;
        }
        Some(Self {
            min: range.min as f64,
            max: range.max as f64,
        })
    }

    pub(super) fn join(self, other: Self) -> Option<Self> {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
        }
        .known()
    }

    fn restrict(self, op: BinaryOperator, other: Self) -> Option<Self> {
        use BinaryOperator as Op;
        match op {
            Op::LessThan | Op::LessEqualThan => Self {
                min: self.min,
                max: self.max.min(other.max),
            }
            .known(),
            Op::GreaterThan | Op::GreaterEqualThan => Self {
                min: self.min.max(other.min),
                max: self.max,
            }
            .known(),
            Op::Addition
            | Op::Subtraction
            | Op::Multiplication
            | Op::Division
            | Op::Remainder
            | Op::Exponential
            | Op::Equality
            | Op::Inequality
            | Op::StrictEquality
            | Op::StrictInequality
            | Op::BitwiseAnd
            | Op::BitwiseOR
            | Op::BitwiseXor
            | Op::ShiftLeft
            | Op::ShiftRight
            | Op::ShiftRightZeroFill => None,
        }
    }

    /// For a positive ordered outcome only, its ceiling can be converted
    /// exactly to Int32. NaN is still permitted by the source envelope.
    pub(super) fn ceil_fits_int32(self) -> bool {
        self.max.ceil() <= f64::from(i32::MAX)
    }

    /// Project just the necessary endpoint onto an already-whole counter.
    /// The non-strict integer comparison describes exactly the same ordered
    /// branch for integral values, including a fractional opposite operand.
    fn whole_test(self, op: BinaryOperator) -> Option<(BinaryOperator, Range)> {
        use BinaryOperator as Op;
        let (op, endpoint) = match op {
            Op::LessThan => (Op::LessEqualThan, self.max.ceil() - 1.0),
            Op::LessEqualThan => (Op::LessEqualThan, self.max.floor()),
            Op::GreaterThan => (Op::GreaterEqualThan, self.min.floor() + 1.0),
            Op::GreaterEqualThan => (Op::GreaterEqualThan, self.min.ceil()),
            Op::Addition
            | Op::Subtraction
            | Op::Multiplication
            | Op::Division
            | Op::Remainder
            | Op::Exponential
            | Op::Equality
            | Op::Inequality
            | Op::StrictEquality
            | Op::StrictInequality
            | Op::BitwiseAnd
            | Op::BitwiseOR
            | Op::BitwiseXor
            | Op::ShiftLeft
            | Op::ShiftRight
            | Op::ShiftRightZeroFill => return None,
        };
        // Beyond this magnitude subtracting or adding one may round.
        (endpoint.abs() < EXACT as f64)
            .then(|| Range::number(endpoint).map(|range| (op, range)))
            .flatten()
    }
}

/// The evaluated opposite operand of an ordinary ordering. A whole
/// range is already consumed by the existing integer/relational transfer.
#[derive(Clone, Copy)]
pub(super) struct ComparisonBound {
    envelope: Ordered,
    whole: bool,
    non_nan: bool,
}

impl ComparisonBound {
    pub(super) fn of(expr: &Expr, range: Option<Range>, envelope: Option<Ordered>) -> Option<Self> {
        Some(Self {
            envelope: envelope?,
            whole: range.is_some(),
            non_nan: range.is_some()
                || typeudon_hir::constant::closed(expr)
                    .and_then(|value| value.number())
                    .is_some_and(|value| !value.is_nan()),
        })
    }
}

impl Walk<'_> {
    /// Read only the actual source Number, never its selected storage carrier.
    /// The bounded recursive fallback is for pure arithmetic whose operands
    /// have not been written by evaluation; mutable local snapshots come from
    /// the shared interval store instead of re-evaluating a declaration.
    pub(super) fn ordered_at(
        &self,
        expression: &Expr,
        state: &State,
        range: Option<Range>,
    ) -> Option<Ordered> {
        if let Some(ordered) = range.and_then(Ordered::from_range) {
            return Some(ordered);
        }
        if !self.carriers.number_payloads.contains(&expression.id) {
            return None;
        }
        self.ordered_within(expression, state, DEPTH)
    }

    fn ordered_within(&self, expr: &Expr, state: &State, depth: u32) -> Option<Ordered> {
        if !self.carriers.number_payloads.contains(&expr.id) {
            return None;
        }
        let next = depth.checked_sub(1)?;
        // This is a semantic value classifier, not a new effect decision:
        // effectful expressions never get a re-read proof.
        match &expr.kind {
            ExprKind::Local(id) => state.values().ordered(id),
            ExprKind::Literal(Literal::Number(n)) => Ordered { min: *n, max: *n }.known(),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Math(op)),
                arguments,
                ..
            } if crate::effects::reads_only(expr) => {
                let argument = |index| self.ordered_within(arguments.get(index)?, state, next);
                if arguments.len() == 2 && matches!(op, MathIntrinsic::Min | MathIntrinsic::Max) {
                    let a = argument(0).unwrap_or(Ordered::ANY);
                    let b = argument(1).unwrap_or(Ordered::ANY);
                    let combine = if *op == MathIntrinsic::Min {
                        f64::min
                    } else {
                        f64::max
                    };
                    return Ordered {
                        min: combine(a.min, b.min),
                        max: combine(a.max, b.max),
                    }
                    .known();
                }
                if arguments.len() == 1 {
                    let apply = if *op == MathIntrinsic::Floor {
                        f64::floor
                    } else if *op == MathIntrinsic::Ceil {
                        f64::ceil
                    } else if *op == MathIntrinsic::Trunc {
                        f64::trunc
                    } else {
                        return None;
                    };
                    let a = argument(0)?;
                    return Ordered {
                        min: apply(a.min),
                        max: apply(a.max),
                    }
                    .known();
                }
                None
            }
            ExprKind::Binary {
                operator: BinaryOperator::Remainder,
                right,
                ..
            } if crate::effects::reads_only(expr) => {
                let divisor = self.ordered_within(right, state, next)?;
                let max = divisor.min.abs().max(divisor.max.abs());
                (max.is_finite() && max > 0.0).then_some(Ordered { min: -max, max })
            }
            ExprKind::Literal(_)
            | ExprKind::Call { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
        }
    }

    /// The selected ordered comparison guarantees the other operand was not
    /// NaN. Its false branch can only be complemented when the other value
    /// was independently proved ordered (the local itself may still be NaN).
    pub(super) fn narrow_ordered(
        &self,
        local: &Expr,
        op: BinaryOperator,
        opposite: Option<ComparisonBound>,
        yes: &mut State,
        no: &mut State,
    ) {
        let Some(id) = local.direct_local() else {
            return;
        };
        if !self.carriers.number_payloads.contains(&local.id) {
            return;
        }
        let Some(opposite) = opposite else { return };
        self.narrow_ordered_branch(id, op, opposite, yes);
        if opposite.non_nan
            && let Some(negated) = op.negated()
        {
            // For a whole local it is an ordinary complement; for a real
            // local the envelope continues permitting NaN.
            self.narrow_ordered_branch(id, negated, opposite, no);
        }
    }

    fn narrow_ordered_branch(
        &self,
        id: BindingId,
        op: BinaryOperator,
        other: ComparisonBound,
        state: &mut State,
    ) {
        use BinaryOperator as Op;
        if !state.live
            || !matches!(
                op,
                Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan
            )
        {
            return;
        }
        if state
            .values()
            .value(&id)
            .is_some_and(|value| value.kind() == IntegerKind::Number)
        {
            if !other.whole
                && let Some((op, bound)) = other.envelope.whole_test(op)
            {
                Self::narrow_local(id, op, bound, true, &self.carriers.bigints, state);
            }
        } else {
            let current = state.values().ordered(&id).unwrap_or(Ordered::ANY);
            if let Some(value) = current.restrict(op, other.envelope) {
                state.values_mut().set_ordered(id, value);
            }
        }
    }
}
