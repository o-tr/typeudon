use super::*;
use analysis::numeric_demand::Demand;
use analysis::numeric_storage::{self, length_minus_offset};
use typeudon_externs::KnownExtern;
use typeudon_hir::literals::{NegativeZero, int32_value};

/// A counted `for` loop whose Number counter only ever feeds array indices and
/// comparisons. Such a counter lives in an Int32 cell: its Double view is materialized by a
/// ToDouble that the consumers bypass, so the loop pays Int32 comparisons and additions
/// instead of Double ones.
pub(super) struct Int32CounterLoop {
    binding: BindingId,
    start: i32,
    // A start that is not a literal but is proved a non-negative Int32 integer.
    start_expression: Option<Expr>,
    // None when the bound is evaluated afresh by every test.
    limit: Option<i32>,
    ordered_limit: Option<ExprId>,
}

/// An Int32 view of a contextual Number fact. Ordering can use the integer even for
/// negative zero; an exact Number view must keep the sign of that zero.
struct Int32ViewLiteral {
    value: i32,
    negative_zero: bool,
}

impl Int32ViewLiteral {
    fn new(number: f64) -> Option<Self> {
        let value = int32_value(number, NegativeZero::Zero).filter(|value| *value != i32::MIN)?;
        Some(Self {
            value,
            negative_zero: number == 0.0 && number.is_sign_negative(),
        })
    }

    fn exact(self) -> Option<i32> {
        (!self.negative_zero).then_some(self.value)
    }
}

/// A non-negative integral literal small enough that adding it to a counter below the Int32 limit
/// is checked against the range proof before it is added.
/// Whether the expression is a tree of `+`, `-` and `*` whose leaves are locals, integral literals or
/// operands with a proven Int32 range.
fn is_wrapping_operator(operator: BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::Addition | BinaryOperator::Subtraction | BinaryOperator::Multiplication
    )
}

fn int32_range(range: Option<integer_range::Range>) -> Option<integer_range::Range> {
    range.filter(|range| range.fits_int32())
}

fn is_wrapping_tree(expr: &Expr, fits_int32: &impl Fn(&Expr) -> bool) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            operator:
                BinaryOperator::Addition | BinaryOperator::Subtraction | BinaryOperator::Multiplication,
            left,
            right,
        } => is_wrapping_tree(left, fits_int32) && is_wrapping_tree(right, fits_int32),
        ExprKind::Local(_) => true,
        ExprKind::Literal(Literal::Number(_)) => offset_literal(expr).is_some(),
        // Any other operand whose proven range is an integer interval inside Int32 is a leaf too:
        // it is converted to Int32 exactly, and the tree's arithmetic only has to agree modulo 2^32.
        _ => fits_int32(expr),
    }
}

/// The largest magnitude any value of the tree can take, or `None` once one exceeds 2^53 (where a
/// Double no longer holds it exactly). `leaf` yields the magnitude bound of each leaf in order.
fn wrapping_bound(expr: &Expr, leaf: &mut impl FnMut(&Expr) -> Option<u128>) -> Option<u128> {
    let ExprKind::Binary {
        operator,
        left,
        right,
    } = &expr.kind
    else {
        return leaf(expr);
    };
    if !is_wrapping_operator(*operator) {
        return leaf(expr);
    }
    let left = wrapping_bound(left, leaf)?;
    let right = wrapping_bound(right, leaf)?;
    // Integer arithmetic: a rounded f64 bound could admit 2^53 + 1, which a Double cannot hold.
    let bound = if *operator == BinaryOperator::Multiplication {
        left.saturating_mul(right)
    } else {
        left.saturating_add(right)
    };
    (bound <= 1 << 53).then_some(bound)
}

/// A non-negative Int32 literal.
pub(super) fn offset_literal(expr: &Expr) -> Option<i32> {
    i32::try_from(typeudon_hir::literals::integer_literal(expr)?)
        .ok()
        .filter(|value| *value >= 0)
}

impl<'a> Emitter<'a> {
    /// Whether the expression is the counter of an enclosing Int32 loop, which starts at a
    /// non-negative Int32 and only steps up, so an element access needs no lower bound test.
    pub(super) fn is_int32_counter(&self, expr: &Expr) -> bool {
        matches!(expr.kind, ExprKind::Local(id) if self.loop_counters.contains(&id))
    }
    pub(super) fn int32_counter_plan(&self, init: Option<&ForInit>) -> Option<Int32CounterLoop> {
        if !self.optimize_number_inputs {
            return None;
        }
        let Some(ForInit::Declarations(declarations)) = init else {
            return None;
        };
        let [declaration] = declarations.as_slice() else {
            return None;
        };
        let plan = self.facts.storage.counter(declaration.binding.id)?;
        Some(Int32CounterLoop {
            binding: declaration.binding.id,
            start: plan.start.unwrap_or(0),
            start_expression: plan
                .start
                .is_none()
                .then(|| declaration.initializer.clone()),
            limit: plan.limit,
            ordered_limit: plan.ordered_limit,
        })
    }

    pub(super) fn int32_counter_loop(
        &mut self,
        plan: Int32CounterLoop,
        test: &Expr,
        body: &Stmt,
    ) -> Result<()> {
        let counter = self.allocate(ValueType::plain(ScalarKind::UdonInt));
        if let Some(expression) = &plan.start_expression {
            let value = self.expression(expression)?.plain()?;
            let start = self.bounded_int32(value);
            self.copy(start.0, counter.slot());
        } else {
            let start = self.literal(ScalarKind::UdonInt, plan.start.to_string());
            self.copy_value(start.into(), counter)?;
        }
        self.slots.declared_local_slots.extend(counter.payload);
        let mut scope = Scope::default();
        scope.insert(
            plan.binding,
            Some(StoragePlace {
                value: counter,
                mutable: true,
                stable_reference: false,
                known_number: None,
            }),
        );
        self.control.scopes.push(scope);
        self.int32_counters.insert(plan.binding);
        self.loop_counters.insert(plan.binding);
        let slot = counter.slot();
        let head = self.label();
        let run = self.label();
        let next = self.label();
        let end = self.label();
        let one = self.literal(ScalarKind::UdonInt, "1".into());
        let ordered = plan
            .ordered_limit
            .map(|expected| {
                let (operand, inclusive) =
                    analysis::loop_summary::ascending_test(test, plan.binding)
                        .expect("ordered limit plan names the actual ascending test");
                assert!(!inclusive && operand.id == expected);
                self.ordered_counter_ceiling(operand)
            })
            .transpose()?;
        self.mark(&head);
        let below = match (plan.limit, ordered) {
            (Some(limit), None) => {
                let limit = self.literal(ScalarKind::UdonInt, limit.to_string());
                self.extern_value(
                    KnownExtern::IntLess.signature(),
                    &[
                        ScalarValue {
                            slot,
                            kind: ScalarKind::UdonInt,
                        },
                        limit,
                    ],
                    ScalarKind::Boolean,
                )
            }
            (None, Some(limit)) => self.extern_value(
                KnownExtern::IntLess.signature(),
                &[
                    ScalarValue {
                        slot,
                        kind: ScalarKind::UdonInt,
                    },
                    limit,
                ],
                ScalarKind::Boolean,
            ),
            (None, None) => self.expression(test)?.plain()?,
            (Some(_), Some(_)) => unreachable!("a counter has one limit plan"),
        };
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.mark(&run);
        self.loop_body(body, &end, &next)?;
        self.mark(&next);
        // The counter stays below the Int32 limit inside the body, so the step cannot wrap.
        self.abi_extern(KnownExtern::IntAdd.signature(), &[slot, one.slot], slot);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        self.leave_local_scope();
        Ok(())
    }

    /// A stable ordinary Number limit for a nonnegative whole counter.
    /// Only the positive ordered branch converts: NaN, negative infinity and
    /// nonpositive Numbers all mean an empty trip interval. The shared proof
    /// bounds the ceiling on the positive branch within Int32.
    fn ordered_counter_ceiling(&mut self, operand: &Expr) -> Result<ScalarValue> {
        let value = self.expression(operand)?.plain()?;
        let limit = self.int32_temporary();
        let zero = self.literal(ScalarKind::UdonInt, "0".into());
        self.copy(zero.slot, limit.0);
        let double_zero = self.number_literal(0.0);
        let positive = self.extern_value(
            KnownExtern::DoubleLess.signature(),
            &[double_zero, value],
            ScalarKind::Boolean,
        );
        let done = self.label();
        self.push(positive.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let ceiling = self.extern_value(
            KnownExtern::MathCeiling.signature(),
            &[value],
            ScalarKind::Number,
        );
        let converted = self.bounded_int32(ceiling);
        self.copy(converted.0, limit.0);
        self.mark(&done);
        Ok(ScalarValue {
            slot: limit.0,
            kind: ScalarKind::UdonInt,
        })
    }

    /// Ordering between two Doubles that are exact views of Int32 cells (or an integral literal)
    /// is the Int32 ordering, so the conversions that produced them go unused.
    pub(super) fn int32_comparison(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<Option<ScalarValue>> {
        if !matches!(
            operator,
            BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
        ) || left.kind != ScalarKind::Number
            || right.kind != ScalarKind::Number
        {
            return Ok(None);
        }
        let operand = |emitter: &mut Self, value: ScalarValue| {
            emitter.int32_source(value).or_else(|| {
                let literal = emitter.known_int32_view_literal(value)?;
                Some(emitter.constant_scalar(crate::fold::Const::I32(literal.value)))
            })
        };
        let (Some(left), Some(right)) = (operand(self, left), operand(self, right)) else {
            return Ok(None);
        };
        Ok(Some(self.udon_int_binary(operator, left, right)?))
    }

    /// Equality between two Doubles that are both exact views of Int32 cells (or integral literals,
    /// or elements of a byte-backed array): the Int32 comparison, so the Double view of a cell is
    /// not materialized for a comparison that never needed it. Why both views are checked before
    /// either is taken: taking one emits its conversion, which a Double comparison would not use.
    pub(super) fn int32_equality(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<Option<ScalarValue>> {
        if !self.optimize_number_inputs
            || !operator.is_equality()
            || left.kind != ScalarKind::Number
            || right.kind != ScalarKind::Number
            || !self.has_int32_view(left)
            || !self.has_int32_view(right)
        {
            return Ok(None);
        }
        let (Some(left), Some(right)) = (
            self.int32_exact_view(left.into())?,
            self.int32_exact_view(right.into())?,
        ) else {
            return Ok(None);
        };
        Ok(Some(self.udon_int_binary(operator, left, right)?))
    }

    /// Whether `int32_exact_view` would find an Int32 behind the Double, without emitting anything.
    pub(super) fn has_int32_view(&self, number: ScalarValue) -> bool {
        if self.int32_source(number).is_some()
            || self
                .mode
                .byte_copy
                .iter()
                .any(|(double, ..)| *double == number.slot)
        {
            return true;
        }
        self.known_int32_view_literal(number)
            .and_then(Int32ViewLiteral::exact)
            .is_some()
    }

    fn known_int32_view_literal(&self, number: ScalarValue) -> Option<Int32ViewLiteral> {
        let bits = *self.proof.known_numbers.get(&number.slot)?;
        Int32ViewLiteral::new(f64::from_bits(bits))
    }

    /// An Int32 operation on Doubles that are exact views of Int32 cells (or integral literals), when
    /// the range proof keeps the result an Int32 and the result cannot be `-0`. Why `-0` matters: an
    /// Int32 has no negative zero, so `-3 * 0` or `-8 % 8` computed as Int32 would differ from
    /// Node where the Double is observed (`1 / x`, `Object.is`).
    pub(super) fn int32_view_binary(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
        inputs: (Option<integer_range::Range>, Option<integer_range::Range>),
        result: Option<integer_range::Range>,
        // Why a parameter: whether Node may produce `-0` is `analysis::negative_zero`'s answer
        // about the expression, which ranges of the operands do not replace.
        never_negative_zero: bool,
    ) -> Result<Option<Value>> {
        use BinaryOperator as Op;
        let numbers = ValueType::plain(ScalarKind::Number);
        if left.ty != numbers || right.ty != numbers {
            return Ok(None);
        }
        let fits =
            |range: Option<integer_range::Range>| range.is_some_and(|range| range.fits_int32());
        let positive =
            |range: Option<integer_range::Range>| range.is_some_and(|range| range.min > 0);
        let (_, right_range) = inputs;
        match operator {
            Op::Addition | Op::Subtraction if fits(result) => {}
            Op::Multiplication if fits(result) && never_negative_zero => {}
            // Why the divisor is positive too: an Int32 remainder faults on zero and on
            // `int.MinValue % -1`, where Node answers `NaN` and `-0`.
            Op::Remainder if fits(result) && never_negative_zero && positive(right_range) => {}
            _ => return Ok(None),
        }
        let (Some(left), Some(right)) =
            (self.int32_exact_view(left)?, self.int32_exact_view(right)?)
        else {
            return Ok(None);
        };
        let value = self.udon_int_binary(operator, left, right)?;
        Ok(Some(if value.kind == ScalarKind::UdonInt {
            self.int32_temporary_number(integer::Int32Value(value.slot))
                .into()
        } else {
            value.into()
        }))
    }

    /// `int32_exact_view` of the value that `code` makes, with what the view emits appended to
    /// `code`. Why not in front of it: the view of a byte read widens a cell that `code` writes.
    /// Why the view is not kept: `code` runs on one path only, and the Double may outlive it.
    pub(super) fn int32_view_after(
        &mut self,
        value: Value,
        code: &mut Vec<Instruction>,
    ) -> Result<Option<ScalarValue>> {
        let start = self.buffer.code.len();
        self.buffer.code.append(code);
        let kept = self.slots.views.clone();
        let view = self.int32_exact_view(value);
        self.slots.views = kept;
        *code = self.buffer.code.split_off(start);
        view
    }

    /// The Int32 an exact Double view stands for: the cell it was made from, or an integral literal
    /// that is not `-0`.
    pub(super) fn int32_exact_view(&mut self, value: Value) -> Result<Option<ScalarValue>> {
        let Ok(value) = value.plain() else {
            return Ok(None);
        };
        self.byte_int32_view(value);
        if let Some(source) = self.int32_source(value) {
            return Ok(Some(source));
        }
        let Some(integer) = self
            .known_int32_view_literal(value)
            .and_then(Int32ViewLiteral::exact)
        else {
            return Ok(None);
        };
        Ok(Some(self.constant_scalar(crate::fold::Const::I32(integer))))
    }

    /// Both operands of a bitwise or shift operator, in source order. Why at most one side of a
    /// `&` drops its zero fill: the mask that hides the other side's sign bits has to be exact.
    pub(super) fn int32_bitwise_operands(
        &mut self,
        expression: ExprId,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<(Value, Value)> {
        let (left_demand, right_demand) = if operator == BinaryOperator::BitwiseAnd {
            self.facts
                .bitwise_demands
                .operands(expression, left.id, right.id)
        } else {
            (Demand::ALL_BITS, Demand::ALL_BITS)
        };
        let mut operand = |expr: &Expr, demand: Demand| {
            if demand != Demand::ALL_BITS
                && let Some(shifted) = self.int32_unsigned_shift_operand(expr, demand)?
            {
                return Ok(shifted);
            }
            self.int32_wrapping_operand(expr)
        };
        let left = operand(left, left_demand)?;
        let right = operand(right, right_demand)?;
        Ok((left, right))
    }

    /// An operand of a bitwise or shift operator, which only reads the operand modulo 2^32. A tree of
    /// `+`, `-` and `*` over locals and integral literals is evaluated by Node in exact Doubles while
    /// every intermediate stays within 2^53, and these operators agree modulo 2^32 with their
    /// wrapping Int32 forms, so when every leaf is an exact Int32 view the tree is done in Int32
    /// without a range proof. Native Int32 multiplication wraps (`Math.imul` relies on it); a tree
    /// whose bound could leave 2^53 keeps the Double operations.
    pub(super) fn int32_wrapping_operand(&mut self, expr: &Expr) -> Result<Value> {
        if let Some(shifted) = self.int32_unsigned_shift_operand(expr, Demand::ALL_BITS)? {
            return Ok(shifted);
        }
        let ranges = &self.facts.integer_ranges;
        let fits_int32 = |leaf: &Expr| int32_range(ranges.get(leaf.id)).is_some();
        if !matches!(expr.kind, ExprKind::Binary { .. }) || !is_wrapping_tree(expr, &fits_int32) {
            return self.expression(expr);
        }
        let mut leaves = Vec::new();
        self.wrapping_leaves(expr, &mut leaves)?;
        let numbers = ValueType::plain(ScalarKind::Number);
        // The leaves are evaluated once, here, so every fallback below reuses their values.
        if leaves.iter().any(|(_, leaf)| leaf.ty != numbers) {
            return self.wrapping_doubles(expr, &mut leaves.into_iter().map(|(_, value)| value));
        }
        let mut views = Vec::new();
        for (leaf_expr, leaf) in &leaves {
            let view = match self.int32_exact_view(*leaf)? {
                Some(view) => Some(view),
                None if int32_range(self.facts.integer_ranges.get(leaf_expr.id)).is_some() => {
                    // The range proves a finite integer inside Int32, so the conversion is exact.
                    let cell = self.bounded_int32(leaf.plain()?);
                    Some(ScalarValue {
                        slot: cell.0,
                        kind: ScalarKind::UdonInt,
                    })
                }
                None => None,
            };
            let Some(view) = view else {
                return self
                    .wrapping_doubles(expr, &mut leaves.into_iter().map(|(_, value)| value));
            };
            views.push(view);
        }
        let leaves: Vec<Value> = leaves.into_iter().map(|(_, value)| value).collect();
        let mut bounded = leaves.iter();
        if wrapping_bound(expr, &mut |leaf| {
            let value = bounded.next()?;
            // A proven range bounds the leaf more tightly than the Int32 limit does, which is what
            // keeps a product of two small operands inside the exact range of a Double.
            let magnitude = int32_range(self.facts.integer_ranges.get(leaf.id))
                .map(|range| range.min.unsigned_abs().max(range.max.unsigned_abs()));
            Some(
                match self.proof.known_numbers.get(&value.plain().ok()?.slot) {
                    Some(bits) => f64::from_bits(*bits).abs() as u128,
                    None => u128::from(magnitude.unwrap_or(1 << 31)),
                },
            )
        })
        .is_none()
        {
            return self.wrapping_doubles(expr, &mut leaves.into_iter());
        }
        let result = self.wrapping_ints(expr, &mut views.into_iter());
        Ok(self.int32_temporary_number(result).into())
    }

    fn wrapping_leaves<'e>(
        &mut self,
        expr: &'e Expr,
        leaves: &mut Vec<(&'e Expr, Value)>,
    ) -> Result<()> {
        if let ExprKind::Binary {
            left,
            right,
            operator,
        } = &expr.kind
            && is_wrapping_operator(*operator)
        {
            self.wrapping_leaves(left, leaves)?;
            self.wrapping_leaves(right, leaves)
        } else {
            leaves.push((expr, self.expression(expr)?));
            Ok(())
        }
    }

    fn wrapping_ints(
        &mut self,
        expr: &Expr,
        views: &mut impl Iterator<Item = ScalarValue>,
    ) -> integer::Int32Value {
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &expr.kind
        else {
            return integer::Int32Value(views.next().expect("one view per leaf").slot);
        };
        if !is_wrapping_operator(*operator) {
            return integer::Int32Value(views.next().expect("one view per leaf").slot);
        }
        let left = self.wrapping_ints(left, views);
        let right = self.wrapping_ints(right, views);
        let method = match operator {
            BinaryOperator::Addition => "Addition",
            BinaryOperator::Subtraction => "Subtraction",
            _ => "Multiplication",
        };
        self.int32_op(method, left, right)
    }

    fn wrapping_doubles(
        &mut self,
        expr: &Expr,
        leaves: &mut impl Iterator<Item = Value>,
    ) -> Result<Value> {
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &expr.kind
        else {
            return Ok(leaves.next().expect("one value per leaf"));
        };
        if !is_wrapping_operator(*operator) {
            return Ok(leaves.next().expect("one value per leaf"));
        }
        let left = self.wrapping_doubles(left, leaves)?;
        let right = self.wrapping_doubles(right, leaves)?;
        Ok(self.value_binary(*operator, left, right)?.into())
    }

    /// The Int32 cell behind a Double that was produced from it, valid within one statement.
    pub(super) fn int32_source(&self, number: ScalarValue) -> Option<ScalarValue> {
        self.slots
            .views
            .int32_cell(number.slot)
            .map(|slot| ScalarValue {
                slot,
                kind: ScalarKind::UdonInt,
            })
    }

    /// An Int32 cell holding the same value as a Number constant that is a whole number inside
    /// Int32. `-0` has no Int32 cell, so it is left to the ordinary path.
    pub(super) fn int32_literal_source(&mut self, number: ScalarValue) -> Option<ScalarValue> {
        let Some(crate::fold::Const::F64(value)) = self.slot_constant(number.slot) else {
            return None;
        };
        let value = int32_value(value, NegativeZero::Refused)?;
        Some(ScalarValue {
            slot: self.int32_constant(value).0,
            kind: ScalarKind::UdonInt,
        })
    }

    /// `counter + k` for an Int32 counter and a literal `k`: the sum is added in Int32 when the range
    /// proof keeps it within Int32, and its Double view remembers the Int32 cell, so an index or
    /// an ordering that consumes it skips the conversion. Anything else takes the ordinary path.
    pub(super) fn int32_counter_offset(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<ScalarValue>> {
        let (ExprKind::Local(binding), Some(offset)) = (&left.kind, offset_literal(right)) else {
            return Ok(None);
        };
        if operator != BinaryOperator::Addition || !self.int32_counters.contains(binding) {
            return Ok(None);
        }
        let fits = self
            .facts
            .integer_ranges
            .get(left.id)
            .is_some_and(|range| range.max + i64::from(offset) <= i64::from(i32::MAX));
        if !fits {
            return Ok(None);
        }
        let counter = integer::Int32Value(self.lookup(*binding)?.value.slot());
        let offset = self.int32_literal(offset);
        let sum = self.int32_op("Addition", counter, offset);
        Ok(Some(self.int32_temporary_number(sum)))
    }

    /// `array.length - k` for an indexable array and a literal `k`: an Int32 subtraction viewed as
    /// a Double that remembers its Int32 cell, so an Int32 counter compares against it directly.
    /// The range proof keeps the difference within Int32 (it is at least -k).
    pub(super) fn int32_length_offset(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<ScalarValue>> {
        if operator != BinaryOperator::Subtraction || !self.optimize_number_inputs {
            return Ok(None);
        }
        let (Some(array), Some(offset)) = (length_minus_offset(left, right), offset_literal(right))
        else {
            return Ok(None);
        };
        let ExprKind::Local(id) = array.kind else {
            return Ok(None);
        };
        if !self
            .lookup(id)
            .is_ok_and(|place| numeric_storage::indexable_array(place.value.ty))
        {
            return Ok(None);
        }
        let length = self.expression(left)?.plain()?;
        let Some(source) = self.int32_source(length) else {
            return Ok(None);
        };
        let offset = self.int32_literal(offset);
        let difference = self.int32_op("Subtraction", integer::Int32Value(source.slot), offset);
        Ok(Some(self.int32_temporary_number(difference)))
    }

    /// `x + y OP c` over Int32 operands whose sum can leave Int32, as `y OP c - x` (or `x OP c - y`,
    /// mirrored when the sum is the right operand) in Int32. Over the integers the two sides
    /// compare alike, and the range proof shows the subtraction cannot leave Int32, so no Double
    /// sum or conversion is needed. The operand chosen to subtract is the first one for which
    /// `c - operand` fits.
    pub(super) fn int32_sum_comparison(
        &mut self,
        expression: &Expr,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<Value>> {
        use BinaryOperator as Op;
        if !self.optimize_number_inputs
            || !matches!(
                operator,
                Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan
            )
            || self.facts.integer_ranges.comparison(expression).is_some()
        {
            return Ok(None);
        }
        fn addends(expr: &Expr) -> Option<(&Expr, &Expr)> {
            match &expr.kind {
                ExprKind::Binary {
                    operator: BinaryOperator::Addition,
                    left,
                    right,
                } => Some((left, right)),
                _ => None,
            }
        }
        let (sum, sum_on_left, ((x, y), c)) = match (addends(left), addends(right)) {
            (Some(pair), _) => (left, true, (pair, right)),
            (None, Some(pair)) => (right, false, (pair, left)),
            (None, None) => return Ok(None),
        };
        let int32 = |emitter: &Self, expr: &Expr| {
            emitter
                .facts
                .integer_ranges
                .get(expr.id)
                .filter(|range| range.fits_int32())
        };
        let (Some(xr), Some(yr), Some(cr)) = (int32(self, x), int32(self, y), int32(self, c))
        else {
            return Ok(None);
        };
        if int32(self, sum).is_some() {
            return Ok(None);
        }
        let difference_fits = |minuend: integer_range::Range, subtrahend: integer_range::Range| {
            i32::try_from(minuend.min - subtrahend.max).is_ok()
                && i32::try_from(minuend.max - subtrahend.min).is_ok()
        };
        let subtract_x = if difference_fits(cr, xr) {
            true
        } else if difference_fits(cr, yr) {
            false
        } else {
            return Ok(None);
        };
        let demanded = |emitter: &mut Self, expr: &Expr| -> Result<Value> {
            let number_as = if emitter.int32_exact(expr) {
                NumberAs::Int32
            } else {
                NumberAs::Natural
            };
            emitter.expression_as(expr, false, number_as)
        };
        let (xv, yv, cv);
        if sum_on_left {
            xv = demanded(self, x)?;
            yv = demanded(self, y)?;
            cv = demanded(self, c)?;
        } else {
            cv = demanded(self, c)?;
            xv = demanded(self, x)?;
            yv = demanded(self, y)?;
        }
        let numbers = ValueType::plain(ScalarKind::Number);
        let views = if [xv, yv, cv].iter().all(|value| value.ty == numbers) {
            match (
                self.int32_exact_view(xv)?,
                self.int32_exact_view(yv)?,
                self.int32_exact_view(cv)?,
            ) {
                (Some(x), Some(y), Some(c)) => Some((x, y, c)),
                _ => None,
            }
        } else {
            None
        };
        let Some((x, y, c)) = views else {
            let total = self.value_binary(Op::Addition, xv, yv)?;
            let (a, b) = if sum_on_left {
                (total.into(), cv)
            } else {
                (cv, total.into())
            };
            return Ok(Some(self.value_binary(operator, a, b)?.into()));
        };
        let (kept, subtracted) = if subtract_x { (y, x) } else { (x, y) };
        let difference = self.udon_int_binary(Op::Subtraction, c, subtracted)?;
        let result = if sum_on_left {
            self.udon_int_binary(operator, kept, difference)?
        } else {
            self.udon_int_binary(operator, difference, kept)?
        };
        Ok(Some(result.into()))
    }

    pub(super) fn int32_counter_read(&mut self, binding: BindingId) -> Result<ScalarValue> {
        let slot = self.lookup(binding)?.value.slot();
        let value = self.read_integer_cell(slot, "SystemInt32");
        let number = self.int32_number(integer::Int32Value(value));
        self.slots.views.record_int32(number.slot, value);
        Ok(number)
    }
}
