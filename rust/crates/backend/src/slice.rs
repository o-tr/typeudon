use super::*;
use crate::fold::Const;
use typeudon_externs::KnownExtern;

#[derive(Clone, Copy)]
pub(super) enum IndexMode {
    Relative,
    /// Count from the end as usual, but stop below zero and start no higher than the last item.
    RelativeLast,
    Clamped,
}

/// What the range analysis decided of one call's range bounds (`integer_ranges::clamps`); the
/// default decides nothing.
#[derive(Default)]
pub(super) struct Decided {
    /// By argument position, whether the bound lies between zero and the length.
    pub(super) inside: Vec<bool>,
    /// Whether the range needs no test: it ends at or after its start, and fits its target.
    pub(super) ordered: bool,
}

impl Decided {
    pub(super) fn inside(&self, index: usize) -> bool {
        self.inside.get(index).copied().unwrap_or(false)
    }
    /// The same facts for the arguments after the first `count`.
    pub(super) fn after(&self, count: usize) -> Self {
        Self {
            inside: self.inside.iter().skip(count).copied().collect(),
            ordered: self.ordered,
        }
    }
}

impl Emitter<'_> {
    /// Whether every given bound is a non-negative Int32, by its own range or by being inside.
    pub(super) fn bounds_proven(&self, values: &[Value], decided: &Decided) -> bool {
        values.iter().enumerate().all(|(index, value)| {
            self.index_proven(Some(*value))
                || decided.inside(index) && value.ty == ValueType::plain(ScalarKind::Number)
        })
    }
    /// The position one constant argument names: ToIntegerOrInfinity of it, saturated to Int32.
    /// Saturating changes no range, since no length is outside Int32.
    pub(super) fn constant_position(&self, value: Value) -> Option<i32> {
        if value.ty != ValueType::plain(ScalarKind::Number) {
            return None;
        }
        match self.slot_constant(value.slot())? {
            Const::F64(number) => Some(typeudon_hir::constant::integer_or_infinity(number) as i32),
            _ => None,
        }
    }
    pub(super) fn slice_bounds(
        &mut self,
        length: ScalarValue,
        values: &[Value],
        decided: &Decided,
    ) -> Result<(integer::Int32Value, integer::Int32Value)> {
        search_contract::require_slice_argument_count(values.len())?;
        // Why apart from `bounds_proven`: a constant may be negative, which only `clamped_endpoint`
        // reads; the other users of that test take a proven bound as non-negative.
        let settled = values.iter().enumerate().all(|(index, value)| {
            self.constant_position(*value).is_some()
                || self.index_proven(Some(*value))
                || decided.inside(index) && value.ty == ValueType::plain(ScalarKind::Number)
        });
        if settled {
            let length = self.bounded_int32(length);
            return self.nonnegative_slice_bounds(length, values, decided);
        }
        let zero = self.number_literal(0.0);
        let start =
            self.index_endpoint(values.first().copied(), zero, length, IndexMode::Relative)?;
        let end =
            self.index_endpoint(values.get(1).copied(), length, length, IndexMode::Relative)?;
        let count = self.slice_number_op(BinaryOperator::Subtraction, end, start)?;
        let negative = self.slice_number_op(BinaryOperator::LessThan, count, zero)?;
        let nonnegative = self.label();
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(nonnegative));
        self.copy(zero.slot, count.slot);
        self.mark(&nonnegative);
        Ok((self.bounded_int32(start), self.bounded_int32(count)))
    }
    /// Whether an optional relative index is omitted or an operand proven a non-negative Int32.
    pub(super) fn index_proven(&self, value: Option<Value>) -> bool {
        value.is_none_or(|value| {
            value.ty == ValueType::UNDEFINED
                || (value.ty == ValueType::plain(ScalarKind::Number)
                    && self.proof.index_operands.contains(&value.slot()))
        })
    }
    /// `slice_bounds`' clamp of one index that is a constant or that `bounds_proven` accepts: it
    /// stays in Int32, and an operand `inside` the array needs no clamp.
    pub(super) fn clamped_endpoint(
        &mut self,
        value: Option<Value>,
        default: integer::Int32Value,
        length: integer::Int32Value,
        inside: bool,
    ) -> Result<integer::Int32Value> {
        let Some(value) = value.filter(|value| value.ty != ValueType::UNDEFINED) else {
            return Ok(default);
        };
        let input = match self.constant_position(value) {
            Some(0) => return Ok(self.int32_literal(0)),
            Some(position) if position < 0 => return self.endpoint_from_end(position, length),
            Some(position) => self.int32_constant(position),
            None => self.bounded_int32(value.plain()?),
        };
        if inside {
            return Ok(input);
        }
        self.cap_int32(input, length)
    }

    pub(super) fn cap_int32(
        &mut self,
        input: integer::Int32Value,
        limit: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        let int32 = |value: integer::Int32Value| ScalarValue {
            slot: value.0,
            kind: ScalarKind::UdonInt,
        };
        let result = self.int32_temporary();
        self.copy(input.0, result.0);
        let within = self.label();
        let above = self.scalar_binary(BinaryOperator::GreaterThan, int32(result), int32(limit))?;
        self.push(above.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(within));
        self.copy(limit.0, result.0);
        self.mark(&within);
        Ok(result)
    }
    /// The endpoint a negative constant names: `length + position`, and 0 where that is negative.
    /// The sum stays in Int32 because a length is not negative.
    fn endpoint_from_end(
        &mut self,
        position: i32,
        length: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        let int32 = |value: integer::Int32Value| ScalarValue {
            slot: value.0,
            kind: ScalarKind::UdonInt,
        };
        let offset = self.int32_constant(position);
        let zero = self.int32_literal(0);
        let sum = self.scalar_binary(BinaryOperator::Addition, int32(length), int32(offset))?;
        let result = self.int32_temporary();
        self.copy(sum.slot, result.0);
        let within = self.label();
        let below = self.scalar_binary(BinaryOperator::LessThan, int32(result), int32(zero))?;
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(within));
        self.copy(zero.0, result.0);
        self.mark(&within);
        Ok(result)
    }
    pub(super) fn index_endpoint(
        &mut self,
        value: Option<Value>,
        default: ScalarValue,
        length: ScalarValue,
        mode: IndexMode,
    ) -> Result<ScalarValue> {
        self.index_endpoint_with_length(value, default, |_| length, mode)
    }

    /// A statically omitted or undefined endpoint uses its supplied default without
    /// reading the bound. The argument has already been evaluated by the caller.
    pub(super) fn index_endpoint_with_length(
        &mut self,
        value: Option<Value>,
        default: ScalarValue,
        length: impl FnOnce(&mut Self) -> ScalarValue,
        mode: IndexMode,
    ) -> Result<ScalarValue> {
        let Some(value) = value else {
            return Ok(default);
        };
        if value.ty == ValueType::UNDEFINED {
            return Ok(default);
        }
        ensure!(
            value.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number)) && !value.ty.null,
            "index arguments require actual numbers or undefined"
        );
        let length = length(self);
        if !value.ty.undefined {
            return self.slice_index(value.plain()?, length, mode);
        }
        let result = self.temporary(ScalarKind::Number);
        self.copy(default.slot, result.slot);
        let end = self.label();
        let present = self.is_present(value);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let index = self.slice_index(value.present().plain()?, length, mode)?;
        self.copy(index.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }
    fn slice_number_op(
        &mut self,
        operator: BinaryOperator,
        left: ScalarValue,
        right: ScalarValue,
    ) -> Result<ScalarValue> {
        let (signature, kind) = binary_signature(operator, left.kind, right.kind)?;
        Ok(self.extern_value(&signature, &[left, right], kind))
    }

    /// ToIntegerOrInfinity of a Number operand, the one place a position argument is made an
    /// integer. It gives `+0`, never `-0`, so a caller may return the position as its result.
    pub(super) fn integer_or_infinity(&mut self, input: ScalarValue) -> Result<ScalarValue> {
        if let Some(Const::F64(number)) = self.slot_constant(input.slot) {
            return Ok(self.number_literal(typeudon_hir::constant::integer_or_infinity(number)));
        }
        let zero = self.number_literal(0.0);
        let index_operand = self.proof.index_operands.contains(&input.slot);
        let safe_integer = self.proof.safe_integer_numbers.contains(&input.slot);
        let result = self.temporary(ScalarKind::Number);
        // A proven integer is neither NaN nor fractional, though it may be `-0`.
        if index_operand || safe_integer {
            let sum = self.slice_number_op(BinaryOperator::Addition, input, zero)?;
            self.copy(sum.slot, result.slot);
        } else {
            self.copy(zero.slot, result.slot);
            let done = self.label();
            let not_nan = self.slice_number_op(BinaryOperator::StrictEquality, input, input)?;
            self.push(not_nan.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
            let truncated = self.extern_value(
                KnownExtern::Truncate.signature(),
                &[input],
                ScalarKind::Number,
            );
            let sum = self.slice_number_op(BinaryOperator::Addition, truncated, zero)?;
            self.copy(sum.slot, result.slot);
            self.mark(&done);
        }
        if index_operand {
            self.proof.index_operands.insert(result.slot);
        }
        if safe_integer {
            self.proof.safe_integer_numbers.insert(result.slot);
        }
        Ok(result)
    }

    /// The position a relative argument names in `length` items, counted from the end when it is
    /// negative. It is not clamped: it may lie outside the items on either side.
    pub(super) fn relative_position(
        &mut self,
        input: ScalarValue,
        length: ScalarValue,
    ) -> Result<ScalarValue> {
        let non_negative = self.proof.index_operands.contains(&input.slot);
        let integer = self.integer_or_infinity(input)?;
        if non_negative {
            return Ok(integer);
        }
        let zero = self.number_literal(0.0);
        let result = self.temporary(ScalarKind::Number);
        self.copy(integer.slot, result.slot);
        let nonnegative = self.label();
        let negative = self.slice_number_op(BinaryOperator::LessThan, integer, zero)?;
        self.push(negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(nonnegative));
        let relative = self.slice_number_op(BinaryOperator::Addition, length, integer)?;
        self.copy(relative.slot, result.slot);
        self.mark(&nonnegative);
        Ok(result)
    }

    /// Clamp to `0..=length`, or `-1..length` for a backward element search.
    pub(super) fn slice_index(
        &mut self,
        input: ScalarValue,
        length: ScalarValue,
        mode: IndexMode,
    ) -> Result<ScalarValue> {
        let non_negative = self.proof.index_operands.contains(&input.slot);
        let position = match mode {
            IndexMode::Relative | IndexMode::RelativeLast => {
                self.relative_position(input, length)?
            }
            IndexMode::Clamped => self.integer_or_infinity(input)?,
        };
        let (lower, upper_bound) = if matches!(mode, IndexMode::RelativeLast) {
            let one = self.number_literal(1.0);
            let last = self.slice_number_op(BinaryOperator::Subtraction, length, one)?;
            (self.number_literal(-1.0), last)
        } else {
            (self.number_literal(0.0), length)
        };
        let result = self.temporary(ScalarKind::Number);
        self.copy(position.slot, result.slot);
        let done = self.label();
        if !non_negative {
            let upper = self.label();
            let below = self.slice_number_op(BinaryOperator::LessThan, result, lower)?;
            self.push(below.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(upper));
            self.copy(lower.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&upper);
        }
        let above = self.slice_number_op(BinaryOperator::GreaterThan, result, upper_bound)?;
        self.push(above.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        self.copy(upper_bound.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }
}
