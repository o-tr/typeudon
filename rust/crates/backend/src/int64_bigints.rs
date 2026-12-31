//! The bigint locals and parameters `analysis::numeric_storage` plans as Int64 cells live in
//! them, and their text is built where a decimal string is required.
//! Why not decimal text throughout: an addition of two decimal strings costs hundreds of
//! instructions, and the cell adds in one.
use super::*;
use analysis::numeric_storage::{bit_operator, costly_operation};
use typeudon_externs::KnownExtern;

/// The largest magnitude `integer_range::Range` can hold, which is far inside Int64.
use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SMALL;

impl Emitter<'_> {
    /// The range analysis proves the bigint expression a value of a known range.
    pub(super) fn int64_result(&self, expr: &Expr) -> bool {
        self.facts.integer_ranges.raw(expr.id).is_some_and(|range| {
            range.kind == integer_range::IntegerKind::BigInt
                && range.min >= -SMALL
                && range.max <= SMALL
        })
    }

    /// An operand of a bit operation: an Int64 operand, or a bigint local that is held as text
    /// and that the analysis keeps a safe integer, parsed once where it is read. Why only here:
    /// the text helper of a bit operation costs far more than the parse, where an addition of two
    /// texts is cheap enough that a parse for each operand is not a clear gain.
    pub(super) fn int64_bit_operand(&self, expr: &Expr, held: &dyn Fn(BindingId) -> bool) -> bool {
        self.int64_operand(expr, held)
            || matches!(expr.kind, ExprKind::Local(_)) && self.int64_result(expr)
    }

    /// Whether the analysis keeps a shift count inside `[0, 63]`, which Int64 shifts take as given.
    pub(super) fn int64_count(&self, count: &Expr) -> bool {
        self.facts
            .integer_ranges
            .raw(count.id)
            .is_some_and(|range| {
                range.kind == integer_range::IntegerKind::BigInt
                    && range.min >= 0
                    && range.max <= 63
            })
    }

    /// Whether `left op right` of bigints runs in Int64 once its result is proven inside the
    /// range: the one definition of the operators that do, and of what each asks of its operands.
    ///
    /// Why a proven result and a proven count: ECMAScript bigint bit operations are those of an
    /// infinite two's complement integer, which Int64 reproduces for a result inside its range,
    /// and a shift by a negative count goes the other way where Int64 masks the count. Division
    /// and remainder truncate toward zero as ECMAScript does, but a zero divisor must stay on
    /// the text path, which throws.
    fn int64_operands(
        &self,
        id: ExprId,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        held: &dyn Fn(BindingId) -> bool,
    ) -> bool {
        use BinaryOperator as Op;
        match operator {
            Op::Addition | Op::Subtraction | Op::Multiplication => {
                self.int64_operand(left, held) && self.int64_operand(right, held)
            }
            _ => {
                let proven = match operator {
                    // The proof the text path asks of a divisor, so that the same programs compile
                    // whether the optimizer computes a division in Int64 or not.
                    Op::Division | Op::Remainder => {
                        self.facts.exceptions.bigint_check(Some(id), operator)
                            == exception_flow::BigintCheck::Proved
                    }
                    Op::ShiftLeft | Op::ShiftRight => self.int64_count(right),
                    _ => bit_operator(operator),
                };
                proven && self.int64_bit_operand(left, held) && self.int64_bit_operand(right, held)
            }
        }
    }

    /// `left op right` of two Int64 values, where a shift takes its count as an Int32.
    fn int64_binary(
        &mut self,
        operator: BinaryOperator,
        left_expr: &Expr,
        right_expr: &Expr,
    ) -> Result<ScalarValue> {
        let left = self.int64_value(left_expr)?;
        let left = self.int64_kept(left, right_expr);
        if operator == BinaryOperator::Remainder {
            return self.int64_remainder(left_expr, left, right_expr);
        }
        if !matches!(
            operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) {
            let right = self.int64_value(right_expr)?;
            return self.scalar_binary(operator, left, right);
        }
        let count = self.int64_shift_count(right_expr)?;
        let method = if operator == BinaryOperator::ShiftLeft {
            "LeftShift"
        } else {
            "RightShift"
        };
        let result = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(
            &ids::operator(method, "Int64", "Int32", "Int64"),
            &[left.slot, count],
            result.slot,
        );
        Ok(result)
    }

    /// `value`, an operand already evaluated, unchanged by evaluating `later`: it may be the cell
    /// of a local that `later` writes.
    pub(super) fn int64_kept(&mut self, value: ScalarValue, later: &Expr) -> ScalarValue {
        if analysis::effects::reads_only(later) {
            return value;
        }
        let kept = self.temporary(value.kind);
        self.copy(value.slot, kept.slot);
        kept
    }

    /// Udon exposes no Int64 remainder. Of a dividend that is not negative, by a power of two,
    /// it is the low bits; else it is `left - left / right * right`, as the quotient truncates
    /// toward zero.
    fn int64_remainder(
        &mut self,
        left_expr: &Expr,
        left: ScalarValue,
        right_expr: &Expr,
    ) -> Result<ScalarValue> {
        let ranges = &self.facts.integer_ranges;
        let mask = ranges
            .raw(right_expr.id)
            // Why pure: the mask does not evaluate the divisor, whose range may be one value
            // while it still calls something.
            .filter(|divisor| {
                analysis::effects::reads_only(right_expr)
                    && divisor.min == divisor.max
                    && divisor.min > 0
                    && divisor.min.count_ones() == 1
                    && ranges.raw(left_expr.id).is_some_and(|range| range.min >= 0)
            })
            .map(|divisor| divisor.min - 1);
        if let Some(mask) = mask {
            let mask = self.wide_literal(ScalarKind::UdonLong, crate::fold::Const::I64(mask));
            return self.scalar_binary(BinaryOperator::BitwiseAnd, left, mask);
        }
        let right = self.int64_value(right_expr)?;
        let quotient = self.scalar_binary(BinaryOperator::Division, left, right)?;
        let product = self.scalar_binary(BinaryOperator::Multiplication, quotient, right)?;
        self.scalar_binary(BinaryOperator::Subtraction, left, product)
    }

    /// The Int32 shift count of a bigint operand the analysis keeps inside `[0, 63]`.
    pub(super) fn int64_shift_count(&mut self, count: &Expr) -> Result<SlotId> {
        Ok(match &count.kind {
            ExprKind::Literal(Literal::BigInt(text)) => {
                self.int32_literal(text.as_str().parse()?).0
            }
            _ => {
                let long = self.int64_value(count)?;
                let result = self.int32_temporary();
                self.abi_extern(
                    KnownExtern::ConvertToInt32Int64.signature(),
                    &[long.slot],
                    result.0,
                );
                result.0
            }
        })
    }

    /// Whether `expr` is computed in Int64 without leaving the proven range: a held local, a
    /// small literal, `BigInt(number)` of a Number the analysis proves integral and safe, or a sum
    /// or difference of such operands whose own range is proven.
    pub(super) fn int64_operand(&self, expr: &Expr, held: &dyn Fn(BindingId) -> bool) -> bool {
        match &expr.kind {
            ExprKind::Local(id) => {
                held(*id)
                    || self.int64_bigints.contains(id)
                    || self.int64_shadows.contains_key(id)
                    || self.int64_result(expr)
            }
            ExprKind::Literal(Literal::BigInt(text)) => text
                .as_str()
                .parse::<i64>()
                .is_ok_and(|n| n.unsigned_abs() <= SMALL as u64),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::BigInt(BigIntRepresentation::DecimalString)),
                receiver: None,
                arguments,
            } => {
                matches!(arguments.as_slice(), [argument]
                if analysis::effects::reads_only(argument)
                    && (self.facts.integer_ranges.get(argument.id).is_some()
                        || matches!(
                            &argument.kind,
                            ExprKind::Local(id)
                                if self.int32_counters.contains(id)
                                    || self.uint32_locals.contains(id)
                        )))
                    && (self.int64_result(expr)
                        || matches!(arguments.as_slice(), [argument]
                        if self.facts.integer_ranges.get(argument.id).is_some_and(|range| {
                            range.min >= -SMALL && range.max <= SMALL
                        })))
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                self.int64_result(expr)
                    && self.int64_operands(expr.id, *operator, left, right, held)
            }
            ExprKind::Unary {
                operator: UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot,
                argument,
            } => self.int64_result(expr) && self.int64_operand(argument, held),
            ExprKind::Get { target, .. } => {
                self.int64_field_target(target) && self.int64_result(expr)
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.int64_result(expr)
                    && self.int64_operand(yes, held)
                    && self.int64_operand(no, held)
            }
            // An element is read as text and its cell reused, so the fallback is an operand too.
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                right,
                ..
            } if self.int64_element(expr) => {
                self.int64_result(expr) && self.int64_operand(right, held)
            }
            // The text a project function returns, parsed once; the range proves the parse exact.
            // Why a plain bigint return only: a nullable one can answer `undefined`, which the
            // range does not cover and which has no text to parse.
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                self.program.functions[function].return_kind
                    == ReturnKind::Value(ValueType::plain(ScalarKind::BigInt))
                    && self.int64_result(expr)
            }
            _ => false,
        }
    }

    /// The Int64 cell that holds the number whose decimal text is in `text`: the cell the text was
    /// built from when it was just built, else a parse. The analysis shows the text a safe
    /// integer, so the parse cannot fail.
    pub(super) fn int64_cell_of_text(&mut self, text: SlotId) -> SlotId {
        if let Some((built, cell)) = self.mode.int64_loaded
            && built == text
        {
            return cell;
        }
        let cell = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(KnownExtern::Int64Parse.signature(), &[text], cell.slot);
        cell.slot
    }

    /// Whether `expr` reads an element of an array held as an Int64 backing, through `??`.
    fn int64_element(&self, expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Logical { operator: LogicalOperator::Coalesce, left, .. }
            if matches!(&left.kind, ExprKind::Index(typeudon_hir::IndexRead { array, .. })
                if self.facts.int64_array_operands.contains(&array.id)))
    }

    /// Whether a bigint local or parameter is held in an Int64 cell in the code being lowered.
    fn int64_carriers(&self) -> bool {
        !self.facts.int64_array_operands.is_empty()
            || !self.int64_bigints.is_empty()
            || !self.int64_shadows.is_empty()
            || (self.facts.storage.has_int64_fields() && self.storage.readiness.is_none())
    }

    /// Whether `target` names a field held in an Int64 cell that is read or written on an object
    /// the constructor has finished. Why not inside a constructor: its fields may still be absent.
    fn int64_field_target(&self, target: &FieldTarget) -> bool {
        matches!(target, FieldTarget::Object { shape, field }
            if self.optimize_number_inputs
                && self.storage.readiness.is_none()
                && self.facts.storage.int64_field(*shape, *field))
    }

    /// Whether `expr` reads a carrier of Int64 cells, so that computing it in Int64 replaces text
    /// arithmetic on a value that is held in a cell anyway.
    fn int64_mentions_carrier(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Local(id) => {
                self.int64_bigints.contains(id) || self.int64_shadows.contains_key(id)
            }
            ExprKind::Get { target, .. } => self.int64_field_target(target),
            ExprKind::Logical { .. } => self.int64_element(expr),
            ExprKind::Binary { left, right, .. } => {
                self.int64_mentions_carrier(left) || self.int64_mentions_carrier(right)
            }
            ExprKind::Unary { argument, .. } => self.int64_mentions_carrier(argument),
            _ => false,
        }
    }

    /// The Int32-style shadow of a bigint parameter: `Int64.Parse` of its text once at entry, so
    /// that each use as an operand is computed in Int64. The analysis shows every argument a safe
    /// integer, so the parse cannot fail; a parameter nothing writes keeps the text in step.
    pub(super) fn int64_parameter_shadow(
        &mut self,
        binding: BindingId,
        value: Value,
    ) -> Result<()> {
        if !self.optimize_number_inputs
            || !self.facts.storage.int64_entry(binding)
            || self.facts.assigned_locals.contains(&binding)
            || self.int64_shadows.contains_key(&binding)
            || value.ty != ValueType::plain(ScalarKind::BigInt)
        {
            return Ok(());
        }
        let text = value.plain()?;
        self.census("int64_parameters", "parameter", "Int64");
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonLong));
        self.abi_extern(
            KnownExtern::Int64Parse.signature(),
            &[text.slot],
            cell.slot(),
        );
        self.slots.declared_local_slots.extend(cell.payload);
        self.int64_shadows.insert(binding, cell.slot());
        Ok(())
    }

    /// `left + right`, `left - right` and `left * right` of bigints the analysis keeps safe
    /// integers, computed in Int64 where an operand is held in a cell, with one text built from
    /// the result instead of a digit-wise operation on text.
    pub(super) fn int64_arithmetic(&mut self, expr: &Expr) -> Result<Option<ScalarValue>> {
        if !self.optimize_number_inputs
            || !matches!(expr.kind, ExprKind::Binary { .. } | ExprKind::Unary { .. })
            || !(costly_operation(expr)
                || self.int64_carriers() && self.int64_mentions_carrier(expr))
            || !self.int64_operand(expr, &|_| false)
        {
            return Ok(None);
        }
        let result = self.int64_value(expr)?;
        let text = self.scalar_to_text(result)?;
        self.mode.int64_loaded = Some((text.slot, result.slot));
        Ok(Some(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        }))
    }

    pub(super) fn int64_local_plan(&self, declaration: &Declaration) -> bool {
        self.optimize_number_inputs && self.facts.storage.int64_local(declaration.binding.id)
    }

    pub(super) fn int64_local_declare(&mut self, declaration: &Declaration) -> Result<()> {
        self.census("int64_local_plan", "local", "Int64");
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonLong));
        let start = self.int64_value(&declaration.initializer)?;
        self.copy(start.slot, cell.slot());
        self.slots.declared_local_slots.extend(cell.payload);
        let scope = self.control.reserving_scope(declaration.binding.id);
        ensure!(
            scope.contains_key(&declaration.binding.id),
            "declaration requires reserved lexical binding"
        );
        scope.insert(
            declaration.binding.id,
            Some(StoragePlace {
                value: cell,
                mutable: true,
                stable_reference: false,
                known_number: None,
            }),
        );
        self.int64_bigints.insert(declaration.binding.id);
        Ok(())
    }

    /// A bigint that `int64_operand` accepts, or that the analysis keeps a safe integer, as an
    /// Int64. The second is computed as it is anywhere else and its text parsed.
    pub(super) fn int64_value(&mut self, expr: &Expr) -> Result<ScalarValue> {
        if !self.int64_operand(expr, &|_| false) {
            let value = self.expression(expr)?.present().plain()?;
            return Ok(match value.kind {
                ScalarKind::UdonLong => value,
                _ => ScalarValue {
                    slot: self.int64_cell_of_text(value.slot),
                    kind: ScalarKind::UdonLong,
                },
            });
        }
        match &expr.kind {
            ExprKind::Local(id) if self.int64_bigints.contains(id) => {
                let slot = self.lookup(*id)?.value.slot();
                Ok(ScalarValue {
                    slot: self.read_integer_cell(slot, "SystemInt64"),
                    kind: ScalarKind::UdonLong,
                })
            }
            ExprKind::Local(id) if self.int64_shadows.contains_key(id) => Ok(ScalarValue {
                slot: self.int64_shadows[id],
                kind: ScalarKind::UdonLong,
            }),
            // A local the analysis keeps a safe integer, which `int64_bit_operand` admitted.
            ExprKind::Local(_) => {
                let text = self.expression(expr)?.plain()?;
                Ok(ScalarValue {
                    slot: self.int64_cell_of_text(text.slot),
                    kind: ScalarKind::UdonLong,
                })
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                let receiver = receiver
                    .as_deref()
                    .map(|receiver| self.expression(receiver))
                    .transpose()?;
                let place = self.projected_object_place(receiver, *shape, *field, false)?;
                self.load_object_int64(place)
            }
            ExprKind::Logical { .. } => {
                let text = self.expression(expr)?.plain()?;
                Ok(ScalarValue {
                    slot: self.int64_cell_of_text(text.slot),
                    kind: ScalarKind::UdonLong,
                })
            }
            ExprKind::Literal(Literal::BigInt(text)) => {
                let number: i64 = text.as_str().parse()?;
                Ok(self.wide_literal(ScalarKind::UdonLong, crate::fold::Const::I64(number)))
            }
            ExprKind::Conditional { test, yes, no } => {
                let yes_label = self.label();
                let no_label = self.label();
                let end = self.label();
                self.condition(test, &yes_label, &no_label)?;
                self.mark(&yes_label);
                let yes = self.int64_value(yes)?;
                let result = self.temporary(ScalarKind::UdonLong);
                self.copy(yes.slot, result.slot);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&no_label);
                let no = self.int64_value(no)?;
                self.copy(no.slot, result.slot);
                self.mark(&end);
                Ok(result)
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => {
                let text = self.expression(expr)?.plain()?;
                let result = self.temporary(ScalarKind::UdonLong);
                self.abi_extern(
                    KnownExtern::Int64Parse.signature(),
                    &[text.slot],
                    result.slot,
                );
                Ok(result)
            }
            ExprKind::Call { arguments, .. } => {
                let number = self.expression(&arguments[0])?.plain()?;
                let result = self.temporary(ScalarKind::UdonLong);
                let Some(signature) =
                    numeric_contract::bigint_int64_operand_signature(number.kind)?
                else {
                    return Ok(number);
                };
                self.abi_extern(signature, &[number.slot], result.slot);
                Ok(result)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.int64_binary(*operator, left, right),
            // `-x` is `0 - x`, and `~x` is `-1 - x`.
            ExprKind::Unary { operator, argument } => {
                let from = i64::from(*operator == UnaryOperator::UnaryNegation) - 1;
                let from = self.wide_literal(ScalarKind::UdonLong, crate::fold::Const::I64(from));
                let value = self.int64_value(argument)?;
                self.scalar_binary(BinaryOperator::Subtraction, from, value)
            }
            _ => bail!("not an Int64 operand"),
        }
    }

    /// `local = value` on an Int64 local.
    pub(super) fn int64_local_store(&mut self, binding: BindingId, value: &Expr) -> Result<()> {
        let slot = self.lookup(binding)?.value.slot();
        let value = self.int64_value(value)?;
        self.copy(value.slot, slot);
        Ok(())
    }

    /// The decimal text of an Int64 local.
    pub(super) fn int64_local_read(&mut self, binding: BindingId) -> Result<ScalarValue> {
        let cell = ScalarValue {
            slot: self.lookup(binding)?.value.slot(),
            kind: ScalarKind::UdonLong,
        };
        let text = self.scalar_to_text(cell)?;
        Ok(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        })
    }

    pub(super) fn int64_local_assign(
        &mut self,
        binding: BindingId,
        value: &Expr,
    ) -> Result<ScalarValue> {
        self.int64_local_store(binding, value)?;
        self.int64_local_read(binding)
    }
}

impl Emitter<'_> {
    /// Whether an operand of a comparison is read from an Int64 cell instead of as decimal text.
    pub(super) fn int64_comparable(&self, operand: &Expr) -> bool {
        self.optimize_number_inputs
            && self.int64_carriers()
            && self.int64_operand(operand, &|_| false)
    }

    /// An ordering of two operands that `int64_comparable` accepts, as Int64 comparison instead of
    /// the digit comparison of their decimal text. `equality.rs` compares them for equality.
    pub(super) fn int64_comparison(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<ScalarValue>> {
        use BinaryOperator as Op;
        if !matches!(
            operator,
            Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan
        ) || !self.int64_comparable(left)
            || !self.int64_comparable(right)
        {
            return Ok(None);
        }
        let value = self.int64_value(left)?;
        let left = self.int64_kept(value, right);
        let right = self.int64_value(right)?;
        Ok(Some(self.scalar_binary(operator, left, right)?))
    }

    /// `Number(value)` of an operand that `int64_operand` accepts.
    pub(super) fn int64_number(&mut self, expr: &Expr) -> Result<Option<ScalarValue>> {
        let ExprKind::Call {
            target: CallTarget::Host(HostCall::Number),
            receiver: None,
            arguments,
        } = &expr.kind
        else {
            return Ok(None);
        };
        let [argument] = arguments.as_slice() else {
            return Ok(None);
        };
        if !self.int64_carriers()
            || !(matches!(argument.kind, ExprKind::Local(_))
                || self.int64_mentions_carrier(argument))
            || !self.int64_operand(argument, &|_| false)
        {
            return Ok(None);
        }
        let long = self.int64_value(argument)?;
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleInt64.signature(),
            &[long.slot],
            result.slot,
        );
        Ok(Some(result))
    }

    /// `local++` and `local--` on an Int64 local, as the text of the old or the new value.
    pub(super) fn int64_local_step(
        &mut self,
        binding: BindingId,
        operator: &UpdateOperator,
        prefix: bool,
        wanted: bool,
    ) -> Result<Option<ScalarValue>> {
        let slot = self.lookup(binding)?.value.slot();
        let old = if wanted && !prefix {
            Some(self.int64_local_read(binding)?)
        } else {
            None
        };
        let one = self.wide_literal(ScalarKind::UdonLong, crate::fold::Const::I64(1));
        let method = if *operator == UpdateOperator::Increment {
            "Addition"
        } else {
            "Subtraction"
        };
        self.abi_extern(
            &ids::operator(method, "Int64", "Int64", "Int64"),
            &[slot, one.slot],
            slot,
        );
        match (wanted, old) {
            (false, _) => Ok(None),
            (true, Some(old)) => Ok(Some(old)),
            (true, None) => Ok(Some(self.int64_local_read(binding)?)),
        }
    }
}

impl Emitter<'_> {
    /// `object.field = value` where the field is held in an Int64 cell and `value` is an Int64
    /// operand whose result the analysis keeps a safe integer.
    pub(super) fn int64_field_assign(
        &mut self,
        expr: &Expr,
        wanted: bool,
    ) -> Result<Option<ScalarValue>> {
        let ExprKind::Assign {
            target:
                Place::Field {
                    target: field_target @ FieldTarget::Object { shape, field },
                    receiver,
                },
            operator: AssignmentOperator::Assign,
            value,
        } = &expr.kind
        else {
            return Ok(None);
        };
        if !self.int64_field_target(field_target)
            || !self.int64_result(expr)
            || !self.int64_operand(value, &|_| false)
        {
            return Ok(None);
        }
        let receiver = receiver
            .as_deref()
            .map(|receiver| self.expression(receiver))
            .transpose()?;
        let place = self.projected_object_place(receiver, *shape, *field, true)?;
        let result = self.int64_value(value)?;
        self.store_object_int64(place, result)?;
        if !wanted {
            return Ok(Some(result));
        }
        let text = self.scalar_to_text(result)?;
        Ok(Some(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        }))
    }

    /// `object.field++` and `--` where the field is held in an Int64 cell, as the text of the old
    /// or the new value when it is wanted.
    pub(super) fn int64_field_step(
        &mut self,
        expr: &Expr,
        wanted: bool,
    ) -> Result<Option<ScalarValue>> {
        let ExprKind::Update {
            target:
                Place::Field {
                    target: field_target @ FieldTarget::Object { shape, field },
                    receiver,
                },
            operator,
            prefix,
        } = &expr.kind
        else {
            return Ok(None);
        };
        if !self.int64_field_target(field_target) || !self.int64_result(expr) {
            return Ok(None);
        }
        let receiver = receiver
            .as_deref()
            .map(|receiver| self.expression(receiver))
            .transpose()?;
        let place = self.projected_object_place(receiver, *shape, *field, true)?;
        let old = self.load_object_int64(place)?;
        let one = self.wide_literal(ScalarKind::UdonLong, crate::fold::Const::I64(1));
        let method = if *operator == UpdateOperator::Increment {
            "Addition"
        } else {
            "Subtraction"
        };
        let new = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(
            &ids::operator(method, "Int64", "Int64", "Int64"),
            &[old.slot, one.slot],
            new.slot,
        );
        self.store_object_int64(place, new)?;
        if !wanted {
            return Ok(Some(new));
        }
        let text = self.scalar_to_text(if *prefix { new } else { old })?;
        Ok(Some(ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        }))
    }
}
