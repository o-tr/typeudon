use super::*;
use analysis::integer_ranges::UnsignedFill;
use analysis::numeric_demand::Demand;
use analysis::numeric_storage::Carrier;
use typeudon_externs::KnownExtern;

impl<'a> Emitter<'a> {
    fn int32_range(&self, expr: &Expr) -> Option<integer_range::Range> {
        self.facts
            .integer_ranges
            .get(expr.id)
            .filter(|range| range.fits_int32())
    }
    /// The range proof keeps the expression an exact Int32.
    pub(super) fn int32_fits(&self, expr: &Expr) -> bool {
        self.int32_range(expr).is_some()
    }
    /// An exact Int32 that Node cannot hold as `-0`, so an Int32 cell reproduces it.
    pub(super) fn int32_exact(&self, expr: &Expr) -> bool {
        self.int32_fits(expr) && self.never_negative_zero(expr)
    }
    /// Whether Node never produces `-0` for the expression, by the sign rules of
    /// `analysis::negative_zero` alone. Why no Int32 cell is assumed to hold such a binding: a
    /// cell the zero relaxation admitted holds `+0` where Node may hold `-0`, and asking the
    /// emitter's cell state changed none of the 2,362 gate programs.
    pub(super) fn never_negative_zero(&self, expr: &Expr) -> bool {
        self.facts
            .negative_zero
            .never_negative_zero(expr, &self.facts.integer_ranges)
    }

    /// The integer cell a `let` or `const` Number local is held in, if one can reproduce what its
    /// readers observe of it (`analysis::numeric_storage`): an Int32 cell for the exact Int32s, the
    /// clamping cell, the wrapping cell, in that order.
    pub(super) fn int32_local_plan(&self, declaration: &Declaration) -> Option<Carrier> {
        let carrier = self.int32_local_carrier(declaration);
        match carrier {
            Some(Carrier::Int32) => self.census("int32_local_plan", "local", "Int32"),
            Some(Carrier::Int32Clamped) => {
                self.census("int32_saturating_plan", "local", "Int32Clamped");
            }
            Some(_) => self.census("int32_wrapping_local", "local", "Int32Bits"),
            None if self.optimize_number_inputs
                && self.diagnostics.missed.enabled()
                && let Some(blame) = self.facts.storage.blame(declaration.binding.id) =>
            {
                self.diagnostics.missed.record(
                    "storage",
                    blame.origin,
                    blame.reason.clone(),
                    blame.because,
                );
            }
            None => {}
        }
        carrier
    }

    /// The carrier choice alone; `int32_local_plan` adds the census rows and missed-optimization
    /// records.
    fn int32_local_carrier(&self, declaration: &Declaration) -> Option<Carrier> {
        if !self.optimize_number_inputs {
            return None;
        }
        let legal = self.facts.storage.local(declaration.binding.id);
        // Why a priced-out Int32 cell falls to the wrapping cell and not to the clamping one: the
        // wrapping cell takes the same writes (a maybe -0 start included) and does its sums in
        // Int32, which the conversion prices count as Double reads; the clamping cell is never
        // legal together with the Int32 cell.
        let priced_out = legal.int32
            && if legal.int32_strict {
                declaration.binding.mutable
                    && self
                        .conversion_prices()
                        .double_saves_conversions(&legal.sites)
            } else {
                self.conversion_prices()
                    .int32_over_double(&legal.sites, !declaration.binding.mutable)
                    >= 0
            };
        if legal.int32 && !priced_out {
            Some(Carrier::Int32)
        } else if legal.clamped {
            Some(Carrier::Int32Clamped)
        } else if legal.bits {
            Some(Carrier::Int32Bits)
        } else {
            None
        }
    }

    pub(super) fn int32_local_declare(
        &mut self,
        declaration: &Declaration,
        carrier: Carrier,
    ) -> Result<()> {
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonInt));
        if !self
            .facts
            .storage
            .local(declaration.binding.id)
            .unobserved_entry
        {
            // The cell takes an Int32, so a conditional start merges its branches in Int32 as well,
            // instead of in a Double that is converted back.
            let number_as = if carrier != Carrier::Int32Bits
                && matches!(declaration.initializer.kind, ExprKind::Conditional { .. })
            {
                NumberAs::Int32
            } else {
                NumberAs::Natural
            };
            let value = self.expression_as(&declaration.initializer, false, number_as)?;
            // The element of an Int32 backing that was read behind a presence flag has its Int32 cell
            // written, and so no Double has to be converted back. Why `present` is sound: the plan
            // needs a range for the start, and a range is only ever given to an expression that is a
            // number there, never `undefined`, so the flag is set.
            let start = match self.mode.int32_element.take() {
                Some((payload, element)) if value.payload == Some(payload) => {
                    integer::Int32Value(element)
                }
                // The wrapping cell takes `ToInt32` of its start, which may be a Uint32.
                _ if carrier == Carrier::Int32Bits => {
                    let range = self.facts.integer_ranges.get(declaration.initializer.id);
                    self.range_int32(value.present().plain()?, range)?
                }
                _ => self.bounded_int32(value.present().plain()?),
            };
            self.copy(start.0, cell.slot());
        } else {
            ensure!(
                carrier == Carrier::Int32,
                "unobserved numeric entry must be an inert undefined initializer"
            );
        }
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
        self.int32_counters.insert(declaration.binding.id);
        if carrier == Carrier::Int32Clamped {
            self.int32_saturating.insert(declaration.binding.id);
        }
        Ok(())
    }

    /// `local = value`, `local += value`, `local -= value` and the compound bitwise forms on an Int32 local, as the Double view
    /// of the new value. The range proof checked by the plan keeps every result in Int32.
    pub(super) fn int32_local_assign(
        &mut self,
        binding: BindingId,
        operator: AssignmentOperator,
        value: &Expr,
        assignment: ExprId,
    ) -> Result<ScalarValue> {
        self.int32_local_store(binding, operator, value, assignment)?;
        self.int32_counter_read(binding)
    }

    /// Both shifts consume the low five count bits. For a negative input,
    /// MIN >> c has c + 1 leading ones. Shifting that word left once leaves
    /// exactly the c copied sign bits (zero when c is zero). XOR removes them.
    pub(super) fn int32_unsigned_shift(
        &mut self,
        x: integer::Int32Value,
        count: integer::Int32Value,
        fill: UnsignedFill,
    ) -> integer::Int32Value {
        let shifted = self.int32_op("RightShift", x, count);
        match fill {
            UnsignedFill::None => return shifted,
            UnsignedFill::Keep(bits) => {
                let mask = self.int32_constant(bits as i32);
                return self.int32_op("LogicalAnd", shifted, mask);
            }
            UnsignedFill::Negative => return self.clear_negative_fill(shifted, count),
            UnsignedFill::BySign => {}
        }
        let result = integer::Int32Value(self.integer_slot("SystemInt32", "0".into()));
        let zero = self.int32_constant(0);
        let non_negative = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[x.0, zero.0],
            non_negative.slot,
        );
        let negative = self.label();
        let end = self.label();
        self.push(non_negative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(negative));
        self.copy(shifted.0, result.0);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&negative);
        let masked = self.clear_negative_fill(shifted, count);
        self.copy(masked.0, result.0);
        self.mark(&end);
        result
    }

    fn clear_negative_fill(
        &mut self,
        shifted: integer::Int32Value,
        count: integer::Int32Value,
    ) -> integer::Int32Value {
        let sign = self.int32_constant(i32::MIN);
        let high = self.int32_op("RightShift", sign, count);
        let one = self.int32_constant(1);
        let fill = self.int32_op("LeftShift", high, one);
        self.int32_op("LogicalXor", shifted, fill)
    }

    /// The write of `int32_local_assign` without the Double view of the new value, for a statement
    /// whose value nobody reads: the view is an extern a later pass does not remove.
    pub(super) fn int32_local_store(
        &mut self,
        binding: BindingId,
        operator: AssignmentOperator,
        value: &Expr,
        assignment: ExprId,
    ) -> Result<()> {
        let slot = self.lookup(binding)?.value.slot();
        let value_range = self.facts.integer_ranges.get(value.id);
        let value_origin = value.origin;
        // A combining write consumes the operand in an integer operation. A plain
        // store can keep the range on its Double view until the destination copy.
        let binary = operator.to_binary_operator();
        let demand = if binary.is_some() && self.int32_exact(value) {
            NumberAs::Int32
        } else {
            NumberAs::Natural
        };
        let value = self.expression_as(value, false, demand)?;
        // Why not `plain` for a nullable value: the plain binary operator accepts the same operand
        // and reads an absent one as NaN, so the compound form has to as well.
        let value = if value.ty.nullable() {
            self.numeric_operand(value)?
        } else {
            value.plain()?
        };
        if self.optimize_number_inputs
            && let Some(binary) = binary
            && !matches!(
                binary,
                BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
            )
        {
            self.why_int32_conversion(binary, "right", value_origin, value.into(), value_range);
        }
        // Only a Number operand takes its range: another carrier (such as a BigInt) keeps the rejection `coerce_int32` makes of a mixed operand.
        let value_range = value_range.filter(|range| {
            value.kind == ScalarKind::Number
                && range.matches_type(ValueType::plain(ScalarKind::Number))
        });
        let method = match operator {
            AssignmentOperator::BitwiseAnd => Some("LogicalAnd"),
            AssignmentOperator::BitwiseOR => Some("LogicalOr"),
            AssignmentOperator::BitwiseXor => Some("LogicalXor"),
            AssignmentOperator::ShiftLeft => Some("LeftShift"),
            AssignmentOperator::ShiftRight | AssignmentOperator::ShiftRightZeroFill => {
                Some("RightShift")
            }
            _ => None,
        };
        // The right side of a bitwise operator is converted with `ToInt32`, which wraps; the
        // range proof that `bounded_int32` relies on is not required of it.
        if let Some(method) = method {
            // The right side goes through `range_int32` as the plain operator does, so a literal
            // operand needs no `ToInt32` extern and a literal shift count is masked at compile time.
            let shift = matches!(
                operator,
                AssignmentOperator::ShiftLeft
                    | AssignmentOperator::ShiftRight
                    | AssignmentOperator::ShiftRightZeroFill
            );
            let right = match value_range {
                Some(range) if shift && range.min == range.max => {
                    self.int32_literal((range.min & 31) as i32)
                }
                _ => self.range_int32(value, value_range)?,
            };
            let result = if operator == AssignmentOperator::ShiftRightZeroFill {
                // Numeric storage excludes RHS writes to this cell. The old word and
                // every bit of the stored result matter, even for a discarded statement.
                let fill = UnsignedFill::for_word(
                    self.facts.integer_ranges.previous(assignment),
                    analysis::integer_ranges::shift_count_range(value_range),
                    Demand::ALL_BITS,
                );
                self.int32_unsigned_shift(integer::Int32Value(slot), right, fill)
            } else {
                self.int32_op(method, integer::Int32Value(slot), right)
            };
            self.copy(result.0, slot);
            return Ok(());
        }
        let operand = match value_range {
            // Why modular: only the wrapping cell admits a value outside Int32.
            Some(range) if operator == AssignmentOperator::Assign => {
                self.range_int32(value, Some(range))?
            }
            _ => self.bounded_int32(value),
        };
        if operator == AssignmentOperator::Addition && self.int32_saturating.contains(&binding) {
            self.int32_saturating_add(slot, operand)?;
            return Ok(());
        }
        match operator {
            AssignmentOperator::Assign => self.copy(operand.0, slot),
            AssignmentOperator::Addition | AssignmentOperator::Subtraction => {
                let method = if operator == AssignmentOperator::Addition {
                    "Addition"
                } else {
                    "Subtraction"
                };
                // Why the range of the assignment: it is the new value of the local.
                let non_negative = operator == AssignmentOperator::Addition
                    && self
                        .facts
                        .integer_ranges
                        .get(assignment)
                        .is_some_and(|range| range.min >= 0 && range.max <= i64::from(i32::MAX));
                if non_negative {
                    self.abi_non_negative_sum(&[slot, operand.0], slot);
                } else {
                    self.abi_extern(
                        &ids::operator(method, "Int32", "Int32", "Int32"),
                        &[slot, operand.0],
                        slot,
                    );
                }
            }
            _ => bail!("an Int32 local is written only by =, += and -="),
        }
        Ok(())
    }

    /// `counter++` and `counter--` on an Int32 local: the step is an Int32 add (the range proof
    /// keeps it in range), and the result is the Double view of the old or the new value.
    pub(super) fn int32_local_write(
        &mut self,
        binding: BindingId,
        step: i32,
        prefix: bool,
    ) -> Result<ScalarValue> {
        let slot = self.lookup(binding)?.value.slot();
        let old = if prefix {
            None
        } else {
            Some(self.int32_counter_read(binding)?)
        };
        let step = self.literal(ScalarKind::UdonInt, step.to_string());
        self.abi_extern(KnownExtern::IntAdd.signature(), &[slot, step.slot], slot);
        match old {
            Some(old) => Ok(old),
            None => self.int32_counter_read(binding),
        }
    }

    /// Names the Int32 cell behind an immutable Number binding whose value is an exact Int32, so
    /// that every read of the binding is a Double view that remembers the cell. Why not a cell
    /// that replaces the Double: a read that needs a Double, which is most of them for a value
    /// that is not an index or an operand of an Int32 operation, would pay a conversion each time.
    pub(super) fn int32_shadow(
        &mut self,
        binding: &Binding,
        value: Value,
        initializer: Option<&Expr>,
    ) -> Result<()> {
        if !self.optimize_number_inputs
            || (binding.declared != ValueType::plain(ScalarKind::Number)
                && !self.facts.storage.local(binding.id).int32_when_defined)
            || self.facts.assigned_locals.contains(&binding.id)
        {
            return Ok(());
        }
        let source = if value.ty == ValueType::plain(ScalarKind::Number) {
            let Some(source) = self.int32_exact_view(value)? else {
                return self.uint32_shadow(binding, value, initializer);
            };
            source.slot
        } else {
            // The element of an Int32 backing read behind a presence flag: its cell is written
            // wherever the flag is set, and only a read that is narrowed to a present Number
            // takes the view (`int32_shadow_read`), so the flag stays the one test of absence.
            match self.mode.int32_element.take() {
                Some((payload, element))
                    if value.payload == Some(payload)
                        && value.ty.present() == ValueType::plain(ScalarKind::Number) =>
                {
                    element
                }
                _ => return Ok(()),
            }
        };
        // A cell another local writes would change under the shadow; a temporary or a literal
        // is written once, where it is computed.
        let cell = if self.slots.declared_local_slots.contains(&source) {
            let cell = self.allocate(ValueType::plain(ScalarKind::UdonInt));
            self.copy(source, cell.slot());
            self.slots.declared_local_slots.extend(cell.payload);
            cell.slot()
        } else {
            source
        };
        self.census("int32_shadow", shadow_locus(initializer), "Int32Shadow");
        self.int32_shadows.insert(binding.id, cell);
        Ok(())
    }

    /// The UInt32 cell behind an immutable Number binding whose value is a view of one, so that
    /// each read of the binding is a Double that remembers the cell.
    fn uint32_shadow(
        &mut self,
        binding: &Binding,
        value: Value,
        initializer: Option<&Expr>,
    ) -> Result<()> {
        let Ok(number) = value.plain() else {
            return Ok(());
        };
        // Why a cell is made for an initializer that left no view: `x >>> 0` over an Int32 view
        // yields a Double that a Uint32 store or unsigned shift would convert at every use, and
        // the conversion is one extern where the cell is made once.
        let source = match self.uint32_source(number) {
            Some(source) => source,
            None if self.facts.storage.local(binding.id).uint32 => self.uint32_cell_of(number),
            None => return Ok(()),
        };
        let cell = if self.slots.declared_local_slots.contains(&source.0) {
            let cell = self.allocate(ValueType::plain(ScalarKind::UdonUInt));
            self.copy(source.0, cell.slot());
            self.slots.declared_local_slots.extend(cell.payload);
            cell.slot()
        } else {
            source.0
        };
        self.census("uint32_shadow", shadow_locus(initializer), "UInt32Shadow");
        self.uint32_shadows.insert(binding.id, cell);
        Ok(())
    }

    /// `element ?? fallback` where the element is read from an Int32 backing and the fallback is an
    /// exact Int32: the merge is an Int32 cell, so a comparison against another exact view stays
    /// Int32 and the Double is converted only if some consumer reads it. Why not the Double merge
    /// that `??` otherwise makes: it copies a Double into the result on both paths, which forgets
    /// the Int32 the element came from.
    pub(super) fn int32_coalesce(
        &mut self,
        left: Value,
        right: Value,
        right_code: &[Instruction],
    ) -> Result<Option<Value>> {
        let Some((payload, element)) = self.mode.int32_element.take() else {
            return Ok(None);
        };
        let numbers = ValueType::plain(ScalarKind::Number);
        if left.payload != Some(payload) || left.ty.present() != numbers || right.ty != numbers {
            return Ok(None);
        }
        let mut right_code = right_code.to_vec();
        let Some(fallback) = self.int32_view_after(right, &mut right_code)? else {
            return Ok(None);
        };
        let cell = self.int32_temporary();
        let use_right = self.out_of_range_label();
        let end = self.label();
        let present = self.is_present(left);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(use_right));
        self.copy(element, cell.0);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&use_right);
        self.buffer.code.extend(right_code);
        self.copy(fallback.slot, cell.0);
        self.mark(&end);
        Ok(Some(self.int32_temporary_number(cell).into()))
    }

    /// The Int32 cell of a Number parameter that every call passes as an exact Int32 and nothing
    /// writes: converted once at entry, so each read inside the body can be an Int32 operand. An
    /// argument that already has a cell is shadowed by `int32_shadow` instead of converted again.
    pub(super) fn int32_parameter_shadow(
        &mut self,
        binding: BindingId,
        value: Value,
    ) -> Result<()> {
        if !self.optimize_number_inputs
            || !self.facts.storage.int32_entry(binding)
            || self.facts.assigned_locals.contains(&binding)
            || self.int32_shadows.contains_key(&binding)
            || value.ty != ValueType::plain(ScalarKind::Number)
        {
            return Ok(());
        }
        // The analysis showed every argument an integer inside Int32 that is never `-0`, so the
        // conversion neither rounds nor overflows.
        let cell = self.proven_bounded_int32(value.plain()?);
        self.census("int32_parameters", "parameter", "Int32Shadow");
        self.int32_shadows.insert(binding, cell.0);
        Ok(())
    }

    /// Whether the frame of `function` carries an Int32 cell for `parameter`: the conditions of
    /// `int32_parameter_shadow`, for a function that only its project calls enter.
    pub(super) fn int32_frame_parameter(
        &self,
        function: FunctionId,
        parameter: &Parameter,
    ) -> bool {
        self.optimize_number_inputs
            && self.facts.storage.int32_entry(parameter.binding)
            && !self.facts.assigned_locals.contains(&parameter.binding)
            && !self.facts.suspending_functions.contains(&function)
            && !self.methods[&function].is_async
            && parameter.ty == ValueType::plain(ScalarKind::Number)
            && matches!(parameter.initialization, ParameterInit::Required)
    }

    /// The Int32 cell of a Number parameter that every call passes as an exact Int32 and that the
    /// body only moves by Int32 writes the range proof keeps in range: it replaces the Double
    /// storage, as the cell of a `let` local does.
    pub(super) fn int32_parameter_cell(
        &mut self,
        parameter: &Parameter,
        value: Value,
    ) -> Result<Option<StoragePlace>> {
        let binding = parameter.binding;
        if !self.optimize_number_inputs
            || !self.facts.storage.int32_entry(binding)
            || !self.facts.assigned_locals.contains(&binding)
            || value.ty != ValueType::plain(ScalarKind::Number)
        {
            return Ok(None);
        }
        let legal = self.facts.storage.parameter(binding);
        if !legal.int32 || !legal.written {
            return Ok(None);
        }
        let cell = self.allocate(ValueType::plain(ScalarKind::UdonInt));
        let start = self.bounded_int32(value.plain()?);
        self.copy(start.0, cell.slot());
        self.slots.declared_local_slots.extend(cell.payload);
        self.census("int32_parameters", "parameter", "Int32");
        self.int32_counters.insert(binding);
        Ok(Some(StoragePlace {
            value: cell,
            mutable: true,
            stable_reference: false,
            known_number: None,
        }))
    }

    /// The Double read of a shadowed binding, which stands for the cell's Int32 until the end of
    /// the statement.
    pub(super) fn int32_shadow_read(&mut self, binding: BindingId, value: Value) {
        if let (Some(cell), Some(number)) =
            (self.uint32_shadows.get(&binding), value.plain_scalar())
            && number.kind == ScalarKind::Number
        {
            self.slots.views.record_uint32(number.slot, *cell);
        }
        if let (Some(cell), Some(number)) = (self.int32_shadows.get(&binding), value.plain_scalar())
            && number.kind == ScalarKind::Number
        {
            self.slots.views.record_int32(number.slot, *cell);
        } else if let (Some(&cell), Some(payload)) =
            (self.int32_shadows.get(&binding), value.payload)
            && value.ty.present() == ValueType::plain(ScalarKind::Number)
        {
            // The tagged value still owns the absence test. Only a present arm may use this cell.
            self.mode.int32_element = Some((payload, cell));
        }
    }
}

/// The locus an Int32 or UInt32 shadow is made for: a `const` initializer, or a parameter, which
/// has none.
fn shadow_locus(initializer: Option<&Expr>) -> &'static str {
    if initializer.is_some() {
        "const"
    } else {
        "parameter"
    }
}
