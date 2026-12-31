use super::*;
use crate::fold::Const;

impl Emitter<'_> {
    pub(super) fn discard_expression(&mut self, expr: &Expr) -> Result<()> {
        match &expr.kind {
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.discard_then(promise, fulfilled, rejected)?;
            }
            // A lifted `then` whose Promise nothing observes: its rejection is unhandled.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseStart),
                receiver: Some(started),
                ..
            } if matches!(
                &started.kind,
                ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    ..
                } if self.methods[function].is_async && self.facts.exceptions.escapes(*function)
            ) =>
            {
                self.discard_started(started)?;
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                self.call_site(expr.id, false);
                self.call.result_unused = true;
                self.call(*target, receiver.as_deref(), arguments)?;
            }
            ExprKind::New { target, arguments } => {
                self.construct(*target, arguments, expr.id)?;
            }
            ExprKind::Assign {
                target: Place::Local(id),
                operator,
                value,
            } if self.int32_counters.contains(id)
                && !self.control.promise_rethrows.contains_key(id) =>
            {
                self.int32_local_store(*id, *operator, value, expr.id)?;
            }
            ExprKind::Assign {
                target: Place::Local(id),
                value,
                ..
            } if self.uint32_locals.contains(id) => {
                self.uint32_local_store(*id, value)?;
            }
            ExprKind::Assign {
                target: Place::Local(id),
                value,
                ..
            } if self.int64_bigints.contains(id) => {
                self.int64_local_store(*id, value)?;
            }
            ExprKind::Update {
                target: Place::Local(id),
                operator,
                prefix,
            } if self.int64_bigints.contains(id) => {
                self.int64_local_step(*id, operator, *prefix, false)?;
            }
            _ if self.int64_field_assign(expr, false)?.is_some()
                || self.int64_field_step(expr, false)?.is_some() => {}
            _ => {
                self.expression(expr)?;
            }
        }
        Ok(())
    }
    /// Names `origin` as the construct of each extern emitted since `start` that no construct inside
    /// it named first, so an extern belongs to the innermost construct that emitted it. A construct
    /// the normalizers synthesized has no span and leaves its externs to the construct around it.
    pub(super) fn attribute_externs(&mut self, start: usize, origin: typeudon_hir::Origin) {
        if origin.end <= origin.start {
            return;
        }
        for instruction in self.buffer.code.iter_mut().skip(start) {
            if let Instruction::Extern(signature, _) = instruction
                && signature.origin.end <= signature.origin.start
            {
                signature.origin = origin;
            }
        }
    }
    /// The fact the pre-analysis published of `expression` that holds of `value`.
    pub(super) fn expression_fact(&self, expression: &Expr, value: &Value) -> Option<proof::Fact> {
        let fact = self.proof.frames.last()?.facts.get(&expression.id)?.clone();
        // Why not the constant of a wrapped read: its slot holds the low bits of that
        // constant, and an operator that hands the slot on would carry the constant with it.
        let wrapped = typeudon_analysis::numeric_demand::Locus::read_by(expression)
            .is_some_and(|locus| self.facts.storage.wrapped().contains(&locus));
        let compatible = !wrapped
            && matches!(
                (&fact, value.ty.payload),
                (
                    proof::Fact::Number(_),
                    Some(PayloadKind::Scalar(ScalarKind::Number))
                ) | (
                    proof::Fact::Int32(_),
                    Some(PayloadKind::Scalar(ScalarKind::UdonInt))
                ) | (
                    proof::Fact::Boolean(_),
                    Some(PayloadKind::Scalar(ScalarKind::Boolean))
                ) | (
                    proof::Fact::String(_) | proof::Fact::AsciiString,
                    Some(PayloadKind::Scalar(ScalarKind::String))
                )
            );
        (compatible && !value.ty.nullable()).then_some(fact)
    }
    pub(super) fn expression(&mut self, expression: &Expr) -> Result<Value> {
        self.expression_in(expression, false)
    }

    /// `returned` is set for the expression of a `return`, so a conditional or logical choice
    /// joins the arrays of its operands as a returned value does, with the refinements of any
    /// other expression applied to its result.
    pub(super) fn expression_in(&mut self, expression: &Expr, returned: bool) -> Result<Value> {
        self.expression_as(expression, returned, NumberAs::Natural)
    }

    /// `expression_in`, with the carrier its consumer reads the Number in.
    pub(super) fn expression_as(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
    ) -> Result<Value> {
        self.expression_as_with_conditional_code(expression, returned, number_as, None)
    }

    pub(super) fn expression_as_with_conditional_code(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
        conditional_code: Option<&mut super::conditional_code::ConditionalCode>,
    ) -> Result<Value> {
        let previous = self.mode.unreachable;
        self.mode.unreachable |= self
            .proof
            .frames
            .last()
            .is_some_and(|frame| frame.unreachable_exprs.contains(&expression.id));
        let start = self.buffer.code.len();
        let claim_depth = self.claim_depth();
        let result = self
            .expression_inner(expression, returned, number_as, conditional_code)
            .map(|mut value| {
                if matches!(
                    expression.kind,
                    ExprKind::Get {
                        target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                        ..
                    } | ExprKind::Index(_)
                        | ExprKind::Logical {
                            operator: LogicalOperator::Coalesce,
                            ..
                        }
                ) && let Some(ty) = self
                    .facts
                    .local_presence
                    .refined_type(expression.id, value.ty)
                {
                    value.ty = ty;
                }
                value
            })
            .map_err(|error| typeudon_hir::in_construct(error, "expression", expression.origin));
        self.attribute_externs(start, expression.origin);
        if let Ok(value) = &result {
            self.claim_facts(start, claim_depth, expression, value);
        }
        self.mode.unreachable = previous;
        // Per-use branch facts need private storage: attaching them to a const
        // slot leaks them across branches, while dropping them loses supported
        // finite-domain operations such as Number formatting.
        // Why the facts come first: the scan of the open scopes costs the number of live locals,
        // and most expressions carry no fact that would use its answer.
        let contextual_metadata = self.optimize_number_inputs
            && (self.proof.frames.last().is_some_and(|frame| {
                frame.facts.get(&expression.id).is_some_and(|fact| {
                    matches!(
                        fact,
                        proof::Fact::Number(_)
                            | proof::Fact::Int32(_)
                            | proof::Fact::Boolean(_)
                            | proof::Fact::String(_)
                            | proof::Fact::AsciiString
                    )
                }) || frame.finite_numbers.contains_key(&expression.id)
            }) || self.facts.integer_ranges.get(expression.id).is_some()
                || self
                    .facts
                    .field_facts
                    .number_domain(expression.id)
                    .is_some())
            && result
                .as_ref()
                .ok()
                .and_then(|value| value.payload)
                .is_some_and(|slot| {
                    self.control
                        .scopes
                        .iter()
                        .flat_map(|scope| scope.values())
                        .flatten()
                        .any(|place| !place.mutable && place.value.payload == Some(slot))
                });
        let result = if contextual_metadata {
            result.and_then(|value| {
                let known_number = value
                    .payload
                    .and_then(|slot| self.proof.known_numbers.get(&slot).copied());
                // The snapshot holds the same Double, so it stands for the same Int32 cell.
                let source = value
                    .plain()
                    .ok()
                    .and_then(|number| self.int32_source(number));
                let unsigned = value
                    .plain()
                    .ok()
                    .and_then(|number| self.uint32_source(number));
                let snapshot = self.snapshot(StoragePlace {
                    value,
                    mutable: false,
                    stable_reference: false,
                    known_number,
                })?;
                if let (Some(source), Ok(number)) = (source, snapshot.plain()) {
                    self.slots.views.record_int32(number.slot, source.slot);
                }
                if let (Some(source), Ok(number)) = (unsigned, snapshot.plain()) {
                    self.slots.views.record_uint32(number.slot, source.0);
                }
                Ok(snapshot)
            })
        } else {
            result
        };
        if let Ok(value) = result
            && let Some(fact) = self.expression_fact(expression, &value)
            && let Some(slot) = value.payload
        {
            if let proof::Fact::Number(bits) = fact {
                self.proof.known_numbers.insert(slot, bits);
            }
            self.proof.values.insert(slot, fact);
        }
        // A string the stored values show to be ASCII (`element_values::ascii_strings`).
        if let Ok(value) = result
            && value.ty == ValueType::plain(ScalarKind::String)
            && let Some(slot) = value.payload
            && self.facts.ascii_strings.contains(&expression.id)
        {
            self.proof
                .values
                .entry(slot)
                .or_insert(proof::Fact::AsciiString);
        }
        if let Ok(value) = result
            && value.ty == ValueType::plain(ScalarKind::Number)
            && let Some(slot) = value.payload
            && self.facts.integer_ranges.get(expression.id).is_some()
        {
            self.proof.safe_integer_numbers.insert(slot);
        }
        if let Ok(value) = result
            && value.ty == ValueType::plain(ScalarKind::Number)
            && let Some(slot) = value.payload
            && let Some(values) = self
                .proof
                .frames
                .last()
                .and_then(|frame| frame.finite_numbers.get(&expression.id))
        {
            self.proof.finite_numbers.insert(slot, values.clone());
        }
        if let Ok(value) = result
            && value.ty == ValueType::plain(ScalarKind::Number)
            && let Some(slot) = value.payload
            && let Some(values) = self.facts.field_facts.number_domain(expression.id)
        {
            if let [bits] = values {
                self.proof.known_numbers.insert(slot, *bits);
            }
            self.proof
                .finite_numbers
                .entry(slot)
                .or_insert_with(|| values.to_vec());
        }
        let relabelled = result.map(|value| self.relabel_array_facts(expression.id, value));
        let lean = self.facts.array_layout.lean_expression(expression.id);
        let sparse = self.facts.array_layout.sparse_expression(expression.id);
        let known = self.facts.array_layout.known_array_density(expression.id);
        let result = relabelled.and_then(|value| self.layout_density(value, lean, sparse, known));
        // The audit half of the parity check: the type the final outlined emission held
        // for the expression in its natural reading. An Int32-demanded reading holds the
        // demanded carrier's type, which is a different question, and the visits
        // before emission type reads by their own rules (present elements, symbolic
        // arguments), so none of those is recorded. Nor is the body of an uncalled
        // root: it never runs, and its array parameters take the density the emitter assumes.
        #[cfg(feature = "type-audit")]
        if number_as == NumberAs::Natural
            && !self.mode.validating
            && !self.mode.uncalled_root
            && self.mode.outlined
            && let Ok(value) = &result
            && let Some(audit) = &self.audit
        {
            let mut guard = audit
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard
                .observed
                .entry(expression.id)
                .or_default()
                .push(value.ty);
        }
        result
    }
    /// The array facts that hold for this reading of `expression`, in place of the producer's.
    fn relabel_array_facts(&self, expression: ExprId, mut value: Value) -> Value {
        if matches!(value.ty.payload, Some(PayloadKind::TypedArray(_)))
            && let Some(least) = self.facts.integer_ranges.view_length(expression)
        {
            value.array_bounds = value
                .array_bounds
                .strengthen(ArrayBounds::length(least as usize));
        }
        if matches!(value.ty.payload, Some(PayloadKind::NativeArray(_)))
            && let Some(least) = self
                .facts
                .array_extents
                .fixed_allocation_minimum(expression)
        {
            value.array_bounds = value
                .array_bounds
                .strengthen(ArrayBounds::length(least as usize));
        }
        if matches!(value.ty.payload, Some(PayloadKind::Array(_)))
            && !self.array_bounds_stable(expression)
        {
            value.array_bounds = if self.array_length_stable(expression) {
                ArrayBounds::length(value.array_bounds.minimum_len())
            } else {
                ArrayBounds::UNKNOWN
            };
            if !self.array_bounds_current(expression) {
                return value;
            }
        }
        if matches!(value.ty.payload, Some(PayloadKind::Array(_)))
            && let Some(minimum) = self
                .facts
                .element_presence(self.program.arrays_may_shrink)
                .extent_minimum(expression)
                .into_iter()
                .chain(self.facts.field_facts.array_minimum(expression))
                .max()
        {
            value.array_bounds = value
                .array_bounds
                .strengthen(ArrayBounds::length(minimum as usize));
        }
        if matches!(value.ty.payload, Some(PayloadKind::Array(_)))
            && let Some(prefix) = self.facts.array_extents.initialized_prefix(expression)
        {
            value.array_bounds = value
                .array_bounds
                .strengthen(ArrayBounds::length(prefix as usize));
        }
        if array::reference_covered(&self.facts.array_layout, expression, value.ty) {
            value.array_density = ArrayDensity::Dense;
        }
        value
    }
    /// Whether a bound proved earlier may not hold at the read of `array`: once a function has
    /// suspended, every other event may have run, and any of them may shrink an array that a
    /// local still aliases. The analyses do not model the suspension, so where the program has a
    /// `pop` or a `splice` anywhere, nothing after a suspension keeps a bound, whether it was
    /// proved from the array's literal, its prefix or a loop's test (`analysis::suspension`).
    pub(super) fn suspension_may_shrink_arrays(&self, array: ExprId) -> bool {
        // Why a region owner answers yes: a callee inlined into the region of a sliced caller
        // shares that caller's job, which may have suspended before the callee's code.
        self.program.arrays_may_shrink && self.after_suspension(array)
    }
    /// Whether the job may have waited, and other events run, before this expression.
    pub(super) fn after_suspension(&self, expression: ExprId) -> bool {
        self.call.region_owner.is_some()
            || match self.call.calls.last() {
                Some(function) => {
                    self.facts
                        .suspension
                        .after(&self.facts.index, *function, expression)
                }
                // Why the handlers and not nothing: a handler body is emitted from the job
                // drain, where no function is current, and it runs after other events.
                None => self
                    .facts
                    .suspension
                    .in_handler(&self.facts.index, expression),
            }
    }
    pub(super) fn array_bounds_current(&self, expression: ExprId) -> bool {
        self.array_bounds_stable(expression)
            || (!self.suspension_may_shrink_arrays(expression)
                && self.facts.array_extents.isolated_read(expression))
    }
    pub(super) fn array_bounds_stable(&self, expression: ExprId) -> bool {
        self.bounds_stable(expression, |mutation, function| {
            mutation.function_stable(function)
        })
    }
    /// Whether the length of the array is kept from here on. Weaker than `array_bounds_stable`,
    /// which also keeps the elements present: a function that only rewrites elements (`fill`,
    /// `reverse`) shortens nothing, so it must not take the length bound from every array its
    /// callers hold.
    pub(super) fn array_length_stable(&self, expression: ExprId) -> bool {
        self.bounds_stable(expression, |mutation, function| {
            mutation.function_shrink_free(function)
        })
    }
    fn bounds_stable(
        &self,
        expression: ExprId,
        function_keeps: impl Fn(&typeudon_analysis::array_mutation::Analysis, FunctionId) -> bool,
    ) -> bool {
        // Why before the suspension: no event of this program can change the length of a tuple.
        if self.program.tuple_rows.contains_key(&expression) {
            return true;
        }
        if self.suspension_may_shrink_arrays(expression) {
            return false;
        }
        self.facts.array_mutation.stable_expr(expression)
            || self.facts.grid_rows.is_row(expression)
            || self
                .call
                .calls
                .last()
                .is_some_and(|function| function_keeps(&self.facts.array_mutation, *function))
    }
    fn binary_value(
        &mut self,
        expression: &Expr,
        operator: &BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Result<Value> {
        let id = expression.id;
        if matches!(operator, BinaryOperator::Addition)
            && (matches!(left.kind, ExprKind::Caught(_))
                != matches!(right.kind, ExprKind::Caught(_)))
        {
            // A caught value beside a string is the text it prints as; beside anything else its
            // type decides the operation, which is not known when the program is compiled.
            let (caught, other, caught_first) = match (&left.kind, &right.kind) {
                (ExprKind::Caught(binding), _) => (*binding, right, true),
                (_, ExprKind::Caught(binding)) => (*binding, left, false),
                _ => unreachable!("exactly one operand is a caught value"),
            };
            let result = if caught_first {
                // The left GetValue precedes the right operand; conversion follows both.
                self.with_caught_packet_snapshot(caught, |emitter, packet| {
                    let other = emitter.expression(other)?.plain()?;
                    let text = emitter.caught_packet_to_text(packet)?;
                    emitter.concat(text, other)
                })?
            } else {
                let other = self.expression(other)?.plain()?;
                let text = self.caught_to_text(caught)?;
                self.concat(other, text)?
            };
            return Ok(result.into());
        }
        let (left, right, number_side) = if *operator == BinaryOperator::Addition {
            numeric::optional_text_addition_operands(left, right, |operand| {
                self.facts.expr_types().semantic(operand.id)
            })
        } else {
            (left, right, None)
        };
        if let Some(value) = self.equality_expression(expression, *operator, left, right)? {
            return Ok(value.into());
        }
        let input_ranges = (
            self.facts.integer_ranges.get(left.id),
            self.facts.integer_ranges.get(right.id),
        );
        if let Some(value) = self.int64_comparison(*operator, left, right)? {
            return Ok(value.into());
        }
        if let Some(value) = self.int64_arithmetic(expression)? {
            return Ok(value.into());
        }
        if let Some(value) = self.int32_counter_offset(*operator, left, right)? {
            return Ok(value.into());
        }
        if let Some(value) = self.int32_length_offset(*operator, left, right)? {
            return Ok(value.into());
        }
        if let Some(value) = self.int32_sum_comparison(expression, *operator, left, right)? {
            return Ok(value);
        }
        let operand_origins = (left.origin, right.origin);
        let (left, right) = if self.optimize_number_inputs
            && matches!(
                operator,
                BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill
            ) {
            self.int32_bitwise_operands(expression.id, *operator, left, right)?
        } else {
            let demand = self.optimize_number_inputs
                && matches!(
                    operator,
                    BinaryOperator::LessThan
                        | BinaryOperator::LessEqualThan
                        | BinaryOperator::GreaterThan
                        | BinaryOperator::GreaterEqualThan
                )
                && self.int32_exact(left)
                && self.int32_exact(right);
            let number_as = if demand {
                NumberAs::Int32
            } else {
                NumberAs::Natural
            };
            (
                self.expression_as(left, false, number_as)?,
                self.expression_as(right, false, number_as)?,
            )
        };
        let (left, right, printer_site) =
            self.finish_optional_text_operands(left, right, number_side)?;
        if let Some(decided) = self.decided_comparison(expression, left, right) {
            return Ok(decided.into());
        }
        if self.optimize_number_inputs
            && let Some(value) = self.int32_view_binary(
                *operator,
                left,
                right,
                input_ranges,
                self.facts.integer_ranges.get(id),
                self.never_negative_zero(expression),
            )?
        {
            return Ok(value);
        }
        if self.optimize_number_inputs {
            self.why_int32_conversion(*operator, "left", operand_origins.0, left, input_ranges.0);
            if !matches!(
                operator,
                BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
            ) {
                self.why_int32_conversion(
                    *operator,
                    "right",
                    operand_origins.1,
                    right,
                    input_ranges.1,
                );
            }
        }
        if self.optimize_number_inputs
            && let Some(value) =
                self.range_bitwise_binary(*operator, left, right, input_ranges.0, input_ranges.1)?
        {
            return Ok(value.into());
        }
        if *operator == BinaryOperator::Addition
            && let Some(value) = self.number_plus_optional_text(left, right, printer_site)?
        {
            return Ok(value);
        }
        if *operator == BinaryOperator::Addition && Self::adds_by_kind(left.ty, right.ty) {
            return self.mixed_addition(left, right);
        }
        Ok(self
            .value_binary_at(*operator, left, right, Some(id))?
            .into())
    }
    /// The outcome of a comparison of two Numbers that their known values or their ranges decide.
    pub(super) fn decided_comparison(
        &mut self,
        expression: &Expr,
        left: Value,
        right: Value,
    ) -> Option<ScalarValue> {
        // An expression is lowered again for each specialised call, with other values.
        self.decided_comparisons.remove(&expression.id);
        // Why only Number operands: a range of a `bigint`, `UdonInt` or `unknown` value is not a
        // proof about the values an external caller can pass in.
        let plain_numbers = |value: Value| value.ty == ValueType::plain(ScalarKind::Number);
        if !self.optimize_number_inputs || !plain_numbers(left) || !plain_numbers(right) {
            return None;
        }
        if let ExprKind::Binary { operator, .. } = &expression.kind
            && let (Some(a), Some(b)) = (
                self.known_number(left.plain().ok()?),
                self.known_number(right.plain().ok()?),
            )
            && let Some(typeudon_hir::constant::Constant::Boolean(decided)) =
                typeudon_hir::constant::binary(
                    *operator,
                    &typeudon_hir::constant::Constant::Number(a),
                    &typeudon_hir::constant::Constant::Number(b),
                )
        {
            self.decided_comparisons
                .insert(expression.id, DecidedBy::Values);
            return Some(self.constant_scalar(crate::fold::Const::Bool(decided)));
        }
        // Why only ranges that fit Int32: the parameter forms refine the Int32 entry
        // guards, and a comparison outside that domain keeps its Double form.
        let decided = match &expression.kind {
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self
                .refined_raw_range(left)
                .filter(|range| range.fits_int32())
                .zip(
                    self.refined_raw_range(right)
                        .filter(|range| range.fits_int32()),
                )
                .and_then(|(a, b)| a.compare(*operator, b)),
            _ => None,
        }
        .or_else(|| self.facts.integer_ranges.comparison(expression))?;
        self.decided_comparisons
            .insert(expression.id, DecidedBy::Ranges);
        Some(self.constant_scalar(crate::fold::Const::Bool(decided)))
    }
    /// The value of an operand, with the payload and Int32 cell of the element it read, if it is
    /// an element read that has one: the comparison reads the cell instead of the Double.
    pub(super) fn expression_and_int32_element(
        &mut self,
        expression: &Expr,
        number_as: NumberAs,
    ) -> Result<(Value, Option<(SlotId, SlotId)>)> {
        let ExprKind::Index(read) = &expression.kind else {
            return Ok((self.expression_as(expression, false, number_as)?, None));
        };
        self.mode.int32_element = None;
        let previous = self.mode.int32_property_read.replace(read.array.id);
        let value = self.expression_as(expression, false, number_as);
        self.mode.int32_property_read = previous;
        let element = self.mode.int32_element.take();
        let value = value?;
        Ok((
            value,
            element.filter(|(payload, _)| value.payload == Some(*payload)),
        ))
    }
    pub(super) fn assign_value(
        &mut self,
        id: ExprId,
        origin: Origin,
        operator: &AssignmentOperator,
        target: &Place,
        value: &Expr,
        value_active: bool,
    ) -> Result<Value> {
        let rethrow = match target {
            Place::Local(id) => self
                .control
                .promise_rethrows
                .get(id)
                .map(|packet| (*id, *packet)),
            _ => None,
        };
        if rethrow.is_some() && !(*operator == AssignmentOperator::Assign) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::CompoundAssignmentToARejectionReasonIs,
                format_args!("compound assignment to a rejection reason is unsupported"),
            ));
        };
        if let Place::Local(local) = target
            && self.uint32_locals.contains(local)
        {
            return Ok(self.uint32_local_assign(*local, value)?.into());
        }
        if let Place::Local(local) = target
            && self.int32_counters.contains(local)
        {
            return Ok(self
                .int32_local_assign(*local, *operator, value, id)?
                .into());
        }
        if let Place::Local(id) = target
            && self.int64_bigints.contains(id)
        {
            return Ok(self.int64_local_assign(*id, value)?.into());
        }
        let target = self.assignment_lvalue(target, value_active)?;
        self.audit_place(id, &target);
        if let Some(logical) = operator.to_logical_operator() {
            target.require_logical_assignment(value_active)?;
            return self.logical_assignment(target, logical, value);
        }
        let previous = if *operator != AssignmentOperator::Assign {
            Some(self.read_lvalue(target)?)
        } else {
            None
        };
        // Why here: any place may hold a `number | string` where the checker narrowed it to
        // `string`, and only its type here says so; the number is then added, not made text.
        let value = match value.implicit_addition_number() {
            Some(number)
                if *operator == AssignmentOperator::Addition
                    && previous
                        .is_some_and(|previous| numeric::may_be_string_union(previous.ty)) =>
            {
                number
            }
            _ => value,
        };
        let same_reason = rethrow
            .is_some_and(|(id, _)| matches!(value.kind, ExprKind::Local(other) if other == id));
        let value_id = value.id;
        let value_origin = value.origin;
        let value_range = self.refined_range(value);
        let value_fits = self.int32_fits(value);
        let value = self.expression(value)?;
        let mut target = target;
        if previous.is_none()
            && let LValue::ArrayElement(array::ArrayPlace::TypedArray(place)) = &mut target
        {
            place.stored = value_range
                .filter(|range| self.optimize_number_inputs && range.matches_type(value.ty));
        }
        let value = if let Some(previous) = previous {
            let binary = operator
                .to_binary_operator()
                .ok_or_else(|| anyhow::anyhow!("unsupported assignment"))?;
            // Why: `+=` on a union place is the `+` of the kinds it holds, whatever the
            // checker narrowed the place to.
            if binary == BinaryOperator::Addition && Self::adds_by_kind(previous.ty, value.ty) {
                let sum = self.mixed_addition(previous, value)?;
                self.store_lvalue(target, sum)?;
                return Ok(sum);
            }
            if matches!(
                operator,
                AssignmentOperator::Addition | AssignmentOperator::Subtraction
            ) && self.int32_target(&target)
                && value_fits
                && let Some(left) = self.int32_source(previous.plain()?)
            {
                let right = self.bounded_int32(value.plain()?);
                // The range proof keeps every store of the field inside Int32.
                let method = if *operator == AssignmentOperator::Addition {
                    "Addition"
                } else {
                    "Subtraction"
                };
                let sum = self.int32_op(method, integer::Int32Value(left.slot), right);
                let result = self.int32_temporary_number(sum);
                self.store_lvalue(target, result.into())?;
                return Ok(result.into());
            }
            if self.optimize_number_inputs {
                self.why_int32_conversion(
                    binary,
                    "left",
                    origin,
                    previous,
                    self.facts.integer_ranges.previous(id),
                );
            }
            if self.optimize_number_inputs
                && !matches!(
                    binary,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                )
            {
                self.why_int32_conversion(
                    binary,
                    "right",
                    value_origin,
                    value,
                    self.facts.integer_ranges.get(value_id),
                );
            }
            if self.optimize_number_inputs
                && let Some(result) = self.range_bitwise_binary(
                    binary,
                    previous,
                    value,
                    self.facts.integer_ranges.previous(id),
                    self.facts.integer_ranges.get(value_id),
                )?
            {
                self.store_lvalue(target, result.into())?;
                return Ok(result.into());
            }
            let result = self.value_binary_at(binary, previous, value, Some(id));
            result?.into()
        } else {
            value
        };
        if let Some((_, packet)) = rethrow
            && !same_reason
        {
            let saved = self.exception_packet_slot();
            self.copy(self.control.pending_exception.0, saved);
            self.capture_exception(value)?;
            self.copy(self.control.pending_exception.0, packet);
            self.copy(saved, self.control.pending_exception.0);
            let empty = self.null_object();
            self.copy(empty, saved);
        }
        self.store_lvalue(target, value)?;
        Ok(value)
    }
    fn update_value(
        &mut self,
        id: ExprId,
        operator: &UpdateOperator,
        target: &Place,
        prefix: &bool,
    ) -> Result<Value> {
        if let Place::Local(id) = target
            && self.int64_bigints.contains(id)
        {
            let step = self.int64_local_step(*id, operator, *prefix, true)?;
            return Ok(step.context("an Int64 step yields its text")?.into());
        }
        if let Place::Local(id) = target
            && self.int32_counters.contains(id)
        {
            let step = match operator {
                UpdateOperator::Increment => 1,
                UpdateOperator::Decrement => -1,
            };
            return Ok(self.int32_local_write(*id, step, *prefix)?.into());
        }
        let target = self.assignment_lvalue(target, false)?;
        self.audit_place(id, &target);
        let snapshot = self.read_lvalue(target)?;
        if Self::is_mixed(snapshot.ty) && !snapshot.ty.nullable() {
            return self.mixed_update(operator, target, snapshot, *prefix);
        }
        if snapshot.ty == ValueType::plain(ScalarKind::BigInt) {
            let previous = snapshot.plain()?;
            let result = self.bigint_update(operator, previous)?;
            self.store_lvalue(target, result.into())?;
            return Ok(if *prefix { result } else { previous }.into());
        }
        if snapshot.ty.is_branded_bigint() {
            let previous = snapshot.plain()?;
            let result = self.udon_integer_step(operator, previous);
            self.store_lvalue(target, result.into())?;
            return Ok(if *prefix { result } else { previous }.into());
        }
        expression_contract::require_number_update(snapshot.ty)?;
        let previous = self.numeric_operand(snapshot)?;
        if (self.int32_target(&target)
            || matches!(target, LValue::ArrayElement(place)
                if *operator == UpdateOperator::Increment && array::holds_int32_elements(&place)))
            && let Some(source) = self.int32_source(previous)
        {
            // The range proof keeps every store of the field inside Int32, so the step cannot
            // overflow, and the sum is not `-0`. An element update of an Int32 backing is a store
            // whose counted bound the array analysis has checked, or the array is not held as
            // Int32.
            let step = self.int32_literal(1);
            let method = match operator {
                UpdateOperator::Increment => "Addition",
                UpdateOperator::Decrement => "Subtraction",
            };
            let sum = self.int32_op(method, integer::Int32Value(source.slot), step);
            let result = self.int32_temporary_number(sum);
            self.store_lvalue(target, result.into())?;
            return Ok(if *prefix { result } else { previous }.into());
        }
        let one = self.number_literal(1.0);
        let op = match operator {
            UpdateOperator::Increment => BinaryOperator::Addition,
            UpdateOperator::Decrement => BinaryOperator::Subtraction,
        };
        let (signature, kind) = binary_signature(op, previous.kind, one.kind)?;
        let result = self.extern_value(&signature, &[previous, one], kind);
        self.store_lvalue(target, result.into())?;
        Ok(if *prefix { result } else { previous }.into())
    }
    fn unary_value(&mut self, operator: &UnaryOperator, argument: &Expr) -> Result<Value> {
        if *operator == UnaryOperator::Void {
            self.discard_expression(argument)?;
            return Ok(Value::absent(ValueType::UNDEFINED));
        }
        if *operator == UnaryOperator::Typeof {
            let value = if let ExprKind::Caught(binding) = argument.kind {
                self.caught_primitive_value(binding)?
            } else {
                self.expression(argument)?
            };
            return self.typeof_value(value).map(Into::into);
        }
        if *operator == UnaryOperator::LogicalNot {
            let yes = self.label();
            let no = self.label();
            let end = self.label();
            let result = self.temporary(ScalarKind::Boolean);
            self.condition(argument, &yes, &no)?;
            self.mark(&no);
            let truth = self.literal(ScalarKind::Boolean, "true".into());
            self.copy(truth.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&yes);
            let falsity = self.literal(ScalarKind::Boolean, "false".into());
            self.copy(falsity.slot, result.slot);
            self.mark(&end);
            return Ok(result.into());
        }
        let value = self.expression(argument)?;
        let value = match operators::unary_rule(*operator, value.ty) {
            operators::UnaryRule::BigInt if *operator == UnaryOperator::BitwiseNot => {
                return Ok(self.bigint_not(value.plain()?)?.into());
            }
            operators::UnaryRule::BigInt => {
                return Ok(self.bigint_negate(value.plain()?)?.into());
            }
            operators::UnaryRule::UdonInt => value.plain()?,
            operators::UnaryRule::Numeric => self.numeric_operand(value)?,
            operators::UnaryRule::Bitwise => {
                let scalar = value.plain()?;
                self.widen_single(scalar)
            }
        };
        if *operator == UnaryOperator::BitwiseNot {
            return Ok(self.bitwise_not(value)?.into());
        }
        match unary_signature(*operator, value.kind)? {
            Some(signature) => {
                let result = self.extern_value(&signature, &[value], value.kind);
                if value.kind == ScalarKind::Number
                    && *operator == UnaryOperator::UnaryNegation
                    && let Some(bits) = self.proof.known_numbers.get(&value.slot).copied()
                {
                    self.proof
                        .known_numbers
                        .insert(result.slot, (-f64::from_bits(bits)).to_bits());
                }
                Ok(result.into())
            }
            None => Ok(value.into()),
        }
    }
    pub(super) fn literal_value(&mut self, literal: &Literal) -> Value {
        match literal {
            Literal::Number(n) => self.number_literal(*n).into(),
            Literal::Boolean(b) => self.constant_scalar(Const::Bool(*b)).into(),
            Literal::String(s) => self.string_literal(s).into(),
            Literal::LoneSurrogateString(units) => self.lone_surrogate_string_literal(units).into(),
            Literal::Int32(n) => self.constant_scalar(Const::I32(*n)).into(),
            Literal::UInt64(n) => self
                .wide_literal(ScalarKind::UdonULong, Const::U64(*n))
                .into(),
            Literal::Byte(n) => self
                .wide_literal(ScalarKind::UdonByte, Const::U8(*n))
                .into(),
            Literal::UInt32(n) => self
                .wide_literal(ScalarKind::UdonUInt, Const::U32(*n))
                .into(),
            Literal::Int64(n) => self
                .wide_literal(ScalarKind::UdonLong, Const::I64(*n))
                .into(),
            Literal::BigInt(n) => self
                .literal(ScalarKind::BigInt, n.as_str().to_owned())
                .into(),
            Literal::Null => Value::absent(ValueType::NULL),
            Literal::Undefined => Value::absent(ValueType::UNDEFINED),
            // A cell that nothing writes holds the null of its type.
            Literal::Unset(_) => self.allocate(literal.value_type()),
        }
    }
    fn local_value(&mut self, id: ExprId, binding: BindingId) -> Result<Value> {
        let mut place = self.lookup(binding)?;
        // Why the refined type is recomputed here and not read from the
        // pre-emission table (`expr_types`): the copy refinement below reads the
        // storage types of the current visit, which differ between the validating
        // visit and the actual one (an element read is present in the first and
        // may be absent in the second), so no single pre-emission type equals
        // both. The table still records its answer for admission consumers, and
        // the parity audit checks it against these live types in actual visits.
        let (ty, sources) = self.facts.local_presence.local_read(id, place.value.ty);
        place.value.ty = if sources.is_some_and(|sources| {
            sources.iter().all(|source| {
                self.lookup(*source)
                    .ok()
                    .or_else(|| self.storage.modules.get(source).copied().flatten())
                    .is_some_and(|source| {
                        !source.value.ty.nullable()
                            && source.value.ty.payload.is_some()
                            && !source.value.ty.is_opaque()
                    })
            })
        }) {
            ty.present()
        } else {
            ty
        };
        if !place.mutable
            && let (Some(payload), Some(tag)) = (place.value.payload, place.value.tag)
            && let Some(initializer) = self.facts.expr_types().saved_index_read(id, binding)
            && self.slots.saved_index_slots.get(&(payload, tag)) == Some(&(binding, initializer))
        {
            place.value = place.value.present();
        }
        if self.optimize_number_inputs && !place.mutable {
            // Lexical const slots cannot be rebound during evaluation;
            // recursive calls save/restore them with the function frame.
            let mut value = place.value;
            self.set_external_presence(value);
            if !value.ty.tagged() {
                value.tag = None;
            }
            if value.ty.payload.is_none() {
                value.payload = None;
            }
            if let (Some(bits), Some(slot)) = (place.known_number, value.payload) {
                self.proof.known_numbers.insert(slot, bits);
            }
            self.int32_shadow_read(binding, value);
            Ok(value)
        } else {
            let value = self.snapshot(place)?;
            self.int32_shadow_read(binding, value);
            Ok(value)
        }
    }
    fn call_value(
        &mut self,
        id: ExprId,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        number_as: NumberAs,
    ) -> Result<Value> {
        self.call_site(id, number_as == NumberAs::Int32);
        let result = self.call(target, receiver, arguments)?;
        // Preserve the actual absence of a return, distinguishing a never call only when it
        // supplied no value. A never call cannot return; a void call is a separate result kind.
        let never = result.is_none()
            && matches!(target, CallTarget::Project { function, .. }
            if self.program.functions[&function].never);
        let mut value = expression_contract::MissingValue::Call { never }.require(result)?;
        // Why a copy is widened here and not by widening its input: the input may be read
        // where only a dense array is accepted, and a copy's own storage can hold more.
        if matches!(
            target,
            CallTarget::Host(HostCall::ArraySlice | HostCall::ArrayConcat { .. })
        ) && matches!(value.ty.payload, Some(PayloadKind::Array(_)))
            && self.facts.array_layout.sparse_allocation(id)
        {
            value = self.widen_copy_to_sparse(value)?;
        }
        Ok(value)
    }
    fn expression_inner(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
        conditional_code: Option<&mut super::conditional_code::ConditionalCode>,
    ) -> Result<Value> {
        let outer_site = self
            .mode
            .source_site
            .replace(hir::flow::Site::Expr(expression.id));
        self.enter_expression(expression.id);
        let value = self.expression_form(expression, returned, number_as, conditional_code);
        self.leave_expression(expression.id);
        self.mode.source_site = outer_site;
        value
    }
    fn expression_form(
        &mut self,
        expression: &Expr,
        returned: bool,
        number_as: NumberAs,
        conditional_code: Option<&mut super::conditional_code::ConditionalCode>,
    ) -> Result<Value> {
        if self.optimize_number_inputs {
            let facts = self.facts;
            if let Some(plan) = facts.byte_words().root(expression.id) {
                return Ok(self.emit_byte_word(plan)?.into());
            }
        }
        match &expression.kind {
            ExprKind::Await(argument) => self.suspend_await(argument),
            ExprKind::PromiseThen { .. } => Err(crate::refusals::reject(
                crate::refusals::RuleId::PromiseThenRuntimeIsNotSupported,
                format_args!("Promise.then runtime is not supported"),
            )),
            ExprKind::Literal(literal) => Ok(self.literal_value(literal)),
            ExprKind::Local(binding) if self.int64_bigints.contains(binding) => {
                Ok(self.int64_local_read(*binding)?.into())
            }
            ExprKind::Local(binding) if self.uint32_locals.contains(binding) => {
                Ok(Value::from(self.uint32_local_read(*binding)?))
            }
            ExprKind::Local(binding) if self.int32_counters.contains(binding) => {
                let number = self.int32_counter_read(*binding)?;
                Ok(Value::from(number))
            }
            ExprKind::Local(binding) => self.local_value(expression.id, *binding),
            ExprKind::Module(binding) => {
                let mut place = self.initialized_module_place(*binding)?;
                // A module binding's storage is allocated at its declared type, so the
                // pre-emission table's refinement of that type is the live one.
                if let Some(ty) = self.facts.expr_types().semantic(expression.id) {
                    place.value.ty = ty;
                } else if let Some(ty) = self
                    .facts
                    .local_presence
                    .refined_type(expression.id, place.value.ty)
                {
                    place.value.ty = ty;
                }
                self.snapshot(place)
            }
            ExprKind::Caught(_) => Err(crate::refusals::reject(
                crate::refusals::RuleId::ACaughtValueCanOnlyBeRethrown,
                format_args!(
                    "a caught value can only be rethrown, tested with instanceof Error or converted to text: its type is not known when the program is compiled, so it cannot be passed on or used as anything else; to read its `message`, test it with `instanceof Error` first"
                ),
            )),
            ExprKind::CaughtIsError(binding) => self.caught_is_error(*binding),
            ExprKind::SetCaughtScalar {
                binding,
                kind,
                value,
            } => self.set_caught_scalar(*binding, *kind, value),
            ExprKind::This => self.ready_this_value(),
            ExprKind::ViewUpcast {
                value,
                view,
                narrowing,
            } => {
                let value = self.expression(value)?;
                if *narrowing {
                    return self.view_narrow(value, *view);
                }
                self.view_upcast(value, *view)
            }
            ExprKind::MixedNarrow { value, to } => {
                let value = self.expression(value)?;
                self.mixed_unbox(value, *to)
            }
            ExprKind::NumberText { value, present, .. } => {
                let [argument] = self.arguments(std::slice::from_ref(value))?[..] else {
                    bail!("the Number text takes one operand");
                };
                if !(!*present || !argument.ty.nullable()) {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::TheTextOfAnOperandThatMay,
                        format_args!(
                            "the text of an operand that may be absent: Node throws on an absent receiver of toString()"
                        ),
                    ));
                };
                self.number_text(argument)
            }
            ExprKind::ViewDowncast { value, shape } => {
                let operand = value.id;
                let mut value = self.expression(value)?;
                // A test of an element is what shows it present: its read alone is as absent
                // as the array may be.
                if value.ty.nullable() && self.facts.local_presence.present_value(operand) {
                    value = value.present();
                }
                // Why only a view needs the certificate: a value whose type is already the shape
                // (a field, an element or a result declared as the arm) is not projected.
                if !(value.ty.payload == Some(PayloadKind::Object(*shape))
                    || self.facts.local_presence.permits_projection(expression.id))
                {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::ViewProjectionRequiresAControlFlowShape,
                        format_args!(
                            "view projection requires a control-flow shape certificate: the compiler does not prove that every path to this read leaves the value in the arm TypeScript narrowed it to; test the discriminator again before the read"
                        ),
                    ));
                };
                self.view_downcast(value, *shape)
            }
            ExprKind::ViewIs {
                value,
                headers,
                member,
            } => {
                let value = self.expression(value)?;
                if *member {
                    super::object::require_present(value)?;
                }
                self.view_is(value, headers)
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueFunction(view)),
                receiver: Some(value),
                ..
            } => {
                let input = self.expression(value)?;
                self.opaque_function(*view, input)
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(wanted)),
                receiver: Some(value),
                ..
            } => {
                let input = if let ExprKind::Caught(binding) = value.kind {
                    // Only a `typeof` test narrows a caught value, which shows it present.
                    self.caught_primitive_value(binding)?.present()
                } else {
                    self.expression(value)?
                };
                self.narrow_opaque(*wanted, input)
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ReasonPacketValue(ty)),
                receiver: Some(receiver),
                arguments,
            } if matches!(ty.payload, Some(PayloadKind::Object(_)))
                && !ty.nullable()
                && arguments.is_empty()
                && let ExprKind::Caught(binding) = receiver.kind =>
            {
                self.caught_object_value(binding, *ty)
            }
            ExprKind::Call { .. } if let Some(number) = self.int64_number(expression)? => {
                Ok(number.into())
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call_value(
                expression.id,
                *target,
                receiver.as_deref(),
                arguments,
                number_as,
            ),
            ExprKind::New { target, arguments } => expression_contract::MissingValue::Construction
                .require(self.construct(*target, arguments, expression.id)?),
            ExprKind::Get { target, receiver } => {
                let value = self.field_value(*target, receiver.as_deref())?;
                if self.program.asserted_reads.contains(&expression.id) {
                    // A slot the program can leave `undefined` is refused once emission is
                    // complete (`PresentUndefined`), so there is nothing to test.
                    if let FieldTarget::Object { shape, field } = *target
                        && self
                            .program
                            .objects
                            .required_fields
                            .contains_key(&(shape, field))
                    {
                        return Ok(value.present());
                    }
                    return self.assert_present(value);
                }
                Ok(value)
            }
            ExprKind::Index(read) => {
                let value = self.array_read(&read.array, &read.index, read.presence())?;
                if self.program.filled_reads.contains(&expression.id) {
                    return Ok(value.present());
                }
                if self.program.asserted_reads.contains(&expression.id) {
                    return self.assert_present(value);
                }
                Ok(value)
            }
            ExprKind::Record { shape, fields } => {
                self.record_literal(*shape, fields, expression.id)
            }
            ExprKind::Array { element, items } => self.array_literal(
                *element,
                items,
                array::literal_density(&self.facts.array_layout, expression.id),
            ),
            ExprKind::Template {
                quasis,
                expressions,
            } => {
                let mut result = self.template_start(&quasis[0]);
                for (expr, tail) in expressions.iter().zip(&quasis[1..]) {
                    if let ExprKind::Caught(binding) = expr.kind {
                        let text = self.caught_to_text(binding)?;
                        result = self.concat(result, text)?;
                        let suffix = self.template_start(tail);
                        result = self.concat(result, suffix)?;
                        continue;
                    }
                    let mut value = self.expression(expr)?;
                    // Mixed and unknown share an immutable payload/kind box
                    // and a separate presence tag. Select the reader only
                    // for this evaluated substitution, never change the ABI.
                    if value.ty.payload == Some(PayloadKind::Unknown)
                        && let Some(domain) = self.facts.primitive_result(expr.id)
                        && domain == mixed::number_or_string()
                    {
                        value.ty.payload = domain.payload;
                    }
                    let non_negative = self
                        .facts
                        .integer_ranges
                        .raw(expr.id)
                        .is_some_and(|range| range.min >= 0 && range.matches_type(value.ty));
                    result = self.template_append(result, value, tail, non_negative)?;
                }
                Ok(result.into())
            }
            ExprKind::Conditional { .. } => {
                self.conditional_expression(expression, returned, number_as, conditional_code)
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => self.logical_value(*operator, left, right, returned),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary_value(expression, operator, left, right),
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                if let Some(text) = self.int64_field_assign(expression, true)? {
                    return Ok(text.into());
                }
                let value_active = self.facts.index.contains(
                    hir::flow::Kind::Active,
                    self.facts.index.expr_span(value.id),
                );
                self.assign_value(
                    expression.id,
                    expression.origin,
                    operator,
                    target,
                    value,
                    value_active,
                )
            }
            ExprKind::Update {
                operator,
                target,
                prefix,
            } => {
                if let Some(text) = self.int64_field_step(expression, true)? {
                    return Ok(text.into());
                }
                self.update_value(expression.id, operator, target, prefix)
            }
            ExprKind::Unary { operator, argument } => self.unary_value(operator, argument),
        }
    }
}
