use super::*;
use typeudon_analysis::array_layout::UnsetSlots;
use typeudon_externs::KnownExtern;

const DIGITS_REASON: &str = "Node throws a RangeError for any other";
const RADIX_REASON: &str = "the printer cannot model invalid or non-integer radices";

/// What a host call is emitted from: the evaluated operands and the proofs gathered for them.
struct HostOperands<'a> {
    /// The expressions `arguments` were evaluated from.
    argument_exprs: &'a [Expr],
    receiver: Option<Value>,
    receiver_expr: Option<&'a Expr>,
    arguments: Vec<Value>,
    site: Option<ExprId>,
    demanded: bool,
    result_unused: bool,
    integer_range: Option<integer_range::Range>,
    first_argument: Option<ExprId>,
    first_origin: Option<Origin>,
    index_counter: bool,
    system_array_ranges: Vec<Option<integer_range::Range>>,
    removal_present: bool,
    proven_set_operands: Vec<bool>,
    fits_set: bool,
    set_in_room: bool,
    count_given: bool,
}

impl Emitter<'_> {
    /// Authenticate the existing formatter helper contract before its operands are emitted.
    fn admit_formatter_range(&mut self, target: CallTarget, arguments: &[Expr]) -> Result<()> {
        if let CallTarget::Project { function, .. } = target
            && let Some((name, operand, least, most, reason)) = [
                (
                    self.program.number_fixed,
                    "toFixed",
                    "digits",
                    0,
                    100,
                    DIGITS_REASON,
                ),
                (
                    self.program.number_exponential,
                    "toExponential",
                    "digits",
                    0,
                    100,
                    DIGITS_REASON,
                ),
                (
                    self.program.number_precision,
                    "toPrecision",
                    "digits",
                    1,
                    100,
                    DIGITS_REASON,
                ),
                (
                    self.program.number_radix,
                    "Number.prototype.toString",
                    "a radix",
                    2,
                    36,
                    RADIX_REASON,
                ),
                (
                    self.program.bigint_radix,
                    "BigInt.prototype.toString",
                    "a radix",
                    2,
                    36,
                    RADIX_REASON,
                ),
            ]
            .into_iter()
            .find_map(|(candidate, name, operand, least, most, reason)| {
                (candidate == Some(function)).then_some((name, operand, least, most, reason))
            })
        {
            // Outside these integer domains the printer cannot model Node's RangeError.
            let proved = arguments
                .get(1)
                .and_then(|digits| self.facts.integer_ranges.get(digits.id))
                .is_some_and(|range| {
                    range.kind == integer_range::IntegerKind::Number
                        && range.min >= least
                        && range.max <= most
                });
            self.admit(ProofRule::DigitsRange, proved, || {
                format!(
                    "{name} requires {operand} with a proved integer range of {least} to {most}: {reason}"
                )
            })?;
        }
        Ok(())
    }

    pub(super) fn arguments(&mut self, arguments: &[Expr]) -> Result<Vec<Value>> {
        arguments
            .iter()
            .map(|argument| self.expression(argument))
            .collect()
    }
    /// The receiver is captured before any argument runs: an argument can reassign what the
    /// receiver expression named, and Node has already read it by then.
    pub(super) fn call_receiver(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Result<Option<Value>> {
        // The lowering writes `null` for the receiver of a method that reads no `this`, the one
        // receiver that may be absent: the call gets a slot nothing reads.
        if let CallTarget::Project {
            kind: CallableKind::ObjectMethod,
            shape: Some(shape),
            ..
        } = target
            && receiver.is_some_and(|expression| {
                matches!(expression.kind, ExprKind::Literal(Literal::Null))
            })
        {
            return Ok(Some(self.allocate(ValueType::object(shape))));
        }
        Ok(
            if matches!(
                target,
                CallTarget::Project {
                    kind: CallableKind::ObjectMethod,
                    ..
                }
            ) && receiver.is_some_and(|expression| matches!(expression.kind, ExprKind::This))
                && self.storage.readiness.is_some()
            {
                let CallTarget::Project { function, .. } = target else {
                    unreachable!("matched a project call above")
                };
                Some(self.publish_constructor_receiver(function, arguments)?)
            } else if matches!(
                target,
                CallTarget::Host(
                    HostCall::ArrayIndexOf
                        | HostCall::ArrayIncludes
                        | HostCall::ArrayLastIndexOf
                        | HostCall::ArrayJoin
                )
            ) {
                receiver
                    .map(|expression| self.array_operand(expression))
                    .transpose()?
            } else if target == CallTarget::Host(HostCall::ArraySlice) {
                match receiver {
                    Some(expression) => {
                        let value = self.expression(expression)?;
                        Some(self.with_row_facts(expression, value))
                    }
                    None => None,
                }
            } else {
                receiver
                    .map(|expression| self.expression(expression))
                    .transpose()?
            },
        )
    }
    /// A dense array has no unset flags, so the whole length is safe to scan.
    fn unset_slots(&self, array: Value, receiver: Option<&Expr>) -> UnsetSlots {
        if array.density() == ArrayDensity::Dense {
            UnsetSlots::Stored
        } else {
            receiver.map_or(UnsetSlots::Unknown, |expr| {
                self.facts.array_layout.unset_slots(expr)
            })
        }
    }

    /// Link only the helper selected at emission. A linked helper may be
    /// used solely by another entry, or avoided by a constant conversion.
    pub(super) fn invoke_helper(
        &mut self,
        function: FunctionId,
        arguments: Vec<Value>,
    ) -> Result<Option<Value>> {
        use hir::flow::Site;
        if let Some(calls) = &mut self.call.implicit_calls
            && !self.mode.unreachable
        {
            let index = &self.facts.index;
            let unit = match self.mode.source_site {
                Some(Site::Expr(id)) if !self.facts.exceptions.unreachable_expression(id) => {
                    index.expr_unit(id)
                }
                Some(Site::Stmt(id)) if !self.facts.exceptions.unreachable_statement(id) => {
                    index.stmt_unit(id)
                }
                _ => None,
            };
            if let Some(unit) = unit {
                calls.insert((unit, function));
            }
        }
        let target = CallTarget::Project {
            function,
            kind: CallableKind::FreeFunction,
            shape: None,
        };
        self.invoke_project(target, None, arguments)
    }

    /// Takes operands already evaluated because a caller that has switched to the callee's frame
    /// must not evaluate them there: a throw would be handled as the callee's own rejection.
    pub(super) fn invoke_project(
        &mut self,
        target: CallTarget,
        receiver: Option<Value>,
        arguments: Vec<Value>,
    ) -> Result<Option<Value>> {
        let CallTarget::Project {
            function,
            kind,
            shape,
        } = target
        else {
            unreachable!("invoke_project takes a project target")
        };
        if self.program.number_helpers.contains(&function)
            && !self
                .call
                .calls
                .iter()
                .any(|caller| self.program.number_helpers.contains(caller))
        {
            self.facts
                .number_helpers_called
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        let receiver = if kind == CallableKind::ObjectMethod {
            Some(self.handle_from_value(
                receiver.ok_or_else(|| anyhow::anyhow!("object receiver missing"))?,
                shape.expect("object method shape"),
            )?)
        } else {
            None
        };
        self.invoke_with_receiver(function, arguments, receiver)
    }
    /// Names the call expression the next `call` emits, for the decisions that hold only where
    /// that call is made.
    pub(super) fn call_site(&mut self, site: ExprId, int32_demanded: bool) {
        self.call.site = Some(site);
        self.call.int32_demanded = int32_demanded;
    }
    /// The text of a Number operand: a conversion with a proved text needs no call, and
    /// `scalar_to_text` calls the printer for the rest.
    pub(super) fn number_text(&mut self, argument: Value) -> Result<Value> {
        let outer = std::mem::replace(&mut self.mode.printer_site, true);
        // A value TypeScript types as `number` can be nullable here (an element read whose
        // index is not proved in bounds): Node's text of an absent one is "undefined". The
        // receiver of `toString()` is refused before this when it may be absent.
        let text = if argument.ty.nullable()
            || Self::is_mixed(argument.ty)
            || argument.ty.payload == Some(PayloadKind::OpaqueNonThenable)
        {
            self.primitive_to_text(argument, false)
        } else {
            self.scalar_to_text(argument.plain()?)
        };
        self.mode.printer_site = outer;
        Ok(text?.into())
    }
    pub(super) fn call(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Result<Option<Value>> {
        // Taken before the operands, whose own calls would otherwise claim it.
        let site = self.call.site.take();
        let result_unused = std::mem::take(&mut self.call.result_unused);
        let demanded = site.is_some() && std::mem::take(&mut self.call.int32_demanded);
        if let CallTarget::Project { function, .. } = target
            && self.methods[&function].is_async
        {
            // This guard has no proof that awaiting a returned Promise preserves completion.
            // In a try statement it can change what catch handles and when finally runs.
            if !(self.mode.allowed_async_call.take() == Some(function)) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AnAsyncCallIsSupportedOnlyAs,
                    format_args!(
                        "an async call is supported only as the operand of await or the receiver of Promise.then; returning, storing or discarding its Promise is not"
                    ),
                ));
            };
        }
        if let CallTarget::Host(HostCall::PromiseCombinator {
            race,
            results,
            held: Some(held),
        }) = target
            && let [array] = arguments
        {
            let site = site.context("a combinator call has a site")?;
            let density = super::array::literal_density(&self.facts.array_layout, site);
            return Ok(Some(
                self.start_held_combinator(race, results, held, array, density)?,
            ));
        }
        if let CallTarget::Host(host) = &target
            && let Some(value) = self.executor_call(host, receiver, arguments)?
        {
            return Ok(Some(value));
        }
        if target == CallTarget::Host(HostCall::PromiseStart) {
            let call = receiver.context("a started Promise has a call")?;
            return Ok(Some(self.start_promise(call)?));
        }
        if target == CallTarget::Host(HostCall::ArrayIncludes)
            && let (Some(array), [needle]) = (receiver, arguments)
            && let Some(result) = self.constant_literal_includes(array, needle)?
        {
            return Ok(Some(result.into()));
        }
        let receiver_expr = receiver;
        let receiver = match receiver {
            Some(Expr {
                id,
                kind:
                    ExprKind::New {
                        target: NewTarget::Array(kind),
                        arguments: length,
                    },
                ..
            }) if target == CallTarget::Host(HostCall::ArrayFill)
                && arguments.len() == 1
                && (kind.null_holes()
                    || kind.is_reference()
                    || self.facts.array_layout.filled_dense(*id)) =>
            {
                Some(self.filled_array_construct(*kind, length)?)
            }
            _ => self.call_receiver(target, receiver, arguments)?,
        };
        if matches!(
            target,
            CallTarget::Host(HostCall::SystemArray(
                SystemArrayCall::CopyJs | SystemArrayCall::CopyJsRange
            ))
        ) && !arguments.iter().all(analysis::effects::reads_only)
        {
            return Err(
                crate::refusals::RuleId::JavaScriptArrayCopyRequiresEffectFreeArguments.error(),
            );
        }
        let system_array_ranges: Vec<_> =
            if matches!(target, CallTarget::Host(HostCall::SystemArray(_))) {
                arguments
                    .iter()
                    .map(|argument| self.facts.integer_ranges.raw(argument.id))
                    .collect()
            } else {
                Vec::new()
            };
        // The operands of `set(source.subarray(begin, end), offset)` that the range analysis proves
        // are non-negative Int32 values, which the copy then handles without a Double.
        let proven_set_operands: Vec<bool> =
            if matches!(target, CallTarget::Host(HostCall::TypedArraySet)) {
                arguments
                    .iter()
                    .map(|argument| {
                        self.optimize_number_inputs
                            && self
                                .facts
                                .integer_ranges
                                .get(argument.id)
                                .is_some_and(|range| range.array_length())
                    })
                    .collect()
            } else {
                Vec::new()
            };
        let removal_present = receiver_expr.is_some_and(|receiver| {
            self.facts
                .element_presence(self.program.arrays_may_shrink)
                .removal_read(receiver)
        });
        let first_argument = arguments.first().map(|argument| argument.id);
        let first_origin = arguments.first().map(|argument| argument.origin);
        let integer_range = arguments
            .first()
            .and_then(|expr| self.facts.integer_ranges.get(expr.id));
        self.admit_formatter_range(target, arguments)?;
        let site_ranges = match target {
            CallTarget::Project { function, .. } => {
                Some((function, self.site_parameter_ranges(function, arguments)))
            }
            _ => None,
        };
        let index_counter = arguments
            .first()
            .is_some_and(|index| self.is_int32_counter(index));
        let fits_set = site.is_some_and(|site| self.facts.integer_ranges.set_fits(site));
        let set_in_room = site.is_some_and(|site| self.facts.integer_ranges.set_in_room(site));
        let subarray_count = matches!(target, CallTarget::Host(HostCall::TypedArraySet))
            .then(|| subarray_count(arguments, &proven_set_operands, fits_set))
            .flatten();
        let argument_exprs = arguments;
        let mut arguments = match subarray_count {
            // The end of the range is evaluated as the count it adds to the begin.
            Some(count) => {
                let mut values = Vec::with_capacity(arguments.len());
                for (index, argument) in arguments.iter().enumerate() {
                    values.push(self.expression(if index == 2 { count } else { argument })?);
                }
                values
            }
            // A conditional of exact Int32 values pushed onto an Int32-backed array merges in an
            // Int32 cell, which the store takes without converting the Double the merge would make.
            None if target == CallTarget::Host(HostCall::ArrayPush)
                && receiver.is_some_and(crate::array::int32_backed) =>
            {
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let number_as = if self.optimize_number_inputs
                        && matches!(argument.kind, ExprKind::Conditional { .. })
                        && self.int32_exact(argument)
                    {
                        NumberAs::Int32
                    } else {
                        NumberAs::Natural
                    };
                    let value = self.expression_as(argument, false, number_as);
                    values.push(value?);
                }
                values
            }
            None if self.optimize_number_inputs
                && analysis::numeric_demand::reads_argument_bits(target) =>
            {
                arguments
                    .iter()
                    .map(|argument| self.int32_wrapping_operand(argument))
                    .collect::<Result<Vec<_>>>()?
            }
            None => self.arguments(arguments)?,
        };
        let count_given =
            subarray_count.is_some() && self.set_takes_fast_path(&arguments, &proven_set_operands);
        if subarray_count.is_some() && !count_given {
            let end = self.scalar_binary(
                BinaryOperator::Addition,
                arguments[1].plain()?,
                arguments[2].plain()?,
            )?;
            arguments[2] = end.into();
        }
        if let CallTarget::Project { function, .. } = target
            && self.program.number_text == Some(function)
        {
            let [argument] = arguments[..] else {
                bail!("the Number printer takes one argument");
            };
            return self.number_text(argument).map(Some);
        }
        match target {
            CallTarget::Project { function, .. } => {
                self.call.pending_site_ranges = site_ranges;
                let yields = self.program.sliced_callees.contains(&function)
                    && !self.inlines_sliced(function);
                if yields {
                    // Its result reaches the caller as that of an awaited call does.
                    crate::async_await::require_settled(crate::async_await::completion_type(
                        self.methods[&function].return_kind,
                    ))?;
                }
                if yields && self.mode.outlined {
                    self.suspend_sync_child(target, receiver, arguments)
                } else {
                    self.invoke_project(target, receiver, arguments)
                }
            }
            CallTarget::Host(host) => {
                // Why not with `count_given`: the third operand is then the count, not the
                // value of the expression the range was proved for.
                let proven = if count_given {
                    HashSet::default()
                } else {
                    self.proven_index_operands(argument_exprs, &arguments)
                };
                let outer = std::mem::replace(&mut self.proof.index_operands, proven);
                let result = self.host_call(
                    host,
                    &HostOperands {
                        receiver,
                        receiver_expr,
                        arguments,
                        argument_exprs,
                        site,
                        demanded,
                        result_unused,
                        integer_range,
                        first_argument,
                        first_origin,
                        index_counter,
                        system_array_ranges,
                        removal_present,
                        proven_set_operands,
                        fits_set,
                        set_in_room,
                        count_given,
                    },
                );
                self.proof.index_operands = outer;
                result
            }
        }
    }
    /// The operand slots whose argument the range analysis proves is an integer in `0..=i32::MAX`.
    fn proven_index_operands(&self, arguments: &[Expr], values: &[Value]) -> HashSet<SlotId> {
        if !self.optimize_number_inputs {
            return HashSet::default();
        }
        arguments
            .iter()
            .zip(values)
            .filter(|(argument, value)| {
                value.ty == ValueType::plain(ScalarKind::Number)
                    && self
                        .facts
                        .integer_ranges
                        .get(argument.id)
                        .is_some_and(|range| range.array_length())
            })
            .map(|(_, value)| value.slot())
            .collect()
    }
    /// Materialize a shared constant result only after the regular operand emission. Why check
    /// the emitted carriers: an expression's language constant alone does not discharge an
    /// unsupported conversion at a host-call boundary.
    fn constant_string_call(
        &mut self,
        operands: &HostOperands<'_>,
        compute: impl FnOnce(
            &mut dyn FnMut(&Expr) -> Option<typeudon_hir::constant::Constant>,
        ) -> Option<typeudon_hir::constant::Constant>,
    ) -> Result<Option<Value>> {
        use typeudon_hir::constant;
        let mut operand = |expr: &Expr| {
            let emitted = operands
                .receiver_expr
                .zip(operands.receiver)
                .into_iter()
                .chain(
                    operands
                        .argument_exprs
                        .iter()
                        .zip(operands.arguments.iter().copied()),
                )
                .find_map(|(source, value)| (source.id == expr.id).then_some(value))?;
            let value = constant::closed(expr)?;
            (value.clone().into_literal().value_type() == emitted.ty).then_some(value)
        };
        let Some(value) = compute(&mut operand) else {
            return Ok(None);
        };
        let Some(expected) = operands
            .site
            .and_then(|id| self.facts.expr_types().semantic(id))
        else {
            return Ok(None);
        };
        let literal = value.into_literal();
        if !expected.accepts(literal.value_type()) {
            return Ok(None);
        }
        let value = self.literal_value(&literal);
        if value.ty == expected {
            return Ok(Some(value));
        }
        // In particular codePointAt's host result still has a Number and an undefined tag.
        let result = self.allocate(expected);
        self.copy_value(value, result)?;
        Ok(Some(result))
    }

    fn string_search_call_host(
        &mut self,
        operation: StringSearch,
        operands: &HostOperands<'_>,
    ) -> Result<Value> {
        if let Some(value) = self.constant_string_call(operands, |operand| {
            typeudon_hir::constant::string_search(
                operation,
                operands.receiver_expr,
                operands.argument_exprs,
                operand,
            )
        })? {
            return Ok(value);
        }
        self.string_search_host(operation, operands)
    }

    fn string_transform_call_host(
        &mut self,
        operation: StringTransform,
        operands: &HostOperands<'_>,
    ) -> Result<Value> {
        if let Some(value) = self.constant_string_call(operands, |operand| {
            typeudon_hir::constant::string_transform(
                operation,
                operands.receiver_expr,
                operands.argument_exprs,
                operand,
            )
        })? {
            return Ok(value);
        }
        let receiver = operands
            .receiver
            .ok_or_else(|| anyhow::anyhow!("host receiver missing"))?;
        Ok(self.string_transform(operation, receiver)?.into())
    }

    fn string_slice_call_host(&mut self, operands: &HostOperands<'_>) -> Result<Value> {
        if let Some(value) = self.constant_string_call(operands, |operand| {
            typeudon_hir::constant::string_slice(
                operands.receiver_expr,
                operands.argument_exprs,
                operand,
            )
        })? {
            return Ok(value);
        }
        let receiver = operands
            .receiver
            .ok_or_else(|| anyhow::anyhow!("host receiver missing"))?;
        Ok(self.string_slice(receiver, &operands.arguments)?.into())
    }

    fn string_from_char_code_call_host(&mut self, operands: &HostOperands<'_>) -> Result<Value> {
        if let Some(value) = self.constant_string_call(operands, |operand| {
            typeudon_hir::constant::string_from_char_code(operands.argument_exprs, operand)
        })? {
            return Ok(value);
        }
        Ok(self.string_from_char_code(&operands.arguments)?.into())
    }

    fn string_to_string_call_host(
        &mut self,
        operands: &HostOperands<'_>,
        optional_receiver: bool,
    ) -> Result<Value> {
        if let Some(value) = self.constant_string_call(operands, |operand| {
            typeudon_hir::constant::string_to_string(
                operands.receiver_expr,
                operands.argument_exprs,
                operand,
            )
        })? {
            return Ok(value);
        }
        let receiver = operands
            .receiver
            .ok_or_else(|| anyhow::anyhow!("host receiver missing"))?;
        self.string_to_string(receiver, optional_receiver)
    }

    fn string_search_host(
        &mut self,
        operation: StringSearch,
        operands: &HostOperands<'_>,
    ) -> Result<Value> {
        let arguments = &operands.arguments[..];
        let receiver = || {
            operands
                .receiver
                .ok_or_else(|| anyhow::anyhow!("host receiver missing"))
        };
        let value = match operation {
            StringSearch::CodePointAt => self.string_code_point_at(receiver()?, arguments[0])?,
            StringSearch::Repeat => {
                let proved = operands.receiver_expr.is_some_and(|receiver| {
                    analysis::exception_flow::repeat_is_proved(receiver, operands.integer_range)
                });
                self.string_repeat(receiver()?, arguments[0], proved)?
                    .into()
            }
            StringSearch::CharCodeAt | StringSearch::CharAt
                if operands
                    .receiver_expr
                    .zip(operands.first_argument)
                    .is_some_and(|(text, position)| self.text_position_proven(text, position))
                    && arguments
                        .first()
                        .is_some_and(|position| !position.ty.nullable()) =>
            {
                if operation == StringSearch::CharAt {
                    self.string_char_at_inside(receiver()?, arguments[0])?
                } else {
                    self.string_unit_at(receiver()?, arguments[0])?
                }
                .into()
            }
            StringSearch::IndexOf
            | StringSearch::Includes
            | StringSearch::StartsWith
            | StringSearch::EndsWith
            | StringSearch::CharCodeAt
            | StringSearch::CharAt
            | StringSearch::Substring
            | StringSearch::LastIndexOf
            | StringSearch::Concat
            | StringSearch::Substr => self
                .string_search(operation, receiver()?, arguments)?
                .into(),
        };
        Ok(value)
    }

    fn owner_reference_transfer(
        &mut self,
        layout: hir::OwnerReferenceLayout,
        resolve: bool,
        operands: &HostOperands<'_>,
    ) -> Result<Value> {
        let arguments = &operands.arguments[..];
        ensure!(
            (if resolve {
                (1..=2).contains(&arguments.len())
            } else {
                arguments.len() == 2
            }) && operands.receiver.is_none(),
            "owner reference operands do not match its operation"
        );
        self.owner_reference_value(layout, resolve, arguments[0], arguments.get(1).copied())
    }

    fn owner_reference_import(
        &mut self,
        view: ViewId,
        operands: &HostOperands<'_>,
    ) -> Result<Value> {
        let arguments = &operands.arguments[..];
        ensure!(
            arguments.len() == 2 && operands.receiver.is_none(),
            "owner reference import needs owner and token"
        );
        self.receive_owner_reference(view, arguments[0], arguments[1])
    }

    /// Emits a call of a host function from its evaluated operands and the proofs gathered for it.
    fn emit_math_host(
        &mut self,
        op: MathIntrinsic,
        operands: &HostOperands<'_>,
    ) -> Result<ScalarValue> {
        self.math_call(
            op,
            &operands.arguments,
            operands.integer_range.filter(|_| operands.demanded),
            operands.argument_exprs,
        )
    }

    fn host_call(&mut self, host: HostCall, operands: &HostOperands<'_>) -> Result<Option<Value>> {
        let HostOperands {
            receiver_expr,
            argument_exprs: exprs,
            site,
            result_unused,
            integer_range,
            first_argument,
            first_origin,
            index_counter,
            removal_present,
            fits_set,
            set_in_room,
            count_given,
            ..
        } = *operands;
        let arguments = &operands.arguments[..];
        let decided = self.decided(site, exprs);
        let system_array_ranges = &operands.system_array_ranges;
        let proven_set_operands = &operands.proven_set_operands;
        let receiver = || {
            operands
                .receiver
                .ok_or_else(|| anyhow::anyhow!("host receiver missing"))
        };
        self.require_conversion_row(host, arguments)?;
        let value = match host {
            HostCall::OwnerReference { layout, resolve } => {
                self.owner_reference_transfer(layout, resolve, operands)?
            }
            HostCall::OwnerReferenceReceive { view } => {
                self.owner_reference_import(view, operands)?
            }
            HostCall::OwnerReferenceReadOwner { view, kind } => {
                ensure!(
                    arguments.len() == 1 && operands.receiver.is_none(),
                    "owner reference owner read needs one token"
                );
                self.remote_reference_owner(view, kind, arguments[0])?
            }
            HostCall::OwnerReferenceReadToken { view } => {
                ensure!(
                    arguments.len() == 1 && operands.receiver.is_none(),
                    "owner reference token read needs one view"
                );
                self.remote_reference_token(view, arguments[0])?
            }
            HostCall::PromiseCellReasonValue(_)
            | HostCall::PromiseCellReasonPacket(_)
            | HostCall::PromiseCellStartedReasonPacket(_)
            | HostCall::ReasonPacketPack(_)
            | HostCall::ReasonPacketValue(_)
            | HostCall::ReasonPacketIsError
            | HostCall::ReasonPacketIsPromise
            | HostCall::ReasonPacketText
            | HostCall::PromiseReject
            | HostCall::PromiseResolve(_)
            | HostCall::PromiseCellReason
            | HostCall::PromiseExecutorCell { .. }
            | HostCall::PromiseExecutorSettle { .. }
            | HostCall::PromiseCellValue(..)
            | HostCall::PromiseStart
            | HostCall::PromiseExecutorAdopt
            | HostCall::PromiseExecutorPending
            | HostCall::PromiseExecutorResult
            | HostCall::PromiseAdopt(_)
            | HostCall::PromiseAdoptThenable { .. }
            | HostCall::PromiseCombinator { .. } => {
                self.promise_value_host(host, operands.receiver, arguments)?
            }
            HostCall::PropagateCompletion => self.propagate_completion(receiver()?)?,
            HostCall::OpaqueNarrow(_) | HostCall::OpaqueFunction(_) => {
                bail!("opaque narrowing takes its operand as the receiver")
            }
            HostCall::MapLoop(..) => bail!("unlowered Map iteration request"),
            HostCall::MapFirstKey(kind) => self.map_first_key(kind, receiver()?)?,
            HostCall::MapToArray(kind, projection) => {
                let density =
                    if site.is_some_and(|site| self.facts.array_layout.sparse_allocation(site)) {
                        ArrayDensity::Sparse
                    } else {
                        ArrayDensity::Dense
                    };
                self.map_to_array(kind, projection, receiver()?, density)?
            }
            HostCall::Map(kind, op) => {
                let storage = site.and_then(|id| self.facts.array_layout.map_array_storage(id));
                return self.map_call(kind, op, receiver()?, arguments, storage);
            }
            HostCall::DebugLog(level) => return self.log_value(arguments[0], level).map(|()| None),
            HostCall::ConsoleLog(level) => return self.log_console(arguments, exprs, level),
            HostCall::JoinStore => return self.join_store(receiver()?, arguments),
            HostCall::JoinStored => self.join_stored(receiver()?, arguments[0])?,
            HostCall::ArrayPushHole => {
                self.array_push_hole(receiver()?, arguments[0], first_argument)?;
                return Ok(None);
            }
            HostCall::ArrayLengthCheck => {
                self.array_length_proof(arguments[0], integer_range)?;
                return Ok(None);
            }
            HostCall::Math(op) => self.emit_math_host(op, operands)?.into(),
            HostCall::Mathf(op) => self.mathf_call(op, arguments)?.into(),
            HostCall::SystemString(operation) => self.string_op_call(operation, arguments)?.into(),
            HostCall::BitConverter(output) => self.bit_converter_call(output, arguments)?.into(),
            HostCall::Convert(contract) => {
                if let Some(origin) = first_origin {
                    self.why_convert_int32(contract, origin, arguments[0], integer_range);
                }
                self.convert_call(contract, arguments[0], exprs)?.into()
            }
            HostCall::Number => {
                let argument = arguments[0];
                if argument.ty == ValueType::plain(ScalarKind::Number) {
                    // The argument was already evaluated as a Double. Returning
                    // it preserves all Number values, including NaN and -0.
                    argument
                } else {
                    self.number_from_udon_int(argument)?.into()
                }
            }
            HostCall::NumberPredicate(predicate) => {
                self.number_predicate(predicate, arguments[0])?.into()
            }
            HostCall::StringFromCharCode => self.string_from_char_code_call_host(operands)?,
            HostCall::DateNow => self.date_now().into(),
            HostCall::NumberToLong { unsigned } => self
                .number_to_long(unsigned, arguments[0], integer_range)?
                .into(),
            HostCall::SystemNativeByteArray(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Byte);
            }
            HostCall::SystemInt32Array(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Int32);
            }
            HostCall::SystemBooleanArray(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Boolean);
            }
            HostCall::SystemSingleArray(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Single);
            }
            HostCall::SystemInt64Array(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Int64);
            }
            HostCall::SystemByteArray(operation) => {
                return self.byte_array_call(operation, arguments, FixedArrayCarrier::Uint8);
            }
            HostCall::List(operation) => {
                return self.list_call(
                    operation,
                    receiver()?,
                    arguments,
                    integer_range,
                    index_counter,
                );
            }
            HostCall::MinInt64 => self
                .extern_value(
                    KnownExtern::MathMinInt64Int64.signature(),
                    &[arguments[0].plain()?, arguments[1].plain()?],
                    ScalarKind::UdonLong,
                )
                .into(),
            HostCall::SystemArray(operation) => {
                self.system_array_call(operation, arguments, system_array_ranges)?;
                return Ok(None);
            }
            // A bigint operand of the native conversion is the asserted value itself.
            HostCall::BigInt(BigIntRepresentation::NativeInt32)
                if arguments[0].ty.payload == Some(PayloadKind::Scalar(ScalarKind::BigInt)) =>
            {
                let proved = first_argument.and_then(|id| self.facts.integer_ranges.raw(id));
                self.bigint_as_udon_int(arguments[0], proved)?.into()
            }
            HostCall::BigInt(representation) => self
                .bigint_call(representation, arguments[0], integer_range)?
                .into(),
            HostCall::BigIntAsUdonInt => {
                let proved = first_argument.and_then(|id| self.facts.integer_ranges.raw(id));
                self.bigint_as_udon_int(arguments[0], proved)?.into()
            }
            HostCall::UdonConvert(op) => self
                .udon_converter_call(op, arguments[0], integer_range)?
                .into(),
            HostCall::Native(NativeMember::External(member)) if member.is_static => {
                return self.external_call(member, None, arguments);
            }
            HostCall::Native(op) => return self.native_call(op, receiver()?, arguments),
            HostCall::StringSearch(operation) => {
                self.string_search_call_host(operation, operands)?
            }
            HostCall::StringTransform(operation) => {
                self.string_transform_call_host(operation, operands)?
            }
            HostCall::StringSlice => self.string_slice_call_host(operands)?,
            HostCall::StringSplit => {
                let density =
                    if site.is_some_and(|site| self.facts.array_layout.sparse_allocation(site)) {
                        ArrayDensity::Sparse
                    } else {
                        ArrayDensity::Dense
                    };
                self.string_split(receiver()?, arguments, density)?
            }
            HostCall::StringToString { optional_receiver } => {
                self.string_to_string_call_host(operands, optional_receiver)?
            }
            HostCall::ArraySlice => self.slice_call(receiver()?, arguments, &decided)?,
            HostCall::TypedArraySubarray => {
                self.typed_array_slice(receiver()?, arguments, &decided)?
            }
            HostCall::ArrayCopy => self.array_from_copy(receiver_expr, receiver()?, arguments)?,
            HostCall::ArrayConcat { .. } => self.array_concat(receiver()?, arguments)?,
            HostCall::ArrayPush => self.array_push(receiver()?, arguments)?.into(),
            HostCall::ArrayUnshift => self.array_unshift(receiver()?, arguments)?.into(),
            HostCall::ArrayPop => self.array_pop(receiver()?, removal_present)?,
            HostCall::ArrayShift => self.array_shift(receiver()?, removal_present)?,
            HostCall::ArrayRequireHoleFree | HostCall::ArrayRequireUniformUnset => {
                self.require_hole_free_layout(
                    receiver()?,
                    receiver_expr,
                    host == HostCall::ArrayRequireUniformUnset,
                )?;
                return Ok(None);
            }
            HostCall::ArrayIndexOccupied => {
                self.array_index_occupied(receiver()?, arguments[0])?.into()
            }
            HostCall::ArrayRequireNoStoredUndefined
            | HostCall::ArrayRequireNoUndefinedStoredHere => {
                let typed = host == HostCall::ArrayRequireNoUndefinedStoredHere;
                self.require_no_stored_undefined(receiver()?, receiver_expr, typed)?;
                return Ok(None);
            }
            HostCall::ArrayRequireNeverLacking => {
                self.require_never_lacking_value(&receiver()?, receiver_expr)?;
                return Ok(None);
            }
            HostCall::ArrayRequireDense => {
                let proved = receiver()?.density() == ArrayDensity::Dense;
                self.require_array_proof(ProofRule::HoleFree, proved, "this call requires an array proved to have no holes or undefined elements: a hole is skipped (and moved to the end by `sort`) while a stored undefined is an element, and one flag stands for both")?;
                return Ok(None);
            }
            HostCall::ArrayRequireIndexOnlyKeys => {
                self.require_index_only_keys(receiver()?, receiver_expr)?;
                return Ok(None);
            }
            HostCall::TypedArraySet => {
                self.typed_array_set(
                    receiver()?,
                    arguments,
                    proven_set_operands,
                    fits_set,
                    set_in_room,
                    count_given,
                )?;
                return Ok(None);
            }
            HostCall::ArrayReverse => self.array_reverse(receiver()?)?,
            HostCall::ArrayCopyWithin => {
                self.array_copy_within(receiver()?, arguments, &decided)?
            }
            HostCall::ArrayFill => {
                let fresh_length = receiver_expr.and_then(|r| self.constructed_length(r));
                self.array_fill(receiver()?, arguments, fresh_length, &decided)?
            }
            HostCall::ArrayJoin => {
                let array = receiver()?;
                self.array_join(array, arguments.first().copied())?.into()
            }
            HostCall::ArrayLastIndexOf => {
                let array = receiver()?;
                let slots = self.unset_slots(array, receiver_expr);
                self.array_search(array, arguments, true, slots)?.into()
            }
            HostCall::ArrayIncludes => {
                let array = receiver()?;
                self.array_includes(array, arguments)?.into()
            }
            HostCall::ArrayIndexOf => {
                let array = receiver()?;
                if matches!(array.ty.payload, Some(PayloadKind::Array(_))) {
                    let slots = self.unset_slots(array, receiver_expr);
                    self.array_search(array, arguments, false, slots)?.into()
                } else {
                    self.external_array_index_of(array, arguments[0])?.into()
                }
            }
            HostCall::ArraySplice if result_unused && arguments.len() == 1 => {
                match self.array_truncate(receiver()?, arguments[0])? {
                    Some(()) => return Ok(None),
                    None => self.array_splice(receiver()?, arguments)?,
                }
            }
            HostCall::ArraySplice => self.array_splice(receiver()?, arguments)?,
        };
        Ok(Some(value))
    }
    /// A consumer that skips holes must not skip an explicitly stored undefined.
    fn require_no_stored_undefined(
        &mut self,
        array: Value,
        receiver: Option<&Expr>,
        typed: bool,
    ) -> Result<()> {
        let proved = array.density() == ArrayDensity::Dense
            || receiver.is_some_and(|expression| {
                let layout = &self.facts.array_layout;
                layout.never_given_undefined(expression)
                    || typed && layout.never_given_undefined_here(expression)
            });
        self.require_array_proof(ProofRule::HoleFree, proved, "this call skips absent elements as holes, but the array may be given an `undefined` element, which Node visits: test a value before storing it (`const v = a[i]; if (v !== undefined) ...`), or declare the array `(T | undefined)[]`")
    }

    /// Positions-only enumeration can omit no other own key. This is a
    /// layout proof of the evaluated receiver, never a runtime key test.
    fn require_index_only_keys(&mut self, array: Value, receiver: Option<&Expr>) -> Result<()> {
        let proved = matches!(array.ty.payload, Some(PayloadKind::Array(_)))
            && receiver.is_some_and(|array| self.facts.array_layout.property_free_at(array));
        self.require_array_proof(
            ProofRule::ArrayIndexOnlyKeys, proved,
            "positions-only array key enumeration requires an array proved to have no non-index own properties",
        )
    }

    /// The proof a loop asked of the array it walks, which emits nothing.
    /// Proof-only layout operations emit no code, unlike the runtime occupancy query.
    fn require_hole_free_layout(
        &mut self,
        array: Value,
        receiver_expr: Option<&Expr>,
        uniform_unset: bool,
    ) -> Result<()> {
        let slots = self.unset_slots(array, receiver_expr);
        let proved = slots == UnsetSlots::Stored
            || (uniform_unset
                && matches!(
                    array.ty.payload,
                    Some(PayloadKind::Array(ArrayElementKind::Scalar(_)))
                )
                && slots == UnsetSlots::StoredPrefix(0));
        self.require_array_proof(ProofRule::HoleFree, proved, "this call requires an array proved to have no holes: a hole is skipped while a stored undefined is an element, and one flag stands for both")
    }

    fn require_array_proof(&mut self, rule: ProofRule, proved: bool, refusal: &str) -> Result<()> {
        if !proved {
            self.admit(rule, false, || refusal.to_string())?;
        }
        Ok(())
    }
    /// `require_never_lacking` for the array a value holds.
    pub(super) fn require_never_lacking_value(
        &mut self,
        array: &Value,
        expr: Option<&Expr>,
    ) -> Result<()> {
        let storage = match array.ty.payload {
            Some(PayloadKind::Array(element)) => Some((array.density(), element)),
            _ => None,
        };
        self.require_never_lacking(storage, expr)
    }
    /// A read of an element at a type that rules `undefined` out takes only an array no element
    /// is missing from. Why the storage class of an array of references is no proof: one made by
    /// `new Array(n)` is dense and holds a `null` in every hole.
    pub(super) fn require_never_lacking(
        &mut self,
        storage: Option<(ArrayDensity, ArrayElementKind)>,
        array: Option<&Expr>,
    ) -> Result<()> {
        // A dense array of scalars has no presence flags, so no position of it can be empty.
        let proved = storage.is_some_and(|(density, element)| {
            density == ArrayDensity::Dense && !element.is_reference()
        }) || array
            .is_some_and(|array| self.facts.array_layout.never_lacks_an_element(array));
        self.require_array_proof(ProofRule::HoleFree, proved, "this reads an element as a type without `undefined`, but the array may lack one (a hole, or an `undefined` stored in it): fill every position before reading it, or declare the array `(T | undefined)[]` and test the element")
    }
    /// What turns each hole of `source` into a present `undefined`, a spread and `Array.from`,
    /// takes only an array proved to hold neither a hole nor a stored `undefined`: one flag stands
    /// for both, so the copy could not keep the element apart from a hole. The layout analysis
    /// answers which arrays those are (`hole_free_to_copy`).
    pub(super) fn require_copy_hole_free(
        &mut self,
        source: Option<&Expr>,
        value: Value,
        rule: crate::refusals::RuleId,
        refusal: &str,
    ) -> Result<()> {
        let element = match value.ty.payload {
            Some(PayloadKind::Array(kind)) => Some(kind),
            _ => None,
        };
        if value.density() == ArrayDensity::Dense
            || self.facts.array_layout.hole_free_to_copy(source, element)
        {
            return Ok(());
        }
        // Sparse storage alone does not prove a hole. Symbolic validation visits
        // bodies outside the layout solve too. Retained frames must discharge
        // the copy obligation with their actual presence facts.
        if self.mode.validating {
            self.defer(ProofRule::ArrayCopyDensity);
            return Ok(());
        }
        Err(crate::refusals::reject(
            rule,
            format_args!(
                "{refusal}: Node makes each hole a present undefined element; create the array with its length (`new Array<number>(n).fill(0)`) and store only inside it (`const i = ...; if (Number.isInteger(i) && i >= 0 && i < a.length) a[i] = v`)"
            ),
        ))
    }
    fn array_from_copy(
        &mut self,
        source: Option<&Expr>,
        value: Value,
        arguments: &[Value],
    ) -> Result<Value> {
        self.require_copy_hole_free(
            source,
            value,
            crate::refusals::RuleId::ArrayFromCopiesOnlyAnArrayWithout,
            "Array.from copies only an array without holes",
        )?;
        self.array_slice(value, arguments, &Default::default())
    }
    /// `slice` of an array or of a typed array.
    fn slice_call(
        &mut self,
        value: Value,
        arguments: &[Value],
        decided: &slice::Decided,
    ) -> Result<Value> {
        if matches!(value.ty.payload, Some(PayloadKind::TypedArray(_))) {
            self.typed_array_slice(value, arguments, decided)
        } else {
            self.array_slice(value, arguments, decided)
        }
    }
    /// The range facts of the call at `site` over its argument expressions.
    fn decided(&self, site: Option<ExprId>, arguments: &[Expr]) -> slice::Decided {
        let ranges = &self.facts.integer_ranges;
        slice::Decided {
            inside: arguments
                .iter()
                .map(|argument| ranges.bound_within(argument.id))
                .collect(),
            ordered: site.is_some_and(|site| ranges.range_fits(site)),
        }
    }
    /// Empties the presence variable an array parameter was read from. It holds what the last caller
    /// wrote, and a caller that writes the positions only (UdonSharp) must not be read with those
    /// holes. `Get` of a field is a copy, so the field is named by the expression.
    fn empty_presence(&mut self, source: Option<&Expr>) {
        if let Some(Expr {
            kind:
                ExprKind::Get {
                    target: FieldTarget::Behavior(field),
                    receiver: None,
                },
            ..
        }) = source
            && let Some(place) = self.storage.fields.get(field).copied()
        {
            let null = self.null_object();
            self.copy(null, place.value.slot());
        }
    }

    pub(super) fn construct(
        &mut self,
        target: NewTarget,
        arguments: &[Expr],
        id: ExprId,
    ) -> Result<Option<Value>> {
        let length_range = arguments
            .first()
            .and_then(|e| self.facts.integer_ranges.get(e.id));
        let presence_source = arguments.get(1);
        let hole_free = arguments
            .first()
            .is_some_and(|array| self.facts.array_layout.hole_free_at(array));
        let arguments = self.arguments(arguments)?;
        match target {
            NewTarget::Builtin(kind, name) => {
                self.builtin_construct(kind, name, &arguments).map(Some)
            }
            NewTarget::Map(kind) => self.map_construct(kind).map(Some),
            NewTarget::TypedArray(kind) => self
                .typed_array_construct(kind, &arguments, length_range)
                .map(Some),
            NewTarget::TypedArrayLiteral(kind) => {
                self.typed_array_literal(kind, &arguments).map(Some)
            }
            NewTarget::ArrayFromNative(kind) => {
                // Why the label follows the analysis: the place the copy is stored in keeps one
                // density capability, and a field that other arrays widen holds this one too.
                let density = if self.facts.array_layout.sparse_allocation(id) {
                    ArrayDensity::Sparse
                } else {
                    ArrayDensity::Dense
                };
                self.copy_native_array_to_array(arguments[0], kind, density)
                    .map(Some)
            }
            NewTarget::ArrayFromNativeNulls => self
                .copy_native_array_to_nullable_array(arguments[0])
                .map(Some),
            NewTarget::NativeArrayOfNulls => self
                .copy_nullable_array_to_native_array(arguments[0])
                .map(Some),
            NewTarget::ArrayFromNativeElements(kind) => {
                let array = self.copy_native_arrays_to_array(arguments[0], arguments[1], kind)?;
                self.empty_presence(presence_source);
                Ok(Some(array))
            }
            NewTarget::ArrayFromBoxedElements(element) => {
                let array = self.copy_boxed_arrays_to_array(arguments[0], arguments[1], element)?;
                self.empty_presence(presence_source);
                Ok(Some(array))
            }
            NewTarget::JaggedPositions => self.jagged_to_wire(arguments[0], false).map(Some),
            NewTarget::JaggedPresence => self.jagged_to_wire(arguments[0], true).map(Some),
            NewTarget::ArrayFromJagged(element) => {
                let array = self.jagged_from_wire(arguments[0], arguments[1], element)?;
                self.empty_presence(presence_source);
                Ok(Some(array))
            }
            NewTarget::BoxedArrayOfElements => {
                self.copy_array_elements_to_boxed(arguments[0]).map(Some)
            }
            NewTarget::NativeArrayOfElements(kind) => self
                .copy_array_elements_to_native(arguments[0], kind)
                .map(Some),
            NewTarget::NativeArrayOfPositions(kind) => self
                .copy_array_positions_to_native(arguments[0], kind)
                .map(Some),
            NewTarget::NativeArrayOfPresence => {
                self.copy_array_presence_to_native(arguments[0]).map(Some)
            }
            NewTarget::JoinTexts => self.join_texts(arguments[0]).map(Some),
            NewTarget::NativeArray(kind) => self
                .native_array_construct(kind, &arguments, length_range, hole_free)
                .map(Some),
            NewTarget::List(kind) => self
                .list_construct(kind, &arguments, length_range)
                .map(Some),
            NewTarget::ListOf(kind) => self.list_of(kind, &arguments).map(Some),
            NewTarget::ListFromNative(kind, known) => {
                self.list_from_native(kind, known, &arguments).map(Some)
            }
            NewTarget::Ready(shape) => self.ready_construct(shape, &arguments).map(Some),
            NewTarget::Constructor { function, .. } => self.invoke(function, arguments),
            NewTarget::Native(kind) => self.native_construct(kind, &arguments).map(Some),
            NewTarget::Array(kind) => {
                // Why not an array of null holes: its holes are `undefined` in Node, but an unset
                // presence flag of this array reads as `null`. `filled_array_construct` takes the
                // one form whose holes nothing can read.
                if !(!kind.null_holes()) {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::NewArrayLengthOfAnArrayWith,
                        format_args!(
                            "new Array(length) of an array with null elements is not supported"
                        ),
                    ));
                };
                let hole_free =
                    !kind.is_reference() && self.facts.array_layout.fresh_array_hole_free(id);
                let storage = if self.facts.array_layout.sparse_host_constructor(id) {
                    ArrayDensity::Sparse
                } else if hole_free {
                    ArrayDensity::Dense
                } else {
                    ArrayDensity::Unknown
                };
                self.array_construct(kind, arguments[0], length_range, storage)
                    .map(Some)
            }
        }
    }
    /// `new Array<T | null>(n)` as the receiver of a `fill` given only its value: the fill writes
    /// every position before anything else can read the array, so no hole of it is ever observed.
    /// An array of references is then dense, which `array_fill` enforces by refusing a value that
    /// may be `undefined` for a dense array.
    /// The length of `new Array(length)` when the range analysis proves it one constant that a
    /// doubling fill unrolls.
    fn constructed_length(&self, receiver: &Expr) -> Option<u32> {
        let ExprKind::New {
            target: NewTarget::Array(_),
            arguments,
        } = &receiver.kind
        else {
            return None;
        };
        let [length] = arguments.as_slice() else {
            return None;
        };
        let range = self.facts.integer_ranges.get(length.id)?;
        (range.min == range.max && (1..=1 << 12).contains(&range.min))
            .then(|| u32::try_from(range.min).ok())
            .flatten()
    }
    fn filled_array_construct(&mut self, kind: ArrayElementKind, length: &[Expr]) -> Result<Value> {
        let range = length
            .first()
            .and_then(|e| self.facts.integer_ranges.get(e.id));
        let length = self.arguments(length)?;
        // Why only the scalar kinds are dense at allocation: an array of references is relabelled
        // below, as before, and one of null elements keeps its presence cell.
        let dense = !kind.null_holes() && !kind.is_reference();
        let storage = if dense {
            ArrayDensity::Dense
        } else {
            ArrayDensity::Unknown
        };
        let mut array = self.array_construct(kind, length[0], range, storage)?;
        if kind.is_reference() {
            array.array_density = ArrayDensity::Dense;
        }
        Ok(array)
    }
}

/// The operand of `begin + count` that `set(source.subarray(begin, begin + count), offset)` has as
/// its end, when the range analysis proves the copy fits and both its bounds are Int32 values.
/// Why the end is not needed then: the range of the copy is `end - begin`, which is `count`
/// exactly, as neither the sum nor the difference leaves Int32; and the count is evaluated in
/// the end's place so that the sum is not computed to be subtracted again. Why the count must
/// be effect-free: it is evaluated once where the original read the begin a second time.
fn subarray_count<'a>(arguments: &'a [Expr], proven: &[bool], fits: bool) -> Option<&'a Expr> {
    let [_, begin, end, _] = arguments else {
        return None;
    };
    if !fits || !proven.get(1).copied().unwrap_or(false) || !proven.get(2).copied().unwrap_or(false)
    {
        return None;
    }
    let ExprKind::Binary {
        operator: BinaryOperator::Addition,
        left,
        right,
    } = &end.kind
    else {
        return None;
    };
    let count = if typeudon_hir::actions::same_storage(left, begin) {
        right
    } else if typeudon_hir::actions::same_storage(right, begin) {
        left
    } else {
        return None;
    };
    analysis::effects::reads_only(count).then_some(&**count)
}
