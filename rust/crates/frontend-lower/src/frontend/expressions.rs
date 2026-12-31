use super::labeled::ReturnedCell;
use super::*;
use crate::check::SourceOffset;
use oxc_allocator::{GetAddress, UnstableAddress};
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan, Site};
use typeudon_frontend_registration::wrappers;

impl Builder<'_> {
    /// The type of an operand read into a constant. Why text for a converted number: the lowering
    /// converts where the source writes the operand of a template or of a string `+`, which is the
    /// initializer of the constant, not its read.
    pub(super) fn spilled_type(
        &self,
        origin: oxc_span::Span,
        value: oxc_span::Span,
    ) -> Result<h::ValueType> {
        if self.number_text.is_some()
            && InstanceSpan::from_oxc(value)
                .is_some_and(|span| self.checked.converts_number_to_text(span))
        {
            return Ok(h::ValueType::plain(h::ScalarKind::String));
        }
        self.checked
            .erased
            .spilled_operands
            .get(&crate::check::SourceSpan {
                start: origin.start,
                end: origin.end,
            })
            .copied()
            .ok_or_else(|| anyhow::anyhow!("spilled operand lacks checked type"))
    }
    pub(super) fn expr(&mut self, e: &Expression<'_>) -> Result<h::Expr> {
        self.expr_for(e, h::NumberTextUsage::Value)
    }
    /// `value` converted from the native value of its brand, where the check recorded that `e`
    /// widens it to `bigint`.
    fn widened_integer(&mut self, e: &Expression<'_>, value: h::Expr) -> h::Expr {
        let site = Site::of_oxc_expr(e);
        if !self.checked.host_calls.widened_integers.contains(&site) {
            return value;
        }
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::BigInt(
                    h::BigIntRepresentation::DecimalString,
                )),
                receiver: None,
                arguments: vec![value],
            },
            e.span(),
        )
    }
    /// Keeps what the check recorded of `e`, when it reads a Unity object, for the node it was
    /// lowered to.
    fn note_unity_read(&mut self, e: &Expression<'_>, id: h::ExprId) {
        // A call is here for a member read that was rewritten into a getter call.
        if !matches!(
            e,
            Expression::Identifier(_)
                | Expression::StaticMemberExpression(_)
                | Expression::ComputedMemberExpression(_)
                | Expression::AwaitExpression(_)
                | Expression::CallExpression(_)
        ) {
            return;
        }
        let span = crate::check::SourceSpan {
            start: e.span().start,
            end: e.span().end,
        };
        if let Some(site) = InstanceSpan::from_oxc(e.span()) {
            if self.checked.unity_reads.contains(&site) {
                self.unity_reads.insert(id);
            }
            if self.checked.captured_unity_reads.contains(&site) {
                self.captured_unity_reads.insert(id);
            }
            if self.checked.captured_narrowed_reads.contains(&site) {
                self.captured_narrowed_reads.insert(id);
            }
        }
        if self.checked.capture_creations.contains(&span) {
            self.capture_creations.insert(id, span.start);
        }
        if self.checked.written_calls.contains(&span) {
            self.written_calls.insert(id);
        }
    }

    /// The typed check decides if this node requests Number text. The authored parent
    /// operator, not the node's span or its syntax in isolation, decides how it uses it.
    fn expr_for(&mut self, e: &Expression<'_>, usage: h::NumberTextUsage) -> Result<h::Expr> {
        // A read of a set iterator is a value like any other: the text conversions and the
        // coercions below apply to it.
        let iterated = self.set_iterator_read(e)?;
        if iterated.is_none()
            && self.checked.host_calls.array_text_at(e.span()).is_some()
            && let Some(result) = self.hoisted.remove(&callbacks::text_key(e))
        {
            return Ok(self.synthetic(h::ExprKind::Local(result), e.span()));
        }
        if iterated.is_none()
            && let Some(held) = self.held_operands.remove(&(e.span().start, e.span().end))
        {
            return Ok(self.synthetic(h::ExprKind::Local(held), e.span()));
        }
        if iterated.is_none()
            && let Some(read) = self.read_spilled_receiver(e.span())
        {
            return Ok(read);
        }
        let mut value = match iterated {
            Some(read) => read,
            None => self
                .expr_inner(e, usage)
                .map_err(|error| located(error, "expression", e.span()))?,
        };
        self.record_checked_direct_call(e, &value);
        value = self.widened_integer(e, value);
        // Why the checker's types are keyed by this node and not by what `expr` returns: the
        // wrappers added below (text conversions, view coercions) share the span of the operand
        // but hold another type.
        let mut checked_node = value.id;
        if let Some(site) = InstanceSpan::from_oxc(e.span())
            && let Some(&(view, id)) = self.checked.view_facts.text_view_calls.get(&site)
        {
            let function = self.view_helper(view, id, None)?;
            value = self.synthetic(Self::helper_call(function, vec![value]), e.span());
            if let h::ViewMember::Method {
                result: h::ReturnKind::Value(result),
                ..
            } = self.checked.view_facts.views[&view].members[&id]
            {
                value = self.primitive_conversion_text(value, result, usage)?;
            }
        }
        if let Some(target) = self
            .checked
            .project_calls
            .template_text_methods
            .get(&Site::of_oxc_expr(e))
            .copied()
        {
            if value.direct_catch().is_some() {
                value = self.synthetic(
                    h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::ReasonPacketValue(
                            h::ValueType::object(target.shape),
                        )),
                        receiver: Some(Box::new(value)),
                        arguments: Vec::new(),
                    },
                    e.span(),
                );
            }
            let may_be_absent = match &value.kind {
                h::ExprKind::Index(_) => true,
                h::ExprKind::Local(binding) => self.element_locals.contains(binding),
                _ => false,
            };
            value = if may_be_absent {
                self.element_text(target, value)?
            } else {
                let value = self.synthetic(
                    h::ExprKind::Call {
                        target: Self::text_method(target),
                        receiver: Some(Box::new(value)),
                        arguments: Vec::new(),
                    },
                    e.span(),
                );
                match self
                    .checked
                    .project_calls
                    .method_signatures
                    .get(&SourceOffset(target.method))
                    .map(|signature| signature.return_kind)
                {
                    Some(crate::check::ReturnKind::Value(result)) => {
                        self.primitive_conversion_text(value, result, usage)?
                    }
                    _ => value,
                }
            };
        }
        if matches!(value.kind, h::ExprKind::Index(_))
            && self
                .checked
                .arrays
                .late_capture_reads
                .contains(&Site::of_oxc_expr(e))
        {
            self.asserted_reads.insert(value.id);
            self.filled_reads.insert(value.id);
        }
        if let Expression::StaticMemberExpression(member) = e
            && matches!(
                value.kind,
                h::ExprKind::Get {
                    target: h::FieldTarget::Object { .. },
                    ..
                }
            )
            && let site = typeudon_frontend_registration::site::Site::of_oxc(member)
            && self
                .checked
                .object_facts
                .asserted_field_reads
                .contains_key(&site)
        {
            self.asserted_reads.insert(value.id);
            self.marked_record_reads.insert(site);
        }
        // A read of a getter is a call of its method by now; the narrowing is recorded at the
        // property name the call keeps.
        if let Expression::CallExpression(call) = e
            && call.arguments.is_empty()
            && let Expression::StaticMemberExpression(member) = &call.callee
            && let Some(&shape) = self
                .checked
                .view_facts
                .view_property_downcasts
                .get(&SourceOffset(member.property.span.start))
            && self
                .checked
                .view_facts
                .view_class_receivers
                .contains(&SourceOffset(member.property.span.start))
        {
            value = self.synthetic(
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                },
                e.span(),
            );
        }
        if let Expression::CallExpression(call) = e
            && self
                .checked
                .host_calls
                .started_async_calls
                .contains(&Site::of_oxc_call(call))
        {
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            value = h::Expr {
                id,
                origin: value.origin,
                kind: h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseStart),
                    receiver: Some(Box::new(value)),
                    arguments: Vec::new(),
                },
            };
        }
        self.note_unity_read(e, value.id);
        self.note_narrowing_test(e, &value);
        if Self::is_read(e) {
            self.reference_of(e.span(), value.id);
        }
        self.note_store(e, &value);
        if Self::is_read(e)
            && let Some(site) = InstanceSpan::from_oxc(e.span())
            && self.narrow_read(site, &mut value)
        {
            // Why here: the narrowing holds the operand's checked type, which is the one the
            // checker recorded for the span.
            checked_node = value.id;
        }
        if let Some(narrowed) = self.narrowed_element(e, &value) {
            checked_node = value.id;
            value = narrowed;
        }
        if let Expression::Identifier(identifier) = e
            && let Some(&conversion) = self.checked.object_facts.tuple_conversions.get(
                &typeudon_frontend_registration::site::Site::of_oxc_span(identifier.span),
            )
        {
            value = self.tuple_conversion(value, conversion, identifier.span)?;
        }
        let site = InstanceSpan::from_oxc(e.span());
        if let Some(site) = site.and_then(|span| self.generated.number_text_site(e.address(), span))
        {
            value = self.apply_number_text(site, value, usage)?;
        }
        if let Expression::Identifier(name) = e
            && let Some(&shape) = self
                .checked
                .view_facts
                .variant_values
                .get(&Site::of_oxc_ident(name))
        {
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            value = h::Expr {
                id,
                origin: value.origin,
                kind: h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                },
            };
        }
        let before_coercion = value.id;
        let coercion_span = crate::check::SourceSpan {
            start: e.span().start,
            end: e.span().end,
        };
        let value = if self.skip_view_coercions.contains(&coercion_span) {
            value
        } else if let Some(view) = self.checked.view_facts.view_coercions.get(&coercion_span) {
            self.coerce_view(value, *view)
        } else {
            value
        };
        // After the coercion: the density analysis asks about the expression that is stored,
        // which is the view conversion and not the value under it. A conversion of a value that
        // is already absent (the inner expression under an erased wrapper) is absent as well.
        if site.is_some_and(|span| self.checked.absent_values.contains(&span))
            || self.absent_exprs.contains(&before_coercion)
        {
            self.absent_exprs.insert(value.id);
        } else if matches!(value.kind, h::ExprKind::Local(_))
            && site.is_some_and(|span| self.checked.present_values.contains(&span))
        {
            self.present_exprs.insert(value.id);
        }
        if let Some(&length) = site.and_then(|span| self.checked.tuple_rows.get(&span)) {
            self.tuple_rows.insert(value.id, length as usize);
        } else if let h::ExprKind::Local(binding) = &value.kind
            && let Some(&length) = self.tuple_roots.get(binding)
        {
            self.tuple_rows.insert(value.id, length);
        }
        if let Some(&ty) = self.checked.operand_types.get(&crate::check::SourceSpan {
            start: e.span().start,
            end: e.span().end,
        }) {
            // Why the innermost type wins: the lowering erases a wrapper (`as`, `!`, parentheses)
            // and returns the inner node, which the emitter typed by what it holds.
            self.operand_types.entry(checked_node).or_insert(ty);
        }
        if self.slot_zero_read(e.span()) {
            self.record_slot_zero_read(checked_node, value.id);
        }
        if let Expression::AssignmentExpression(assignment) = e
            && matches!(value.kind, h::ExprKind::Assign { .. })
            && let Some(&ty) = self.checked.operand_types.get(&crate::check::SourceSpan {
                start: assignment.left.span().start,
                end: assignment.left.span().end,
            })
        {
            self.target_types.insert(value.id, ty);
        }
        Ok(value)
    }

    /// Records the direct call of a project function or method that `e` lowered to.
    fn record_checked_direct_call(&mut self, e: &Expression<'_>, value: &h::Expr) {
        // Only the lowered call itself owns this witness. Wrapping it in a conversion below must
        // not attach the witness to the conversion's different expression identity.
        if let (
            Expression::CallExpression(call),
            h::ExprKind::Call {
                target:
                    h::CallTarget::Project {
                        function,
                        kind,
                        shape,
                    },
                receiver,
                arguments,
            },
        ) = (e, &value.kind)
        {
            let site = Site::of_oxc_call(call);
            if let Some(fact) = self.checked.project_calls.behaviour_calls.get(&site)
                && let Some((selection, fragment)) =
                    super::number_slots::checked_fragment(fact, self.type_id_prefixes)
            {
                self.checked_direct_calls
                    .record_behaviour(value, *function, arguments, selection, fragment);
            }
            let recorded = match (kind, shape, receiver) {
                (h::CallableKind::FreeFunction, None, None)
                    if self
                        .checked
                        .project_calls
                        .function_calls
                        .get(&site)
                        .is_some_and(|&selected| {
                            self.ordinary_project_callee(call, selected) == Some(*function)
                        })
                        || self.ordinary_declarations.get(function).is_some_and(
                            |declaration| {
                                self.normalized.ordinary_generated_callee(
                                    call,
                                    *declaration,
                                    *function,
                                ) == Some(*function)
                            },
                        ) =>
                {
                    self.checked_direct_calls.record_free(value.id, *function);
                    true
                }
                (h::CallableKind::StaticMethod, None, None)
                    if self
                        .checked
                        .project_calls
                        .static_calls
                        .get(&site)
                        .and_then(|call| call.ordinary())
                        == Some(*function) =>
                {
                    let entrance = self
                        .checked
                        .project_calls
                        .static_default_calls
                        .get(&site)
                        .map(|&entrances| h::CheckedEntrance {
                            source_start: site.start(),
                            entrances,
                        });
                    self.checked_direct_calls
                        .record_static_entry(value.id, *function, entrance);
                    true
                }
                (h::CallableKind::InstanceMethod, None, None)
                    if self
                        .checked
                        .project_calls
                        .ordinary_method_target(site, false)
                        == Some(*function) =>
                {
                    self.checked_direct_calls
                        .record_instance(value.id, *function);
                    true
                }
                (h::CallableKind::ObjectMethod, Some(shape), Some(receiver))
                    if site.instance() == 0
                        && let Expression::StaticMemberExpression(member) =
                            call.callee.without_parentheses()
                        && !self
                            .checked
                            .project_calls
                            .receiverless_method_calls
                            .contains(&Site::of_oxc(member))
                        && let Some(&(target, entrances)) =
                            self.checked.project_calls.fixed_object_calls.get(&site)
                        && target.shape == *shape
                        && h::FunctionId(target.method) == *function
                        && self
                            .checked
                            .project_calls
                            .object_method_calls
                            .get(&Site::of_oxc(member))
                            .map_or_else(
                                || {
                                    self.checked
                                        .project_calls
                                        .ordinary_method_target(site, false)
                                        == Some(*function)
                                },
                                |registered| *registered == target,
                            ) =>
                {
                    self.checked_direct_calls.record_object(
                        value.id,
                        *function,
                        h::CheckedReceiver {
                            expression: receiver.id,
                            shape: *shape,
                        },
                        h::CheckedEntrance {
                            source_start: site.start(),
                            entrances,
                        },
                    );
                    true
                }
                _ => false,
            };
            // A packed rest argument is also an ordinary lowered parameter. Use the table
            // that performs the pack rather than guessing from the HIR array type.
            if recorded
                && !self.rest_parameters.contains_key(function)
                && call.arguments.len() == arguments.len()
                && call
                    .arguments
                    .iter()
                    .all(|argument| !matches!(argument, Argument::SpreadElement(_)))
            {
                self.checked_direct_calls
                    .record_fixed_arguments(value.id, *kind, *function, arguments);
            }
        }
    }

    fn record_slot_zero_read(&mut self, checked_node: h::ExprId, value: h::ExprId) {
        // The stored array still admits `undefined` at later indexes; this read of slot 0 does
        // not. `asserted_reads` is the existing present-element wrapper, not a generated `!` in
        // the source.
        self.present_exprs.insert(value);
        self.asserted_reads.insert(value);
        self.operand_types
            .entry(checked_node)
            .or_insert(h::ValueType::plain(h::ScalarKind::String));
    }

    /// The checked selected method's result, not the source object's type,
    /// supplies the ordinary Number-printer contract. Keep addition's
    /// delayed conversion usage so its other operand is evaluated first.
    pub(super) fn primitive_conversion_text(
        &mut self,
        value: h::Expr,
        result: h::ValueType,
        usage: h::NumberTextUsage,
    ) -> Result<h::Expr> {
        let number = result == h::ValueType::plain(h::ScalarKind::Number);
        let mixed_number = matches!(result.payload, Some(h::PayloadKind::Mixed(kinds)) if kinds.contains(h::ScalarKind::Number));
        if !number && !mixed_number {
            return Ok(value);
        }
        if self.number_text.is_none() {
            if self.ask_printer_for_conversions {
                return Err(typeudon_hir::Unsupported::ask(
                    typeudon_hir::DYNAMIC_NUMBER_TEXT,
                ));
            }
            return Ok(value);
        }
        if !number {
            return Ok(value);
        }
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        Ok(h::Expr {
            id,
            origin: value.origin,
            kind: h::ExprKind::NumberText {
                value: Box::new(value),
                present: false,
                usage,
            },
        })
    }

    fn apply_number_text(
        &mut self,
        span: InstanceSpan,
        mut value: h::Expr,
        usage: h::NumberTextUsage,
    ) -> Result<h::Expr> {
        if self.number_text.is_none()
            && self.ask_printer_for_conversions
            && self.checked.mixed_number_text_operands.contains(&span)
        {
            return Err(typeudon_hir::Unsupported::ask(
                typeudon_hir::DYNAMIC_NUMBER_TEXT,
            ));
        }
        // Why apart: the backend converts a `bigint` itself, so no printer is asked for.
        if self.checked.bigint_text_receivers.contains(&span) {
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            return Ok(h::Expr {
                id,
                origin: value.origin,
                kind: h::ExprKind::NumberText {
                    value: Box::new(value),
                    present: true,
                    usage: h::NumberTextUsage::Value,
                },
            });
        }
        let strict = self.checked.strict_number_text_operands.contains(&span);
        if self.checked.number_text_operands.contains(&span)
            || strict
            || self.checked.nullable_number_text_operands.contains(&span)
        {
            if self.number_text.is_none() {
                if self.ask_printer_for_conversions {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                }
            } else {
                // A negative constant is a negation of a literal that both start and end where the
                // operand does, so the literal was wrapped too; the text of the whole is wanted.
                if let h::ExprKind::Unary { argument, .. } = &mut value.kind
                    && let h::ExprKind::NumberText { value: inner, .. } = &mut argument.kind
                    && argument.origin == value.origin
                {
                    let inner = std::mem::replace(
                        &mut **inner,
                        h::Expr {
                            id: h::ExprId(0),
                            origin: value.origin,
                            kind: h::ExprKind::This,
                        },
                    );
                    **argument = inner;
                }
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                value = h::Expr {
                    id,
                    origin: value.origin,
                    kind: h::ExprKind::NumberText {
                        value: Box::new(value),
                        present: strict,
                        usage: if strict {
                            h::NumberTextUsage::Value
                        } else {
                            usage
                        },
                    },
                };
            }
        }
        Ok(value)
    }

    fn slot_zero_read(&self, span: oxc_span::Span) -> bool {
        // The checker records the same token span the rest of lowering uses (`skip_trivia` on
        // the tsrs start, oxc already at the first token). A shared start or end is a neighbor
        // (`found`, `found[0].length`), not this read.
        self.checked
            .exec_slot_zero_reads
            .contains(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            })
    }

    /// Marks an expression whose value nobody reads: a postfix update there keeps no old value.
    pub(super) fn discards(&mut self, expression: &Expression<'_>) {
        match transparent(expression) {
            Expression::UpdateExpression(update) => self.unused_update = Some(update.span.start),
            Expression::AssignmentExpression(assignment) => {
                self.unused_update = Some(assignment.span.start);
            }
            _ => {}
        }
    }

    /// The expression of an expression statement. A call of an async function whose Promise is
    /// dropped starts the function and waits for nothing, which is what `call().then(() => {})`
    /// does: the derived Promise is never observed, so a rejection of it is unhandled.
    pub(super) fn discarded_async_call(&mut self, expression: &Expression<'_>) -> Result<h::Expr> {
        self.discards(expression);
        let mut call = expression;
        loop {
            call = match call {
                Expression::ParenthesizedExpression(inner) => &inner.expression,
                Expression::TSAsExpression(inner) => &inner.expression,
                Expression::TSSatisfiesExpression(inner) => &inner.expression,
                Expression::TSNonNullExpression(inner) => &inner.expression,
                Expression::TSTypeAssertion(inner) => &inner.expression,
                Expression::UnaryExpression(inner)
                    if inner.operator == oxc_syntax::operator::UnaryOperator::Void =>
                {
                    &inner.argument
                }
                _ => break,
            };
        }
        let Expression::CallExpression(c) = call else {
            return self.expr(expression);
        };
        if let Expression::CallExpression(dropped) = transparent(expression) {
            self.discarded_call = Some((dropped.span.start, dropped.span.end));
        }
        if !self
            .checked
            .host_calls
            .discarded_async_calls
            .contains(&Site::of_oxc_call(c))
        {
            return self.expr(expression);
        }
        let promise = self.expr(call)?;
        let ignore = || h::PromiseHandler {
            parameters: Vec::new(),
            captures: Vec::new(),
            snapshots: Vec::new(),
            captures_caught: Vec::new(),
            captures_this: false,
            thenable_free_source: false,
            return_kind: h::ReturnKind::Void,
            asynchronous: None,
            body: h::PromiseHandlerBody::Block(h::Block {
                bindings: Vec::new(),
                statements: Vec::new(),
            }),
        };
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        Ok(h::Expr {
            id,
            origin: Self::origin(c.span),
            kind: h::ExprKind::PromiseThen {
                promise: Box::new(promise),
                fulfilled: Some(Box::new(ignore())),
                rejected: None,
            },
        })
    }
    /// The `Promise.all` or `Promise.race` call that an expression statement awaits, and whether it
    /// is `race`.
    /// The receiver of a `then` or `catch`; a Promise held in a heap cell is read through its value.
    pub(super) fn then_receiver(
        &mut self,
        object: &Expression<'_>,
        member: &StaticMemberExpression<'_>,
    ) -> Result<h::Expr> {
        let operand = self.expr(object)?;
        let Some(&ty) = self
            .checked
            .host_calls
            .then_cells
            .get(&Site::of_oxc(member))
        else {
            return Ok(operand);
        };
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        Ok(h::Expr {
            id,
            origin: operand.origin,
            kind: h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCellValue(ty, h::CellRead::Held)),
                receiver: Some(Box::new(operand)),
                arguments: Vec::new(),
            },
        })
    }

    /// The operand of the `await` of a combinator: the join that the await waits on, or, over an
    /// array value, a read of the combinator's Promise cell.
    pub(super) fn awaited_combinator_value(
        &mut self,
        call: &CallExpression<'_>,
        race: bool,
        results: bool,
    ) -> Result<h::Expr> {
        let host = self.combinator_call(call, race, results)?;
        let h::ExprKind::Call {
            target:
                h::CallTarget::Host(h::HostCall::PromiseCombinator {
                    held: Some(held), ..
                }),
            ..
        } = host.kind
        else {
            return Ok(host);
        };
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCellValue(held, h::CellRead::Held)),
                receiver: Some(Box::new(host)),
                arguments: Vec::new(),
            },
            call.span,
        ))
    }
    pub(super) fn combinator_call(
        &mut self,
        call: &CallExpression<'_>,
        race: bool,
        results: bool,
    ) -> Result<h::Expr> {
        let name = if race { "race" } else { "all" };
        typeudon_hir::ensure_supported!(
            !call.optional && call.arguments.len() == 1,
            "Promise.{name} takes one array literal"
        );
        let argument = call.arguments[0].as_expression();
        let Some(Expression::ArrayExpression(array)) =
            argument.map(|argument| argument.without_parentheses().get_inner_expression())
        else {
            return self.held_combinator_call(call, race, results);
        };
        typeudon_hir::ensure_supported!(
            !array.elements.is_empty(),
            "Promise.{name} is not supported over an empty array"
        );
        let mut elements = Vec::new();
        for element in &array.elements {
            let Some(element) = element.as_expression() else {
                typeudon_hir::bail_unsupported!(
                    "Promise.{name} is not supported over anything but an array literal of direct calls of project async functions"
                );
            };
            typeudon_hir::ensure_supported!(
                matches!(
                    element.without_parentheses().get_inner_expression(),
                    Expression::CallExpression(_)
                ),
                "Promise.{name} is not supported over anything but an array literal of direct calls of project async functions"
            );
            elements.push(self.expr(element)?);
        }
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCombinator {
                    race,
                    results,
                    held: None,
                }),
                receiver: None,
                arguments: elements,
            },
            call.span,
        ))
    }
    /// `Promise.all(held)` and `Promise.race(held)` over an array value: the call is the
    /// combinator's Promise cell.
    fn held_combinator_call(
        &mut self,
        call: &CallExpression<'_>,
        race: bool,
        results: bool,
    ) -> Result<h::Expr> {
        let name = if race { "race" } else { "all" };
        let Some(argument) = call.arguments[0].as_expression() else {
            typeudon_hir::bail_unsupported!(
                "Promise.{name} is not supported over a spread argument"
            );
        };
        let held = match &call.callee {
            Expression::StaticMemberExpression(member) => self
                .checked
                .host_calls
                .held_combinators
                .get(&Site::of_oxc(member))
                .copied()
                .flatten(),
            _ => None,
        };
        let held = match held {
            _ if !results => h::ValueType::UNDEFINED,
            Some(held) => held,
            None => typeudon_hir::bail_unsupported!(
                "Promise.{name} over an array is not supported where its result has no representation a Promise holds: plain numbers, booleans, strings and records are"
            ),
        };
        let elements = self.expr(argument)?;
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCombinator {
                    race,
                    results,
                    held: Some(held),
                }),
                receiver: None,
                arguments: vec![elements],
            },
            call.span,
        ))
    }
    /// The `Promise.reject(...)` call that an expression statement awaits, if it is one.
    pub(super) fn awaited_rejection<'e>(
        &self,
        expression: &'e Expression<'e>,
    ) -> Option<&'e CallExpression<'e>> {
        let Expression::AwaitExpression(wait) = expression.without_parentheses() else {
            return None;
        };
        let Expression::CallExpression(call) = wait.argument.without_parentheses() else {
            return None;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        self.checked
            .host_calls
            .promise_reject_calls
            .contains(&Site::of_oxc(member))
            .then_some(&**call)
    }
    /// `await Promise.reject(reason);` waits one reaction job, as the await of any settled Promise
    /// does, and then throws `reason`, so it is `await undefined; throw reason;`. The reason is
    /// evaluated after the wait instead of before it, which nothing can observe when it is a
    /// literal, a `const` local or a built-in error made from those; any other reason is held in a
    /// temporary across the wait. The expression
    /// `await Promise.reject(reason)` never produces a value, so a `return` of it is the same
    /// statement.
    pub(super) fn rejection_statement(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<h::StmtKind> {
        let call = self
            .awaited_rejection(expression)
            .ok_or_else(|| anyhow::anyhow!("not an awaited rejection"))?;
        self.rejection_waits(call, 1)
    }
    /// The `Promise.reject(...)` call that an async function returns outside every `try`.
    pub(super) fn returned_reject<'e>(
        &self,
        statement: &'e ReturnStatement<'e>,
    ) -> Option<&'e CallExpression<'e>> {
        let Expression::CallExpression(call) = statement
            .argument
            .as_ref()?
            .without_parentheses()
            .get_inner_expression()
        else {
            return None;
        };
        self.checked
            .host_calls
            .returned_async_rejects
            .contains(&Site::of_oxc_call(call))
            .then_some(&**call)
    }
    /// `return Promise.reject(reason);` in an async function resolves the function's Promise with
    /// a rejected Promise, which adopts it through one job to call its `then` and one more to
    /// reject, so it is `await undefined; await undefined; throw reason;`. Outside every `try`,
    /// the rejection leaves the function instead of reaching a `catch` of it.
    pub(super) fn rejected_return_statement(
        &mut self,
        statement: &ReturnStatement<'_>,
    ) -> Result<h::StmtKind> {
        let call = self
            .returned_reject(statement)
            .ok_or_else(|| anyhow::anyhow!("not a returned rejection"))?;
        self.rejection_waits(call, 2)
    }
    fn rejection_waits(&mut self, call: &CallExpression<'_>, waits: usize) -> Result<h::StmtKind> {
        typeudon_hir::ensure_supported!(
            !call.optional
                && call.arguments.len() <= 1
                && !call.arguments.iter().any(|argument| argument.is_spread()),
            "unsupported Promise.reject call"
        );
        let argument = call
            .arguments
            .first()
            .and_then(|argument| argument.as_expression());
        let reason = match argument {
            Some(argument) => self.expr(argument)?,
            None => self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), call.span),
        };
        // A reason that nothing can observe is thrown where it stands. Any other is evaluated
        // before the waits in ECMAScript, so it is held in a temporary across them.
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        let reason = if self.inert_reason(&reason) {
            reason
        } else {
            // Why `unknown` for a type that was not recorded: it holds any value with its kind.
            let ty = argument
                .and_then(|argument| {
                    self.checked
                        .locals
                        .expression_types
                        .get(&typeudon_frontend_registration::site::Site::<
                            typeudon_frontend_registration::site::Expr,
                        >::of_oxc_span(argument.span()))
                        .copied()
                })
                .unwrap_or(h::ValueType::UNKNOWN);
            let temporary = self.binding("rejection reason#", ty, false);
            statements.push(self.declare(&temporary, reason, call.span));
            let read = self.synthetic(h::ExprKind::Local(temporary.id), call.span);
            bindings.push(temporary);
            read
        };
        for _ in 0..waits {
            let nothing = self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), call.span);
            let wait = self.synthetic(h::ExprKind::Await(Box::new(nothing)), call.span);
            statements.push(self.synthetic_statement(h::StmtKind::Eval(wait), call.span));
        }
        statements.push(self.synthetic_statement(h::StmtKind::Throw(reason), call.span));
        Ok(h::StmtKind::Block(h::Block {
            bindings,
            statements,
        }))
    }
    /// The `Promise.resolve(...)` call that an async function returns, if the statement is one.
    pub(super) fn returned_resolve<'e>(
        &self,
        statement: &'e ReturnStatement<'e>,
    ) -> Option<&'e CallExpression<'e>> {
        let Expression::CallExpression(call) = statement
            .argument
            .as_ref()?
            .without_parentheses()
            .get_inner_expression()
        else {
            return None;
        };
        self.checked
            .host_calls
            .returned_async_resolves
            .contains(&Site::of_oxc_call(call))
            .then_some(&**call)
    }
    /// `return Promise.resolve(value);` in an async function resolves the function's Promise with
    /// another Promise, which adopts it through one extra job to call its `then` and one more to
    /// settle, so it is `await undefined; await undefined; return value;`. The value is evaluated
    /// after the waits instead of before them, which nothing can observe when it is a literal or
    /// a local that is never reassigned, and a value of a primitive type has no `then` to adopt.
    pub(super) fn resolved_return_statement(
        &mut self,
        statement: &ReturnStatement<'_>,
    ) -> Result<h::StmtKind> {
        let call = self
            .returned_resolve(statement)
            .ok_or_else(|| anyhow::anyhow!("not a returned resolution"))?;
        typeudon_hir::ensure_supported!(
            !call.optional
                && call.arguments.len() <= 1
                && !call.arguments.iter().any(|argument| argument.is_spread()),
            "unsupported Promise.resolve call"
        );
        // A function that returns nothing returns no value for `Promise.resolve()` or
        // `Promise.resolve(undefined)` alike.
        let value = call
            .arguments
            .first()
            .and_then(|argument| argument.as_expression())
            .map(|argument| self.expr(argument))
            .transpose()?;
        typeudon_hir::ensure_supported!(
            value
                .as_ref()
                .is_none_or(|value| self.is_inert_primitive(value)),
            "return Promise.resolve(value) supports a literal or an unchanged local of a primitive type: any other value is evaluated before the waits in ECMAScript, or may be a Promise that is adopted instead"
        );
        let value = value.filter(|value| {
            self.body_return != h::ReturnKind::Void
                || !matches!(value.kind, h::ExprKind::Literal(h::Literal::Undefined))
        });
        let mut statements = Vec::new();
        if self.finalizing > 0 {
            // A `finally` runs when the return completes, before the Promise is adopted, so the
            // waits follow every `finally` of the function (`with_adoption_waits`) instead of
            // preceding the return.
            let flag = self.adoption_flag();
            let on = self.literal(h::Literal::Boolean(true), call.span);
            statements.push(self.assign(&flag, on, call.span));
            self.adopting_returns += 1;
        } else {
            statements.extend(self.adoption_waits(call.span));
        }
        statements.push(self.synthetic_statement(h::StmtKind::Return(value), call.span));
        Ok(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements,
        }))
    }
    /// `return cell;` in an async function resolves the function's Promise with another Promise,
    /// which adopts it through one job to call its `then` and one more to settle: the cell is
    /// evaluated where the return is, then `await undefined; return await cell;` waits the jobs and
    /// raises a rejection. Inside `try` the waits belong after the statement, where no `catch` of it
    /// sees the rejection and after every `finally`: the return keeps the cell and leaves by a throw
    /// that each `catch` passes on (`passing_return`), and the outermost `try` statement is followed
    /// by the waits (`with_returned_cell`).
    pub(super) fn returned_cell_statement(
        &mut self,
        statement: &ReturnStatement<'_>,
    ) -> Result<h::StmtKind> {
        let ty = *self
            .checked
            .host_calls
            .returned_cells
            .get(&Site::of_oxc_return(statement))
            .ok_or_else(|| anyhow::anyhow!("not a returned Promise cell"))?;
        let absent = self
            .checked
            .host_calls
            .absent_returned_cells
            .contains(&Site::of_oxc_return(statement));
        let span = statement.span;
        let argument = statement
            .argument
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("a returned Promise cell has an operand"))?;
        let value = self.expr(argument)?;
        if self.tries > 0 {
            let ReturnedCell { flag, held, .. } = self.returned_cell(ty, absent);
            let keep = self.assign(&held, value, span);
            let on = self.literal(h::Literal::Boolean(true), span);
            let set = self.assign(&flag, on, span);
            let undefined = self.literal(h::Literal::Undefined, span);
            let leave = self.synthetic_statement(h::StmtKind::Throw(undefined), span);
            self.cell_returns += 1;
            return Ok(h::StmtKind::Block(h::Block {
                bindings: Vec::new(),
                statements: vec![keep, set, leave],
            }));
        }
        let cell = self.binding(
            &format!("cell#{}", span.start),
            super::labeled::cell_type(absent),
            false,
        );
        let mut statements = vec![self.declare(&cell, value, span)];
        statements.extend(self.adopted_cell(&cell, ty, span));
        Ok(h::StmtKind::Block(h::Block {
            bindings: vec![cell],
            statements,
        }))
    }
    /// `await undefined; return await cell;`, without the first job when the cell is not there:
    /// returning `undefined` fulfills at once, as there is no `then` to adopt it through. Whether
    /// it can be absent is the backend's to know (the types here omit an unproven element's
    /// `undefined`), and a return type that excludes `undefined` then refuses it.
    pub(super) fn adopted_cell(
        &mut self,
        cell: &h::Binding,
        ty: h::ValueType,
        span: oxc_span::Span,
    ) -> Vec<h::Stmt> {
        let held = self.read(cell, span);
        let undefined = self.literal(h::Literal::Undefined, span);
        let present = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(held),
                right: Box::new(undefined),
            },
            span,
        );
        let nothing = self.literal(h::Literal::Undefined, span);
        let wait = self.synthetic(h::ExprKind::Await(Box::new(nothing)), span);
        let wait = self.synthetic_statement(h::StmtKind::Eval(wait), span);
        let mut statements = vec![self.synthetic_statement(
            h::StmtKind::If {
                test: present,
                yes: Box::new(wait),
                no: None,
            },
            span,
        )];
        let operand = self.read(cell, span);
        let read = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::PromiseCellValue(
                    ty,
                    h::CellRead::Returned,
                )),
                receiver: Some(Box::new(operand)),
                arguments: Vec::new(),
            },
            span,
        );
        let settled = self.synthetic(h::ExprKind::Await(Box::new(read)), span);
        if self.body_return == h::ReturnKind::Void {
            statements.push(self.synthetic_statement(h::StmtKind::Eval(settled), span));
            statements.push(self.synthetic_statement(h::StmtKind::Return(None), span));
        } else {
            statements.push(self.synthetic_statement(h::StmtKind::Return(Some(settled)), span));
        }
        statements
    }
    /// A literal, or a read of a local that the program never reassigns, of a primitive type.
    fn is_inert_primitive(&self, value: &h::Expr) -> bool {
        match &value.kind {
            h::ExprKind::Literal(_) => true,
            h::ExprKind::Local(id) => self
                .scopes
                .iter()
                .flat_map(|scope| scope.values())
                .find(|binding| binding.id == *id)
                .is_some_and(|binding| {
                    !binding.mutable
                        && binding
                            .declared
                            .payload
                            .is_none_or(|payload| matches!(payload, h::PayloadKind::Scalar(_)))
                }),
            _ => false,
        }
    }
    fn inert_reason(&self, reason: &h::Expr) -> bool {
        match &reason.kind {
            h::ExprKind::Literal(_) => true,
            // Any type: a `const` binding holds the value that it holds now when it is read later.
            // `mutable` marks every non-`const` declaration, not only a reassigned one, so an
            // unchanged `let` is refused rather than analyzed.
            h::ExprKind::Local(id) => self
                .scopes
                .iter()
                .flat_map(|scope| scope.values())
                .find(|binding| binding.id == *id)
                .is_some_and(|binding| !binding.mutable),
            h::ExprKind::New {
                target: h::NewTarget::Builtin(..),
                arguments,
            } => arguments.iter().all(|argument| self.inert_reason(argument)),
            _ => false,
        }
    }
    /// The operand of an `await`. Awaiting performs `PromiseResolve(%Promise%, value)`, which is
    /// what `Promise.resolve(value)` is, and resolving an operand that is already a native Promise
    /// returns it unchanged, so `await Promise.resolve(value)` waits exactly as `await value`
    /// does: one reaction job for a plain value, the thenable job first for a thenable.
    fn await_operand(&mut self, argument: &Expression<'_>) -> Result<h::Expr> {
        if let Expression::CallExpression(call) = argument.without_parentheses()
            && let Expression::StaticMemberExpression(member) = &call.callee
            && self
                .checked
                .host_calls
                .promise_resolve_calls
                .contains(&Site::of_oxc(member))
        {
            typeudon_hir::ensure_supported!(
                !call.optional
                    && !member.optional
                    && call.arguments.len() <= 1
                    && !call.arguments.iter().any(|argument| argument.is_spread()),
                "Promise.resolve takes at most one value and no optional chain"
            );
            return match call.arguments.first() {
                Some(value) => self.expr(value.as_expression().ok_or_else(|| {
                    anyhow::anyhow!("Promise.resolve value is not an expression")
                })?),
                None => {
                    let id = h::ExprId(self.next_expr);
                    self.next_expr += 1;
                    Ok(h::Expr {
                        id,
                        origin: Self::origin(call.span),
                        kind: h::ExprKind::Literal(h::Literal::Undefined),
                    })
                }
            };
        }
        if let Expression::CallExpression(call) = argument.without_parentheses()
            && let Expression::StaticMemberExpression(member) = &call.callee
            && let Some(fact) = self
                .checked
                .project_calls
                .behaviour_calls
                .get(&Site::of_oxc_call(call))
            && let Some(check::ReturnKind::Async(result)) =
                fact.signature.as_ref().map(|s| s.return_kind)
        {
            let kind = self.behaviour_call(call, member, fact, false, true)?;
            let peer = self.synthetic(kind, call.span);
            return Ok(self.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseCellValue(
                        result.unwrap_or(h::ValueType::UNDEFINED),
                        h::CellRead::Held,
                    )),
                    receiver: Some(Box::new(peer)),
                    arguments: Vec::new(),
                },
                call.span,
            ));
        }
        self.expr(argument)
    }
    pub(super) fn coerce_view(&mut self, value: h::Expr, view: h::ViewId) -> h::Expr {
        let h::Expr { id, origin, kind } = value;
        let kind = match kind {
            h::ExprKind::Conditional { test, yes, no } => h::ExprKind::Conditional {
                test,
                yes: Box::new(self.coerce_view(*yes, view)),
                no: Box::new(self.coerce_view(*no, view)),
            },
            h::ExprKind::Logical {
                operator,
                left,
                right,
            } => h::ExprKind::Logical {
                operator,
                left: Box::new(self.coerce_view(*left, view)),
                right: Box::new(self.coerce_view(*right, view)),
            },
            kind => {
                let value = h::Expr { id, origin, kind };
                let id = h::ExprId(self.next_expr);
                self.next_expr += 1;
                return h::Expr {
                    id,
                    origin,
                    kind: h::ExprKind::ViewUpcast {
                        value: Box::new(value),
                        view,
                        narrowing: false,
                    },
                };
            }
        };
        h::Expr { id, origin, kind }
    }
    /// What `actions::reads_storage` may judge a path through a view by.
    pub(super) fn path_views<'s>(
        &'s self,
        listed_late: &'s dyn Fn(&h::ViewId) -> bool,
    ) -> h::actions::PathViews<'s> {
        h::actions::PathViews {
            views: &self.checked.view_facts.views,
            listed_late,
        }
    }
    pub(super) fn listed_late(&self, view: &h::ViewId) -> bool {
        self.checked.view_facts.class_views.contains_key(view)
    }
    pub(super) fn view_helper(
        &self,
        view: h::ViewId,
        member: h::ViewMemberId,
        setter: Option<&StaticMemberExpression<'_>>,
    ) -> Result<h::FunctionId> {
        let facts = &self.checked.view_facts.views[&view];
        // Why not a dispatch with no branch: the helper would have no statement to run, and a
        // throw in its place would be an effect the source does not have.
        // A function signature view with no implementation has only absent values, so no call of
        // it is entered.
        typeudon_hir::ensure_supported!(
            self.checked.view_has_runtime_representation(view),
            "no class that implements this interface is constructed in the program, so no value of it exists to read a member of or call a method on; construct an implementing class with `new`, or use a class type"
        );
        match &facts.members[&member] {
            h::ViewMember::Field { get, set, .. } => {
                if let Some(access) = setter {
                    if let Some(blocker) = facts.write_blocker(member) {
                        let selected = self
                            .checked
                            .view_facts
                            .selected_writes
                            .get(&typeudon_frontend_registration::site::Site::of_oxc_span(
                                access.span,
                            ))
                            .is_some_and(|proof| proof.authorizes(view, member, access, facts));
                        if !selected {
                            match blocker {
                                h::ViewWriteBlocker::Absent => typeudon_hir::bail_unsupported!(
                                    "a write through an interface to an optional member that a class does not declare would add a property to that object"
                                ),
                                h::ViewWriteBlocker::GetterOnly => typeudon_hir::bail_unsupported!(
                                    "a property that a class implements with only a getter is assigned through an interface, which would throw a TypeError: declare the property `readonly` and do not assign it, or add a setter to that class"
                                ),
                            }
                        }
                    }
                    set.ok_or_else(|| {
                        typeudon_hir::Unsupported::reject("readonly interface field".to_string())
                    })
                } else {
                    Ok(*get)
                }
            }
            h::ViewMember::Method { function, .. } if setter.is_none() => Ok(*function),
            _ => bail!("invalid interface operation"),
        }
    }
    /// The function that tests for an optional method, `None` for a required one, which has none.
    /// Asked through `view_helper`: a view no class implements has no presence helper either.
    fn view_presence_helper(
        &self,
        view: h::ViewId,
        member: h::ViewMemberId,
    ) -> Result<Option<h::FunctionId>> {
        match self.checked.view_facts.views[&view].members[&member] {
            h::ViewMember::Method { present, .. } => {
                if present.is_some() {
                    self.view_helper(view, member, None)?;
                }
                Ok(present)
            }
            _ => bail!("invalid interface operation"),
        }
    }
    /// The text of a Number operand (see `ExprKind::NumberText`).
    pub(super) fn number_text_kind(value: h::Expr) -> h::ExprKind {
        h::ExprKind::NumberText {
            value: Box::new(value),
            present: false,
            usage: h::NumberTextUsage::Value,
        }
    }
    pub(super) fn helper_call(function: h::FunctionId, arguments: Vec<h::Expr>) -> h::ExprKind {
        h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments,
        }
    }
    /// The headers of the objects that are the arm laid out as `shape`: those with the literal of
    /// the arm in their discriminator, whichever layout they have.
    pub(super) fn arm_headers(&self, shape: h::ShapeId) -> Vec<h::HeaderId> {
        self.checked
            .view_facts
            .arm_headers
            .get(&shape)
            .cloned()
            .unwrap_or_else(|| {
                vec![
                    self.checked
                        .view_facts
                        .layout_header_domain(shape)
                        .primary(),
                ]
            })
    }
    fn variant_tag_value_kind(
        &mut self,
        v: &StaticMemberExpression<'_>,
        read: check::variants::LiteralTagRead,
    ) -> Result<h::ExprKind> {
        self.arm_reads.insert(v.span);
        use check::variants::TagLiteral;
        let (tests, fallback) = read.tests_and_fallback();
        let literal = |this: &mut Self, tag: TagLiteral| {
            let value = match tag {
                TagLiteral::Boolean(flag) => h::Literal::Boolean(flag),
                TagLiteral::String(units) => match String::from_utf16(&units) {
                    Ok(text) => h::Literal::String(text),
                    Err(_) => h::Literal::LoneSurrogateString(units.into()),
                },
                TagLiteral::Number(bits) => h::Literal::Number(f64::from_bits(bits)),
            };
            this.literal(value, v.span)
        };
        // A sequence of layout tests must not run an effectful receiver more than once.
        // Normalization holds it where a statement can declare a constant. A parameter default
        // and the head of a `for` have none, so the first test assigns a local the others read.
        let held = if !read.requires_stable_receiver()
            || matches!(v.object, Expression::Identifier(_))
            || crate::tsnormalize::only_reads(&v.object, self.checked, self.generated)
        {
            None
        } else {
            let object = v.object.span();
            let ty = self
                .checked
                .erased
                .spilled_operands
                .get(&crate::check::SourceSpan {
                    start: object.start,
                    end: object.end,
                })
                .copied()
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "the discriminator of a union of more than two records is read only from a variable",
                    )
                })?;
            let local = h::Binding {
                generated: true,
                ..self.binding("tag receiver#", ty, true)
            };
            self.tag_receivers.push(local.clone());
            Some(local)
        };
        let mut result = literal(self, fallback.clone());
        for (position, (shape, tag)) in tests.iter().enumerate().rev() {
            let receiver = match &held {
                Some(local) if position == 0 => {
                    let value = self.expr(&v.object)?;
                    let assignment = h::ExprKind::Assign {
                        operator: h::AssignmentOperator::Assign,
                        target: h::Place::Local(local.id),
                        value: Box::new(value),
                    };
                    self.synthetic(assignment, v.span)
                }
                Some(local) => self.read(local, v.span),
                None => self.expr(&v.object)?,
            };
            let test = self.synthetic(
                h::ExprKind::ViewIs {
                    value: Box::new(receiver),
                    headers: self.arm_headers(*shape),
                    member: true,
                },
                v.span,
            );
            let yes = literal(self, tag.clone());
            result = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(result),
                },
                v.span,
            );
        }
        Ok(result.kind)
    }
    /// The read of a field. One that the shared layout of its record makes optional and the type
    /// read through does not holds a value whenever it is read, so `??` removes the `undefined`
    /// the layout adds; its right side is never evaluated. Why only a number, a boolean or a
    /// string: the others have no literal to write there, and keep the refusal.
    /// Whether the source may build a run-time checked array or typed array length or `repeat` count, whose
    /// RangeError stores its offending Number instead of a rendered message. Why this wide: the
    /// range analyses that prove an allocation unchecked run after lowering, and a wider answer
    /// only links the Number printer.
    fn has_checked_allocation(&self) -> bool {
        !self.checked.arrays.typed_array_constructors.is_empty()
            || !self.checked.arrays.array_constructors.is_empty()
            || !self.checked.host_calls.array_from_calls.is_empty()
            || self
                .checked
                .host_calls
                .string_search_calls
                .values()
                .any(|call| *call == h::StringSearch::Repeat)
    }
    /// `caught.message`: the stored message, or for the RangeError of a checked allocation the
    /// text Node gives, built from the reason and the Number the error carries.
    fn caught_message(&mut self, binding: h::CatchId, span: oxc_span::Span) -> Result<h::ExprKind> {
        let Some(_) = self.number_text else {
            return Err(typeudon_hir::Unsupported::ask(
                typeudon_hir::DYNAMIC_NUMBER_TEXT,
            ));
        };
        let member = |this: &mut Self, member| {
            let caught = this.synthetic(h::ExprKind::Caught(binding), span);
            this.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::Builtin(member),
                    receiver: Some(Box::new(caught)),
                },
                span,
            )
        };
        let equals = |this: &mut Self, member_kind, value: f64| {
            let left = member(this, member_kind);
            let right = this.literal(h::Literal::Number(value), span);
            this.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            )
        };
        let text = |this: &mut Self, prefix: &str| {
            let left = this.literal(h::Literal::String(prefix.into()), span);
            let argument = member(this, h::BuiltinMember::ErrorArgument);
            let number = this.synthetic(Self::number_text_kind(argument), span);
            this.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Addition,
                    left: Box::new(left),
                    right: Box::new(number),
                },
                span,
            )
        };
        let mut chain = self.literal(h::Literal::String("Invalid string length".into()), span);
        for (reason, prefix, fixed) in [
            (3.0, Some("Invalid count value: "), ""),
            (2.0, None, "Array buffer allocation failed"),
            (1.0, Some("Invalid typed array length: "), ""),
            (5.0, None, "Invalid array length"),
        ] {
            let test = equals(self, h::BuiltinMember::ErrorReason, reason);
            let yes = match prefix {
                Some(prefix) => text(self, prefix),
                None => self.literal(h::Literal::String(fixed.into()), span),
            };
            chain = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(chain),
                },
                span,
            );
        }
        let test = equals(self, h::BuiltinMember::ErrorEncoding, 0.0);
        let stored = member(self, h::BuiltinMember::ErrorMessage);
        Ok(h::ExprKind::Conditional {
            test: Box::new(test),
            yes: Box::new(stored),
            no: Box::new(chain),
        })
    }
    /// The value `??` falls back to when a property that the object holds is read through a
    /// layout whose slot may be undefined. The read never reaches it; it only gives the result
    /// the type without `undefined`. Why a zero value and not a throw: the join of the two sides
    /// is the type the caller needs. A record is built from its properties, and a shape that
    /// contains itself has no finite fallback. Why a budget of nodes: a record whose fields
    /// share one record type is built once per field, so the size can grow with the product of
    /// the levels; past the budget `shared_absent_value` builds each shape once instead.
    pub(in crate::frontend) fn absent_value(
        &mut self,
        ty: h::ValueType,
        span: oxc_span::Span,
        visiting: &mut Vec<h::ShapeId>,
        budget: &mut usize,
    ) -> Option<h::ExprKind> {
        *budget = budget.checked_sub(1)?;
        if ty.null {
            return Some(h::ExprKind::Literal(h::Literal::Null));
        }
        if ty.payload.is_none() && ty.undefined {
            return Some(h::ExprKind::Literal(h::Literal::Undefined));
        }
        match ty.payload? {
            h::PayloadKind::Scalar(h::ScalarKind::Number) => {
                Some(h::ExprKind::Literal(h::Literal::Number(0.0)))
            }
            // A Single has no literal of its own; the converter of `0` is the value `UdonFloat` gives.
            h::PayloadKind::Scalar(h::ScalarKind::Single) => {
                let zero = self.synthetic(h::ExprKind::Literal(h::Literal::Number(0.0)), span);
                Some(h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::UdonConvert(
                        h::UdonConverter::ToUdonFloat,
                    )),
                    receiver: None,
                    arguments: vec![zero],
                })
            }
            h::PayloadKind::Scalar(h::ScalarKind::Boolean) => {
                Some(h::ExprKind::Literal(h::Literal::Boolean(false)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::String) => {
                Some(h::ExprKind::Literal(h::Literal::String("".into())))
            }
            h::PayloadKind::Scalar(h::ScalarKind::UdonByte) => {
                Some(h::ExprKind::Literal(h::Literal::Byte(0)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::UdonInt) => {
                Some(h::ExprKind::Literal(h::Literal::Int32(0)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::UdonLong) => {
                Some(h::ExprKind::Literal(h::Literal::Int64(0)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::UdonUInt) => {
                Some(h::ExprKind::Literal(h::Literal::UInt32(0)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::UdonULong) => {
                Some(h::ExprKind::Literal(h::Literal::UInt64(0)))
            }
            h::PayloadKind::Scalar(h::ScalarKind::BigInt) => Some(h::ExprKind::Literal(
                h::Literal::BigInt(h::literals::BigIntLiteral::from_i128(0)),
            )),
            h::PayloadKind::Array(element) => Some(h::ExprKind::Array {
                element,
                items: Vec::new(),
            }),
            h::PayloadKind::Object(shape) if !visiting.contains(&shape) => {
                let checked = self.checked;
                let record = checked.object_facts.record_shapes.get(&shape)?;
                visiting.push(shape);
                let mut fields = Vec::new();
                for field in &record.fields {
                    // An optional slot is filled with `undefined`, as a literal that omits the
                    // property does, because the layout holds every slot.
                    let kind = if field.optional {
                        h::ExprKind::Literal(h::Literal::Undefined)
                    } else {
                        self.absent_value(field.ty, span, visiting, budget)?
                    };
                    let value = self.synthetic(kind, span);
                    fields.push(h::RecordItem::Field(h::FieldId(field.identity), value));
                }
                visiting.pop();
                Some(h::ExprKind::Record { shape, fields })
            }
            _ => None,
        }
    }
    /// The fallback of a record type whose tree is past the node budget: each record shape is
    /// built once, by a function the sub-records call, so the size follows the number of shapes
    /// and not the paths through them. Why a function and not a shared local: the lowering has
    /// no expression that binds a value and then uses it twice.
    fn shared_absent_value(
        &mut self,
        ty: h::ValueType,
        span: oxc_span::Span,
    ) -> Result<Option<h::ExprKind>> {
        let Some(h::PayloadKind::Object(shape)) = ty.payload else {
            return Ok(None);
        };
        if ty.null {
            return Ok(None);
        }
        let mut made = Vec::new();
        let saved = self.next_deferred_callable;
        let call = self.absent_shape_call(shape, span, &mut Vec::new(), &mut made);
        let call = match call {
            Ok(Some(call)) => call,
            other => {
                // Only the private, unpublished shape plan reserved IDs in this attempt.
                self.next_deferred_callable = saved;
                return other;
            }
        };
        for (key, function) in made {
            self.behaviour_calls.insert(
                key,
                crate::frontend::calls::BehaviourCallFunction { function },
            );
        }
        Ok(Some(call))
    }
    fn absent_shape_call(
        &mut self,
        shape: h::ShapeId,
        span: oxc_span::Span,
        visiting: &mut Vec<h::ShapeId>,
        made: &mut Vec<((String, String), h::Function)>,
    ) -> Result<Option<h::ExprKind>> {
        let key = ("<absent record>".to_owned(), format!("{}", shape.0));
        let existing = self
            .behaviour_calls
            .get(&key)
            .map(|call| call.function.id)
            .or_else(|| {
                made.iter()
                    .find(|(made_key, _)| *made_key == key)
                    .map(|(_, function)| function.id)
            });
        let function = match existing {
            Some(function) => function,
            None => {
                if visiting.contains(&shape) {
                    return Ok(None);
                }
                let checked = self.checked;
                let Some(record) = checked.object_facts.record_shapes.get(&shape) else {
                    return Ok(None);
                };
                visiting.push(shape);
                let mut fields = Vec::new();
                for field in &record.fields {
                    let kind = if field.optional {
                        h::ExprKind::Literal(h::Literal::Undefined)
                    } else if let (false, Some(h::PayloadKind::Object(inner))) =
                        (field.ty.null, field.ty.payload)
                    {
                        let Some(kind) = self.absent_shape_call(inner, span, visiting, made)?
                        else {
                            return Ok(None);
                        };
                        kind
                    } else {
                        let Some(kind) = self.absent_value(field.ty, span, visiting, &mut 256)
                        else {
                            return Ok(None);
                        };
                        kind
                    };
                    let value = self.synthetic(kind, span);
                    fields.push(h::RecordItem::Field(h::FieldId(field.identity), value));
                }
                visiting.pop();
                let id = self.reserve_deferred_callable()?;
                let record = self.synthetic(h::ExprKind::Record { shape, fields }, span);
                let answer = self.synthetic_statement(h::StmtKind::Return(Some(record)), span);
                made.push((
                    key,
                    h::Function {
                        id,
                        is_async: false,
                        kind: h::CallableKind::FreeFunction,
                        parameters: Vec::new(),
                        return_kind: h::ReturnKind::Value(h::ValueType::object(shape)),
                        body: h::Block {
                            bindings: Vec::new(),
                            statements: vec![answer],
                        },
                        object_shape: None,
                        object_fields: None,
                        default_locals: Vec::new(),
                        never: false,
                    },
                ));
                id
            }
        };
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::FreeFunction,
                shape: None,
            },
            receiver: None,
            arguments: Vec::new(),
        }))
    }
    fn present_read(
        &mut self,
        v: &StaticMemberExpression<'_>,
        target: h::FieldTarget,
        receiver: Option<Box<h::Expr>>,
    ) -> Result<h::ExprKind> {
        if target == h::FieldTarget::Builtin(h::BuiltinMember::ErrorMessage)
            && let Some(receiver) = &receiver
            && let h::ExprKind::Caught(binding) = receiver.kind
            && self.has_checked_allocation()
        {
            return self.caught_message(binding, v.span);
        }
        let h::FieldTarget::Object { shape, field } = target else {
            return Ok(h::ExprKind::Get { target, receiver });
        };
        let ty = self
            .checked
            .object_facts
            .record_shapes
            .get(&shape)
            .and_then(|record| record.fields.iter().find(|f| f.identity == field.0))
            .map(|f| f.ty);
        // Why a nullable field falls back to `null` and not to a zero value: `??` keeps a stored
        // `null`, and the only `undefined` left is the layout's slot of a record built without
        // the property, which this read never reaches for a required property.
        let facts = &self.checked.object_facts;
        if !facts
            .present_reads
            .contains(&typeudon_frontend_registration::site::Site::of_oxc(v))
            && !facts
                .present_key_reads
                .contains(&SourceOffset(v.property.span.start))
        {
            return Ok(h::ExprKind::Get { target, receiver });
        }
        let inline = ty.and_then(|ty| self.absent_value(ty, v.span, &mut Vec::new(), &mut 256));
        let fallback = match (inline, ty) {
            (Some(value), _) => Some(value),
            (None, Some(ty)) => self.shared_absent_value(ty, v.span)?,
            (None, None) => None,
        };
        let Some(fallback) = fallback else {
            return Ok(h::ExprKind::Get { target, receiver });
        };
        let left = self.synthetic(h::ExprKind::Get { target, receiver }, v.span);
        let right = self.synthetic(fallback, v.span);
        Ok(h::ExprKind::Logical {
            operator: h::LogicalOperator::Coalesce,
            left: Box::new(left),
            right: Box::new(right),
        })
    }
    /// A field both arms of a view have: the arm the view holds is asked and its field is read.
    fn shared_read(
        &mut self,
        v: &StaticMemberExpression<'_>,
        arms: Vec<(h::ShapeId, u32)>,
    ) -> Result<h::ExprKind> {
        self.arm_reads.insert(v.span);
        let read = |this: &mut Self, shape: h::ShapeId, field: u32| -> Result<h::Expr> {
            let value = this.expr(&v.object)?;
            let downcast = this.synthetic(
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                },
                v.span,
            );
            Ok(this.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::Object {
                        shape,
                        field: h::FieldId(field),
                    },
                    receiver: Some(Box::new(downcast)),
                },
                v.span,
            ))
        };
        // Why the last arm needs no test: the view holds one of the arms.
        let Some(((shape, field), rest)) = arms.split_last() else {
            bail!("a shared field read has an arm")
        };
        // A receiver that may run code runs once, where the first arm is asked, and every other
        // read of the receiver is its temporary's.
        let called = !rest.is_empty()
            && self
                .checked
                .view_facts
                .evaluated_once
                .contains(&Site::of_oxc_expr(&v.object))
            && !self
                .spilled_receivers
                .contains_key(&(v.object.span().start, v.object.span().end));
        let (mut first, spilled) = if called {
            let (value, key) = self.update_receiver(v, false)?;
            (Some(value), key)
        } else {
            (None, None)
        };
        let mut result = read(self, *shape, *field)?;
        for (index, (shape, field)) in rest.iter().enumerate().rev() {
            let value = match first.take_if(|_| index == 0) {
                Some(value) => value,
                None => self.expr(&v.object)?,
            };
            let test = self.synthetic(
                h::ExprKind::ViewIs {
                    value: Box::new(value),
                    headers: self
                        .checked
                        .view_facts
                        .layout_header_domain(*shape)
                        .members(),
                    member: true,
                },
                v.span,
            );
            let yes = read(self, *shape, *field)?;
            result = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(result),
                },
                v.span,
            );
        }
        if let Some(key) = spilled {
            self.spilled_receivers.remove(&key);
        }
        Ok(result.kind)
    }
    /// A write of a field every arm of a view has: the arm the view holds is asked and its field
    /// is written. Why the receiver is lowered once per arm: it is an identifier, which runs
    /// nothing.
    fn shared_write(
        &mut self,
        object: &Expression<'_>,
        arms: Vec<(h::ShapeId, u32)>,
        span: oxc_span::Span,
        mut write: impl FnMut(&mut Self, h::Place) -> Result<h::ExprKind>,
    ) -> Result<h::ExprKind> {
        let mut store = |this: &mut Self, shape: h::ShapeId, field: u32| -> Result<h::Expr> {
            let value = this.expr(object)?;
            let downcast = this.synthetic(
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                },
                span,
            );
            let place = h::Place::Field {
                target: h::FieldTarget::Object {
                    shape,
                    field: h::FieldId(field),
                },
                receiver: Some(Box::new(downcast)),
            };
            let kind = write(this, place)?;
            Ok(this.synthetic(kind, span))
        };
        // Why the last arm needs no test: the view holds one of the arms.
        let Some(((shape, field), rest)) = arms.split_last() else {
            bail!("a shared field write has an arm")
        };
        let mut result = store(self, *shape, *field)?;
        for (shape, field) in rest.iter().rev() {
            let value = self.expr(object)?;
            let test = self.synthetic(
                h::ExprKind::ViewIs {
                    value: Box::new(value),
                    headers: self
                        .checked
                        .view_facts
                        .layout_header_domain(*shape)
                        .members(),
                    member: true,
                },
                span,
            );
            let yes = store(self, *shape, *field)?;
            result = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(result),
                },
                span,
            );
        }
        Ok(result.kind)
    }
    fn variant_read_kind(&mut self, v: &StaticMemberExpression<'_>) -> Result<h::ExprKind> {
        self.arm_reads.insert(v.span);
        Ok({
            let (read, negate) =
                self.checked.view_facts.variant_reads[&SourceOffset(v.property.span.start)].clone();
            if let check::variants::Read::Shared { arms } = read {
                return self.shared_read(v, arms);
            }
            let receiver = self.expr(&v.object)?;
            match read {
                // With a false singleton, only (broad && flag) can be true.
                // With a true singleton, only (broad && !flag) can be false.
                // This leaves the layout test visible to the projection proof.
                check::variants::Read::StoredBoolean {
                    shape,
                    field,
                    singleton,
                } => {
                    let test = self.synthetic(
                        h::ExprKind::ViewIs {
                            value: Box::new(receiver),
                            headers: self
                                .checked
                                .view_facts
                                .layout_header_domain(shape)
                                .members(),
                            member: true,
                        },
                        v.span,
                    );
                    let value = self.expr(&v.object)?;
                    let downcast = self.synthetic(
                        h::ExprKind::ViewDowncast {
                            value: Box::new(value),
                            shape,
                        },
                        v.span,
                    );
                    let flag = self.synthetic(
                        h::ExprKind::Get {
                            target: h::FieldTarget::Object {
                                shape,
                                field: h::FieldId(field),
                            },
                            receiver: Some(Box::new(downcast)),
                        },
                        v.span,
                    );
                    let invert = |value| h::ExprKind::Unary {
                        operator: h::UnaryOperator::LogicalNot,
                        argument: Box::new(value),
                    };
                    let right = if singleton {
                        self.synthetic(invert(flag), v.span)
                    } else {
                        flag
                    };
                    let both = h::ExprKind::Logical {
                        operator: h::LogicalOperator::And,
                        left: Box::new(test),
                        right: Box::new(right),
                    };
                    if singleton {
                        invert(self.synthetic(both, v.span))
                    } else {
                        both
                    }
                }
                check::variants::Read::Tag { shape } => {
                    let kind = h::ExprKind::ViewIs {
                        value: Box::new(receiver),
                        headers: self.arm_headers(shape),
                        member: true,
                    };
                    if negate {
                        let argument = h::Expr {
                            id: h::ExprId(self.next_expr),
                            origin: Self::origin(v.span),
                            kind,
                        };
                        self.next_expr += 1;
                        h::ExprKind::Unary {
                            operator: h::UnaryOperator::LogicalNot,
                            argument: Box::new(argument),
                        }
                    } else {
                        kind
                    }
                }
                check::variants::Read::Shared { .. } => {
                    unreachable!("a shared field read is lowered before its receiver")
                }
                check::variants::Read::Field { shape, field } => {
                    let receiver = h::Expr {
                        id: h::ExprId(self.next_expr),
                        origin: Self::origin(v.span),
                        kind: h::ExprKind::ViewDowncast {
                            value: Box::new(receiver),
                            shape,
                        },
                    };
                    self.next_expr += 1;
                    h::ExprKind::Get {
                        target: h::FieldTarget::Object {
                            shape,
                            field: h::FieldId(field),
                        },
                        receiver: Some(Box::new(receiver)),
                    }
                }
            }
        })
    }
    /// The receiver of a member only one member of a union view has, read as that member's view
    /// where the checker recorded the projection.
    pub(super) fn projected_receiver(&mut self, object: &Expression<'_>) -> Result<h::Expr> {
        let receiver = self.expr(object)?;
        if self.unprojected.is_some()
            || matches!(
                receiver.kind,
                h::ExprKind::ViewUpcast {
                    narrowing: true,
                    ..
                }
            )
        {
            return Ok(receiver);
        }
        let Some(&view) = self
            .checked
            .view_facts
            .view_projections
            .get(&crate::check::SourceSpan {
                start: object.span().start,
                end: object.span().end,
            })
        else {
            return Ok(receiver);
        };
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        Ok(h::Expr {
            id,
            origin: receiver.origin,
            kind: h::ExprKind::ViewUpcast {
                value: Box::new(receiver),
                view,
                narrowing: true,
            },
        })
    }
    /// The value a view field holds now, read for an update that writes it back. The receiver is
    /// read again here, which runs nothing: it is a variable, or the temporary that
    /// `update_receiver` holds it in.
    /// The receiver the setter of an update takes, and the key under which a later read of the
    /// receiver gives its temporary. A receiver that is no variable is evaluated once, where the
    /// setter's first argument is: `setter(tmp = r, getter(tmp) op e)`, which is the order of
    /// ECMAScript (the receiver, the read, the operand, the write). The temporary is declared by
    /// the block of the statement that holds the update.
    pub(super) fn update_receiver(
        &mut self,
        member: &StaticMemberExpression<'_>,
        // Whether the receiver is read again after code that may assign its variable ran.
        reread: bool,
    ) -> Result<(h::Expr, Option<(u32, u32)>)> {
        let span = member.object.span();
        let key = (span.start, span.end);
        if matches!(transparent(&member.object), Expression::Identifier(_)) && !reread
            || self.spilled_receivers.contains_key(&key)
        {
            return Ok((self.projected_receiver(&member.object)?, None));
        }
        typeudon_hir::ensure_supported!(
            self.temporary_scopes > 0 || self.module_initializer,
            "this access of a field through an interface, a base class or a union needs a variable for its receiver"
        );
        let view = *self
            .checked
            .view_facts
            .view_receivers
            .get(&Site::of_oxc_expr(&member.object))
            .ok_or_else(|| anyhow::anyhow!("a view update names the view of its receiver"))?;
        self.spill_receiver(span, h::ValueType::view(view), |this| {
            Ok(Box::new(this.projected_receiver(&member.object)?))
        })
    }

    /// Read a receiver already evaluated into the common temporary, without lowering its
    /// authored expression again.
    fn read_spilled_receiver(&mut self, span: Span) -> Option<h::Expr> {
        let receiver = *self.spilled_receivers.get(&(span.start, span.end))?;
        let read = match receiver {
            SpilledReceiver::Local(id) => h::ExprKind::Local(id),
            SpilledReceiver::Module(id) => h::ExprKind::Module(id),
        };
        Some(self.synthetic(read, span))
    }

    /// The common temporary for a receiver whose value must survive more than one use.
    /// The caller decides whether a spill is necessary and supplies the checked carrier.
    /// Allocate before lowering the value: the value itself may introduce temporaries.
    pub(super) fn spill_receiver(
        &mut self,
        span: Span,
        ty: h::ValueType,
        value: impl FnOnce(&mut Self) -> Result<Box<h::Expr>>,
    ) -> Result<(h::Expr, Option<(u32, u32)>)> {
        let mut temporary = self.binding("receiver#", ty, true);
        temporary.generated = true;
        let value = value(self)?;
        let key = (span.start, span.end);
        let (target, spilled) = if self.temporary_scopes > 0 {
            (
                h::Place::Local(temporary.id),
                SpilledReceiver::Local(temporary.id),
            )
        } else {
            (
                h::Place::Module(temporary.id),
                SpilledReceiver::Module(temporary.id),
            )
        };
        let assignment = self.synthetic(
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target,
                value,
            },
            span,
        );
        self.spilled_receivers.insert(key, spilled);
        // The initial value of a variable of the module is checked against its type,
        // which excludes null for these receiver carriers.
        let initial = match (spilled, temporary.declared.payload) {
            (SpilledReceiver::Module(_), Some(payload)) => h::Literal::Unset(payload),
            _ => h::Literal::Null,
        };
        self.pending_temporaries.push((temporary, initial));
        Ok((assignment, Some(key)))
    }
    /// `typeof view.method`: "function" where the object has the method. A method that every
    /// object of the view has leaves only the receiver to evaluate, which is an object.
    fn view_method_typeof(
        &mut self,
        member: &StaticMemberExpression<'_>,
        view: h::ViewId,
        id: h::ViewMemberId,
        span: Span,
    ) -> Result<h::ExprKind> {
        let present = self.view_presence_helper(view, id)?;
        let mut test = self.projected_receiver(&member.object)?;
        if let Some(present) = present {
            let kind = Self::helper_call(present, vec![test]);
            test = self.synthetic(kind, span);
        }
        let mut text = |name: &str| {
            let name = h::Literal::String(name.into());
            self.synthetic(h::ExprKind::Literal(name), span)
        };
        Ok(h::ExprKind::Conditional {
            test: Box::new(test),
            yes: Box::new(text("function")),
            no: Box::new(text("undefined")),
        })
    }
    fn view_field_kind(
        &mut self,
        v: &StaticMemberExpression<'_>,
        view: h::ViewId,
        id: h::ViewMemberId,
    ) -> Result<h::ExprKind> {
        // `present ? true : undefined` answers every test of the member as the method would.
        if self
            .checked
            .view_facts
            .presence_reads
            .contains(&SourceOffset(v.property.span.start))
            && matches!(
                self.checked.view_facts.views[&view].members[&id],
                h::ViewMember::Method {
                    present: Some(_),
                    ..
                }
            )
            && let Some(present) = self.view_presence_helper(view, id)?
        {
            let receiver = self.projected_receiver(&v.object)?;
            let test = Self::helper_call(present, vec![receiver]);
            let test = self.synthetic(test, v.span);
            let yes = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(true)), v.span);
            let no = self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), v.span);
            return Ok(h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(no),
            });
        }
        Ok({
            // Why not the method's helper: it takes the call's arguments, so the read would call
            // it with none, and a method has no value to hold, test or pass beside a call.
            typeudon_hir::ensure_supported!(
                !matches!(
                    self.checked.view_facts.views[&view].members[&id],
                    h::ViewMember::Method { .. }
                ),
                "an interface method used as a value (`const f = x.m`) is unsupported: call it, call an optional method with `x.m?.(a)`, or test that it is there with `if (x.m)` or `typeof x.m`"
            );
            let function = self.view_helper(view, id, None)?;
            Self::helper_call(function, vec![self.projected_receiver(&v.object)?])
        })
    }
    fn map_first_key_kind(&mut self, v: &StaticMemberExpression<'_>) -> Result<h::ExprKind> {
        let kind = self.checked.host_calls.map_first_keys
            [&typeudon_frontend_registration::site::Site::of_oxc(v)];
        let acquisition = Self::immediate_iterator_acquisition(v)?;
        let source = Self::immediate_collection_receiver(acquisition)?;
        Ok(Self::first_collection_key_kind(kind, self.expr(source)?))
    }
    pub(super) fn bigint_literal(
        &self,
        e: &Expression<'_>,
        value: &oxc_ast::ast::BigIntLiteral<'_>,
    ) -> Result<h::Literal> {
        Ok(
            if let Some(value) = self
                .checked
                .literals
                .udon_ulong_literals
                .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(e))
            {
                h::Literal::UInt64(*value)
            } else if let Some(value) = self
                .checked
                .literals
                .udon_uint_literals
                .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(e))
            {
                h::Literal::UInt32(*value)
            } else if let Some(value) = self
                .checked
                .literals
                .udon_long_literals
                .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(e))
            {
                h::Literal::Int64(*value)
            } else if let Some(value) = self
                .checked
                .literals
                .udon_int_literals
                .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(e))
            {
                h::Literal::Int32(*value)
            } else {
                h::Literal::BigInt(bigint_decimal(value, false)?)
            },
        )
    }

    /// `x instanceof C` where `C` is an Error subclass: `x` is an Error whose class tag is the tag
    /// of `C` or of a class that extends it. A caught value is first tested for being an Error.
    /// A test of a view that its classes decide: true for the classes the checker listed, read as
    /// one class test each so that the flow analysis narrows the view like `instanceof`.
    fn view_test(
        &mut self,
        v: &BinaryExpression<'_>,
        test: crate::check::view_tests::ViewTest,
    ) -> Result<h::ExprKind> {
        use crate::check::view_tests::Operand;
        // Whether the member is read whatever the object is: `x?.k` compares `undefined` where
        // `x` is absent.
        fn member_object<'e, 'a>(side: &'e Expression<'a>) -> Option<(&'e Expression<'a>, bool)> {
            match side.get_inner_expression() {
                Expression::StaticMemberExpression(member) => {
                    Some((&member.object, !member.optional))
                }
                _ => crate::tsnormalize::direct_checked_view_chain(side)
                    .map(|(_, receiver)| (receiver, false)),
            }
        }
        let (operand, member) = match test.operand {
            // `in` throws where its right side is absent, as a read does.
            Operand::InRight => Some((&v.right, true)),
            Operand::MemberLeft => member_object(&v.left),
            Operand::MemberRight => member_object(&v.right),
        }
        .ok_or_else(|| anyhow::anyhow!("view test without its operand"))?;
        self.class_keys_relied_on
            .extend(test.by_keys.iter().cloned());
        let mut is = None;
        let shapes = test.shapes.clone();
        for shape in test.shapes {
            let value = self.expr(operand)?;
            let headers = if test.arms {
                self.arm_headers(shape)
            } else {
                self.checked
                    .view_facts
                    .layout_header_domain(shape)
                    .members()
            };
            let class = self.synthetic(
                h::ExprKind::ViewIs {
                    value: Box::new(value),
                    headers,
                    member,
                },
                v.span,
            );
            is = Some(match is {
                None => class,
                Some(left) => self.synthetic(
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Or,
                        left: Box::new(left),
                        right: Box::new(class),
                    },
                    v.span,
                ),
            });
        }
        // Why a stored string after the layout test: an arm that holds several tags has the same
        // layout for each, and its stored tag tells which. The right side runs only for that arm,
        // so its projection is certified by the layout test on the left.
        if let (Some((field, text)), [shape]) = (&test.stored, &shapes[..])
            && let Some(class) = is.take()
        {
            let value = self.expr(operand)?;
            let downcast = self.synthetic(
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape: *shape,
                },
                v.span,
            );
            let read = self.synthetic(
                h::ExprKind::Get {
                    target: h::FieldTarget::Object {
                        shape: *shape,
                        field: h::FieldId(*field),
                    },
                    receiver: Some(Box::new(downcast)),
                },
                v.span,
            );
            let wanted = self.literal(h::Literal::String(text.clone()), v.span);
            let same = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(read),
                    right: Box::new(wanted),
                },
                v.span,
            );
            is = Some(self.synthetic(
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::And,
                    left: Box::new(class),
                    right: Box::new(same),
                },
                v.span,
            ));
        }
        let kind = match is {
            Some(is) => is.kind,
            // Why not the literal: the operand is still read, and may be absent.
            None => h::ExprKind::ViewIs {
                value: Box::new(self.expr(operand)?),
                headers: Vec::new(),
                member,
            },
        };
        if !test.negate {
            return Ok(kind);
        }
        let argument = self.synthetic(kind, v.span);
        Ok(h::ExprKind::Unary {
            operator: h::UnaryOperator::LogicalNot,
            argument: Box::new(argument),
        })
    }
    fn error_tag(&mut self, receiver: h::Expr, span: Span) -> h::Expr {
        self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::Builtin(h::BuiltinMember::ErrorClass),
                receiver: Some(Box::new(receiver)),
            },
            span,
        )
    }

    fn error_tag_matches(&mut self, receiver: h::Expr, tag: i32, span: Span) -> h::Expr {
        let class = self.error_tag(receiver, span);
        let expected = self.literal(h::Literal::Number(f64::from(tag)), span);
        self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictEquality,
                left: Box::new(class),
                right: Box::new(expected),
            },
            span,
        )
    }

    /// Test the first tag on the original value and subsequent tags on its
    /// saved cell. An empty set still evaluates the receiver.
    fn error_presence(
        &mut self,
        binary: &BinaryExpression<'_>,
        tags: &[i32],
    ) -> Result<h::ExprKind> {
        let span = binary.span;
        let object = &binary.right;
        let Some((&first, remaining)) = tags.split_first() else {
            // All Error tags are nonnegative, including the library tag.
            // Testing the object against null would introduce a narrowing fact.
            let cell = self.expr(object)?;
            return Ok(h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(self.error_tag(cell, span)),
                right: Box::new(self.literal(h::Literal::Number(0.0), span)),
            });
        };
        let (value, spilled) = if remaining.is_empty() {
            (self.expr(object)?, None)
        } else {
            self.save_error_cell(object)?
        };
        let mut matched = self.error_tag_matches(value, first, span);
        for &tag in remaining {
            let cell = self
                .read_spilled_receiver(object.span())
                .expect("saved Error cell");
            let test = self.error_tag_matches(cell, tag, span);
            matched = self.synthetic(
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::Or,
                    left: Box::new(matched),
                    right: Box::new(test),
                },
                span,
            );
        }
        if let Some(key) = spilled {
            self.spilled_receivers.remove(&key);
        }
        Ok(matched.kind)
    }

    fn save_error_cell(
        &mut self,
        object: &Expression<'_>,
    ) -> Result<(h::Expr, Option<(u32, u32)>)> {
        typeudon_hir::ensure_supported!(
            self.temporary_scopes > 0 || self.module_initializer,
            "an Error member requires a scope for its receiver"
        );
        self.spill_receiver(
            object.span(),
            h::ValueType::builtin(h::BuiltinKind::Error),
            |this| Ok(Box::new(this.expr(object)?)),
        )
    }

    fn dispatch_error_member(
        &mut self,
        object: &Expression<'_>,
        call: Option<&CallExpression<'_>>,
        routes: &[(i32, InstancePosition)],
        span: Span,
    ) -> Result<h::ExprKind> {
        let (value, spilled) = self.save_error_cell(object)?;
        let mut first = Some(value);
        let mut branches = Vec::new();
        // The checker partitions all compatible concrete classes. The final
        // alternative is the sole remaining member, independent of the static type.
        for &(tag, owner) in routes {
            let cell = self
                .read_spilled_receiver(object.span())
                .expect("saved Error cell");
            let mut arguments = vec![cell];
            if let Some(call) = call {
                arguments.extend(self.arguments(&call.arguments)?);
            }
            let run = Self::helper_call(h::FunctionId(owner.oxc_offset()), arguments);
            branches.push((tag, self.synthetic(run, span)));
        }
        let (_, mut selected) = branches.pop().expect("nonempty Error dispatch");
        while let Some((tag, run)) = branches.pop() {
            let cell = if branches.is_empty() {
                first.take().expect("first tag test")
            } else {
                self.read_spilled_receiver(object.span())
                    .expect("saved Error cell")
            };
            let test = self.error_tag_matches(cell, tag, span);
            selected = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(run),
                    no: Box::new(selected),
                },
                span,
            );
        }
        if let Some(key) = spilled {
            self.spilled_receivers.remove(&key);
        }
        Ok(selected.kind)
    }

    fn error_subclass_instanceof(&mut self, v: &BinaryExpression<'_>) -> Result<h::ExprKind> {
        let test = self.checked.references.error_subclass_instanceof
            [&typeudon_frontend_registration::site::Site::<
                typeudon_frontend_registration::site::Expr,
            >::of_oxc_span(v.span)]
            .clone();
        let left = transparent(&v.left);
        // An ordinary operand is used for the presence test and each tag. Repeated reads of
        // storage run nothing; otherwise hold its checked carrier at the first use.
        let span = v.span;
        let caught = match left {
            Expression::Identifier(name) => self.checked.locals.catch_references.get(
                &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
            ),
            _ => None,
        };
        let (present, spilled) = if let Some(binding) = caught {
            (
                self.synthetic(h::ExprKind::CaughtIsError(*binding), span),
                None,
            )
        } else {
            let value = self.expr(left)?;
            let (value, spilled) = if h::actions::reads_storage_through(
                &value,
                &self.path_views(&|view| self.listed_late(view)),
            ) {
                (value, None)
            } else {
                let ty = test.operand.ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "instanceof of an Error subclass requires a checked Error operand carrier",
                    )
                })?;
                typeudon_hir::ensure_supported!(
                    self.temporary_scopes > 0 || self.module_initializer,
                    "instanceof of an Error subclass requires a scope for its operand"
                );
                self.spill_receiver(left.span(), ty, |_| Ok(Box::new(value)))?
            };
            let null = self.literal(h::Literal::Null, span);
            (
                self.synthetic(
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::Inequality,
                        left: Box::new(value),
                        right: Box::new(null),
                    },
                    span,
                ),
                spilled,
            )
        };
        let mut matched: Option<h::Expr> = None;
        for tag in test.tags {
            let receiver = if spilled.is_some() {
                self.read_spilled_receiver(left.span())
                    .ok_or_else(|| anyhow::anyhow!("a spilled Error operand has a temporary"))?
            } else {
                self.expr(left)?
            };
            let same = self.error_tag_matches(receiver, tag, span);
            matched = Some(match matched {
                None => same,
                Some(previous) => self.synthetic(
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Or,
                        left: Box::new(previous),
                        right: Box::new(same),
                    },
                    span,
                ),
            });
        }
        if let Some(key) = spilled {
            self.spilled_receivers.remove(&key);
        }
        Ok(h::ExprKind::Logical {
            operator: h::LogicalOperator::And,
            left: Box::new(present),
            right: Box::new(matched.expect("an Error subclass has a tag")),
        })
    }

    /// The right operand of a binary operator. The divisor, the exponent or the shift count of
    /// a bigint is the `const` literal it names, since the helpers take those as literals.
    pub(super) fn operand(
        &mut self,
        operand: &Expression<'_>,
        operator: oxc_syntax::operator::BinaryOperator,
    ) -> Result<h::Expr> {
        use oxc_syntax::operator::BinaryOperator as Op;
        if matches!(
            operator,
            Op::Division | Op::Remainder | Op::Exponential | Op::ShiftLeft | Op::ShiftRight
        ) && let Some(literal) = self.bigint_constant(operand)
        {
            return Ok(self.literal(literal, operand.span()));
        }
        self.expr(operand)
    }

    pub(super) fn assigned_operand(
        &mut self,
        operand: &Expression<'_>,
        operator: oxc_syntax::operator::AssignmentOperator,
    ) -> Result<h::Expr> {
        use oxc_syntax::operator::AssignmentOperator as Op;
        if matches!(
            operator,
            Op::Division | Op::Remainder | Op::Exponential | Op::ShiftLeft | Op::ShiftRight
        ) && let Some(literal) = self.bigint_constant(operand)
        {
            return Ok(self.literal(literal, operand.span()));
        }
        self.expr(operand)
    }

    fn bigint_constant(&self, operand: &Expression<'_>) -> Option<h::Literal> {
        let Expression::Identifier(name) = transparent(operand) else {
            return None;
        };
        if self.checked.locals.catch_references.contains_key(
            &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
        ) {
            return None;
        }
        let binding = self.lookup(name.name.as_str()).ok()?;
        self.bigint_constants.get(&binding.id).cloned()
    }

    fn identifier(
        &self,
        v: &oxc_ast::ast::IdentifierReference<'_>,
        local: &mut Option<h::BindingId>,
    ) -> Result<h::ExprKind> {
        Ok({
            if let Some(binding) = self
                .checked
                .locals
                .catch_references
                .get(&typeudon_frontend_registration::site::Site::of_oxc_ident(v))
            {
                h::ExprKind::Caught(*binding)
            } else if self
                .checked
                .references
                .undefined_references
                .contains(&typeudon_frontend_registration::site::Site::of_oxc_ident(v))
            {
                h::ExprKind::Literal(h::Literal::Undefined)
            } else if let Some(value) = self.checked.references.global_number_references.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(v.span),
            ) {
                h::ExprKind::Literal(h::Literal::Number(*value))
            } else if let Some(id) = v
                .reference_id
                .get()
                .and_then(|reference| self.normalized.scoping.get_reference(reference).symbol_id())
                .and_then(|symbol| self.module_operands.get(&symbol))
            {
                h::ExprKind::Module(*id)
            } else if let Some(id) = v
                .reference_id
                .get()
                .and_then(|reference| self.generated.template_reads.get(&reference))
                .or_else(|| {
                    self.checked
                        .references
                        .module_references
                        .get(&typeudon_frontend_registration::site::Site::of_oxc_ident(v))
                })
            {
                h::ExprKind::Module(
                    self.modules
                        .get(id)
                        .ok_or_else(|| anyhow::anyhow!("module binding missing"))?
                        .id,
                )
            } else if self
                .checked
                .references
                .enum_references
                .contains(&typeudon_frontend_registration::site::Site::of_oxc_ident(v))
            {
                return Err(unsupported(
                    format!(
                        "enum {} has no value at run time: only a read of one of its members, such as {}.Member, is supported",
                        v.name, v.name
                    ),
                    v.span,
                ));
            } else {
                let binding = self.lookup(v.name.as_str()).map_err(|_| {
                    unsupported(
                        format!(
                            "`{}` is not a local, parameter or declaration of the project, so it has no value at run time: only project bindings and the supported built-ins can be read",
                            v.name
                        ),
                        v.span,
                    )
                })?;
                *local = Some(binding.id);
                h::ExprKind::Local(binding.id)
            }
        })
    }

    /// The identifier's actual Local construction, with the exact expression identity it emitted.
    fn emitted_identifier(&mut self, v: &IdentifierReference<'_>) -> Result<h::Expr> {
        let mut local = None;
        let kind = self.identifier(v, &mut local)?;
        let value = self.synthetic(kind, v.span);
        if let Some(binding) = h::actions::direct_binding_read(&value)
            && let Some((declaration, actual)) = self.ordinary_constant_bindings.get(&binding)
            && let Some(expected) = self.generated.ordinary_scalar_read(v, *declaration)
            && h::constant::same_ordinary_scalar(expected, actual)
        {
            self.literals
                .ordinary_constants
                .insert(value.id, expected.clone());
        }
        if self
            .active_receiver_initializer
            .is_some_and(|(_, binding)| local == Some(binding))
        {
            self.receiver_reads.insert(value.id);
        }
        Ok(value)
    }

    pub(super) fn is_initializing_receiver(&self, value: &h::Expr) -> bool {
        self.receiver_reads.contains(&value.under_view_casts().id)
    }

    fn unary_expression(&mut self, v: &oxc_ast::ast::UnaryExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            if v.operator == oxc_syntax::operator::UnaryOperator::UnaryPlus
                && self
                    .checked
                    .host_calls
                    .string_plus_operators
                    .contains(&typeudon_frontend_registration::site::Site::of_oxc_unary(v))
            {
                // The parser is not in every program; without it this refusal makes the driver add
                // it (see `compile_with_helpers`).
                let Some(function) = self.number_from_string else {
                    return Err(typeudon_hir::Unsupported::ask(
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                let text = self.expr(&v.argument)?;
                Self::helper_call(function, vec![text])
            } else if v.operator == oxc_syntax::operator::UnaryOperator::Void
                && matches!(v.argument, Expression::NumericLiteral(_))
            {
                // A numeric literal has no effects. This canonical undefined
                // expression also remains valid when the name is shadowed.
                h::ExprKind::Literal(h::Literal::Undefined)
            } else if let Expression::BigIntLiteral(value) = &v.argument
                && v.operator == oxc_syntax::operator::UnaryOperator::UnaryNegation
            {
                h::ExprKind::Literal(
                    if let Some(value) = self.checked.literals.udon_long_literals.get(
                        &typeudon_frontend_registration::site::Site::<
                            typeudon_frontend_registration::site::Expr,
                        >::of_oxc_span(v.span),
                    ) {
                        h::Literal::Int64(*value)
                    } else if let Some(value) = self.checked.literals.udon_int_literals.get(
                        &typeudon_frontend_registration::site::Site::<
                            typeudon_frontend_registration::site::Expr,
                        >::of_oxc_span(v.span),
                    ) {
                        h::Literal::Int32(*value)
                    } else {
                        h::Literal::BigInt(bigint_decimal(value, true)?)
                    },
                )
            } else if v.operator == oxc_syntax::operator::UnaryOperator::Delete
                && let Expression::ComputedMemberExpression(target) =
                    v.argument.without_parentheses()
                && let Some(kind) = self.table_element(target)
            {
                // `delete` answers true for a missing key, where the map's `delete` answers false.
                let call = self.table_call(kind, h::MapMember::Delete, target)?;
                let call = self.synthetic(call, v.span);
                let deleted = self.literal(h::Literal::Boolean(true), v.span);
                h::ExprKind::Logical {
                    operator: h::LogicalOperator::Or,
                    left: Box::new(call),
                    right: Box::new(deleted),
                }
            } else if v.operator == oxc_syntax::operator::UnaryOperator::Typeof
                && let Expression::StaticMemberExpression(member) = v.argument.without_parentheses()
                && !member.optional
                && let Some((view, id)) = self.generated.view_field_read(member, self.checked)
                && matches!(
                    self.checked.view_facts.views[&view].members[&id],
                    h::ViewMember::Method { .. }
                )
            {
                self.view_method_typeof(member, view, id, v.span)?
            } else {
                let operator = unary(v.operator)?;
                let argument = self.expr(&v.argument)?;
                // Why here: `!!c` of a comparison is `c`, and every guard reader of the analyses
                // would otherwise have to see through the pair to keep what `c` proves.
                match argument.kind {
                    // Why only the equality operators: `!(a == b)` is `a != b` for every operand,
                    // where `!(a < b)` is not `a >= b` when an operand is NaN.
                    h::ExprKind::Binary {
                        operator: negated,
                        left,
                        right,
                    } if operator == h::UnaryOperator::LogicalNot
                        && negation(negated).is_some() =>
                    {
                        h::ExprKind::Binary {
                            operator: negation(negated).expect("an equality operator"),
                            left,
                            right,
                        }
                    }
                    h::ExprKind::Unary {
                        operator: h::UnaryOperator::LogicalNot,
                        argument: inner,
                    } if operator == h::UnaryOperator::LogicalNot && is_boolean_valued(&inner) => {
                        inner.kind
                    }
                    kind => h::ExprKind::Unary {
                        operator,
                        argument: Box::new(h::Expr { kind, ..argument }),
                    },
                }
            }
        })
    }

    fn view_getter_read(
        &mut self,
        v: &oxc_ast::ast::StaticMemberExpression<'_>,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(!v.optional, "optional getter reads unsupported");
        let method = self.checked.project_calls.getter_reads[&Site::of_oxc(v)];
        let (kind, shape) = self.functions[&method];
        ensure!(
            kind == h::CallableKind::ObjectMethod && shape.is_some(),
            "view implementation getter requires object receiver"
        );
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function: method,
                kind,
                shape,
            },
            receiver: Some(Box::new(self.expr(&v.object)?)),
            arguments: Vec::new(),
        })
    }
    /// The operand of an assertion, which erases to it; a `bigint` asserted as `UdonInt` keeps its
    /// value, so the emitter has to prove the value fits the 32-bit carrier.
    fn bigint_asserted_int(
        &mut self,
        span: oxc_span::Span,
        operand: &Expression<'_>,
    ) -> Result<h::Expr> {
        let value = self.expr(operand)?;
        let site = typeudon_frontend_registration::site::Site::of_oxc_span(span);
        if !self
            .checked
            .host_calls
            .bigint_udon_int_casts
            .contains(&site)
        {
            return Ok(value);
        }
        // `BigInt(n) as UdonInt` is already the native conversion of `n`.
        if let h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::BigInt(h::BigIntRepresentation::NativeInt32)),
            ..
        } = value.kind
        {
            return Ok(value);
        }
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::BigIntAsUdonInt),
                receiver: None,
                arguments: vec![value],
            },
            span,
        ))
    }
    fn await_expression(&mut self, value: &AwaitExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            self.await_unread = std::mem::take(&mut self.statement_awaits);
            let operand = self.await_operand(&value.argument)?;
            let cell = self
                .checked
                .host_calls
                .awaited_cells
                .get(&Site::of_oxc_await(value))
                .copied();
            let id = h::ExprId(self.next_expr);
            self.next_expr += 1;
            h::ExprKind::Await(Box::new(match cell {
                Some(ty)
                    if !matches!(
                        operand.kind,
                        h::ExprKind::Call {
                            target: h::CallTarget::Host(h::HostCall::PromiseCellValue(..)),
                            ..
                        }
                    ) =>
                {
                    h::Expr {
                        id,
                        origin: operand.origin,
                        kind: h::ExprKind::Call {
                            target: h::CallTarget::Host(h::HostCall::PromiseCellValue(
                                ty,
                                h::CellRead::Awaited,
                            )),
                            receiver: Some(Box::new(operand)),
                            arguments: Vec::new(),
                        },
                    }
                }
                _ => operand,
            }))
        })
    }

    fn identifier_read(&mut self, v: &IdentifierReference<'_>) -> Result<h::Expr> {
        Ok({
            let value = self.emitted_identifier(v)?;
            match self
                .checked
                .view_facts
                .view_projections
                .get(&crate::check::SourceSpan {
                    start: v.span.start,
                    end: v.span.end,
                })
                .copied()
                .filter(|_| self.unprojected != Some(v.span.start))
            {
                Some(view) => self.synthetic(
                    h::ExprKind::ViewUpcast {
                        value: Box::new(value),
                        view,
                        narrowing: true,
                    },
                    v.span,
                ),
                None => value,
            }
        })
    }

    fn view_field_update(&mut self, v: &UpdateExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            let SimpleAssignmentTarget::StaticMemberExpression(member) = &v.argument else {
                unreachable!()
            };
            let WriteReach::Arms(arms) = self.checked.write_reach(member) else {
                unreachable!("tested by the guard")
            };
            self.shared_write(&member.object, arms, v.span, |_, place| {
                Ok(h::ExprKind::Update {
                    operator: match v.operator {
                        oxc_syntax::operator::UpdateOperator::Increment => {
                            h::UpdateOperator::Increment
                        }
                        oxc_syntax::operator::UpdateOperator::Decrement => {
                            h::UpdateOperator::Decrement
                        }
                    },
                    target: place,
                    prefix: v.prefix,
                })
            })?
        })
    }

    /// The accessor calls that serve a write of `member`, where one does.
    fn served_property(&self, member: &StaticMemberExpression<'_>) -> Option<modify::Served> {
        match self.checked.write_reach(member) {
            WriteReach::View { view, member } => Some(modify::Served::View { view, member }),
            WriteReach::Setter { getter, setter } => Some(modify::Served::Class { getter, setter }),
            WriteReach::Arms(_) | WriteReach::Place => None,
        }
    }

    /// Whether the write of `member` goes to one of the layouts of a union.
    fn reaches_arms(&self, member: &StaticMemberExpression<'_>) -> bool {
        matches!(self.checked.write_reach(member), WriteReach::Arms(_))
    }

    fn assignment_expression(
        &mut self,
        v: &AssignmentExpression<'_>,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::ExprKind> {
        let expected = self
            .normalized
            .receiver_initialization(v.unstable_address());
        let used = self.unused_update.take() != Some(v.span.start);
        if let Some(kind) = self.regexp_value_last_index_assignment(v, used)? {
            return Ok(kind);
        }
        Ok({
            if v.operator == oxc_syntax::operator::AssignmentOperator::Assign
                && let AssignmentTarget::AssignmentTargetIdentifier(name) = &v.left
                && let Some(&binding) = self.checked.locals.catch_references.get(
                    &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
                )
            {
                let span = v.right.span();
                let operand = crate::check::SourceSpan {
                    start: span.start,
                    end: span.end,
                };
                let Some(kind) = self
                    .checked
                    .operand_types
                    .get(&operand)
                    .copied()
                    .and_then(h::CaughtScalarKind::from_value_type)
                else {
                    typeudon_hir::bail_unsupported!(
                        "assignment to a catch binding is not supported without a checked plain String, Boolean, or Number operand"
                    );
                };
                h::ExprKind::SetCaughtScalar {
                    binding,
                    kind,
                    value: Box::new(self.expr(&v.right)?),
                }
            } else if let Some(kind) = self.key_assignment(v)? {
                kind
            } else {
                let mut receipt = None;
                let target = self.place_with_receiver_operation(&v.left, expected, &mut receipt)?;
                typeudon_hir::ensure_supported!(
                    expected.is_none() || receipt.is_some(),
                    "the checked super message requires its actual native place"
                );
                self.place_assignment_with_receiver_operation(
                    target,
                    v,
                    receipt,
                    receiver_operation,
                )?
            }
        })
    }

    /// `v`, whose target is the native place `target`.
    pub(super) fn place_assignment(
        &mut self,
        target: h::Place,
        v: &AssignmentExpression<'_>,
    ) -> Result<h::ExprKind> {
        self.place_assignment_with_receiver_operation(target, v, None, &mut None)
    }

    fn place_assignment_with_receiver_operation(
        &mut self,
        target: h::Place,
        v: &AssignmentExpression<'_>,
        receipt: Option<crate::tsnormalize::NormalizedReceiverInitialization>,
        receiver_operation: &mut Option<crate::tsnormalize::NormalizedReceiverInitialization>,
    ) -> Result<h::ExprKind> {
        Ok({
            if v.operator == oxc_syntax::operator::AssignmentOperator::Assign
                && let h::Place::Local(binding) = &target
                && let AssignmentTarget::AssignmentTargetIdentifier(name) = &v.left
                && let Some((locals, source)) =
                    self.regexp_match_write(InstancePosition::from_oxc(name.span.start), *binding)
                && let Some(kind) = self.regexp_match_assignment(&locals, &source, v)?
            {
                return Ok(kind);
            }
            let value = self.assigned_operand(&v.right, v.operator)?;
            if let h::Place::Field {
                target: h::FieldTarget::Object { shape, field },
                receiver: Some(receiver),
            } = &target
                && let Some(record) = self.checked.object_facts.record_shapes.get(shape)
                && let Some((length, count)) = record.writable_tuple_tail(field.0)
            {
                typeudon_hir::ensure_supported!(
                    v.operator == oxc_syntax::operator::AssignmentOperator::Assign
                        && receipt.is_none(),
                    "an optional tuple tail needs a direct assignment"
                );
                let shape = *shape;
                let ty = record.fields[count - 1].ty;
                let held = self.binding("#tuple", h::ValueType::object(shape), false);
                let item = self.binding("#item", ty, false);
                let stored = self.read(&item, v.span);
                let size = self.literal(h::Literal::Number(count as f64), v.span);
                let mut statements = Vec::new();
                for (field, operand) in [(*field, stored), (h::FieldId(length), size)] {
                    let object = self.read(&held, v.span);
                    let assign = self.synthetic(
                        h::ExprKind::Assign {
                            operator: h::AssignmentOperator::Assign,
                            target: h::Place::Field {
                                target: h::FieldTarget::Object { shape, field },
                                receiver: Some(Box::new(object)),
                            },
                            value: Box::new(operand),
                        },
                        v.span,
                    );
                    statements.push(self.synthetic_statement(h::StmtKind::Eval(assign), v.span));
                }
                return self.record_store_call(
                    "<tuple tail>",
                    &[held, item.clone()],
                    statements,
                    &item,
                    vec![*receiver.clone(), value],
                    v.span,
                );
            }
            if let Some(operator) = compound_binary(v.operator)
                && let Some(kind) = self.read_modify_write(
                    &target,
                    v.left.span(),
                    operator,
                    self.as_addition_operand(value.clone(), operator, v.right.span()),
                    v.span,
                )?
            {
                kind
            } else {
                let value = match compound_binary(v.operator) {
                    Some(operator) => self.as_addition_operand(value, operator, v.right.span()),
                    None => value,
                };
                let operator = assignment(v.operator)?;
                if let Some(receipt) = receipt {
                    typeudon_hir::ensure_supported!(
                        operator == h::AssignmentOperator::Assign
                            && receiver_operation.replace(receipt).is_none(),
                        "the checked super message requires its actual plain store"
                    );
                }
                h::ExprKind::Assign {
                    operator,
                    target,
                    value: Box::new(value),
                }
            }
        })
    }

    fn update_expression(&mut self, v: &UpdateExpression<'_>) -> Result<h::ExprKind> {
        let unused = self.unused_update.take() == Some(v.span.start);
        if let Some(kind) = self.regexp_value_last_index_update(v, unused)? {
            return Ok(kind);
        }
        if let Some(kind) = self.key_update(v, unused)? {
            return Ok(kind);
        }
        let target = self.simple_place(&v.argument)?;
        self.place_update(target, v, unused)
    }

    /// `v`, whose target is the native place `target`.
    pub(super) fn place_update(
        &mut self,
        target: h::Place,
        v: &UpdateExpression<'_>,
        unused: bool,
    ) -> Result<h::ExprKind> {
        Ok({
            let increment = v.operator == oxc_syntax::operator::UpdateOperator::Increment;
            // Why `x - -1` for `++` of a number: `+` also takes a string, so a stale
            // narrowing would be removed and `++` would join text where it adds.
            let number = InstanceSpan::from_oxc(v.argument.span())
                .and_then(|at| {
                    self.checked
                        .mixed_reads
                        .get(&at)
                        .or_else(|| self.checked.element_reads.get(&at))
                })
                .is_some_and(|narrowed| {
                    narrowed.payload == Some(h::PayloadKind::Scalar(h::ScalarKind::Number))
                });
            let (operator, step) = match (increment, number) {
                (true, true) => (h::BinaryOperator::Subtraction, -1.0),
                (true, false) => (h::BinaryOperator::Addition, 1.0),
                (false, _) => (h::BinaryOperator::Subtraction, 1.0),
            };
            let one = self.literal(h::Literal::Number(step), v.span);
            // Why only a prefix update: the value of `x++` is the number before the update,
            // which the rewrite to an assignment does not keep.
            if (v.prefix || unused)
                && let Some(kind) =
                    self.read_modify_write(&target, v.argument.span(), operator, one, v.span)?
            {
                kind
            } else {
                h::ExprKind::Update {
                    operator: if increment {
                        h::UpdateOperator::Increment
                    } else {
                        h::UpdateOperator::Decrement
                    },
                    target,
                    prefix: v.prefix,
                }
            }
        })
    }

    fn regexp_metadata_program(
        &mut self,
        compiled: &typeudon_frontend_regexp::regexp_program::Compiled,
        span: oxc_span::Span,
    ) -> h::Expr {
        let items = compiled
            .program
            .iter()
            .map(|instruction| {
                h::ArrayItem::Element(
                    self.literal(h::Literal::Number(f64::from(*instruction)), span),
                )
            })
            .collect();
        self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items,
            },
            span,
        )
    }

    pub(super) fn regexp_metadata_result_call(
        &mut self,
        kind: crate::check::RegexpMetadataKind,
        compiled: &typeudon_frontend_regexp::regexp_program::Compiled,
        subject: h::Expr,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let program = self.regexp_metadata_program(compiled, span);
        let slots = || (2 * (compiled.groups + 1)) as f64;
        let (function, exec) = match kind {
            crate::check::RegexpMetadataKind::Exec if compiled.sticky => {
                (self.regexp_match_at_start, false)
            }
            crate::check::RegexpMetadataKind::Exec => {
                let function = if compiled.groups > 0 && compiled.optional_groups.contains(&true) {
                    self.regexp_match_first_optional
                } else if compiled.groups > 0 {
                    self.regexp_match_first
                } else if compiled.backtracks {
                    self.regexp_match_groups
                } else {
                    self.regexp_match
                };
                (function, true)
            }
            crate::check::RegexpMetadataKind::Match => {
                let function = if compiled.groups > 0 && !compiled.global {
                    if compiled.optional_groups.contains(&true) {
                        self.regexp_match_first_optional
                    } else {
                        self.regexp_match_first
                    }
                } else if compiled.backtracks {
                    self.regexp_match_groups
                } else {
                    self.regexp_match
                };
                (function, false)
            }
        };
        let function =
            function.ok_or_else(|| anyhow::anyhow!("regexp metadata result helper is missing"))?;
        let mut arguments = vec![program, subject];
        if exec {
            if compiled.groups > 0 {
                arguments
                    .push(self.synthetic(h::ExprKind::Literal(h::Literal::Number(slots())), span));
            } else if compiled.backtracks {
                arguments
                    .push(self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), span));
                arguments
                    .push(self.synthetic(h::ExprKind::Literal(h::Literal::Number(slots())), span));
                arguments.push(self.synthetic(
                    h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                    span,
                ));
            } else {
                arguments
                    .push(self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), span));
            }
        } else if compiled.groups > 0 && !compiled.global {
            arguments.push(self.synthetic(h::ExprKind::Literal(h::Literal::Number(slots())), span));
        } else if compiled.backtracks {
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Boolean(compiled.global)),
                span,
            ));
            arguments.push(self.synthetic(h::ExprKind::Literal(h::Literal::Number(slots())), span));
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Boolean(!compiled.memo_blocked)),
                span,
            ));
        } else {
            arguments.push(self.synthetic(
                h::ExprKind::Literal(h::Literal::Boolean(compiled.global)),
                span,
            ));
        }
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::FreeFunction,
                    shape: None,
                },
                receiver: None,
                arguments,
            },
            span,
        ))
    }

    /// The groups local of a binding that holds no match yet, or `null`: an empty array.
    pub(super) fn regexp_groups_none(
        &mut self,
        groups: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        let Some(h::PayloadKind::Array(element)) = groups.declared.payload else {
            unreachable!("a groups local is an array")
        };
        self.synthetic(
            h::ExprKind::Array {
                element,
                items: Vec::new(),
            },
            span,
        )
    }

    /// A copy of the match array `binding` holds, taken where the match or `exec` call wrote it.
    pub(super) fn regexp_groups_copy(
        &mut self,
        binding: &h::Binding,
        groups: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        let array = self.read(binding, span);
        let copy = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArraySlice),
                receiver: Some(Box::new(array)),
                arguments: Vec::new(),
            },
            span,
        );
        // Why tested whatever the binding's type says: `as` can declare a result present.
        let array = self.read(binding, span);
        let null = self.literal(h::Literal::Null, span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(array),
                right: Box::new(null),
            },
            span,
        );
        let none = self.regexp_groups_none(groups, span);
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(copy),
                no: Box::new(none),
            },
            span,
        )
    }

    /// A named group of `binding`, which is a match binding or an array that already is a
    /// `groups` value.
    pub(super) fn regexp_group_read_on(
        &mut self,
        binding: &h::Binding,
        names: &[(String, usize)],
        property: &str,
        span: oxc_span::Span,
    ) -> h::Expr {
        let Some(copy) = self
            .regexp_match_locals
            .values()
            .find(|locals| locals.binding.id == binding.id)
            .and_then(|locals| locals.groups.clone())
        else {
            return self.regexp_group_element(binding, names, property, span);
        };
        let value = self.regexp_group_element(&copy, names, property, span);
        // Why the length of the match binding: the copy is never null, so without a read of
        // the binding nothing would ask for the match to be present.
        let length = self.array_length(binding, span);
        let zero = self.literal(h::Literal::Number(0.0), span);
        let test = self.synthetic(
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(length),
                right: Box::new(zero),
            },
            span,
        );
        let never = self.literal(h::Literal::Undefined, span);
        self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(never),
                no: Box::new(value),
            },
            span,
        )
    }

    fn regexp_group_element(
        &mut self,
        binding: &h::Binding,
        names: &[(String, usize)],
        property: &str,
        span: oxc_span::Span,
    ) -> h::Expr {
        let indices: Vec<usize> = names
            .iter()
            .filter_map(|(name, index)| (name == property).then_some(*index))
            .collect();
        let index_value = |this: &mut Self, index: usize| {
            let array = this.synthetic(h::ExprKind::Local(binding.id), span);
            let index = this.literal(h::Literal::Number(index as f64), span);
            this.synthetic(h::ExprKind::boundary_checked_index(array, index), span)
        };
        let Some(&last) = indices.last() else {
            return self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), span);
        };
        let mut value = index_value(self, last);
        for &index in indices[..indices.len() - 1].iter().rev() {
            let yes = index_value(self, index);
            let test_value = index_value(self, index);
            let undefined = self.synthetic(h::ExprKind::Literal(h::Literal::Undefined), span);
            let test = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictInequality,
                    left: Box::new(test_value),
                    right: Box::new(undefined),
                },
                span,
            );
            value = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(value),
                },
                span,
            );
        }
        value
    }

    /// The `index`, `input` or `groups` of a variable that carries a match, read from what is
    /// kept beside it.
    fn regexp_match_read(&mut self, v: &StaticMemberExpression<'_>) -> Result<Option<h::ExprKind>> {
        if v.optional {
            return Ok(None);
        }
        let site = typeudon_frontend_registration::site::Site::of_oxc(v);
        let Some(locals) = self
            .checked
            .regexp_match_reads
            .get(&site)
            .copied()
            .and_then(|holder| self.regexp_match_visible(holder))
        else {
            return Ok(None);
        };
        let member = match self.checked.regexp_metadata_reads.get(&site) {
            Some(crate::check::RegexpMetadataMember::Index) => &locals.index,
            Some(crate::check::RegexpMetadataMember::Input) => &locals.input,
            Some(crate::check::RegexpMetadataMember::Groups) => {
                if locals.group_names()?.is_empty() {
                    return Ok(Some(h::ExprKind::Literal(h::Literal::Undefined)));
                }
                let Some(groups) = &locals.groups else {
                    return Ok(None);
                };
                groups
            }
            None => return Ok(None),
        };
        Ok(Some(match &locals.present {
            None => h::ExprKind::Local(member.id),
            Some(present) => h::ExprKind::Conditional {
                test: Box::new(self.read(present, v.span)),
                yes: Box::new(self.read(member, v.span)),
                no: Box::new(self.literal(h::Literal::Undefined, v.span)),
            },
        }))
    }

    /// A named group read from a match's `groups`: of the variable itself, or of a binding that
    /// holds its groups, an optional chain's receiver included.
    fn regexp_match_group(
        &mut self,
        v: &StaticMemberExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        let site = typeudon_frontend_registration::site::Site::of_oxc(v);
        let Some(locals) = self
            .checked
            .regexp_group_reads
            .get(&site)
            .copied()
            .and_then(|holder| self.regexp_match_visible(holder))
        else {
            return Ok(None);
        };
        let property = v.property.name.as_str();
        let names = locals.group_names()?;
        if !names.iter().any(|(name, _)| name == property) {
            return Ok(None);
        }
        let binding = match v.object.get_inner_expression() {
            Expression::Identifier(id) => self.lookup(id.name.as_str())?.clone(),
            Expression::StaticMemberExpression(groups) if !groups.optional => {
                locals.binding.clone()
            }
            _ => return Ok(None),
        };

        Ok(Some(
            self.regexp_group_read_on(&binding, &names, property, v.property.span)
                .kind,
        ))
    }

    /// A regex literal as a value constructs the checked RegExp helper class.
    pub(super) fn regexp_value_literal(
        &mut self,
        literal: &RegExpLiteral<'_>,
    ) -> Result<h::ExprKind> {
        let raw = literal
            .raw
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("a RegExp literal has its source"))?;
        let raw = raw.as_str();
        let (compiled, seen) = typeudon_frontend_regexp::regexp_test::compile_raw(
            raw, true, true, true,
        )
        .ok_or_else(|| {
            typeudon_hir::Unsupported::reject("`RegExp` has no supported representation: a RegExp value pattern is outside the matcher subset".to_string())
        })?;
        let close = raw
            .rfind('/')
            .ok_or_else(|| anyhow::anyhow!("a RegExp literal ends with its slash"))?;
        let source = raw[1..close].to_owned();
        let flags = typeudon_frontend_regexp::regexp_lower::canonical_flags(&seen);
        self.regexp_value_construct(compiled, source, flags, literal.span)
    }

    pub(super) fn regexp_value_construct(
        &mut self,
        compiled: typeudon_frontend_regexp::regexp_program::Compiled,
        source: String,
        flags: String,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let (Some(shape), Some(constructor)) =
            (self.regexp_value_shape, self.regexp_value_constructor)
        else {
            bail!("the RegExp value helper class is not declared");
        };
        let program_items = compiled
            .program
            .iter()
            .map(|instruction| {
                h::ArrayItem::Element(
                    self.literal(h::Literal::Number(f64::from(*instruction)), span),
                )
            })
            .collect();
        let program = self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::Number),
                items: program_items,
            },
            span,
        );
        let source = self.literal(h::Literal::String(source), span);
        let flags = self.literal(h::Literal::String(flags), span);
        let slots = self.literal(h::Literal::Number((2 * (compiled.groups + 1)) as f64), span);
        let backtracks = self.literal(h::Literal::Boolean(compiled.backtracks), span);
        let mut names = vec![String::new(); compiled.groups];
        for (name, number) in &compiled.names {
            if let Some(slot) = names.get_mut(number.saturating_sub(1)) {
                *slot = name.clone();
            }
        }
        let names_items = names
            .into_iter()
            .map(|name| h::ArrayItem::Element(self.literal(h::Literal::String(name), span)))
            .collect();
        let names = self.synthetic(
            h::ExprKind::Array {
                element: h::ArrayElementKind::Scalar(h::ScalarKind::String),
                items: names_items,
            },
            span,
        );
        Ok(h::ExprKind::New {
            target: h::NewTarget::Constructor {
                function: constructor,
                shape: Some(shape),
            },
            arguments: vec![program, source, flags, slots, backtracks, names],
        })
    }

    pub(super) fn regexp_value_exec_index_call(
        &mut self,
        receiver: &Expression<'_>,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let Some(shape) = self.regexp_value_shape else {
            bail!("the RegExp value helper class is not declared");
        };
        let Some(function) = self.regexp_value_exec_index else {
            bail!("the RegExp value execIndex helper is not declared");
        };
        let receiver = self.expr(receiver)?;
        Ok(self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::ObjectMethod,
                    shape: Some(shape),
                },
                receiver: Some(Box::new(receiver)),
                arguments: Vec::new(),
            },
            span,
        ))
    }

    pub(super) fn regexp_value_last_index_target(
        &mut self,
        member: &StaticMemberExpression<'_>,
    ) -> Result<Option<(h::ShapeId, h::FunctionId, h::FunctionId)>> {
        if member.optional
            || self
                .checked
                .regexp_value_members
                .get(&Site::of_oxc(member))
                .copied()
                != Some(
                    typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember::LastIndex,
                )
        {
            return Ok(None);
        }
        let (Some(shape), Some(getter)) = (
            self.regexp_value_shape,
            self.regexp_value_methods
                .get(&typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember::LastIndex)
                .copied(),
        ) else {
            return Ok(None);
        };
        let Some(setter) = self
            .regexp_value_setters
            .get(&typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember::LastIndex)
            .copied()
        else {
            return Ok(None);
        };
        let Expression::Identifier(id) = &member.object else {
            return Ok(None);
        };
        let Ok(binding) = self.lookup(id.name.as_str()) else {
            return Ok(None);
        };
        if binding.declared.payload != Some(h::PayloadKind::Object(shape)) {
            return Ok(None);
        }
        Ok(Some((shape, getter, setter)))
    }

    pub(super) fn regexp_value_receiver(
        &mut self,
        shape: h::ShapeId,
        object: &Expression<'_>,
    ) -> Result<h::Expr> {
        let _ = shape;
        self.expr(object)
    }

    pub(super) fn regexp_value_call(
        &mut self,
        shape: h::ShapeId,
        function: h::FunctionId,
        receiver: h::Expr,
        arguments: Vec<h::Expr>,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::ObjectMethod,
                    shape: Some(shape),
                },
                receiver: Some(Box::new(receiver)),
                arguments,
            },
            span,
        )
    }

    fn regexp_value_last_index_assignment(
        &mut self,
        v: &AssignmentExpression<'_>,
        used: bool,
    ) -> Result<Option<h::ExprKind>> {
        let AssignmentTarget::StaticMemberExpression(member) = &v.left else {
            return Ok(None);
        };
        let Some((shape, getter, setter)) = self.regexp_value_last_index_target(member)? else {
            return Ok(None);
        };
        let served = modify::Served::LastIndex {
            shape,
            getter,
            setter,
        };
        let change = modify::Change::Assign(v.operator, &v.right);
        self.property_change(member, served, v.span, change, used)
            .map(Some)
    }

    fn regexp_value_last_index_update(
        &mut self,
        v: &UpdateExpression<'_>,
        unused: bool,
    ) -> Result<Option<h::ExprKind>> {
        let SimpleAssignmentTarget::StaticMemberExpression(member) = &v.argument else {
            return Ok(None);
        };
        let Some((shape, getter, setter)) = self.regexp_value_last_index_target(member)? else {
            return Ok(None);
        };
        let served = modify::Served::LastIndex {
            shape,
            getter,
            setter,
        };
        let change = modify::Change::Step {
            increment: v.operator == oxc_syntax::operator::UpdateOperator::Increment,
            old: !v.prefix && !unused,
        };
        self.property_change(member, served, v.span, change, !unused)
            .map(Some)
    }

    fn regexp_value_member_read(
        &mut self,
        v: &StaticMemberExpression<'_>,
    ) -> Result<Option<h::ExprKind>> {
        if v.optional {
            return Ok(None);
        }
        let Some(member) = self
            .checked
            .regexp_value_members
            .get(&typeudon_frontend_registration::site::Site::of_oxc(v))
            .copied()
        else {
            return Ok(None);
        };
        let Some(shape) = self.regexp_value_shape else {
            return Ok(None);
        };
        let Some(function) = self.regexp_value_methods.get(&member).copied() else {
            return Ok(None);
        };
        let receiver = self.expr(&v.object)?;
        Ok(Some(h::ExprKind::Call {
            target: h::CallTarget::Project {
                function,
                kind: h::CallableKind::ObjectMethod,
                shape: Some(shape),
            },
            receiver: Some(Box::new(receiver)),
            arguments: Vec::new(),
        }))
    }

    fn static_member_read(&mut self, v: &StaticMemberExpression<'_>) -> Result<h::ExprKind> {
        if let Some(kind) = self.regexp_value_member_read(v)? {
            return Ok(kind);
        }
        if let Some(kind) = self.regexp_match_group(v)? {
            return Ok(kind);
        }
        if let Some(kind) = self.regexp_match_read(v)? {
            return Ok(kind);
        }
        Ok({
            if let Some(value) = self.checked.references.global_number_references.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(v.span),
            ) {
                h::ExprKind::Literal(h::Literal::Number(*value))
            } else if let Some(identity) = self.static_binding(v)? {
                h::ExprKind::Module(identity)
            } else if let Some(fact) = self.external_field(v) {
                self.external_field_read(v, &fact)?
            } else if !v.optional
                && self
                    .checked
                    .arrays
                    .list_lengths
                    .contains(&typeudon_frontend_registration::site::Site::of_oxc(v))
            {
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::List(h::ListOp::Length)),
                    receiver: Some(Box::new(self.expr(&v.object)?)),
                    arguments: Vec::new(),
                }
            } else {
                let (target, receiver) = self.member(v)?;
                let asserted = if target == h::FieldTarget::Builtin(h::BuiltinMember::ErrorMessage)
                    && self
                        .checked
                        .references
                        .unnarrowed_error_reads
                        .contains(&typeudon_frontend_registration::site::Site::of_oxc(v))
                {
                    self.caught_variable(&v.object)
                } else {
                    None
                };
                let read = self.present_read(v, target, receiver)?;
                let read = match self
                    .checked
                    .arrays
                    .typed_array_byte_lengths
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(v))
                {
                    Some(size) => {
                        let span = v.span;
                        let length = self.synthetic(read, span);
                        let size = self.literal(h::Literal::Number(*size), span);
                        h::ExprKind::Binary {
                            operator: h::BinaryOperator::Multiplication,
                            left: Box::new(length),
                            right: Box::new(size),
                        }
                    }
                    None => read,
                };
                match asserted {
                    // `(e as Error).message` is the message only of an Error: another thrown
                    // value has none. The branch for it stays a caught value, which no
                    // program can use, so the read compiles only where every throw that
                    // reaches the catch is an Error (the test then folds to true).
                    Some(binding) => {
                        let test = self.synthetic(h::ExprKind::CaughtIsError(binding), v.span);
                        let yes = self.synthetic(read, v.span);
                        let no = self.synthetic(h::ExprKind::Caught(binding), v.span);
                        h::ExprKind::Conditional {
                            test: Box::new(test),
                            yes: Box::new(yes),
                            no: Box::new(no),
                        }
                    }
                    None => read,
                }
            }
        })
    }

    /// The map kind of `table[key]` on a numeric-index object, which is stored as a map.
    pub(super) fn table_element(&self, v: &ComputedMemberExpression<'_>) -> Option<h::MapType> {
        self.checked
            .host_calls
            .table_elements
            .get(&Site::of_oxc_span(v.span))
            .copied()
    }

    /// `table[key]` as the map operation `member` on the table with the key.
    fn table_call(
        &mut self,
        kind: h::MapType,
        member: h::MapMember,
        v: &ComputedMemberExpression<'_>,
    ) -> Result<h::ExprKind> {
        Ok(h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::Map(kind, member)),
            receiver: Some(Box::new(self.expr(&v.object)?)),
            arguments: vec![self.expr(&v.expression)?],
        })
    }

    /// `table[key] = value;`: the map's `set`, whose operands are evaluated in the source order.
    /// Only the statement, since `set` answers the map and the assignment answers the value.
    pub(super) fn table_write(
        &mut self,
        expression: &Expression<'_>,
    ) -> Result<Option<h::StmtKind>> {
        let Expression::AssignmentExpression(assignment) = expression else {
            return Ok(None);
        };
        let AssignmentTarget::ComputedMemberExpression(v) = &assignment.left else {
            return Ok(None);
        };
        let Some(kind) = self.table_element(v) else {
            return Ok(None);
        };
        typeudon_hir::ensure_supported!(
            assignment.operator == oxc_syntax::operator::AssignmentOperator::Assign,
            "a numeric-index object is written only by `table[key] = value;`: write `table[key] = (table[key] ?? initial) + value;`"
        );
        let receiver = self.expr(&v.object)?;
        let key = self.expr(&v.expression)?;
        let value = self.assigned_operand(&assignment.right, assignment.operator)?;
        let call = self.synthetic(
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Map(kind, h::MapMember::Set)),
                receiver: Some(Box::new(receiver)),
                arguments: vec![key, value],
            },
            assignment.span,
        );
        Ok(Some(h::StmtKind::Eval(call)))
    }

    /// A numeric-index object literal, as a new map with each member set in order.
    fn table_literal(&mut self, v: &ObjectExpression<'_>, kind: h::MapType) -> Result<h::ExprKind> {
        let span = v.span;
        let mut value = h::ExprKind::New {
            target: h::NewTarget::Map(kind),
            arguments: Vec::new(),
        };
        for property in &v.properties {
            let ObjectPropertyKind::ObjectProperty(property) = property else {
                typeudon_hir::bail_unsupported!("a numeric-index object literal has no spread")
            };
            // A numeric name written as a key may have been rewritten as its canonical text,
            // which `Number` reads back exactly.
            let key = match &property.key {
                PropertyKey::StaticIdentifier(name) => {
                    let number = name.name.parse::<f64>()?;
                    self.literal(h::Literal::Number(number), name.span)
                }
                key => self
                    .expr(key.as_expression().ok_or_else(|| {
                        anyhow::anyhow!("a numeric-index key is an expression")
                    })?)?,
            };
            let arguments = vec![key, self.expr(&property.value)?];
            let receiver = self.synthetic(value, span);
            value = h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Map(kind, h::MapMember::Set)),
                receiver: Some(Box::new(receiver)),
                arguments,
            };
        }
        Ok(value)
    }

    fn computed_member_read(&mut self, v: &ComputedMemberExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            typeudon_hir::ensure_supported!(!v.optional, "optional indexing unsupported");
            if let Some(kind) = self.table_element(v) {
                self.table_call(kind, h::MapMember::Get, v)?
            } else if let Some(read) = self.split_arm_read(v)? {
                read
            } else if self.checked.arrays.list_indexes.contains_key(
                &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
            ) {
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::List(h::ListOp::Get)),
                    receiver: Some(Box::new(self.expr(&v.object)?)),
                    arguments: vec![self.expr(&v.expression)?],
                }
            } else if let Some(target) = self.tuple_position(v) {
                let get = h::ExprKind::Get {
                    target,
                    receiver: Some(Box::new(self.expr(&v.object)?)),
                };
                // A position of a rest tuple's rest is an element of the array behind it.
                if let Some(&index) = self
                    .checked
                    .object_facts
                    .rest_tuple_reads
                    .get(&InstancePosition::from_oxc(v.expression.span().start))
                {
                    let array = self.synthetic(get, v.span);
                    let index = self.literal(h::Literal::Number(index as f64), v.span);
                    h::ExprKind::boundary_checked_index(array, index)
                } else {
                    get
                }
            } else if let Some(read) = self.union_key_read(v)? {
                read
            } else {
                h::ExprKind::boundary_checked_index(
                    self.expr(&v.object)?,
                    self.expr(&v.expression)?,
                )
            }
        })
    }

    /// Keep what `x instanceof this` of a static member tests for each class the member can be
    /// called on. The test itself is lowered for the declaring class, which is the class the
    /// checker reads `this` as.
    fn record_static_this_test(&mut self, v: &BinaryExpression<'_>) {
        let Expression::ThisExpression(this) = transparent(&v.right) else {
            return;
        };
        let at = SourceOffset(this.span.start);
        let references = &self.checked.references;
        if references.static_initializer_this.contains(&at) {
            return;
        }
        let Some(&declaring) = references.static_this_receivers.get(&at) else {
            return;
        };
        let extends = &self.checked.object_facts.static_extends;
        // Whether `class` is `base` or extends it. Why bounded: `class A extends A` is an error
        // the type check reports later.
        let is_a = |class: h::ShapeId, base: h::ShapeId| {
            std::iter::successors(Some(class), |at| extends.get(at).copied())
                .take(extends.len() + 1)
                .any(|at| at == base)
        };
        // The shapes of a view test name every class of the view below the declaring class, so
        // the ones below a subclass are among them.
        let shapes = self
            .checked
            .view_facts
            .view_instanceof
            .get(&Site::of_oxc_span(v.span))
            .map(|(shapes, _)| shapes)
            .filter(|shapes| shapes.iter().all(|shape| is_a(*shape, declaring)));
        let headers = extends
            .keys()
            .copied()
            .filter(|class| is_a(*class, declaring))
            .chain([declaring])
            .map(|class| {
                let own = shapes.map(|shapes| {
                    shapes
                        .iter()
                        .filter(|shape| is_a(**shape, class))
                        .flat_map(|shape| {
                            self.checked
                                .view_facts
                                .layout_header_domain(*shape)
                                .members()
                        })
                        .collect()
                });
                (class, own)
            })
            .collect();
        self.static_this_tests.insert(
            (v.span.start, v.span.end),
            h::StaticThisTest { declaring, headers },
        );
    }

    fn view_instanceof(
        &mut self,
        v: &BinaryExpression<'_>,
        (shapes, nullable): (Vec<h::ShapeId>, bool),
    ) -> Result<h::ExprKind> {
        // The same membership test represents both a known-empty class set and nonempty sets.
        // Only a nonempty nullable identifier needs the outer presence proof; an empty set
        // reads its operand once and requires no header.
        let guard_presence = nullable
            && !shapes.is_empty()
            && matches!(v.left.without_parentheses(), Expression::Identifier(_));
        let headers = shapes
            .into_iter()
            .flat_map(|shape| {
                self.checked
                    .view_facts
                    .layout_header_domain(shape)
                    .members()
            })
            .collect();
        let value = self.expr(&v.left)?;
        let is = h::ExprKind::ViewIs {
            value: Box::new(value),
            headers,
            member: false,
        };
        if guard_presence {
            let is = self.synthetic(is, v.span);
            let read = self.expr(&v.left)?;
            let null = self.literal(h::Literal::Null, v.span);
            let present = self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::Inequality,
                    left: Box::new(read),
                    right: Box::new(null),
                },
                v.span,
            );
            Ok(h::ExprKind::Logical {
                operator: h::LogicalOperator::And,
                left: Box::new(present),
                right: Box::new(is),
            })
        } else {
            Ok(is)
        }
    }

    fn error_instanceof(&mut self, v: &BinaryExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            let Expression::Identifier(name) = transparent(&v.left) else {
                typeudon_hir::bail_unsupported!("Error instanceof requires a catch binding");
            };
            let Some(binding) = self.checked.locals.catch_references.get(
                &typeudon_frontend_registration::site::Site::of_oxc_ident(name),
            ) else {
                if let Some(binding) = self
                    .scopes
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(name.name.as_str()))
                    .map(|binding| binding.id)
                    && Some(binding) == self.rejection_parameter
                {
                    return Ok(h::ExprKind::Call {
                        target: h::CallTarget::Host(h::HostCall::ReasonPacketIsError),
                        receiver: Some(Box::new(
                            self.synthetic(h::ExprKind::Local(binding), v.left.span()),
                        )),
                        arguments: Vec::new(),
                    });
                }
                typeudon_hir::bail_unsupported!(
                    "Error instanceof requires the binding of a catch clause"
                );
            };
            h::ExprKind::CaughtIsError(*binding)
        })
    }

    fn property_presence_test(&mut self, v: &BinaryExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            let field = self.checked.references.property_presence
                [&typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(v.span)];
            h::ExprKind::Get {
                target: h::FieldTarget::ObjectPresence {
                    shape: field.shape,
                    field: h::FieldId(field.field),
                    effect: h::PropertyPresenceEffect::Ordinary,
                },
                receiver: Some(Box::new(self.expr(&v.right)?)),
            }
        })
    }

    /// A variable operand still needs its read even when the brand test is known to fail.
    fn private_static_in(
        &mut self,
        test: &oxc_ast::ast::PrivateInExpression<'_>,
    ) -> Result<h::ExprKind> {
        let site = typeudon_frontend_registration::site::Site::of_oxc_span(test.span);
        let result = *self
            .checked
            .references
            .private_static_in
            .get(&site)
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "a private static brand test has no checked result: `{} in ...`",
                    test.left.name
                )
            })?;
        if let crate::check::PrivateStaticTest::Constant(value) = result {
            return Ok(h::ExprKind::Literal(h::Literal::Boolean(value)));
        }
        let operand = self.expr(&test.right)?;
        let yes = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), test.span);
        let no = self.synthetic(h::ExprKind::Literal(h::Literal::Boolean(false)), test.span);
        Ok(h::ExprKind::Conditional {
            test: Box::new(operand),
            yes: Box::new(yes),
            no: Box::new(no),
        })
    }

    /// Only addition can request implicit number text from both operands.
    fn binary_expression(&mut self, v: &BinaryExpression<'_>) -> Result<h::ExprKind> {
        if let Some(test) = self.regexp_presence_test(v)? {
            return Ok(test);
        }
        if let Some(&kind) = self
            .checked
            .host_calls
            .table_in
            .get(&Site::of_oxc_span(v.span))
        {
            // `has` takes the table before the key, which JavaScript evaluates first, so neither
            // may run code that changes the other.
            typeudon_hir::ensure_supported!(
                crate::tsnormalize::repeatable_read(&v.left, self.checked, self.generated)
                    && crate::tsnormalize::repeatable_read(&v.right, self.checked, self.generated),
                "`key in table` takes a key and a numeric-index object held by a name, a field or a literal: bind the key to a local"
            );
            let table = self.expr(&v.right)?;
            let key = self.expr(&v.left)?;
            return Ok(h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::Map(kind, h::MapMember::Has)),
                receiver: Some(Box::new(table)),
                arguments: vec![key],
            });
        }
        let operator = binary(v.operator)?;
        let (left, right) = if operator == h::BinaryOperator::Addition {
            let usage = h::NumberTextUsage::AdditionOperand;
            (
                self.expr_for(&v.left, usage)?,
                self.expr_for(&v.right, usage)?,
            )
        } else {
            (self.expr(&v.left)?, self.operand(&v.right, v.operator)?)
        };
        if operator == h::BinaryOperator::Addition
            && let Some(call) = self.ordered_text_addition(&v.left, &left, &right, v.span)?
        {
            return Ok(call);
        }
        Ok(h::ExprKind::Binary {
            operator,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    /// Read the checked physical owner where a lexical current value has an
    /// authenticated nominal target; ordinary object receivers keep This.
    fn checked_this_expression(&self, expression: &Expression<'_>) -> h::ExprKind {
        if self.current_shape.is_none()
            && let Some(owner) = self
                .checked
                .nominal_behaviours
                .owner_value(Site::of_oxc_expr(expression))
        {
            return h::ExprKind::Get {
                target: h::FieldTarget::Native(h::NativeMember::BehaviourOwner(owner)),
                receiver: None,
            };
        }
        h::ExprKind::This
    }

    fn checked_binary(&mut self, v: &BinaryExpression<'_>) -> Result<h::ExprKind> {
        let site = Site::of_oxc_span(v.span);
        let facts = &self.checked.references;
        if v.operator == oxc_syntax::operator::BinaryOperator::Instanceof
            && let Some(test) = self.checked.view_facts.view_instanceof.get(&site).cloned()
        {
            return self.view_instanceof(v, test);
        }
        if facts.error_instanceof.contains(&site) {
            return self.error_instanceof(v);
        }
        if facts.error_subclass_instanceof.contains_key(&site) {
            return self.error_subclass_instanceof(v);
        }
        if let Some(test) = self.checked.view_facts.view_tests.get(&site).cloned() {
            return self.view_test(v, test);
        }
        if v.operator == oxc_syntax::operator::BinaryOperator::In {
            if facts.property_presence.contains_key(&site) {
                return self.property_presence_test(v);
            }
            if let Some(tags) = facts.error_presence.get(&site).cloned() {
                return self.error_presence(v, &tags);
            }
        }
        if self.in_listing(v).is_some() {
            return self.listed_in(v);
        }
        self.binary_expression(v)
    }

    fn expr_inner(&mut self, e: &Expression<'_>, usage: h::NumberTextUsage) -> Result<h::Expr> {
        let mut receiver_operation = None;
        if let Expression::BinaryExpression(v) = e
            && v.operator == oxc_syntax::operator::BinaryOperator::Instanceof
        {
            self.record_static_this_test(v);
        }
        let kind = match e {
            Expression::AwaitExpression(value) => self.await_expression(value)?,
            Expression::ParenthesizedExpression(v) => return self.expr_for(&v.expression, usage),
            Expression::TSAsExpression(v) => {
                return self.bigint_asserted_int(v.span, &v.expression);
            }
            Expression::TSTypeAssertion(v) => {
                return self.bigint_asserted_int(v.span, &v.expression);
            }
            // The author writes none (`unsafe_syntax`); the compiler's own ones only retype, apart
            // from the `null!` of a generated class field or generator completion slot before
            // its first store.
            Expression::TSNonNullExpression(v) => {
                return match self.checked.held_iterators.unset.get(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
                ) {
                    Some(payload) => Ok(self.literal(h::Literal::Unset(*payload), v.span)),
                    None => self.expr(&v.expression),
                };
            }
            Expression::TSSatisfiesExpression(v) => return self.expr(&v.expression),
            Expression::BooleanLiteral(v) => h::ExprKind::Literal(h::Literal::Boolean(v.value)),
            Expression::NumericLiteral(v) => h::ExprKind::Literal(
                self.checked
                    .literals
                    .udon_byte_literals
                    .get(&typeudon_frontend_registration::site::Site::<
                        typeudon_frontend_registration::site::Expr,
                    >::of_oxc_span(v.span))
                    .map_or(h::Literal::Number(v.value), |value| {
                        h::Literal::Byte(*value)
                    }),
            ),
            Expression::RegExpLiteral(v) => self.regexp_value_literal(v)?,
            Expression::StringLiteral(v) => h::ExprKind::Literal(
                h::literals::StringLiteral::from_text_or_units(v.value.as_str(), || {
                    v.value.encode_utf16().collect()
                })
                .into_literal(),
            ),
            Expression::NullLiteral(_) => h::ExprKind::Literal(h::Literal::Null),
            Expression::BigIntLiteral(value) => {
                h::ExprKind::Literal(self.bigint_literal(e, value)?)
            }
            Expression::StaticMemberExpression(v)
                if !self.property_projecting.contains(&v.property.span.start)
                    && self
                        .checked
                        .view_facts
                        .view_property_narrowed
                        .get(&SourceOffset(v.property.span.start))
                        .is_some_and(|property| {
                            self.checked
                                .view_facts
                                .view_instanceof_properties
                                .contains(property)
                        }) =>
            {
                self.narrowed_property_read(e, v)?
            }
            Expression::Identifier(v)
                if self
                    .checked
                    .view_facts
                    .view_downcasts_to_inherited
                    .contains(&Site::of_oxc_ident(v)) =>
            {
                typeudon_hir::bail_unsupported!(
                    "a value of a view narrowed by instanceof to a class that has a subclass is unsupported: it may be an instance of the subclass"
                );
            }
            Expression::Identifier(v)
                if self
                    .checked
                    .view_facts
                    .view_downcasts
                    .contains_key(&Site::of_oxc_ident(v)) =>
            {
                let shape = self.checked.view_facts.view_downcasts[&Site::of_oxc_ident(v)];
                let value = self.emitted_identifier(v)?;
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                }
            }
            Expression::Identifier(v)
                if self.checked.arrays.opaque_narrowed.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
                ) =>
            {
                let wanted = self.checked.arrays.opaque_narrowed
                    [&typeudon_frontend_registration::site::Site::of_oxc_span(v.span)];
                let value = self.emitted_identifier(v)?;
                self.reference_of(v.span, value.id);
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::OpaqueNarrow(wanted)),
                    receiver: Some(Box::new(value)),
                    arguments: Vec::new(),
                }
            }
            Expression::Identifier(v)
                if self.checked.arrays.opaque_functions.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(v.span),
                ) =>
            {
                let view = self.checked.arrays.opaque_functions
                    [&typeudon_frontend_registration::site::Site::of_oxc_span(v.span)];
                let value = self.emitted_identifier(v)?;
                self.reference_of(v.span, value.id);
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::OpaqueFunction(view)),
                    receiver: Some(Box::new(value)),
                    arguments: Vec::new(),
                }
            }
            Expression::Identifier(v) => return self.identifier_read(v),
            Expression::ThisExpression(_) => self.checked_this_expression(e),
            // Only `super.m(...)` of a kept hierarchy reaches here: the checker refuses the rest.
            Expression::Super(v)
                if self
                    .checked
                    .object_facts
                    .super_receivers
                    .contains(&SourceOffset(v.span.start)) =>
            {
                h::ExprKind::This
            }
            Expression::UnaryExpression(v) => self.unary_expression(v)?,
            Expression::BinaryExpression(v) => self.checked_binary(v)?,
            Expression::PrivateInExpression(v) => self.private_static_in(v)?,
            Expression::LogicalExpression(v) => h::ExprKind::Logical {
                operator: logical(v.operator),
                left: Box::new(self.expr(&v.left)?),
                right: Box::new(self.expr(&v.right)?),
            },
            Expression::ConditionalExpression(v) => h::ExprKind::Conditional {
                test: Box::new(self.expr(&v.test)?),
                yes: Box::new(self.expr(&v.consequent)?),
                no: Box::new(self.expr(&v.alternate)?),
            },
            Expression::AssignmentExpression(v) if matches!(&v.left, AssignmentTarget::StaticMemberExpression(m) if self.external_field(m).is_some()) => {
                self.external_field_assignment(v)?
            }
            Expression::AssignmentExpression(v) if matches!(&v.left, AssignmentTarget::StaticMemberExpression(m) if self.served_property(m).is_some()) =>
            {
                let used = self.unused_update.take() != Some(v.span.start);
                let AssignmentTarget::StaticMemberExpression(member) = &v.left else {
                    unreachable!("tested by the guard")
                };
                let served = self.served_property(member).expect("tested by the guard");
                let change = modify::Change::Assign(v.operator, &v.right);
                self.property_change(member, served, v.span, change, used)?
            }
            Expression::AssignmentExpression(v) if matches!(&v.left, AssignmentTarget::StaticMemberExpression(m) if self.checked.host_calls.array_length_clears.contains(&Site::of_oxc(m))) => {
                self.array_length_clear(v)?
            }
            Expression::AssignmentExpression(v) if matches!(&v.left, AssignmentTarget::StaticMemberExpression(m) if self.reaches_arms(m)) => {
                self.shared_member_write(v)?
            }
            Expression::UpdateExpression(v) if matches!(&v.argument, SimpleAssignmentTarget::StaticMemberExpression(m) if self.reaches_arms(m)) => {
                self.view_field_update(v)?
            }
            Expression::AssignmentExpression(v) => {
                self.assignment_expression(v, &mut receiver_operation)?
            }
            Expression::UpdateExpression(v) if matches!(&v.argument, SimpleAssignmentTarget::StaticMemberExpression(m) if self.served_property(m).is_some()) =>
            {
                let used = self.unused_update.take() != Some(v.span.start);
                let SimpleAssignmentTarget::StaticMemberExpression(member) = &v.argument else {
                    unreachable!("tested by the guard")
                };
                let served = self.served_property(member).expect("tested by the guard");
                let change = modify::Change::Step {
                    increment: v.operator == oxc_syntax::operator::UpdateOperator::Increment,
                    old: !v.prefix,
                };
                self.property_change(member, served, v.span, change, used)?
            }
            Expression::UpdateExpression(v) => self.update_expression(v)?,
            Expression::CallExpression(v)
                if let Some(routes) = self
                    .checked
                    .project_calls
                    .error_dispatch
                    .get(&Site::of_oxc_expr(e))
                    .cloned()
                    && let Expression::StaticMemberExpression(member) = &v.callee =>
            {
                self.dispatch_error_member(&member.object, Some(v), &routes, v.span)?
            }
            Expression::StaticMemberExpression(member)
                if let Some(routes) = self
                    .checked
                    .project_calls
                    .error_dispatch
                    .get(&Site::of_oxc_expr(e))
                    .cloned() =>
            {
                self.dispatch_error_member(&member.object, None, &routes, member.span)?
            }
            Expression::CallExpression(v) => self.call(v, false, &mut receiver_operation)?,
            Expression::ChainExpression(v) => {
                if let ChainElement::StaticMemberExpression(member) = &v.expression
                    && let Some(kind) = self.regexp_match_group(member)?
                {
                    kind
                } else {
                    let ChainElement::CallExpression(call) = &v.expression else {
                        typeudon_hir::bail_unsupported!(
                            "this form of optional chain is unsupported: `?.` takes a call or a member read on a value of a project type, and an enum, a host name or a `!` after the chain is refused"
                        )
                    };
                    self.call(call, true, &mut receiver_operation)?
                }
            }
            Expression::NewExpression(v) => self.construction(v)?,
            Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) => {
                self.member_read_kind(e)?
            }
            Expression::ObjectExpression(v) => match self
                .checked
                .host_calls
                .table_literals
                .get(&Site::of_oxc_span(v.span))
                .copied()
            {
                Some(kind) => self.table_literal(v, kind)?,
                None => self.record_literal(v)?,
            },
            Expression::ArrayExpression(v) => self.array_literal(v)?,
            Expression::TemplateLiteral(v) => self.template_literal(v)?,
            Expression::ImportMeta(_) | Expression::NewTarget(_) => {
                typeudon_hir::bail_unsupported!("`import.meta` and `new.target` are unsupported")
            }
            Expression::SequenceExpression(_) => return Err(self.unrepresented_sequence(e)),
            _ => typeudon_hir::bail_unsupported!("this expression is unsupported"),
        };
        let value = self.synthetic(kind, e.span());
        if let Some(operation) = receiver_operation {
            typeudon_hir::ensure_supported!(
                self.receiver_operations
                    .insert(value.id, operation)
                    .is_none(),
                "a receiver initialization requires a unique emitted expression"
            );
        }
        Ok(value)
    }

    fn unrepresented_sequence(&self, expression: &Expression<'_>) -> anyhow::Error {
        // A receiver sequence that ordered normalization could not move
        // still belongs to the checked call, even after dispatch erased its member.
        match self
            .checked
            .function_tags
            .receiver_sequences
            .get(&Site::of_oxc_expr(expression))
        {
            Some(owner) => crate::check::FunctionTagFacts::unsupported_operation(owner),
            None => typeudon_hir::Unsupported::reject("this expression is unsupported"),
        }
    }

    /// The read of a member or an element, apart from the narrowed reads `expr_inner` takes first.
    fn member_read_kind(&mut self, e: &Expression<'_>) -> Result<h::ExprKind> {
        Ok(match e {
            Expression::StaticMemberExpression(v)
                if let Some(read) = self
                    .checked
                    .view_facts
                    .variant_tag_values
                    .get(&Site::of_oxc(v))
                    .cloned() =>
            {
                self.variant_tag_value_kind(v, read)?
            }
            Expression::StaticMemberExpression(v)
                if self
                    .checked
                    .view_facts
                    .variant_reads
                    .contains_key(&SourceOffset(v.property.span.start)) =>
            {
                self.variant_read_kind(v)?
            }
            Expression::StaticMemberExpression(v)
                if let Some((view, id)) = self.generated.view_field_read(v, self.checked) =>
            {
                self.view_field_kind(v, view, id)?
            }
            Expression::StaticMemberExpression(v)
                if self
                    .checked
                    .host_calls
                    .map_first_keys
                    .contains_key(&typeudon_frontend_registration::site::Site::of_oxc(v)) =>
            {
                self.map_first_key_kind(v)?
            }
            Expression::StaticMemberExpression(v)
                if self
                    .checked
                    .project_calls
                    .getter_reads
                    .get(&Site::of_oxc(v))
                    .is_some_and(|method| {
                        self.checked
                            .view_facts
                            .view_getters
                            .contains(&SourceOffset(method.0))
                    }) =>
            {
                self.view_getter_read(v)?
            }
            Expression::StaticMemberExpression(v) => self.static_member_read(v)?,
            Expression::ComputedMemberExpression(v) => {
                let kind = self.computed_member_read(v)?;
                match self
                    .checked
                    .view_facts
                    .view_element_downcasts
                    .get(&Site::of_oxc_span(v.span))
                {
                    Some(&shape) => h::ExprKind::ViewDowncast {
                        value: Box::new(self.synthetic(kind, v.span)),
                        shape,
                    },
                    None => kind,
                }
            }
            _ => typeudon_hir::bail_unsupported!("this expression is unsupported"),
        })
    }

    fn shared_member_write(&mut self, v: &AssignmentExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            let AssignmentTarget::StaticMemberExpression(member) = &v.left else {
                unreachable!()
            };
            let WriteReach::Arms(arms) = self.checked.write_reach(member) else {
                unreachable!("tested by the guard")
            };
            self.shared_write(&member.object, arms, v.span, |this, place| {
                this.place_assignment(place, v)
            })?
        })
    }

    fn array_length_clear(&mut self, v: &AssignmentExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            // `xs.length = 0` empties the array, as `xs.splice(0)` does.
            let AssignmentTarget::StaticMemberExpression(member) = &v.left else {
                unreachable!()
            };
            let zero = self.literal(h::Literal::Number(0.0), v.span);
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArraySplice),
                receiver: Some(Box::new(self.expr(&member.object)?)),
                arguments: vec![zero],
            }
        })
    }

    fn external_field_assignment(&mut self, v: &AssignmentExpression<'_>) -> Result<h::ExprKind> {
        Ok({
            typeudon_hir::ensure_supported!(
                v.operator == oxc_syntax::operator::AssignmentOperator::Assign,
                "a field of a declared UdonSharp behaviour can be read, or assigned with `=`, and nothing else"
            );
            let AssignmentTarget::StaticMemberExpression(member) = &v.left else {
                unreachable!()
            };
            let fact = self.external_field(member).expect("tested by the guard");
            self.external_field_write(member, &fact, &v.right)?
        })
    }

    fn narrowed_property_read(
        &mut self,
        e: &Expression<'_>,
        v: &StaticMemberExpression<'_>,
    ) -> Result<h::ExprKind> {
        Ok({
            let start = SourceOffset(v.property.span.start);
            let Some(shape) = self
                .checked
                .view_facts
                .view_property_downcasts
                .get(&start)
                .copied()
            else {
                typeudon_hir::bail_unsupported!(
                    "a property of a view type narrowed by instanceof to a class the view does not list, or that has a subclass the view holds, is unsupported: the value may be an instance of the subclass; test a local copy of it"
                )
            };
            // Why the read is lowered again with the arm off: the view-typed read is what the
            // flow analysis certifies by its path, and the projection wraps it.
            self.property_projecting.push(v.property.span.start);
            let value = self.expr(e);
            self.property_projecting.pop();
            h::ExprKind::ViewDowncast {
                value: Box::new(value?),
                shape,
            }
        })
    }
}

/// [`wrappers::typed`] and `as bigint`, which `expr` unwraps as well. An assertion to another
/// type is not one of them: a brand such as `UdonLong` would change what the value is.
pub(super) fn transparent<'a, 'b>(expression: &'b Expression<'a>) -> &'b Expression<'a> {
    let mut expression = wrappers::typed(expression);
    loop {
        let (operand, ty) = match expression {
            Expression::TSAsExpression(inner) => (&inner.expression, &inner.type_annotation),
            Expression::TSTypeAssertion(inner) => (&inner.expression, &inner.type_annotation),
            _ => return expression,
        };
        if !matches!(ty, TSType::TSBigIntKeyword(_)) {
            return expression;
        }
        expression = wrappers::typed(operand);
    }
}

const UNREAD_TARGET: &str = "a compound assignment to what a test or an assignment narrowed is unsupported where the target cannot be read twice: keep the object in a variable";

/// The binary operator a compound assignment applies, where it has one.
fn compound_binary(
    operator: oxc_syntax::operator::AssignmentOperator,
) -> Option<h::BinaryOperator> {
    use oxc_syntax::operator::AssignmentOperator as O;
    Some(match operator {
        O::Addition => h::BinaryOperator::Addition,
        O::Subtraction => h::BinaryOperator::Subtraction,
        O::Multiplication => h::BinaryOperator::Multiplication,
        O::Division => h::BinaryOperator::Division,
        O::Remainder => h::BinaryOperator::Remainder,
        O::Exponential => h::BinaryOperator::Exponential,
        O::BitwiseAnd => h::BinaryOperator::BitwiseAnd,
        O::BitwiseOR => h::BinaryOperator::BitwiseOR,
        O::BitwiseXOR => h::BinaryOperator::BitwiseXor,
        O::ShiftLeft => h::BinaryOperator::ShiftLeft,
        O::ShiftRight => h::BinaryOperator::ShiftRight,
        O::ShiftRightZeroFill => h::BinaryOperator::ShiftRightZeroFill,
        _ => return None,
    })
}

impl Builder<'_> {
    /// The read of `target` that a rewritten compound assignment at `at` computes with, or
    /// `None` where the target cannot be read twice without effect. `span`: the target's.
    fn target_read(
        &mut self,
        target: &h::Place,
        at: InstanceSpan,
        span: oxc_span::Span,
    ) -> Option<h::Expr> {
        let read = match target {
            h::Place::Local(id) => h::ExprKind::Local(*id),
            h::Place::Module(id) => h::ExprKind::Module(*id),
            h::Place::Field { target, receiver } => h::ExprKind::Get {
                target: *target,
                receiver: match receiver {
                    None => None,
                    Some(receiver) => Some(Box::new(self.copy_path(receiver)?)),
                },
            },
            h::Place::Index { array, index } => {
                h::ExprKind::boundary_checked_index(self.copy_path(array)?, self.copy_path(index)?)
            }
        };
        let read = self.synthetic(read, span);
        // Why carried over: the read stands for the target, so what the checker knows of the
        // target's narrowing is true of it.
        if let Some(&reference) = self.checked.read_references.get(&at) {
            self.read_references.insert(read.id, reference);
        }
        Some(read)
    }

    /// Records that `read`, which stands for the target of a compound assignment at `at`,
    /// relies on that target's narrowing where the checker found that it does.
    pub(super) fn note_target_read(&mut self, at: InstanceSpan, read: h::ExprId) {
        if self.checked.literal_reads.contains(&at) {
            if let Some(&reference) = self.checked.read_references.get(&at) {
                self.read_references.insert(read, reference);
            }
            self.literals.relying.insert(read);
            if let Some(&Some(ty)) = self.checked.presence_reads.get(&at) {
                self.literals.narrowed_presence.insert(read, ty);
            }
        }
    }

    /// `place = place op operand` where the read of `place` holds by a narrowing: one the
    /// compound assignment or update relies on, or one kind of a union of primitive kinds, which
    /// the store boxes again. The read is then lowered as one the source spells, so that
    /// `analysis::stale_narrowings` judges it. `None` where neither holds. Why a rewrite and not
    /// an operator on the union: the operator is the one of the narrowed kind. It is applied only
    /// where the place is read twice without effect (a variable, or a field of `this` or of a
    /// variable), because the receiver is evaluated again.
    fn read_modify_write(
        &mut self,
        target: &h::Place,
        target_span: oxc_span::Span,
        operator: h::BinaryOperator,
        operand: h::Expr,
        span: oxc_span::Span,
    ) -> Result<Option<h::ExprKind>> {
        let Some(at) = InstanceSpan::from_oxc(target_span) else {
            return Ok(None);
        };
        let recorded = match target {
            h::Place::Index { .. } => self.checked.element_reads.get(&at),
            _ => self.checked.mixed_reads.get(&at),
        };
        // Why only a number is added to an element here: `+=` of an element already adds by the
        // kinds it holds, and this form takes the element as one kind where the proof finds it
        // holds it.
        let narrowed = recorded.copied().filter(|narrowed| {
            matches!(narrowed.payload, Some(h::PayloadKind::Scalar(_)))
                && !(matches!(target, h::Place::Index { .. })
                    && operator == h::BinaryOperator::Addition
                    && narrowed.payload != Some(h::PayloadKind::Scalar(h::ScalarKind::Number)))
        });
        let relies = self.checked.literal_reads.contains(&at);
        if narrowed.is_none() && !relies {
            return Ok(None);
        }
        // Why a rewritten step: `++` and `--` add the number one, which a bigint cannot take, and
        // no other compound assignment of a bigint has a number for its operand; any other number
        // stays as written so the backend refuses it instead of reading it as one.
        let operand = match (
            narrowed.as_ref().and_then(|narrowed| narrowed.payload),
            &operand.kind,
        ) {
            (
                Some(h::PayloadKind::Scalar(h::ScalarKind::BigInt)),
                h::ExprKind::Literal(h::Literal::Number(step)),
            ) if *step == 1.0 => h::Expr {
                kind: h::ExprKind::Literal(h::Literal::BigInt(
                    h::literals::BigIntLiteral::from_i128(1),
                )),
                ..operand
            },
            _ => operand,
        };
        let Some(mut read) = self.target_read(target, at, target_span) else {
            typeudon_hir::ensure_supported!(!relies, "{}", UNREAD_TARGET);
            return Ok(None);
        };
        // Why only without it: a `MixedNarrow` is judged by the walk as it is, which takes it off
        // where the read is stale.
        if narrowed.is_none() {
            self.note_target_read(at, read.id);
        }
        if let Some(to) = narrowed {
            read = self.synthetic(
                h::ExprKind::MixedNarrow {
                    value: Box::new(read),
                    to,
                },
                span,
            );
        }
        let value = self.synthetic(
            h::ExprKind::Binary {
                operator,
                left: Box::new(read),
                right: Box::new(operand),
            },
            span,
        );
        Ok(Some(h::ExprKind::Assign {
            operator: h::AssignmentOperator::Assign,
            target: target.clone(),
            value: Box::new(value),
        }))
    }

    /// `value`, the right side of `+=` rewritten to a `+`: a number made text there is the
    /// implicit conversion of that addition, as it is in a `+` the source spells.
    pub(super) fn as_addition_operand(
        &self,
        mut value: h::Expr,
        operator: h::BinaryOperator,
        span: oxc_span::Span,
    ) -> h::Expr {
        if operator == h::BinaryOperator::Addition
            && InstanceSpan::from_oxc(span)
                .is_some_and(|span| self.checked.number_text_operands.contains(&span))
            && let h::ExprKind::NumberText {
                present: false,
                usage,
                ..
            } = &mut value.kind
        {
            *usage = h::NumberTextUsage::AdditionOperand;
        }
        value
    }

    /// Whether `e` reads a name or a property. Why a call that takes nothing too: a read of a
    /// getter is a call by now, and the check records nothing at the span of a written call.
    fn is_read(e: &Expression<'_>) -> bool {
        match e {
            Expression::Identifier(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_) => true,
            Expression::CallExpression(call) => call.arguments.is_empty(),
            _ => false,
        }
    }

    /// Gives `read` the reference the check recorded at `span`, if it recorded one.
    fn reference_of(&mut self, span: oxc_span::Span, read: h::ExprId) {
        let Some(span) = InstanceSpan::from_oxc(span) else {
            return;
        };
        if let Some(&reference) = self.checked.read_references.get(&span) {
            self.read_references.insert(read, reference);
        }
    }

    /// Wraps `value` as the narrowed read the check recorded at `span`, if it recorded one.
    pub(super) fn narrow_read(&mut self, span: InstanceSpan, value: &mut h::Expr) -> bool {
        let Some(&to) = self.checked.mixed_reads.get(&span) else {
            return false;
        };
        if let Some(&reference) = self.checked.read_references.get(&span) {
            self.read_references.insert(value.id, reference);
        }
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        let inner = h::Expr {
            id: value.id,
            origin: value.origin,
            kind: std::mem::replace(&mut value.kind, h::ExprKind::This),
        };
        value.id = id;
        value.kind = h::ExprKind::MixedNarrow {
            value: Box::new(inner),
            to,
        };
        true
    }

    /// Takes over the reference of the target of the assignment or update `e`.
    fn note_store(&mut self, e: &Expression<'_>, store: &h::Expr) {
        self.note_store_at(e.span(), store);
    }

    /// `note_store` of the store the source writes at `span`.
    pub(super) fn note_store_at(&mut self, span: oxc_span::Span, store: &h::Expr) {
        if let Some(site) = InstanceSpan::from_oxc(span)
            && let Some(&reference) = self.checked.store_references.get(&site)
        {
            self.read_references.insert(store.id, reference);
            if h::actions::project_invocation(store).is_some() {
                self.literals.call_stores.insert(store.id);
            } else if store
                .assignment()
                .is_some_and(|(operator, _)| operator.to_logical_operator().is_some())
                && let Some(&domain) = self.checked.tests.get(&site)
            {
                self.literals.tests.insert(store.id, domain);
            }
        }
    }

    /// Takes over what the check recorded of a tested or relying read.
    fn note_narrowing_test(&mut self, e: &Expression<'_>, value: &h::Expr) {
        let read = value.id;
        let Some(span) = InstanceSpan::from_oxc(e.span()) else {
            return;
        };
        self.note_literal_read(e, span, value);
        if Self::is_read(e)
            && let Some(&held) = self.checked.tests.get(&span)
        {
            self.literals.tests.insert(read, held);
            if let Some(&reference) = self.checked.read_references.get(&span) {
                self.read_references.insert(read, reference);
            }
        }
        // Why a tested literal in any form: a getter read is a call by the time it is lowered.
        if (Self::is_read(e)
            || self
                .literals
                .tests
                .get(&read)
                .is_some_and(|test| test.literals))
            && let Some(&before) = self.checked.tested_types.get(&span)
        {
            self.tested_types.insert(read, before);
            if let Some(&reference) = self.checked.read_references.get(&span) {
                self.read_references.insert(read, reference);
            }
        }
    }

    /// A generated value envelope may retain the exact origin of its value-producing read.
    /// That read has already received the checked narrowing receipt. The envelope's absent arm
    /// has no read to validate, and re-validating the whole expression against effects before
    /// the new read would confuse a fresh value with one retained across a change.
    fn inherits_literal_read(&self, value: &h::Expr, span: InstanceSpan) -> bool {
        let Some((yes, no)) = value.conditional_arms() else {
            return false;
        };
        let receipt = self.checked.read_references.get(&span);
        [(yes, no), (no, yes)].into_iter().any(|(arm, other)| {
            arm.origin == value.origin
                && other.origin == h::Origin::default()
                && matches!(
                    other.direct_literal(),
                    Some(h::Literal::Null | h::Literal::Undefined)
                )
                && self.literals.relying.contains(&arm.id)
                && receipt.is_some()
                && self.read_references.get(&arm.id) == receipt
        })
    }

    /// Takes over what the check recorded of a read of a union of literals.
    fn note_literal_read(&mut self, e: &Expression<'_>, span: InstanceSpan, value: &h::Expr) {
        let read = value.id;
        // Why only these: a lowering builds tests and constants of its own at the span of the
        // expression it lowers, and their values are not of its type.
        let typed = matches!(
            e,
            Expression::Identifier(_)
                | Expression::StaticMemberExpression(_)
                | Expression::ComputedMemberExpression(_)
                | Expression::PrivateFieldExpression(_)
                | Expression::CallExpression(_)
        );
        let relies = self.checked.literal_reads.contains(&span)
            && (typed || !self.inherits_literal_read(value, span));
        let test = self
            .checked
            .tests
            .get(&span)
            .copied()
            .filter(|test| test.literals);
        if typed
            && !self.arm_reads.contains(&e.span())
            && let Some(values) = self.checked.claimed_reads.get(&span)
        {
            let mut claimed = values.clone();
            claimed.origin = (e.span().start, e.span().end);
            self.literals.claimed.insert(read, claimed);
        }
        if self.checked.unnarrowed_tests.contains(&span) {
            self.literals.unnarrowed.insert(read);
        }
        if relies {
            self.literals.relying.insert(read);
            if self.checked.fresh_record_reads.contains(&span) {
                self.literals.fresh_record_members.insert(read);
            }
            if let Some(&Some(ty)) = self.checked.presence_reads.get(&span) {
                self.literals.narrowed_presence.insert(read, ty);
            }
        }
        if self.checked.predicate_values.contains(&span) {
            self.literals.predicate_values.insert(read);
        }
        if let Some(held) = test {
            self.literals.tests.insert(read, held);
        }
        if self.checked.narrowed_literal_tests.contains(&span) {
            self.literals.narrowed_tests.insert(read);
        }
        if let Some(kinds) = self.checked.whole_kind_tests.get(&span) {
            self.literals.whole_kind_tests.insert(read, kinds.clone());
        }
        if !relies && test.is_none() && !self.checked.tested_types.contains_key(&span) {
            return;
        }
        if let Some(&reference) = self.checked.read_references.get(&span) {
            self.read_references.insert(read, reference);
        }
    }

    /// A copy of a receiver that names a variable or reads a field of one, with its own ids.
    /// The element read `value` of `e` as the type the checker narrowed it to, which
    /// `analysis::stale_narrowings` takes off again.
    fn narrowed_element(&mut self, e: &Expression<'_>, value: &h::Expr) -> Option<h::Expr> {
        // A property spelled as an element (`a["v"]`) may be a static member by now.
        if !matches!(
            e,
            Expression::ComputedMemberExpression(_) | Expression::StaticMemberExpression(_)
        ) {
            return None;
        }
        let span = InstanceSpan::from_oxc(e.span())?;
        let &to = self.checked.element_reads.get(&span)?;
        match value.kind {
            h::ExprKind::Index(_) => {}
            h::ExprKind::Get { .. } => {
                self.narrowed_field_reads.insert(value.id);
            }
            _ => return None,
        }
        if let Some(&reference) = self.checked.read_references.get(&span) {
            self.read_references.insert(value.id, reference);
        }
        let id = h::ExprId(self.next_expr);
        self.next_expr += 1;
        Some(h::Expr {
            id,
            origin: value.origin,
            kind: h::ExprKind::MixedNarrow {
                value: Box::new(value.clone()),
                to,
            },
        })
    }

    /// A path of a compound target, to read its old value from.
    fn copy_path(&mut self, path: &h::Expr) -> Option<h::Expr> {
        let next = &mut self.next_expr;
        typeudon_hir::actions::copy_storage(path, &mut || {
            let id = h::ExprId(*next);
            *next = next.checked_add(1)?;
            Some(id)
        })
        .map(|(copy, _)| copy)
    }
}

/// Whether an expression always yields a boolean, by its operator alone: a comparison or a `!`.
fn is_boolean_valued(expression: &h::Expr) -> bool {
    use h::BinaryOperator as B;
    match &expression.kind {
        h::ExprKind::Binary { operator, .. } => matches!(
            operator,
            B::LessThan
                | B::LessEqualThan
                | B::GreaterThan
                | B::GreaterEqualThan
                | B::Equality
                | B::Inequality
                | B::StrictEquality
                | B::StrictInequality
        ),
        h::ExprKind::Unary { operator, .. } => *operator == h::UnaryOperator::LogicalNot,
        h::ExprKind::Literal(h::Literal::Boolean(_)) => true,
        _ => false,
    }
}

/// The equality operator that answers the opposite of `operator`.
fn negation(operator: h::BinaryOperator) -> Option<h::BinaryOperator> {
    use h::BinaryOperator as B;
    match operator {
        B::Equality => Some(B::Inequality),
        B::Inequality => Some(B::Equality),
        B::StrictEquality => Some(B::StrictInequality),
        B::StrictInequality => Some(B::StrictEquality),
        _ => None,
    }
}
