//! Emitting the job queue drain: handler dispatch, delayed and suspended jobs, and prefix scans.
use super::*;
use typeudon_externs::KnownExtern;

struct DispatchTable {
    regions: HashMap<usize, LabelId>,
    chain: LabelId,
    cells: SlotId,
    built: SlotId,
}

impl Emitter<'_> {
    pub(super) fn emit_async_handler(
        &mut self,
        body: &PromiseHandlerBody,
        parameter: Option<&Binding>,
        value: Option<Value>,
        captures: &[(BindingId, Value)],
        output: Option<ValueType>,
    ) -> Result<Option<Value>> {
        let mut scope = HashMap::default();
        let mut opaque_parameter = None;
        for (id, value) in captures {
            scope.insert(
                *id,
                Some(StoragePlace {
                    value: *value,
                    mutable: false,
                    stable_reference: false,
                    known_number: None,
                }),
            );
        }
        if let Some(parameter) = parameter {
            let storage = self.allocate(parameter.declared);
            self.copy_value(value.expect("handler result"), storage)?;
            if parameter.declared.is_opaque() {
                opaque_parameter = storage.payload;
            }
            scope.insert(
                parameter.id,
                Some(StoragePlace {
                    value: storage,
                    mutable: true,
                    stable_reference: false,
                    known_number: None,
                }),
            );
        }
        self.control.scopes.push(scope);
        let end = handler_has_return(&self.facts.index, body).then(|| self.label());
        let previous_return = std::mem::replace(&mut self.control.promise_return, end);
        let result = match (body, output) {
            (PromiseHandlerBody::Expression(body), Some(expected)) => (|| {
                let value = if let ExprKind::Call {
                    target,
                    receiver,
                    arguments,
                } = &body.kind
                {
                    self.call(*target, receiver.as_deref(), arguments)?
                } else {
                    Some(self.expression(body)?)
                }
                .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
                // The chained Promise adopts the state of a Promise that its handler returns, which
                // a cell handed on as a value would not do.
                if !(value.ty.payload != Some(PayloadKind::Builtin(BuiltinKind::Promise))
                    && expected.accepts(value.ty))
                {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::PromiseHandlerResultDoesNotMatchIts,
                        format_args!(
                            "Promise handler result does not match its declared type, or is a Promise that the chain would adopt"
                        ),
                    ));
                };
                if value.ty == expected {
                    Ok(Some(value))
                } else {
                    let result = self.allocate(expected);
                    self.copy_value(value, result)?;
                    Ok(Some(result))
                }
            })(),
            (PromiseHandlerBody::Expression(body), None) => {
                self.discard_expression(body).map(|()| None)
            }
            (PromiseHandlerBody::Block(block), None) => self.block(block).map(|()| None),
            (PromiseHandlerBody::Block(_), Some(_)) => {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::IntermediatePromiseHandlersRequireAnExpressionResult,
                    format_args!("intermediate Promise handlers require an expression result"),
                ));
            }
        };
        self.control.promise_return = previous_return;
        self.control.scopes.pop();
        let result = result?;
        if let Some(end) = end {
            self.mark(&end);
        }
        if let Some(slot) = opaque_parameter {
            let empty = self.null_object();
            self.copy(empty, slot);
        }
        Ok(result)
    }

    /// The cell the node observes has settled, as the job that queued the node ran only then: its
    /// outcome goes to the cells the handler and the next stage read.
    fn load_cell_outcome(
        &mut self,
        jobs: &AsyncJobs,
        outcome: CellOutcome,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        self.load_frame_slot(
            indices,
            jobs.queue.head,
            boxed,
            outcome.cell_index,
            cell.slot(),
        )?;
        let (value, failed, packet) = self.read_settled_cell(cell, outcome.ty)?;
        let empty = self.null_object();
        self.copy(empty, cell.slot());
        self.store_then_outcome(
            ThenOutcome {
                node: jobs.queue.head,
                status: outcome.status,
                has_status: outcome.has_status,
                has_alternate: outcome.has_alternate,
                failed: Some(failed),
                packet: Some(packet),
                value,
                stores_value: outcome.stores_value,
            },
            indices,
        )
    }

    fn emit_alternate_failure_check(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        alternate: &AlternateHandler,
        indices: &mut HashMap<usize, SlotId>,
        boxed: SlotId,
        end: LabelId,
    ) -> Result<()> {
        let capture_offset = handler_capture_offset(
            handler.suspending.is_some(),
            jobs.waiting.is_some(),
            jobs.budget.is_some(),
        );
        let alternate_offset = captures_end(capture_offset, handler.captures.len());
        let status = captures_end(alternate_offset, alternate.captures.len());
        let failed = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(indices, jobs.queue.head, boxed, status, failed)?;
        let success = self.label();
        self.push(failed);
        self.buffer.code.push(Instruction::JumpIfFalse(success));
        if let Some(delayed_id) = alternate.delayed_id {
            self.emit_delayed_alternate(
                jobs,
                alternate,
                alternate_offset,
                boxed,
                delayed_id,
                indices,
            )?;
        } else {
            let rethrow = rethrow_parameter(
                &self.facts.index,
                &alternate.body,
                alternate.parameter.as_ref(),
            );
            let mut original_packet = None;
            let value = if alternate.parameter.is_some() {
                let packet = if rethrow.is_some() {
                    self.exception_packet_slot()
                } else {
                    self.object_slot()
                };
                self.load_frame_slot(indices, jobs.queue.head, boxed, status + 1, packet)?;
                let value = self.allocate(ValueType::UNKNOWN);
                self.load_frame_slot(indices, packet, boxed, Self::REASON_BOX, value.slot())?;
                self.load_frame_slot(indices, packet, boxed, 2, value.tag_slot())?;
                let empty = self.null_object();
                if rethrow.is_some() {
                    original_packet = Some(packet);
                } else {
                    self.copy(empty, packet);
                }
                Some(value)
            } else {
                None
            };
            let mut captures = Vec::with_capacity(alternate.captures.len());
            for (index, (id, ty)) in alternate.captures.iter().enumerate() {
                let capture = self.allocate(*ty);
                if let Some(slot) = capture.payload {
                    self.load_frame_slot(
                        indices,
                        jobs.queue.head,
                        boxed,
                        capture_payload_cell(alternate_offset, index),
                        slot,
                    )?;
                }
                if let Some(slot) = capture.tag {
                    self.load_frame_slot(
                        indices,
                        jobs.queue.head,
                        boxed,
                        capture_tag_cell(alternate_offset, index),
                        slot,
                    )?;
                }
                captures.push((*id, capture));
            }
            let callback_slots = self.buffer.heap.len();
            let thrown = self.handler_throws(&alternate.body).then(|| self.label());
            if let Some(label) = thrown {
                self.control.handlers.push(self.destination(label));
            }
            let prior_rethrow = rethrow
                .zip(original_packet)
                .and_then(|(id, packet)| self.control.promise_rethrows.insert(id, packet));
            let result = self.emit_async_handler(
                &alternate.body,
                alternate.parameter.as_ref(),
                value,
                &captures,
                handler.continuation.as_ref().map(|next| next.output_type),
            )?;
            if alternate.parameter.is_some() {
                let temporaries: Vec<_> = (callback_slots..self.buffer.heap.len())
                    .map(SlotId)
                    .filter(|slot| self.buffer.heap[slot.0].ty == SlotType::OBJECT_ARRAY)
                    .collect();
                let empty = self.null_object();
                for slot in temporaries {
                    self.copy(empty, slot);
                }
                if let Some(slot) = value.and_then(|value| value.payload) {
                    self.copy(empty, slot);
                }
            }
            if let Some(next) = &handler.continuation {
                self.emit_fulfillment_continuation(
                    jobs,
                    next,
                    Some(result.expect("chain result")),
                    None,
                    boxed,
                    indices,
                )?;
            }
            if let Some(id) = rethrow {
                if let Some(previous) = prior_rethrow {
                    self.control.promise_rethrows.insert(id, previous);
                } else {
                    self.control.promise_rethrows.remove(&id);
                }
            }
            if let Some(label) = thrown {
                self.control.handlers.pop();
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&label);
                self.release_thrown_temporaries(callback_slots, value, original_packet);
                self.emit_thrown_rejection(jobs, handler.continuation.as_ref(), boxed, indices)?;
            }
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&success);
        Ok(())
    }

    fn load_handler_value(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        indices: &mut HashMap<usize, SlotId>,
        boxed: SlotId,
        rethrow: bool,
    ) -> Result<(Option<Value>, Option<SlotId>)> {
        // The opaque value carrier omits the original Error discriminator.
        let mut original_packet = None;
        let value = if handler.parameter.is_some() && handler.rejection_only {
            let packet = if rethrow {
                self.exception_packet_slot()
            } else {
                self.object_slot()
            };
            let packet_index = handler.chain_status.map_or_else(
                || {
                    handler.alternate.as_ref().map_or(3, |alternate| {
                        captures_end(
                            handler_capture_offset(
                                handler.suspending.is_some(),
                                jobs.waiting.is_some(),
                                jobs.budget.is_some(),
                            ),
                            handler.captures.len() + alternate.captures.len(),
                        ) + 1
                    })
                },
                |status| status + 1,
            );
            self.load_frame_slot(indices, jobs.queue.head, boxed, packet_index, packet)?;
            let value = self.allocate(ValueType::UNKNOWN);
            let empty = self.null_object();
            self.load_frame_slot(indices, packet, boxed, Self::REASON_BOX, value.slot())?;
            self.load_frame_slot(indices, packet, boxed, 2, value.tag_slot())?;
            if rethrow {
                original_packet = Some(packet);
            } else {
                self.copy(empty, packet);
            }
            Some(value)
        } else if handler.parameter.is_some() {
            let value = self.allocate(handler.result);
            if let Some(slot) = value.payload {
                self.load_frame_slot(indices, jobs.queue.head, boxed, NODE_VALUE_PAYLOAD, slot)?;
            }
            if let Some(slot) = value.tag {
                self.load_frame_slot(indices, jobs.queue.head, boxed, NODE_VALUE_TAG, slot)?;
            }
            Some(value)
        } else {
            None
        };
        Ok((value, original_packet))
    }

    /// A handler that was deferred once carries the negated tag of the next handler's turn: such a
    /// node is moved to the back of the queue under its normal tag instead of running.
    fn emit_deferred_check(
        &mut self,
        jobs: &AsyncJobs,
        handler_id: i32,
        expected: SlotId,
        id: SlotId,
    ) -> Result<()> {
        let deferred_id = self.int32_literal(deferred_tag(handler_id)?).0;
        let flag = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntEq.signature(), &[id, deferred_id], flag);
        let normal = self.label();
        self.push(flag);
        self.buffer.code.push(Instruction::JumpIfFalse(normal));
        self.abi_void(
            KnownExtern::ObjectSet.signature(),
            &[jobs.queue.head, jobs.queue.one, expected],
        );
        let has_next = self.label();
        let done = self.label();
        continuation_queue::defer_current(
            &mut self.buffer.code,
            jobs.queue,
            jobs.again,
            has_next,
            done,
        );
        self.mark(&normal);
        Ok(())
    }

    /// The captured values of a handler, read from its node, and the cell where they start.
    fn load_handler_captures(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        indices: &mut HashMap<usize, SlotId>,
        boxed: SlotId,
    ) -> Result<(Vec<(BindingId, Value)>, usize)> {
        let mut captures = Vec::with_capacity(handler.captures.len());
        let capture_offset = if handler.direct_entry.is_some() {
            5
        } else {
            handler_capture_offset(
                handler.suspending.is_some(),
                jobs.waiting.is_some(),
                jobs.budget.is_some(),
            )
        };
        for (index, (id, ty)) in handler.captures.iter().enumerate() {
            let capture = self.allocate(*ty);
            if let Some(slot) = capture.payload {
                self.load_frame_slot(
                    indices,
                    jobs.queue.head,
                    boxed,
                    capture_payload_cell(capture_offset, index),
                    slot,
                )?;
            }
            if let Some(slot) = capture.tag {
                self.load_frame_slot(
                    indices,
                    jobs.queue.head,
                    boxed,
                    capture_tag_cell(capture_offset, index),
                    slot,
                )?;
            }
            captures.push((*id, capture));
        }
        Ok((captures, capture_offset))
    }

    /// What a handler does when its body throws and the rejection goes to the delayed alternate:
    /// the temporaries of the failed body are released first, then the alternate is queued.
    fn emit_throw_recovery(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        recovery: &ThrowRecovery<'_>,
        boxed: SlotId,
        end: LabelId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let ThrowRecovery {
            label,
            alternate,
            delayed_id,
            callback_slots,
            value,
            original_packet,
            capture_offset,
        } = *recovery;
        let callback_arrays: Vec<_> = (callback_slots..self.buffer.heap.len())
            .map(SlotId)
            .filter(|slot| self.buffer.heap[slot.0].ty == SlotType::OBJECT_ARRAY)
            .collect();
        self.control.handlers.pop();
        let empty = self.null_object();
        for &slot in &callback_arrays {
            self.copy(empty, slot);
        }
        if handler.rejection_only
            && let Some(slot) = value.and_then(|value| value.payload)
        {
            self.copy(empty, slot);
        }
        if let Some(packet) = original_packet {
            self.copy(empty, packet);
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&label);
        let offset = captures_end(capture_offset, handler.captures.len());
        let status = captures_end(offset, alternate.captures.len());
        if alternate.parameter.is_some() {
            self.store_frame_slot(
                indices,
                jobs.queue.head,
                status + 1,
                self.control.pending_exception.0,
            )?;
        }
        for slot in callback_arrays {
            self.copy(empty, slot);
        }
        if handler.rejection_only
            && let Some(slot) = value.and_then(|value| value.payload)
        {
            self.copy(empty, slot);
        }
        if let Some(packet) = original_packet {
            self.copy(empty, packet);
        }
        self.copy(empty, self.control.pending_exception.0);
        self.emit_delayed_alternate(jobs, alternate, offset, boxed, delayed_id, indices)?;
        Ok(())
    }

    /// Releases what a handler body that threw would otherwise keep alive.
    fn release_thrown_temporaries(
        &mut self,
        callback_slots: usize,
        value: Option<Value>,
        original_packet: Option<SlotId>,
    ) {
        let slots: Vec<_> = (callback_slots..self.buffer.heap.len())
            .map(SlotId)
            .filter(|slot| self.buffer.heap[slot.0].ty == SlotType::OBJECT_ARRAY)
            .chain(value.and_then(|value| value.payload))
            .chain(original_packet)
            .collect();
        let empty = self.null_object();
        for slot in slots {
            self.copy(empty, slot);
        }
    }

    /// A handler body that threw, and no handler of its own chain link takes it: the derived
    /// Promise is rejected. A later link that carries rejections takes it; otherwise nothing can.
    fn emit_thrown_rejection(
        &mut self,
        jobs: &AsyncJobs,
        next: Option<&ChainNext>,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let packet = self.control.pending_exception.0;
        match next.filter(|next| next.carry_rejection) {
            Some(next) => {
                self.emit_fulfillment_continuation(jobs, next, None, Some(packet), boxed, indices)?;
            }
            None => self.report_unhandled_rejection(packet)?,
        }
        let empty = self.null_object();
        self.copy(empty, packet);
        Ok(())
    }

    /// A rejection-only handler of a chain that was not rejected passes the previous stage's value
    /// on to the next stage.
    fn emit_rejection_pass(
        &mut self,
        jobs: &AsyncJobs,
        next_stage: &ChainNext,
        result: ValueType,
        pass: LabelId,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        self.mark(&pass);
        let value = self.allocate(result);
        if let Some(slot) = value.payload {
            self.load_frame_slot(indices, jobs.queue.head, boxed, NODE_VALUE_PAYLOAD, slot)?;
        }
        if let Some(slot) = value.tag {
            self.load_frame_slot(indices, jobs.queue.head, boxed, NODE_VALUE_TAG, slot)?;
        }
        self.emit_fulfillment_continuation(jobs, next_stage, Some(value), None, boxed, indices)?;
        Ok(())
    }

    /// The table does not replace the id tests at the start of each region: a handler without a
    /// region (`direct_entry`) holds the start of the chain, and entering a region is only correct
    /// because its tests still reject every id but its own.
    fn plan_dispatch_table(&mut self, jobs: &AsyncJobs) -> Option<DispatchTable> {
        let has_region = |handler: &PendingHandler| {
            handler.direct_entry.is_none()
                && (!handler.resume_parent || handler.suspending.is_some() || handler.deferred)
        };
        let regions: HashMap<usize, LabelId> = jobs
            .handlers
            .iter()
            .enumerate()
            .filter(|(_, handler)| has_region(handler))
            .map(|(index, _)| (index, self.label()))
            .collect();
        if !table_beats_chain(regions.len()) {
            return None;
        }
        let built = self.temporary(ScalarKind::Boolean).slot;
        let cells = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__dispatch_table_{}", cells.0),
            ty: "SystemUInt32Array".into(),
            initializer: None,
        });
        // Why not an `object[]`: it would need a `Convert` for each address.
        self.slots.stack_scratch.extend([built, cells]);
        Some(DispatchTable {
            regions,
            chain: self.label(),
            cells,
            built,
        })
    }

    fn emit_dispatch_table_build(&mut self, jobs: &AsyncJobs, table: &DispatchTable) -> Result<()> {
        let build = self.label();
        let built = self.label();
        self.push(table.built);
        self.buffer.code.push(Instruction::JumpIfFalse(build));
        self.buffer.code.push(Instruction::Jump(built));
        self.mark(&build);
        let size = self
            .int32_literal(
                i32::try_from(jobs.handlers.len())
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.abi_extern(KnownExtern::UIntArrayNew.signature(), &[size], table.cells);
        for index in 0..jobs.handlers.len() {
            let address = self.address_slot();
            self.buffer.relocations.push(instruction::LabelAddress {
                slot: address,
                label: table.regions.get(&index).copied().unwrap_or(table.chain),
            });
            let cell = self
                .int32_literal(
                    i32::try_from(index).context("too many items for an Int32 count or index")?,
                )
                .0;
            self.abi_void(
                KnownExtern::UIntArraySet.signature(),
                &[table.cells, cell, address],
            );
        }
        self.copy(jobs.queue.truth, table.built);
        self.mark(&built);
        Ok(())
    }

    fn emit_table_dispatch(&mut self, jobs: &AsyncJobs, table: &DispatchTable, id: SlotId) {
        let index = self.int32_temporary().0;
        self.copy(id, index);
        let below_zero = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[id, jobs.queue.zero],
            below_zero,
        );
        let lookup = self.label();
        self.push(below_zero);
        self.buffer.code.push(Instruction::JumpIfFalse(lookup));
        let minus_one = self.int32_literal(-1).0;
        self.abi_extern(KnownExtern::IntSub.signature(), &[minus_one, id], index);
        self.mark(&lookup);
        let address = self.address_slot();
        self.abi_extern(
            KnownExtern::UIntArrayGet.signature(),
            &[table.cells, index],
            address,
        );
        self.buffer.code.push(Instruction::JumpIndirect(address));
        self.mark(&table.chain);
    }

    fn emit_handler_dispatch(
        &mut self,
        jobs: &AsyncJobs,
        index: usize,
        handler: &PendingHandler,
        id: SlotId,
        boxed: SlotId,
        end: LabelId,
    ) -> Result<()> {
        let handler_id =
            i32::try_from(index).context("too many items for an Int32 count or index")?;
        let expected = self.int32_literal(handler_id).0;
        if let Some(function) = handler.suspending {
            self.emit_suspended_job(jobs, handler, handler_id, function, id, boxed)?;
        }
        if handler.resume_parent {
            return Ok(());
        }
        if handler.deferred {
            self.emit_deferred_check(jobs, handler_id, expected, id)?;
        }
        let next = self.label();
        if let Some(direct) = handler.direct_entry {
            self.mark(&direct);
        } else {
            let flag = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(KnownExtern::IntEq.signature(), &[id, expected], flag);
            self.push(flag);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
        }
        if let Some(join) = handler.join_element {
            self.emit_join_element(jobs, join, boxed, end)?;
            self.mark(&next);
            return Ok(());
        }
        if let Some(relay_to) = handler.relay_to {
            let target = self.int32_literal(relay_to).0;
            self.abi_void(
                KnownExtern::ObjectSet.signature(),
                &[jobs.queue.head, jobs.queue.one, target],
            );
            let has_next = self.label();
            let done = self.label();
            continuation_queue::defer_current(
                &mut self.buffer.code,
                jobs.queue,
                jobs.again,
                has_next,
                done,
            );
            self.mark(&next);
            return Ok(());
        }
        if handler.reports_unobserved {
            self.emit_unobserved_report(jobs, boxed, end)?;
            self.mark(&next);
            return Ok(());
        }
        let mut indices = HashMap::default();
        if let Some(outcome) = handler.cell_outcome {
            self.load_cell_outcome(jobs, outcome, boxed, &mut indices)?;
        }
        // A last fulfillment stage that is told the outcome is one that no rejection handler follows.
        if !handler.rejection_only
            && handler.continuation.is_none()
            && let Some(status) = handler.chain_status
        {
            let failed = self.temporary(ScalarKind::Boolean).slot;
            self.load_frame_slot(&mut indices, jobs.queue.head, boxed, status, failed)?;
            let success = self.label();
            self.push(failed);
            self.buffer.code.push(Instruction::JumpIfFalse(success));
            let packet = self.object_slot();
            self.load_frame_slot(&mut indices, jobs.queue.head, boxed, status + 1, packet)?;
            self.report_unhandled_rejection(packet)?;
            let empty = self.null_object();
            self.copy(empty, packet);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&success);
            if handler.body.is_none() {
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&next);
                return Ok(());
            }
        }
        if let Some(alternate) = &handler.alternate
            && !handler.rejection_only
        {
            self.emit_alternate_failure_check(jobs, handler, alternate, &mut indices, boxed, end)?;
        }
        // Jumping to `end` as a terminal rejection handler does would drop the value the next stage needs.
        let pass = (handler.rejection_only && handler.continuation.is_some()).then(|| self.label());
        if handler.rejection_only {
            let failed = self.temporary(ScalarKind::Boolean).slot;
            let status = handler.chain_status.unwrap_or_else(|| {
                handler.alternate.as_ref().map_or(2, |alternate| {
                    captures_end(
                        handler_capture_offset(
                            handler.suspending.is_some(),
                            jobs.waiting.is_some(),
                            jobs.budget.is_some(),
                        ),
                        handler.captures.len() + alternate.captures.len(),
                    )
                })
            });
            self.load_frame_slot(&mut indices, jobs.queue.head, boxed, status, failed)?;
            self.push(failed);
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(pass.unwrap_or(end)));
        } else if let (Some(status), Some(next)) = (handler.chain_status, &handler.continuation) {
            let failed = self.temporary(ScalarKind::Boolean).slot;
            self.load_frame_slot(&mut indices, jobs.queue.head, boxed, status, failed)?;
            let success = self.label();
            self.push(failed);
            self.buffer.code.push(Instruction::JumpIfFalse(success));
            let packet = self.object_slot();
            self.load_frame_slot(&mut indices, jobs.queue.head, boxed, status + 1, packet)?;
            self.emit_fulfillment_continuation(
                jobs,
                next,
                None,
                Some(packet),
                boxed,
                &mut indices,
            )?;
            let empty = self.null_object();
            self.copy(empty, packet);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&success);
        }
        let rethrow = handler
            .rejection_only
            .then(|| {
                rethrow_parameter(
                    &self.facts.index,
                    handler.body.as_ref().expect("Promise handler"),
                    handler.parameter.as_ref(),
                )
            })
            .flatten();
        let (value, original_packet) =
            self.load_handler_value(jobs, handler, &mut indices, boxed, rethrow.is_some())?;
        let (captures, capture_offset) =
            self.load_handler_captures(jobs, handler, &mut indices, boxed)?;
        let callback_slots = self.buffer.heap.len();
        let throwing_alternate = handler.alternate.as_ref().and_then(|alternate| {
            let throws = self.handler_throws(handler.body.as_ref().expect("Promise handler"));
            alternate
                .delayed_id
                .filter(|_| throws)
                .map(|id| (alternate, id))
        });
        let thrown = self
            .handler_throws(handler.body.as_ref().expect("Promise handler"))
            .then(|| self.label());
        if let Some(label) = thrown {
            self.control.handlers.push(self.destination(label));
        }
        let prior_rethrow = rethrow
            .zip(original_packet)
            .and_then(|(id, packet)| self.control.promise_rethrows.insert(id, packet));
        let result = self.emit_async_handler(
            handler.body.as_ref().expect("Promise handler"),
            handler.parameter.as_ref(),
            value,
            &captures,
            handler.continuation.as_ref().map(|next| next.output_type),
        )?;
        if let Some(next) = &handler.continuation {
            self.emit_fulfillment_continuation(
                jobs,
                next,
                Some(result.expect("chain result")),
                None,
                boxed,
                &mut indices,
            )?;
        }
        if let Some(id) = rethrow {
            if let Some(previous) = prior_rethrow {
                self.control.promise_rethrows.insert(id, previous);
            } else {
                self.control.promise_rethrows.remove(&id);
            }
        }
        if let Some(label) = thrown
            && throwing_alternate.is_none()
        {
            self.control.handlers.pop();
            let done = self.label();
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&label);
            self.release_thrown_temporaries(
                callback_slots,
                value.filter(|_| handler.rejection_only),
                original_packet,
            );
            self.emit_thrown_rejection(jobs, handler.continuation.as_ref(), boxed, &mut indices)?;
            self.mark(&done);
        } else if let Some(label) = thrown {
            let (alternate, delayed_id) = throwing_alternate.expect("throwing alternate");
            let recovery = ThrowRecovery {
                label,
                alternate,
                delayed_id,
                callback_slots,
                value,
                original_packet,
                capture_offset,
            };
            self.emit_throw_recovery(jobs, handler, &recovery, boxed, end, &mut indices)?;
        }
        if handler.rejection_only && handler.parameter.is_some() {
            let temporaries: Vec<_> = (callback_slots..self.buffer.heap.len())
                .map(SlotId)
                .filter(|slot| self.buffer.heap[slot.0].ty == SlotType::OBJECT_ARRAY)
                .collect();
            let empty = self.null_object();
            for slot in temporaries {
                self.copy(empty, slot);
            }
        }
        if handler.rejection_only
            && let Some(value) = value
            && let Some(slot) = value.payload
        {
            let empty = self.null_object();
            self.copy(empty, slot);
        }
        self.buffer.code.push(Instruction::Jump(end));
        if let Some((pass, next_stage)) = pass.zip(handler.continuation.as_ref()) {
            self.emit_rejection_pass(jobs, next_stage, handler.result, pass, boxed, &mut indices)?;
            self.buffer.code.push(Instruction::Jump(end));
        }
        self.mark(&next);
        Ok(())
    }

    fn finish_queue_turn(&mut self, jobs: &AsyncJobs) {
        if let Some((delayed, done)) = jobs.queue.checkpoint {
            self.push(delayed);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
        }
        self.buffer.code.push(Instruction::Return);
    }

    /// A slice can replenish its budget, but cannot let an exported event
    /// overtake the remaining module jobs by handing off to the next frame.
    fn yield_queue_turn(&mut self, jobs: &AsyncJobs) {
        if let Some((delayed, _)) = jobs.queue.checkpoint {
            self.push(delayed);
            self.buffer.code.push(Instruction::JumpIfFalse(jobs.event));
        }
        self.abi_void(
            KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedFrames.signature(),
            &[
                jobs.queue.owner,
                jobs.queue.event_name,
                jobs.queue.one,
                jobs.queue.timing,
            ],
        );
        self.buffer.code.push(Instruction::Return);
    }

    pub(crate) fn finish_async_jobs(&mut self, init: Option<&SharedInit>) -> Result<AsyncFinish> {
        let Some(mut jobs) = self.async_jobs.take() else {
            return Ok((Vec::new(), HashMap::default()));
        };
        // A handler body emitted below may settle a Promise that already has waiters.
        self.draining_queue = Some(jobs.queue);
        for index in 0..jobs.handlers.len() {
            let alternate = jobs.handlers[index].alternate.clone();
            if let Some(alternate) = alternate.filter(|handler| handler.delayed) {
                let id = i32::try_from(jobs.handlers.len())
                    .context("too many items for an Int32 count or index")?;
                jobs.handlers[index].alternate.as_mut().unwrap().delayed_id = Some(id);
                jobs.handlers.push(PendingHandler {
                    body: Some(alternate.body),
                    parameter: alternate.parameter,
                    captures: alternate.captures,
                    rejection_only: true,
                    ..Default::default()
                });
            }
        }
        // The routines and the shared initialization are appended after this runs, so they are
        // named here: a slot only they write still changes between activations.
        let parts: Vec<&[Instruction]> = std::iter::once(self.buffer.code.as_slice())
            .chain(
                self.buffer
                    .routines
                    .iter()
                    .map(|routine| routine.code.as_slice()),
            )
            .chain(init.map(|init| init.code.as_slice()))
            .collect();
        let written = frame_liveness::written_slots_across(&parts, &self.buffer.extern_inputs);
        let shared_slots = if jobs.budget.is_some() {
            let reachable = self.facts.call_graph.reachable_from(
                jobs.saves
                    .keys()
                    .copied()
                    .chain(hir::call_graph::implicit_functions(self.program)),
            );
            let mut slots: Vec<_> = reachable
                .iter()
                .flat_map(|id| self.call.frame_slots[id].iter().copied())
                .collect();
            slots.sort_unstable_by_key(|slot| slot.0);
            slots.dedup();
            Some(slots)
        } else {
            None
        };
        for function in jobs.saves.keys() {
            let mut slots: Vec<_> = shared_slots
                .as_ref()
                .unwrap_or(&self.call.frame_slots[function])
                .iter()
                .copied()
                .filter(|slot| written.as_ref().is_none_or(|set| set.contains(slot)))
                .collect();
            if !slots.contains(&self.control.pending_exception.0) {
                slots.push(self.control.pending_exception.0);
            }
            jobs.snapshots.insert(*function, slots);
        }
        self.mark(&jobs.event);
        let event_start = self.buffer.code.len();
        if let Some(shared) = jobs.shared {
            self.shared_dispatch_entries(&jobs, shared);
        }
        let table = self.plan_dispatch_table(&jobs);
        if let Some(table) = &table {
            self.emit_dispatch_table_build(&jobs, table)?;
        }
        // What the event itself costs is charged to it: the budget it starts with is the allowance
        // less that cost, which is patched in below once the code that incurs it is known.
        let event_allowance = jobs
            .budget
            .map(|_| self.literal(ScalarKind::UdonLong, "0".into()).slot);
        if let Some(budget) = jobs.budget {
            self.copy(event_allowance.unwrap(), budget.remaining);
            self.copy(jobs.queue.falsity, budget.yielding);
            self.copy(jobs.queue.falsity, jobs.pending);
            if let Some(waiting) = jobs.waiting {
                self.copy(jobs.queue.falsity, waiting);
            }
            self.copy(jobs.queue.falsity, budget.in_head_slice);
            self.start_slice_clock(budget);
            if let Some(scan) = budget.scan {
                let initialize = self.label();
                let initialized = self.label();
                self.push(scan.started);
                self.buffer.code.push(Instruction::JumpIfFalse(initialize));
                self.buffer.code.push(Instruction::Jump(initialized));
                self.mark(&initialize);
                self.copy(jobs.queue.truth, scan.started);
                let single = self.temporary(ScalarKind::Boolean).slot;
                self.abi_extern(
                    KnownExtern::ReferenceEquals.signature(),
                    &[jobs.queue.head, jobs.queue.tail],
                    single,
                );
                let multiple = self.label();
                self.push(single);
                self.buffer.code.push(Instruction::JumpIfFalse(multiple));
                self.buffer.code.push(Instruction::Jump(initialized));
                self.mark(&multiple);
                self.copy(jobs.queue.truth, scan.active);
                self.copy(jobs.queue.tail, scan.end);
                self.mark(&initialized);
            }
        }
        let shared_exit = jobs.shared.map(|_| self.label());
        let event_prefix = executed(&self.buffer.code[event_start..]);
        self.mark(&jobs.again);
        let again_start = self.buffer.code.len();
        if let Some(shared) = jobs.shared {
            self.shared_dispatch_gate(&jobs, shared, shared_exit.unwrap())?;
        }
        let boxed = self.boxed_slot();
        let empty_boxed = self.boxed_slot();
        let id = self.int32_temporary().0;
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[jobs.queue.head, jobs.queue.one],
            boxed,
        );
        self.abi_extern(KnownExtern::ConvertToInt32Object.signature(), &[boxed], id);
        let end = self.label();
        if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
            let dispatch = self.label();
            let parked = self.label();
            let negative = self.temporary(ScalarKind::Boolean).slot;
            self.push(scan.active);
            self.buffer.code.push(Instruction::JumpIfFalse(dispatch));
            self.abi_extern(
                KnownExtern::IntLess.signature(),
                &[id, jobs.queue.zero],
                negative,
            );
            self.push(negative);
            self.buffer.code.push(Instruction::JumpIfFalse(parked));
            let awaited = self.temporary(ScalarKind::Boolean).slot;
            self.load_frame_slot(
                &mut HashMap::default(),
                jobs.queue.head,
                boxed,
                JOB_AWAITED_AT_SUSPEND,
                awaited,
            )?;
            self.push(awaited);
            self.buffer.code.push(Instruction::JumpIfFalse(dispatch));
            self.mark(&parked);
            self.finish_prefix_scan_node(&jobs, scan);
            let has_next = self.label();
            let done = self.label();
            continuation_queue::rotate_current(&mut self.buffer.code, jobs.queue, has_next, done);
            self.buffer.code.push(Instruction::Jump(jobs.again));
            self.mark(&dispatch);
        }
        // The tests that find a job's region are left out: they cost what its position in the
        // chain makes them, which only the table's cost bounds.
        let dispatch_cost = executed(&self.buffer.code[again_start..]);
        self.emit_direct_dispatch(&jobs, id, boxed)?;
        if let Some(table) = &table {
            self.emit_table_dispatch(&jobs, table, id);
        }
        let mut in_direct_section = false;
        let handlers = jobs.handlers.iter().enumerate();
        for (index, handler) in handlers
            .clone()
            .filter(|(_, handler)| handler.direct_entry.is_none())
            .chain(handlers.filter(|(_, handler)| handler.direct_entry.is_some()))
        {
            if handler.direct_entry.is_some() && !in_direct_section {
                self.buffer.code.push(Instruction::Jump(end));
                in_direct_section = true;
            }
            if let Some(region) = table.as_ref().and_then(|table| table.regions.get(&index)) {
                self.mark(region);
            }
            self.emit_handler_dispatch(&jobs, index, handler, id, boxed, end)?;
        }
        self.mark(&end);
        self.copy(empty_boxed, boxed);
        continuation_queue::advance(&mut self.buffer.code, jobs.queue, jobs.again);
        if let Some(exit) = shared_exit {
            self.mark(&exit);
        }
        let epilogue_start = self.buffer.code.len();
        // A pending job may restore an older temporary; clearing before the queue
        // drains would either retain that reference or alter an active job.
        let empty = self.null_object();
        self.copy(empty, self.control.pending_exception.0);
        // Why not the snapshot lists alone: with no suspending function there are none, yet a
        // frame may have held an exception packet.
        let saved: HashSet<_> = if let Some(slots) = &shared_slots {
            slots
                .iter()
                .copied()
                .filter(|slot| written.as_ref().is_none_or(|set| set.contains(slot)))
                .chain(std::iter::once(self.control.pending_exception.0))
                .collect()
        } else {
            jobs.snapshots.values().flatten().copied().collect()
        };
        let kept: HashSet<_> = self
            .storage
            .fields
            .values()
            .chain(self.storage.modules.values().flatten())
            .flat_map(|place| [place.value.payload, place.value.tag])
            .flatten()
            .chain(
                self.storage
                    .persistent_objects
                    .values()
                    .map(|object| object.slot),
            )
            .collect();
        let mut temporaries: Vec<_> = self
            .slots
            .exception_packet_temps
            .iter()
            .filter(|slot| saved.contains(slot))
            .chain(self.slots.error_object_temps.iter())
            // A job restores the frame of the function it resumes, and a handler's parameter is
            // filled by the dispatcher, so an Error that a local, a copy or a parameter held stays
            // in the heap after the drain unless it is cleared here. The places that keep a value
            // between events are not cleared: a field, a module variable or a persistent object.
            .chain(
                self.slots
                    .error_values
                    .iter()
                    .filter(|slot| !kept.contains(slot)),
            )
            // A value of Unknown type can hold an Error that a typed place handed over, and
            // nothing records which, so every Unknown slot is cleared. Why not only the saved
            // frame slots: a caller's local and a returned carrier keep it as well.
            .chain(
                self.slots
                    .unknown_values
                    .iter()
                    .filter(|slot| !kept.contains(slot)),
            )
            .copied()
            .collect();
        temporaries.sort_unstable_by_key(|slot| slot.0);
        for temporary in temporaries {
            self.copy(empty, temporary);
        }
        if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
            self.copy(jobs.queue.falsity, scan.started);
            self.copy(jobs.queue.falsity, scan.active);
            self.copy(jobs.queue.empty, scan.end);
        }
        self.finish_queue_turn(&jobs);
        if let (Some(budget), Some(slot)) = (jobs.budget, event_allowance) {
            let cost = event_prefix + executed(&self.buffer.code[epilogue_start..]);
            let allowance = self.async_allowance(budget);
            // The floor keeps a budget smaller than the event's own cost from running no work.
            let remaining = allowance
                .saturating_sub(cost as i64)
                .max(allowance / 2)
                .max(1);
            self.buffer.heap[slot.0].initializer = Some(remaining.to_string());
        }
        let ends = self.emit_suspend_saves(&jobs)?;
        let plans = if jobs.budget.is_some() {
            self.snapshot_plans(&jobs, ends, dispatch_cost)
        } else {
            HashMap::default()
        };
        // A handler that asked for jobs here got a second, unemitted set of them.
        if self.async_jobs.is_some() {
            return Err(crate::refusals::RuleId::PromiseDispatchCannotQueueJob.error());
        }
        let mut entries = vec![(jobs.event, EVENT)];
        if let Some(shared) = jobs.shared {
            entries.push((shared.step, shared::STEP));
        }
        Ok((entries, plans))
    }

    fn emit_delayed_alternate(
        &mut self,
        jobs: &AsyncJobs,
        alternate: &AlternateHandler,
        offset: usize,
        boxed: SlotId,
        delayed_id: i32,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let status = captures_end(offset, alternate.captures.len());
        let size = self
            .int32_literal(
                i32::try_from(captures_end(NODE_CAPTURES, alternate.captures.len()))
                    .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(jobs.queue, size, jobs.queue.node);
        let tag = self.int32_literal(delayed_id).0;
        self.store_frame_slot(indices, jobs.queue.node, NODE_TAG, tag)?;
        self.store_frame_slot(indices, jobs.queue.node, NODE_REJECTED, jobs.queue.truth)?;
        if alternate.parameter.is_some() {
            let packet = self.object_slot();
            self.load_frame_slot(indices, jobs.queue.head, boxed, status + 1, packet)?;
            self.store_frame_slot(indices, jobs.queue.node, NODE_REJECTION_PACKET, packet)?;
            let empty = self.null_object();
            self.copy(empty, packet);
        }
        for (index, (_, ty)) in alternate.captures.iter().enumerate() {
            let capture = self.allocate(*ty);
            for (slot, from, to) in [
                (
                    capture.payload,
                    capture_payload_cell(offset, index),
                    capture_payload_cell(NODE_CAPTURES, index),
                ),
                (
                    capture.tag,
                    capture_tag_cell(offset, index),
                    capture_tag_cell(NODE_CAPTURES, index),
                ),
            ] {
                if let Some(slot) = slot {
                    self.load_frame_slot(indices, jobs.queue.head, boxed, from, slot)?;
                    self.store_frame_slot(indices, jobs.queue.node, to, slot)?;
                }
            }
        }
        let first = self.label();
        let done = self.label();
        self.enqueue_async_job(jobs.queue, first, done)?;
        Ok(())
    }

    fn emit_direct_dispatch(&mut self, jobs: &AsyncJobs, id: SlotId, boxed: SlotId) -> Result<()> {
        if jobs
            .handlers
            .iter()
            .any(|handler| handler.direct_entry.is_some())
        {
            let direct = self.int32_literal(DIRECT_REACTION_ID).0;
            let flag = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(KnownExtern::IntEq.signature(), &[id, direct], flag);
            let normal = self.label();
            self.push(flag);
            self.buffer.code.push(Instruction::JumpIfFalse(normal));
            let address = self.address_slot();
            self.load_frame_slot(
                &mut HashMap::default(),
                jobs.queue.head,
                boxed,
                NODE_DIRECT_ADDRESS,
                address,
            )?;
            self.buffer.code.push(Instruction::JumpIndirect(address));
            self.mark(&normal);
        }
        Ok(())
    }

    fn emit_fulfillment_continuation(
        &mut self,
        jobs: &AsyncJobs,
        next: &ChainNext,
        result: Option<Value>,
        packet: Option<SlotId>,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let environment = self.object_slot();
        self.load_frame_slot(
            indices,
            jobs.queue.head,
            boxed,
            next.environment_index,
            environment,
        )?;
        let size = self
            .int32_literal(
                i32::try_from(
                    captures_end(NODE_DIRECT_CAPTURES, next.captures.len())
                        + 1
                        + 2 * usize::from(next.carry_rejection),
                )
                .context("too many items for an Int32 count or index")?,
            )
            .0;
        self.new_job_node(jobs.queue, size, jobs.queue.node);
        let id = self.int32_literal(DIRECT_REACTION_ID).0;
        self.store_frame_slot(indices, jobs.queue.node, NODE_TAG, id)?;
        if let Some(slot) = result.and_then(|value| value.payload) {
            self.store_frame_slot(indices, jobs.queue.node, NODE_VALUE_PAYLOAD, slot)?;
        }
        if let Some(slot) = result.and_then(|value| value.tag) {
            self.store_frame_slot(indices, jobs.queue.node, NODE_VALUE_TAG, slot)?;
        }
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: next.target,
        });
        self.store_frame_slot(indices, jobs.queue.node, NODE_DIRECT_ADDRESS, address)?;
        for (index, ty) in next.captures.iter().enumerate() {
            let value = self.allocate(*ty);
            for (slot, from, to) in [
                (
                    value.payload,
                    capture_payload_cell(next.capture_start, index),
                    capture_payload_cell(NODE_DIRECT_CAPTURES, index),
                ),
                (
                    value.tag,
                    capture_tag_cell(next.capture_start, index),
                    capture_tag_cell(NODE_DIRECT_CAPTURES, index),
                ),
            ] {
                if let Some(slot) = slot {
                    self.load_frame_slot(indices, environment, boxed, from, slot)?;
                    self.store_frame_slot(indices, jobs.queue.node, to, slot)?;
                }
            }
        }
        self.store_frame_slot(
            indices,
            jobs.queue.node,
            captures_end(NODE_DIRECT_CAPTURES, next.captures.len()),
            environment,
        )?;
        if next.carry_rejection {
            let status = captures_end(NODE_DIRECT_CAPTURES, next.captures.len()) + 1;
            self.store_frame_slot(
                indices,
                jobs.queue.node,
                status,
                if packet.is_some() {
                    jobs.queue.truth
                } else {
                    jobs.queue.falsity
                },
            )?;
            if let Some(packet) = packet {
                self.store_frame_slot(indices, jobs.queue.node, status + 1, packet)?;
            }
        }
        let empty = self.null_object();
        self.copy(empty, environment);
        let first = self.label();
        let done = self.label();
        self.enqueue_async_job(jobs.queue, first, done)?;
        Ok(())
    }

    fn finish_prefix_scan_node(&mut self, jobs: &AsyncJobs, scan: PrefixScan) {
        let at_end = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[jobs.queue.head, scan.end],
            at_end,
        );
        let more = self.label();
        self.push(at_end);
        self.buffer.code.push(Instruction::JumpIfFalse(more));
        self.copy(jobs.queue.falsity, scan.active);
        self.copy(jobs.queue.empty, scan.end);
        self.mark(&more);
    }

    pub(super) fn retarget_prefix_scan_for_child(
        &mut self,
        parent: SlotId,
        child: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let Some((queue, scan)) = self.async_jobs.as_ref().and_then(|jobs| {
            jobs.budget
                .and_then(|budget| budget.scan)
                .map(|scan| (jobs.queue, scan))
        }) else {
            return Ok(());
        };
        let done = self.label();
        self.push(scan.active);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let at_end = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[parent, scan.end],
            at_end,
        );
        self.push(at_end);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let boxed = self.boxed_slot();
        let awaited = self.temporary(ScalarKind::Boolean).slot;
        self.load_frame_slot(indices, child, boxed, JOB_AWAITING_AT_SAVE, awaited)?;
        let prefix = self.label();
        self.push(awaited);
        self.buffer.code.push(Instruction::JumpIfFalse(prefix));
        self.copy(queue.falsity, scan.active);
        self.copy(queue.empty, scan.end);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&prefix);
        // The parent will be detached; retaining it as the boundary would never finish the scan.
        self.copy(child, scan.end);
        self.mark(&done);
        Ok(())
    }

    pub(super) fn note_prefix_scan_enqueue(&mut self, queue: QueueCells) {
        let Some(scan) = self
            .async_jobs
            .as_ref()
            .and_then(|jobs| jobs.budget)
            .and_then(|budget| budget.scan)
        else {
            return;
        };
        let done = self.label();
        self.push(scan.started);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        self.copy(queue.truth, scan.active);
        self.copy(queue.node, scan.end);
        self.mark(&done);
    }

    /// The child job of a suspending await is complete: its result and failure go to the parent
    /// node, which is queued to resume.
    fn resume_parent_job(
        &mut self,
        jobs: &AsyncJobs,
        function: FunctionId,
        frame: &CallFrame,
        saved: SuspendedJobState,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let SuspendedJobState {
            previous,
            previous_pending,
            previous_waiting,
        } = saved;
        let synchronous = self.program.sliced_callees.contains(&function);
        if !synchronous && let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
            self.finish_prefix_scan_node(jobs, scan);
        }
        let parent = self.object_slot();
        self.load_frame_slot(indices, jobs.queue.head, boxed, JOB_PARENT, parent)?;
        if self.facts.exceptions.escapes(function) {
            self.store_frame_slot(indices, parent, JOB_FAILED, frame.thrown)?;
            self.store_frame_slot(indices, parent, JOB_PACKET, frame.exception_packet.0)?;
            let empty = self.null_object();
            self.copy(empty, frame.exception_packet.0);
            self.copy(empty, self.control.pending_exception.0);
        }
        if let Some(value) = frame.result {
            if let Some(slot) = value.payload {
                self.store_frame_slot(indices, parent, JOB_RESULT_PAYLOAD, slot)?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(indices, parent, JOB_RESULT_TAG, slot)?;
            }
        }
        self.copy(previous, jobs.current);
        self.copy(jobs.queue.empty, previous);
        self.copy(previous_pending, jobs.pending);
        self.copy(
            previous_waiting.expect("child-await state"),
            jobs.waiting.expect("child-await state"),
        );
        if synchronous {
            // A budget yield interrupted a synchronous call, not a Promise reaction. Replace
            // the child with its parent in the same queue position and continue this turn.
            if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
                let at_end = self.temporary(ScalarKind::Boolean).slot;
                self.abi_extern(
                    KnownExtern::ReferenceEquals.signature(),
                    &[jobs.queue.head, scan.end],
                    at_end,
                );
                let keep = self.label();
                self.push(at_end);
                self.buffer.code.push(Instruction::JumpIfFalse(keep));
                self.copy(parent, scan.end);
                self.mark(&keep);
            }
            let next = self.object_slot();
            self.load_frame_slot(indices, jobs.queue.head, boxed, NODE_NEXT, next)?;
            self.store_frame_slot(indices, parent, NODE_NEXT, next)?;
            let at_tail = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[jobs.queue.head, jobs.queue.tail],
                at_tail,
            );
            let keep = self.label();
            self.push(at_tail);
            self.buffer.code.push(Instruction::JumpIfFalse(keep));
            self.copy(parent, jobs.queue.tail);
            self.mark(&keep);
            self.copy(parent, jobs.queue.head);
            self.copy(jobs.queue.empty, parent);
            self.copy(jobs.queue.empty, next);
            let empty = self.boxed_slot();
            self.copy(empty, boxed);
            self.buffer.code.push(Instruction::Jump(jobs.again));
            return Ok(());
        }
        self.store_frame_slot(indices, parent, NODE_NEXT, jobs.queue.empty)?;
        self.copy(parent, jobs.queue.node);
        let first = self.label();
        let done = self.label();
        self.enqueue_async_job(jobs.queue, first, done)?;
        self.copy(jobs.queue.empty, parent);
        let empty_boxed = self.boxed_slot();
        self.copy(empty_boxed, boxed);
        continuation_queue::advance(&mut self.buffer.code, jobs.queue, jobs.again);
        self.finish_queue_turn(jobs);
        Ok(())
    }

    /// The child job of a started Promise is complete: its outcome settles the cell that is its
    /// parent, and the jobs waiting for the cell are queued to resume.
    fn settle_cell_job(
        &mut self,
        jobs: &AsyncJobs,
        function: FunctionId,
        frame: &CallFrame,
        saved: SuspendedJobState,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let SuspendedJobState {
            previous,
            previous_pending,
            previous_waiting,
        } = saved;
        if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
            self.finish_prefix_scan_node(jobs, scan);
        }
        self.settle_pending_cell(jobs, function, frame, boxed, indices)?;
        self.copy(previous, jobs.current);
        self.copy(jobs.queue.empty, previous);
        self.copy(previous_pending, jobs.pending);
        self.copy(
            previous_waiting.expect("child-await state"),
            jobs.waiting.expect("child-await state"),
        );
        let empty_boxed = self.boxed_slot();
        self.copy(empty_boxed, boxed);
        continuation_queue::advance(&mut self.buffer.code, jobs.queue, jobs.again);
        // Nothing is queued: the drain ends here, so its prefix scan starts afresh next time, as at
        // the normal exit. A job that resumes a parent never gets here, since it queues the parent.
        if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
            self.copy(jobs.queue.falsity, scan.started);
            self.copy(jobs.queue.falsity, scan.active);
            self.copy(jobs.queue.empty, scan.end);
        }
        self.finish_queue_turn(jobs);
        Ok(())
    }

    /// A handler's suspended body has completed: what the next stage or alternate needs is stored
    /// in the head node.
    fn store_completed_handler(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        frame: &CallFrame,
        expected: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        self.store_frame_slot(indices, jobs.queue.head, NODE_TAG, expected)?;
        if let Some(status) = handler.chain_status {
            self.store_frame_slot(indices, jobs.queue.head, status, frame.thrown)?;
            self.store_frame_slot(
                indices,
                jobs.queue.head,
                status + 1,
                frame.exception_packet.0,
            )?;
            let empty = self.null_object();
            self.copy(empty, frame.exception_packet.0);
            self.copy(empty, self.control.pending_exception.0);
        }
        if let Some(alternate) = &handler.alternate {
            let offset =
                handler_capture_offset(true, jobs.waiting.is_some(), jobs.budget.is_some());
            let status = captures_end(offset, handler.captures.len() + alternate.captures.len());
            self.store_frame_slot(indices, jobs.queue.head, status, frame.thrown)?;
            if alternate.parameter.is_some()
                || (handler.rejection_only && handler.parameter.is_some())
            {
                self.store_frame_slot(
                    indices,
                    jobs.queue.head,
                    status + 1,
                    frame.exception_packet.0,
                )?;
            }
            let empty = self.null_object();
            self.copy(empty, frame.exception_packet.0);
            self.copy(empty, self.control.pending_exception.0);
        }
        if handler.rejection_only && handler.alternate.is_none() && handler.chain_status.is_none() {
            self.store_frame_slot(indices, jobs.queue.head, NODE_REJECTED, frame.thrown)?;
            if handler.parameter.is_some() {
                self.store_frame_slot(
                    indices,
                    jobs.queue.head,
                    NODE_REJECTION_PACKET,
                    frame.exception_packet.0,
                )?;
            }
            let empty = self.null_object();
            self.copy(empty, frame.exception_packet.0);
            self.copy(empty, self.control.pending_exception.0);
        }
        let passes = handler.rejection_only && handler.continuation.is_some();
        if (passes || (handler.parameter.is_some() && !handler.rejection_only))
            && let Some(value) = frame.result
        {
            if let Some(slot) = value.payload {
                self.store_frame_slot(indices, jobs.queue.head, NODE_VALUE_PAYLOAD, slot)?;
            }
            if let Some(slot) = value.tag {
                self.store_frame_slot(indices, jobs.queue.head, NODE_VALUE_TAG, slot)?;
            }
        }
        Ok(())
    }

    /// Inline calls unwind deepest first. Their cut prefixes were placed consecutively
    /// after the running job. Move that job behind just those prefixes, keeping every
    /// pre-existing reaction in place. A real await instead rotates or detaches as usual.
    fn resume_launch_prefix(
        &mut self,
        jobs: &AsyncJobs,
        tail: SlotId,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let q = jobs.queue;
        let empty = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[tail, q.empty],
            empty,
        );
        let move_head = self.label();
        let ordinary = self.label();
        self.push(empty);
        self.buffer.code.push(Instruction::JumpIfFalse(move_head));
        self.buffer.code.push(Instruction::Jump(ordinary));
        self.mark(&move_head);
        let first = self.object_slot();
        let next = self.object_slot();
        self.load_frame_slot(indices, q.head, boxed, NODE_NEXT, first)?;
        self.load_frame_slot(indices, tail, boxed, NODE_NEXT, next)?;
        self.store_frame_slot(indices, q.head, NODE_NEXT, next)?;
        self.store_frame_slot(indices, tail, NODE_NEXT, q.head)?;
        let keep = self.label();
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[tail, q.tail],
            empty,
        );
        self.push(empty);
        self.buffer.code.push(Instruction::JumpIfFalse(keep));
        self.copy(q.head, q.tail);
        self.mark(&keep);
        self.copy(first, q.head);
        for slot in [tail, first, next] {
            self.copy(q.empty, slot);
        }
        self.yield_queue_turn(jobs);
        self.mark(&ordinary);
        Ok(())
    }

    fn emit_suspended_job(
        &mut self,
        jobs: &AsyncJobs,
        handler: &PendingHandler,
        handler_id: i32,
        function: FunctionId,
        id: SlotId,
        boxed: SlotId,
    ) -> Result<()> {
        let expected = self.int32_literal(handler_id).0;
        let negative = self.int32_literal(deferred_tag(handler_id)?).0;
        let flag = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntEq.signature(), &[id, negative], flag);
        let next = self.label();
        self.push(flag);
        self.buffer.code.push(Instruction::JumpIfFalse(next));
        let frame = self.call.frames[&function].clone();
        let saved = self.object_slot();
        let pc = self.address_slot();
        let restore = self.address_slot();
        let mut indices = HashMap::default();
        self.load_frame_slot(&mut indices, jobs.queue.head, boxed, JOB_SAVED_SLOTS, saved)?;
        self.load_frame_slot(&mut indices, jobs.queue.head, boxed, JOB_RESUME_ADDRESS, pc)?;
        // The snapshot names the routine that restores it, which returns here before anything of
        // the scheduler is changed, as the frame was restored before.
        self.load_frame_slot(&mut indices, saved, boxed, 0, restore)?;
        self.copy(saved, jobs.restore);
        let restored = self.label();
        let back = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: back,
            label: restored,
        });
        self.copy(back, jobs.back);
        self.buffer.code.push(Instruction::JumpIndirect(restore));
        self.mark(&restored);
        self.copy(jobs.queue.empty, saved);
        let previous = self.object_slot();
        let previous_pending = self.temporary(ScalarKind::Boolean).slot;
        self.copy(jobs.current, previous);
        self.copy(jobs.pending, previous_pending);
        let previous_waiting = jobs.waiting.map(|slot| {
            let previous = self.temporary(ScalarKind::Boolean).slot;
            self.copy(slot, previous);
            self.copy(jobs.queue.falsity, slot);
            previous
        });
        self.copy(jobs.queue.head, jobs.current);
        self.copy(jobs.queue.falsity, jobs.pending);
        // The slice that runs now belongs to the job at the head.
        if let Some(budget) = jobs.budget {
            self.copy(jobs.queue.truth, budget.in_head_slice);
            if let Some(tail) = budget.prefix_tail {
                self.copy(jobs.queue.empty, tail);
            }
        }
        let returned = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: returned,
        });
        self.copy(address, frame.return_address);
        self.buffer.code.push(Instruction::JumpIndirect(pc));
        self.mark(&returned);
        if let Some(budget) = jobs.budget {
            self.copy(jobs.queue.falsity, budget.in_head_slice);
        }
        let complete = self.label();
        let rotate = self.label();
        self.push(jobs.pending);
        self.buffer.code.push(Instruction::JumpIfFalse(complete));
        self.buffer.code.push(Instruction::Jump(rotate));
        self.mark(&complete);
        if handler.settle_cell {
            self.settle_cell_job(
                jobs,
                function,
                &frame,
                SuspendedJobState {
                    previous,
                    previous_pending,
                    previous_waiting,
                },
                boxed,
                &mut indices,
            )?;
        } else if handler.resume_parent {
            self.resume_parent_job(
                jobs,
                function,
                &frame,
                SuspendedJobState {
                    previous,
                    previous_pending,
                    previous_waiting,
                },
                boxed,
                &mut indices,
            )?;
        } else {
            self.store_completed_handler(jobs, handler, &frame, expected, &mut indices)?;
        }
        self.mark(&rotate);
        let still_pending = (jobs.budget.is_some() || jobs.waiting.is_some()).then(|| {
            let slot = self.temporary(ScalarKind::Boolean).slot;
            self.copy(jobs.pending, slot);
            slot
        });
        let still_waiting = jobs.waiting.map(|waiting| {
            let slot = self.temporary(ScalarKind::Boolean).slot;
            self.copy(waiting, slot);
            slot
        });
        self.copy(previous, jobs.current);
        self.copy(jobs.queue.empty, previous);
        self.copy(previous_pending, jobs.pending);
        if let Some((waiting, previous_waiting)) = jobs.waiting.zip(previous_waiting) {
            self.copy(previous_waiting, waiting);
            let normal_queue = self.label();
            self.push(still_pending.expect("child-await pending state"));
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(normal_queue));
            self.push(still_waiting.expect("child-await waiting state"));
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(normal_queue));
            // A job that waits for a Promise cell leaves the queue, so it cannot stay the end of
            // the prefix; a parent that awaits a child is replaced by the child instead.
            if let Some(scan) = jobs.budget.and_then(|budget| budget.scan) {
                self.finish_prefix_scan_node(jobs, scan);
            }
            let detached = self.label();
            continuation_queue::advance(&mut self.buffer.code, jobs.queue, detached);
            self.finish_queue_turn(jobs);
            self.mark(&detached);
            if let Some(budget) = jobs.budget {
                let continue_drain = self.label();
                self.push(budget.yielding);
                self.buffer
                    .code
                    .push(Instruction::JumpIfFalse(continue_drain));
                self.yield_queue_turn(jobs);
                self.mark(&continue_drain);
            }
            self.buffer.code.push(Instruction::Jump(jobs.again));
            self.mark(&normal_queue);
        }
        if let Some(tail) = jobs.budget.and_then(|budget| budget.prefix_tail) {
            self.resume_launch_prefix(jobs, tail, boxed, &mut indices)?;
        }
        let has_next = self.label();
        let done = self.label();
        if let Some(budget) = jobs.budget {
            let decision = self.temporary(ScalarKind::Boolean).slot;
            let completed = self.label();
            let have_decision = self.label();
            self.push(still_pending.expect("budget pending state"));
            self.buffer.code.push(Instruction::JumpIfFalse(completed));
            self.load_frame_slot(
                &mut indices,
                jobs.queue.head,
                boxed,
                JOB_AWAITING_AT_SAVE,
                decision,
            )?;
            self.buffer.code.push(Instruction::Jump(have_decision));
            self.mark(&completed);
            self.load_frame_slot(
                &mut indices,
                jobs.queue.head,
                boxed,
                JOB_AWAITED_AT_SUSPEND,
                decision,
            )?;
            if let Some(scan) = budget.scan {
                let not_scanning = self.label();
                self.push(scan.active);
                self.buffer
                    .code
                    .push(Instruction::JumpIfFalse(not_scanning));
                self.copy(jobs.queue.truth, decision);
                self.mark(&not_scanning);
            }
            self.mark(&have_decision);
            let no_rotate = self.label();
            self.push(decision);
            self.buffer.code.push(Instruction::JumpIfFalse(no_rotate));
            if let Some(scan) = budget.scan {
                let not_scanning = self.label();
                self.push(scan.active);
                self.buffer
                    .code
                    .push(Instruction::JumpIfFalse(not_scanning));
                self.finish_prefix_scan_node(jobs, scan);
                self.mark(&not_scanning);
            }
            continuation_queue::rotate_current(&mut self.buffer.code, jobs.queue, has_next, done);
            self.mark(&no_rotate);
            let keep_draining = self.label();
            self.push(budget.yielding);
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(keep_draining));
            self.yield_queue_turn(jobs);
            self.mark(&keep_draining);
            self.buffer.code.push(Instruction::Jump(jobs.again));
        } else {
            continuation_queue::defer_current(
                &mut self.buffer.code,
                jobs.queue,
                jobs.again,
                has_next,
                done,
            );
        }
        self.mark(&next);
        Ok(())
    }

    /// Where each suspending function's saves end: without a budget the save of the whole frame
    /// and the routine that restores it, under one only the job-storing end, which the saves the
    /// cut makes share. Returns where that end starts and the cell it takes the snapshot from.
    fn emit_suspend_saves(
        &mut self,
        jobs: &AsyncJobs,
    ) -> Result<HashMap<FunctionId, (LabelId, SlotId)>> {
        let mut saves: Vec<_> = jobs.saves.iter().map(|(id, label)| (*id, *label)).collect();
        saves.sort_unstable_by_key(|(id, _)| *id);
        let mut ends = HashMap::default();
        for (function, label) in saves {
            let frame = self.call.frames[&function].clone();
            let snapshot = self.object_slot();
            let tail = self.label();
            self.mark(&label);
            let mut indices = HashMap::default();
            // Under a budget the cut gives every guard and suspension of the function a save and
            // a restore of the slots live there, which end in `tail`, so nothing arrives here.
            // Why no save of the whole frame as well: its restore would write every slot of the
            // function from an address no pass can follow, which keeps the instruction passes
            // from treating any of them as written in one place.
            let restore = if jobs.budget.is_some() {
                None
            } else {
                let slots = &jobs.snapshots[&function];
                let restore = self.label();
                let size = self
                    .int32_literal(
                        i32::try_from(slots.len() + 1)
                            .context("too many items for an Int32 count or index")?,
                    )
                    .0;
                self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], snapshot);
                let address = self.address_slot();
                self.buffer.relocations.push(instruction::LabelAddress {
                    slot: address,
                    label: restore,
                });
                self.store_frame_slot(&mut indices, snapshot, 0, address)?;
                self.store_frame_slots(&mut indices, snapshot, 1, slots)?;
                Some((restore, slots))
            };
            self.mark(&tail);
            self.store_frame_slot(&mut indices, jobs.current, JOB_SAVED_SLOTS, snapshot)?;
            if let Some(budget) = jobs.budget {
                self.store_frame_slot(
                    &mut indices,
                    jobs.current,
                    JOB_AWAITING_AT_SAVE,
                    budget.awaiting,
                )?;
            }
            self.copy(jobs.queue.empty, snapshot);
            self.copy(jobs.queue.truth, jobs.pending);
            self.buffer
                .code
                .push(Instruction::JumpIndirect(frame.return_address));
            if let Some((restore, slots)) = restore {
                self.mark(&restore);
                let boxed = self.boxed_slot();
                self.load_frame_slots(&mut indices, jobs.restore, boxed, 1, slots)?;
                self.copy(jobs.queue.empty, jobs.restore);
                self.buffer.code.push(Instruction::JumpIndirect(jobs.back));
            }
            ends.insert(function, (tail, snapshot));
        }
        Ok(ends)
    }
}

/// The events the scheduler adds, and for each suspending function's save the plan its guards
/// and suspensions save by.
pub(crate) type AsyncFinish = (
    Vec<(LabelId, &'static str)>,
    HashMap<LabelId, instruction::slicing::SnapshotPlan>,
);

/// What the recovery of a handler whose body can throw into a delayed alternate needs.
struct ThrowRecovery<'a> {
    label: LabelId,
    alternate: &'a AlternateHandler,
    delayed_id: i32,
    callback_slots: usize,
    value: Option<Value>,
    original_packet: Option<SlotId>,
    capture_offset: usize,
}

/// What a suspended job's resumption saves of the scheduler's state before it runs the job.
struct SuspendedJobState {
    previous: SlotId,
    previous_pending: SlotId,
    previous_waiting: Option<SlotId>,
}

/// Whether a job reaches its region faster through the table than down the chain of id tests.
///
/// A job that takes the chain fails a test for each region before its own; the table replaces them
/// with one lookup, and both then run the region's own test. Jobs are taken to name each region
/// equally often, so the chain fails `(regions - 1) / 2` tests on average. Both shapes are compared
/// by the number of instructions they run. The one-time cost of filling the table and the extra `Subtraction` of a suspended job's negative id are left out: the
/// first happens once per run of the event and the second only for suspended jobs.
fn table_beats_chain(regions: usize) -> bool {
    let [id, expected, zero, flag, cells, address] = std::array::from_fn(SlotId);
    let counted = |code: &[Instruction]| {
        instruction::cost::sequence_cost(code)
            .expect("dispatch sequences hold only counted instructions")
    };
    let test = counted(&[
        Instruction::Push(id),
        Instruction::Push(expected),
        Instruction::Push(flag),
        Instruction::Extern(KnownExtern::IntEq.signature().into(), 3),
        Instruction::Push(flag),
        Instruction::JumpIfFalse(LabelId(0)),
    ]);
    let lookup = counted(&[
        Instruction::Push(flag),
        Instruction::Jump(LabelId(0)),
        Instruction::Push(id),
        Instruction::Push(id),
        Instruction::Copy,
        Instruction::Push(id),
        Instruction::Push(zero),
        Instruction::Push(flag),
        Instruction::Extern(KnownExtern::IntLess.signature().into(), 3),
        Instruction::Push(flag),
        Instruction::Push(cells),
        Instruction::Push(id),
        Instruction::Push(address),
        Instruction::Extern(KnownExtern::UIntArrayGet.signature().into(), 3),
        Instruction::JumpIfFalse(LabelId(0)),
        Instruction::JumpIfFalse(LabelId(0)),
        Instruction::JumpIndirect(address),
    ]);
    test * regions.saturating_sub(1) as u32 > 2 * lookup
}
