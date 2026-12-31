//! A Promise cell that settles later: the call of a project async function whose Promise is stored,
//! passed or returned instead of awaited where it is written.
//!
//! ECMAScript runs the function to its first wait where it is called, and hands back a Promise that
//! settles when the function finishes; the jobs that await it are queued from the job that settles it.
//! The function runs here as a child node whose parent is the cell, as the awaited child's parent is
//! the awaiting job: when the child finishes, `settle_pending_cell` stores its outcome in the cell and
//! queues each waiter, in the order they awaited, with the outcome in their own job frame. A function
//! that finishes before its first wait gives a cell that is settled at once.
use super::*;
use crate::async_await::{completion_type, require_settled};
use crate::promise_cell::{
    FIRST_WAITER_CELL, LAST_WAITER_CELL, PACKET_CELL, PENDING_CELL, REJECTED_CELL, TAG_CELL,
    VALUE_CELL, WAITER_CELLS, WAITER_HANDLER, WAITER_JOB, WAITER_NEXT,
};
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    /// The Promise cell of a call of a project async function that is stored where it is written.
    pub(crate) fn start_promise(&mut self, call: &Expr) -> Result<Value> {
        if let ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseCombinator {
                    race,
                    results,
                    held,
                }),
            arguments,
            ..
        } = &call.kind
        {
            let density = array::literal_density(&self.facts.array_layout, call.id);
            return match (held, &arguments[..]) {
                (Some(held), [array]) => {
                    self.start_held_combinator(*race, *results, *held, array, density)
                }
                _ => self.start_combinator_promise(*race, *results, arguments, density),
            };
        }
        let ExprKind::Call {
            target: target @ CallTarget::Project { function, .. },
            receiver,
            arguments,
        } = &call.kind
        else {
            bail!("a started Promise is a call of a project async function");
        };
        ensure!(
            self.methods[function].is_async,
            "a started Promise is a call of a project async function"
        );
        require_settled(completion_type(self.methods[function].return_kind))?;
        let observes_rejection = self.facts.exceptions.escapes(*function);
        if !self.mode.outlined {
            self.mode.allowed_async_call = Some(*function);
            let value = self.call(*target, receiver.as_deref(), arguments);
            self.mode.allowed_async_call = None;
            let value = value?.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
            return self.settled_promise(false, &[value]);
        }
        let atomic_start = self.label();
        self.mark(&atomic_start);
        self.prepare_async_jobs();
        let receiver_value = self.call_receiver(*target, receiver.as_deref(), arguments)?;
        let argument_values = self.arguments(arguments)?;
        let jobs = self.async_jobs.as_ref().unwrap();
        let queue = jobs.queue;
        let current = jobs.current;
        let pending = jobs.pending;
        let waiting = jobs.waiting.expect("child-await state");
        let has_budget = jobs.budget.is_some();
        let handler_index = jobs.handlers.len();
        let child_suspends = self.facts.suspending_functions.contains(function);
        let id =
            i32::try_from(handler_index).context("too many items for an Int32 count or index")?;
        self.async_jobs
            .as_mut()
            .unwrap()
            .handlers
            .push(PendingHandler {
                result: ValueType::UNDEFINED,
                suspending: child_suspends.then_some(*function),
                resume_parent: true,
                settle_cell: true,
                ..Default::default()
            });
        let size = self.int32_literal(13).0;
        self.new_job_node(queue, size, queue.node);
        let mut indices = HashMap::default();
        if has_budget {
            self.store_frame_slot(
                &mut indices,
                queue.node,
                JOB_AWAITED_AT_SUSPEND,
                queue.falsity,
            )?;
        }
        let previous = self.object_slot();
        // Only the launch needs it: a snapshot of the callee must not keep the caller's job.
        // A callee that can start this function again needs the frame save around the call to
        // keep the caller's job.
        if !self.call_may_start_again(*function) {
            self.slots.stack_scratch.insert(previous);
        }
        let previous_pending = self.temporary(ScalarKind::Boolean).slot;
        let previous_waiting = self.temporary(ScalarKind::Boolean).slot;
        self.copy(current, previous);
        self.copy(pending, previous_pending);
        self.copy(waiting, previous_waiting);
        self.copy(queue.node, current);
        self.copy(queue.falsity, pending);
        self.copy(queue.falsity, waiting);
        let (value, failed, packet) = self.observed_evaluated_call(
            *target,
            receiver_value,
            argument_values,
            observes_rejection,
            observes_rejection,
        )?;
        let value = value.unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        self.async_jobs.as_mut().unwrap().handlers[handler_index].result = value.ty;
        let result = self.allocate(value.ty);
        self.copy_value(value, result)?;
        self.copy(current, queue.node);
        let child_pending = self.temporary(ScalarKind::Boolean).slot;
        let child_waiting = self.temporary(ScalarKind::Boolean).slot;
        self.copy(pending, child_pending);
        self.copy(waiting, child_waiting);
        self.copy(previous, current);
        self.copy(queue.empty, previous);
        self.copy(previous_pending, pending);
        self.copy(previous_waiting, waiting);
        let cell = self.allocate(ValueType::builtin(BuiltinKind::Promise));
        let length = self.int32_literal(crate::promise_cell::CELLS);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            cell.slot(),
        );
        let immediate = self.label();
        let end = self.label();
        self.push(child_pending);
        self.buffer.code.push(Instruction::JumpIfFalse(immediate));
        // The function is waiting: its node settles the cell when it finishes.
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, queue.falsity)?;
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, queue.truth)?;
        self.store_frame_slot(&mut indices, queue.node, JOB_PARENT, cell.slot())?;
        let tag = self.int32_literal(deferred_tag(id)?).0;
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        let enqueue = self.label();
        let skip_enqueue = self.label();
        self.push(child_waiting);
        self.buffer.code.push(Instruction::JumpIfFalse(enqueue));
        self.buffer.code.push(Instruction::Jump(skip_enqueue));
        self.mark(&enqueue);
        self.enqueue_launch(child_pending, skip_enqueue, &mut indices)?;
        self.buffer.code.push(Instruction::Jump(end));
        // The function finished before its first wait: the cell is settled.
        self.mark(&immediate);
        self.store_frame_slot(&mut indices, cell.slot(), PENDING_CELL, queue.falsity)?;
        let rejected = failed.unwrap_or(queue.falsity);
        self.store_frame_slot(&mut indices, cell.slot(), REJECTED_CELL, rejected)?;
        if let Some(packet) = packet {
            self.store_frame_slot(&mut indices, cell.slot(), PACKET_CELL, packet)?;
            self.copy(queue.empty, packet);
            self.track_rejection_if(rejected, cell.slot())?;
        }
        let tag = self.tag(result);
        self.store_frame_slot(&mut indices, cell.slot(), TAG_CELL, tag)?;
        if let Some(payload) = result.payload {
            self.store_frame_slot(&mut indices, cell.slot(), VALUE_CELL, payload)?;
        }
        self.mark(&end);
        self.copy(queue.empty, queue.node);
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        Ok(cell)
    }

    /// The function that settles a cell has finished: its outcome goes to the cell and to each
    /// waiter's job frame, and each waiter is queued.
    pub(super) fn settle_pending_cell(
        &mut self,
        jobs: &AsyncJobs,
        function: FunctionId,
        frame: &CallFrame,
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let queue = jobs.queue;
        let cell = self.object_slot();
        self.load_frame_slot(indices, queue.head, boxed, JOB_PARENT, cell)?;
        let rejects = self.facts.exceptions.escapes(function);
        let failed = if rejects { frame.thrown } else { queue.falsity };
        let value = frame
            .result
            .unwrap_or_else(|| Value::absent(ValueType::UNDEFINED));
        let tag = self.tag(value);
        self.store_frame_slot(indices, cell, REJECTED_CELL, failed)?;
        self.store_frame_slot(indices, cell, PENDING_CELL, queue.falsity)?;
        self.store_frame_slot(indices, cell, TAG_CELL, tag)?;
        if let Some(payload) = value.payload {
            self.store_frame_slot(indices, cell, VALUE_CELL, payload)?;
        }
        if rejects {
            self.store_frame_slot(indices, cell, PACKET_CELL, frame.exception_packet.0)?;
        }
        let packet = rejects.then_some(frame.exception_packet.0);
        self.queue_cell_waiters(
            jobs.queue,
            cell,
            (failed, tag, value.payload, packet),
            boxed,
            indices,
        )?;
        if rejects {
            self.track_rejection_if(failed, cell)?;
            self.copy(queue.empty, frame.exception_packet.0);
            self.copy(queue.empty, self.control.pending_exception.0);
        }
        self.copy(queue.empty, cell);
        self.copy(queue.empty, queue.node);
        Ok(())
    }

    /// Queues, in the order they waited, each job that awaits the pending `cell` and each handler
    /// node given to it, after the outcome `(failed, tag, payload, packet)` is stored in the cell.
    /// A job takes the outcome in its own frame; a handler node reads the settled cell when it runs.
    pub(crate) fn queue_cell_waiters(
        &mut self,
        queue: QueueCells,
        cell: SlotId,
        (failed, tag, payload, packet): (SlotId, SlotId, Option<SlotId>, Option<SlotId>),
        boxed: SlotId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let waiter = self.object_slot();
        let waiting_job = self.object_slot();
        let next = self.object_slot();
        let handler = self.object_slot();
        self.load_frame_slot(indices, cell, boxed, FIRST_WAITER_CELL, waiter)?;
        self.store_frame_slot(indices, cell, FIRST_WAITER_CELL, queue.empty)?;
        self.store_frame_slot(indices, cell, LAST_WAITER_CELL, queue.empty)?;
        let top = self.label();
        let body = self.label();
        let done = self.label();
        self.mark(&top);
        let more = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[waiter, queue.empty],
            more,
        );
        self.push(more);
        self.buffer.code.push(Instruction::JumpIfFalse(body));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&body);
        self.load_frame_slot(indices, waiter, boxed, WAITER_JOB, waiting_job)?;
        self.load_frame_slot(indices, waiter, boxed, WAITER_NEXT, next)?;
        // A handler node reads the settled cell when it runs; only a job takes the outcome now.
        self.load_frame_slot(indices, waiter, boxed, WAITER_HANDLER, handler)?;
        let is_job = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[handler, queue.empty],
            is_job,
        );
        let queued_node = self.label();
        self.push(is_job);
        self.buffer.code.push(Instruction::JumpIfFalse(queued_node));
        self.store_frame_slot(indices, waiting_job, JOB_FAILED, failed)?;
        if let Some(packet) = packet {
            self.store_frame_slot(indices, waiting_job, JOB_PACKET, packet)?;
        }
        if let Some(payload) = payload {
            self.store_frame_slot(indices, waiting_job, JOB_RESULT_PAYLOAD, payload)?;
        }
        self.store_frame_slot(indices, waiting_job, JOB_RESULT_TAG, tag)?;
        self.mark(&queued_node);
        self.store_frame_slot(indices, waiting_job, NODE_NEXT, queue.empty)?;
        self.copy(waiting_job, queue.node);
        let first = self.label();
        let queued = self.label();
        self.enqueue_async_job(queue, first, queued)?;
        self.copy(next, waiter);
        self.buffer.code.push(Instruction::Jump(top));
        self.mark(&done);
        for slot in [waiter, waiting_job, next, handler] {
            self.copy(queue.empty, slot);
        }
        Ok(())
    }

    /// Appends the awaiting job to the waiters of `cell` and suspends it until the cell settles.
    pub(crate) fn wait_for_pending_cell(
        &mut self,
        cell: Value,
        result: Value,
        atomic_start: LabelId,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        let parent = *self.call.calls.last().context("await outside function")?;
        debug_assert!(
            self.facts.suspending_functions.contains(&parent),
            "an await lies in an async function, which analysis lists as suspending"
        );
        self.prepare_async_jobs();
        let jobs = self.async_jobs.as_ref().unwrap();
        let (queue, current) = (jobs.queue, jobs.current);
        let waiting = jobs.waiting.expect("child-await state");
        self.append_waiter(cell.slot(), current, false, indices)?;
        // Only the job that settles the cell resumes this one.
        self.copy(queue.truth, waiting);
        let resume = self.label();
        let address = self.address_slot();
        self.buffer.relocations.push(instruction::LabelAddress {
            slot: address,
            label: resume,
        });
        let save = self.async_save_label(parent);
        if let Some(budget) = self.async_jobs.as_ref().unwrap().budget {
            self.copy(queue.truth, budget.awaiting);
            self.store_frame_slot(indices, current, JOB_AWAITED_AT_SUSPEND, queue.truth)?;
        }
        self.store_frame_slot(indices, current, JOB_RESUME_ADDRESS, address)?;
        self.buffer.code.push(Instruction::Jump(save));
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        self.mark(&resume);
        self.load_child_outcome(current, true, result, indices)
    }
}

impl Emitter<'_> {
    /// Appends `entry`, the awaiting job or the node of a handler, to the waiters of `cell`.
    pub(crate) fn append_waiter(
        &mut self,
        cell: SlotId,
        entry: SlotId,
        handler: bool,
        indices: &mut HashMap<usize, SlotId>,
    ) -> Result<()> {
        self.observe_cell(cell)?;
        let queue = self.async_jobs.as_ref().unwrap().queue;
        let boxed = self.boxed_slot();
        let waiter = self.object_slot();
        let size = self.int32_literal(WAITER_CELLS).0;
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], waiter);
        self.store_frame_slot(indices, waiter, WAITER_JOB, entry)?;
        if handler {
            self.store_frame_slot(indices, waiter, WAITER_HANDLER, queue.truth)?;
        }
        let last = self.object_slot();
        let first = self.object_slot();
        self.load_frame_slot(indices, cell, boxed, FIRST_WAITER_CELL, first)?;
        let is_first = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[first, queue.empty],
            is_first,
        );
        let append = self.label();
        let linked = self.label();
        self.push(is_first);
        self.buffer.code.push(Instruction::JumpIfFalse(append));
        self.store_frame_slot(indices, cell, FIRST_WAITER_CELL, waiter)?;
        self.buffer.code.push(Instruction::Jump(linked));
        self.mark(&append);
        self.load_frame_slot(indices, cell, boxed, LAST_WAITER_CELL, last)?;
        self.store_frame_slot(indices, last, WAITER_NEXT, waiter)?;
        self.mark(&linked);
        self.store_frame_slot(indices, cell, LAST_WAITER_CELL, waiter)?;
        for slot in [waiter, first, last] {
            self.copy(queue.empty, slot);
        }
        Ok(())
    }
}
