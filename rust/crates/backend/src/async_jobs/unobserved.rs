//! Rejected Promise cells that nothing observes. ECMAScript hands such a rejection to the host,
//! which looks once the jobs queued around it have run, so a handler given in one of them counts.
//! Each rejected cell is listed here and a job that stays behind every other queued job then reports
//! the listed cells that nothing awaited or took a `then` of.
use super::*;
use crate::promise_cell::{OBSERVED_CELL, PACKET_CELL, UNOBSERVED_CELL};
use typeudon_externs::KnownExtern;

/// The list, held by the emitter: cells also settle while the job handlers are emitted, when the
/// jobs are taken out of it.
#[derive(Clone, Copy)]
pub(crate) struct Unobserved {
    queue: QueueCells,
    head: SlotId,
    tail: SlotId,
    tag: i32,
}

impl Emitter<'_> {
    /// Makes the list and the job that reports it, with the jobs.
    pub(super) fn prepare_unobserved(&mut self) {
        if !self.facts.tracks_rejections {
            return;
        }
        let head = self.object_slot();
        let tail = self.object_slot();
        self.slots.stack_scratch.extend([head, tail]);
        let jobs = self.async_jobs.as_mut().unwrap();
        let Ok(tag) = i32::try_from(jobs.handlers.len()) else {
            return;
        };
        let queue = jobs.queue;
        jobs.handlers.push(PendingHandler {
            reports_unobserved: true,
            ..Default::default()
        });
        self.unobserved = Some(Unobserved {
            queue,
            head,
            tail,
            tag,
        });
    }

    /// Records that the cell's outcome has a reader.
    pub(crate) fn observe_cell(&mut self, cell: SlotId) -> Result<()> {
        if !self.facts.tracks_rejections || !self.mode.outlined {
            return Ok(());
        }
        let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
        self.store_frame_slot(&mut HashMap::default(), cell, OBSERVED_CELL, truth)
    }

    /// `track_rejection` for a cell that is rejected only where `rejected` holds.
    pub(crate) fn track_rejection_if(&mut self, rejected: SlotId, cell: SlotId) -> Result<()> {
        if !self.facts.tracks_rejections || !self.mode.outlined {
            return Ok(());
        }
        let skip = self.label();
        self.push(rejected);
        self.buffer.code.push(Instruction::JumpIfFalse(skip));
        self.track_rejection(cell)?;
        self.mark(&skip);
        Ok(())
    }

    /// Lists a cell that has just been rejected, unless it already has a reader.
    pub(crate) fn track_rejection(&mut self, cell: SlotId) -> Result<()> {
        if !self.facts.tracks_rejections || !self.mode.outlined {
            return Ok(());
        }
        if self.unobserved.is_none() {
            self.prepare_async_jobs();
        }
        let list = self.unobserved.context("rejections are tracked")?;
        let queue = list.queue;
        let atomic_start = self.label();
        self.mark(&atomic_start);
        let mut indices = HashMap::default();
        let boxed = self.boxed_slot();
        let observed = self.object_slot();
        self.load_frame_slot(&mut indices, cell, boxed, OBSERVED_CELL, observed)?;
        let end = self.label();
        let unread = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[observed, queue.empty],
            unread,
        );
        self.push(unread);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let none = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[list.head, queue.empty],
            none,
        );
        let start = self.label();
        self.push(none);
        self.buffer.code.push(Instruction::JumpIfFalse(start));
        // The first listed cell queues the job that reports the list.
        self.copy(cell, list.head);
        self.copy(cell, list.tail);
        let interrupted = self.object_slot();
        self.copy(queue.node, interrupted);
        let size = self.int32_literal(2).0;
        self.new_job_node(queue, size, queue.node);
        let tag = self.int32_literal(list.tag).0;
        self.store_frame_slot(&mut indices, queue.node, NODE_TAG, tag)?;
        let first = self.label();
        let done = self.label();
        self.enqueue_async_job(queue, first, done)?;
        self.copy(interrupted, queue.node);
        self.copy(queue.empty, interrupted);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&start);
        self.store_frame_slot(&mut indices, list.tail, UNOBSERVED_CELL, cell)?;
        self.copy(cell, list.tail);
        self.mark(&end);
        let atomic_end = self.label();
        self.mark(&atomic_end);
        self.call.atomic_regions.push((atomic_start, atomic_end));
        Ok(())
    }

    /// The job at the head of the queue reports the listed cells that are still unobserved, after
    /// moving behind any queued job that is not another report.
    pub(super) fn emit_unobserved_report(
        &mut self,
        jobs: &AsyncJobs,
        boxed: SlotId,
        end: LabelId,
    ) -> Result<()> {
        let queue = jobs.queue;
        let list = self.unobserved.expect("rejections are tracked");
        let mut indices = HashMap::default();
        // Why not "last in the queue": behaviours that share a queue each have such a job, and two
        // would stay behind each other for ever. Every other node is longer than this one.
        let next = self.object_slot();
        self.load_frame_slot(&mut indices, queue.head, boxed, NODE_NEXT, next)?;
        let own = self.int32_temporary().0;
        self.abi_extern(KnownExtern::ObjectLength.signature(), &[queue.head], own);
        let report = self.label();
        let defer = self.label();
        let scan = self.label();
        let more = self.label();
        self.mark(&scan);
        let last = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[next, queue.empty],
            last,
        );
        self.push(last);
        self.buffer.code.push(Instruction::JumpIfFalse(more));
        self.buffer.code.push(Instruction::Jump(report));
        self.mark(&more);
        let length = self.int32_temporary().0;
        self.abi_extern(KnownExtern::ObjectLength.signature(), &[next], length);
        let alike = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(KnownExtern::IntEq.signature(), &[length, own], alike);
        self.push(alike);
        self.buffer.code.push(Instruction::JumpIfFalse(defer));
        self.load_frame_slot(&mut indices, next, boxed, NODE_NEXT, next)?;
        self.buffer.code.push(Instruction::Jump(scan));
        self.mark(&defer);
        let has_next = self.label();
        let done = self.label();
        continuation_queue::defer_current(&mut self.buffer.code, queue, jobs.again, has_next, done);
        self.mark(&report);
        let cell = self.object_slot();
        self.copy(list.head, cell);
        self.copy(queue.empty, list.head);
        self.copy(queue.empty, list.tail);
        let top = self.label();
        let body = self.label();
        self.mark(&top);
        let finished = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell, queue.empty],
            finished,
        );
        self.push(finished);
        self.buffer.code.push(Instruction::JumpIfFalse(body));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&body);
        let observed = self.object_slot();
        self.load_frame_slot(&mut indices, cell, boxed, OBSERVED_CELL, observed)?;
        let unread = self.temporary(ScalarKind::Boolean).slot;
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[observed, queue.empty],
            unread,
        );
        let advance = self.label();
        self.push(unread);
        self.buffer.code.push(Instruction::JumpIfFalse(advance));
        let packet = self.object_slot();
        self.load_frame_slot(&mut indices, cell, boxed, PACKET_CELL, packet)?;
        self.report_unhandled_rejection(packet)?;
        self.copy(queue.empty, packet);
        self.mark(&advance);
        self.load_frame_slot(&mut indices, cell, boxed, UNOBSERVED_CELL, next)?;
        self.store_frame_slot(&mut indices, cell, UNOBSERVED_CELL, queue.empty)?;
        self.copy(next, cell);
        self.buffer.code.push(Instruction::Jump(top));
        Ok(())
    }
}
