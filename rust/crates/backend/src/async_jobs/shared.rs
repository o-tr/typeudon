//! An async domain is one ordered queue, even when its jobs belong to different
//! Udon programs. A driver never invokes itself through the host: it handles
//! its own jobs directly, and asks a remote step to return at the next owner
//! boundary. The descriptor and promise cells are shared references; job tags
//! and frame addresses remain private to the program that created them.
use super::*;
use instruction::continuation_queue::SharedQueueCells;
use typeudon_externs::KnownExtern;

pub(super) const STEP: &str = "__typeudon_async_peer_step";
const SCHEDULED: usize = 3;

#[derive(Clone, Copy)]
pub(super) struct SharedScheduler {
    pub(super) queue: SharedQueueCells,
    default: SlotId,
    stage: SlotId,
    wire_empty: SlotId,
    driver: SlotId,
    pub(super) step: LabelId,
}

impl Emitter<'_> {
    pub(super) fn prepare_shared_scheduler(&mut self) -> Option<SharedScheduler> {
        let descriptor = self
            .storage
            .fields
            .get(&hir::ASYNC_PEER_CONTEXT)?
            .value
            .slot();
        let stage = self.storage.fields[&hir::ASYNC_PEER_STAGE].value.slot();
        let default = self.object_slot();
        let boxed = self.boxed_slot();
        // COPY propagates the source slot type; clear the exported stage with
        // an Object null, not the scheduler's ObjectArray null.
        let wire_empty = self.boxed_slot();
        let driver = self.temporary(ScalarKind::Boolean).slot;
        self.slots
            .stack_scratch
            .extend([descriptor, stage, default, boxed, wire_empty, driver]);
        Some(SharedScheduler {
            queue: SharedQueueCells { descriptor, boxed },
            default,
            stage,
            wire_empty,
            driver,
            step: self.label(),
        })
    }

    pub(crate) fn begin_async_peer_entry(&mut self, async_peer: bool) -> Result<()> {
        let Some(jobs) = self.async_jobs.as_ref() else {
            return Ok(());
        };
        let Some(shared) = jobs.shared else {
            return Ok(());
        };
        let queue = jobs.queue;
        if async_peer {
            self.copy(shared.stage, shared.queue.descriptor);
            self.copy(shared.wire_empty, shared.stage);
        } else {
            let initialized = self.label();
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[shared.default, queue.empty],
                queue.flag,
            );
            self.push(queue.flag);
            self.buffer.code.push(Instruction::JumpIfFalse(initialized));
            let size = self.int32_literal(4).0;
            self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size], shared.default);
            self.store_frame_slot(&mut HashMap::default(), shared.default, 2, queue.falsity)?;
            self.store_frame_slot(
                &mut HashMap::default(),
                shared.default,
                SCHEDULED,
                queue.falsity,
            )?;
            self.mark(&initialized);
            self.copy(shared.default, shared.queue.descriptor);
        }
        continuation_queue::refresh(&mut self.buffer.code, queue);
        Ok(())
    }

    // The caller schedules its own driver before passing the descriptor to a
    // child. A remote enqueue therefore never needs a delayed event on a peer.
    fn schedule_shared_driver(&mut self, queue: QueueCells) -> Result<()> {
        let Some(shared) = queue.shared else {
            return Ok(());
        };
        let mut indices = HashMap::default();
        self.load_frame_slot(
            &mut indices,
            shared.descriptor,
            shared.boxed,
            SCHEDULED,
            queue.flag,
        )?;
        let idle = self.label();
        let done = self.label();
        self.push(queue.flag);
        self.buffer.code.push(Instruction::JumpIfFalse(idle));
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&idle);
        self.store_frame_slot(&mut indices, shared.descriptor, SCHEDULED, queue.truth)?;
        self.abi_void(
            KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedFrames.signature(),
            &[queue.owner, queue.event_name, queue.one, queue.timing],
        );
        self.mark(&done);
        Ok(())
    }

    pub(crate) fn ensure_async_peer_driver(&mut self) -> Result<()> {
        if !self.mode.outlined {
            return Ok(());
        }
        let queue = self
            .async_jobs
            .as_ref()
            .context("async peer scheduler missing")?
            .queue;
        self.schedule_shared_driver(queue)
    }

    pub(super) fn enqueue_async_job(
        &mut self,
        queue: QueueCells,
        first: LabelId,
        done: LabelId,
    ) -> Result<()> {
        self.schedule_shared_driver(queue)?;
        continuation_queue::enqueue_prepared(&mut self.buffer.code, queue, first, done);
        Ok(())
    }

    pub(super) fn new_job_node(&mut self, queue: QueueCells, size: SlotId, output: SlotId) {
        let len = if queue.shared.is_some() {
            let len = self.int32_temporary().0;
            self.abi_extern(KnownExtern::IntAdd.signature(), &[size, queue.one], len);
            len
        } else {
            size
        };
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[len], output);
        if queue.shared.is_some() {
            self.abi_void(
                KnownExtern::ObjectSet.signature(),
                &[output, size, queue.owner],
            );
        }
    }

    pub(super) fn shared_dispatch_entries(&mut self, jobs: &AsyncJobs, shared: SharedScheduler) {
        let setup = self.label();
        self.copy(shared.default, shared.queue.descriptor);
        self.copy(jobs.queue.truth, shared.driver);
        self.buffer.code.push(Instruction::Jump(setup));
        self.mark(&shared.step);
        self.copy(shared.stage, shared.queue.descriptor);
        self.copy(shared.wire_empty, shared.stage);
        self.copy(jobs.queue.falsity, shared.driver);
        self.mark(&setup);
    }

    pub(super) fn shared_dispatch_gate(
        &mut self,
        jobs: &AsyncJobs,
        shared: SharedScheduler,
        exit: LabelId,
    ) -> Result<()> {
        let q = jobs.queue;
        continuation_queue::refresh(&mut self.buffer.code, q);
        let empty = self.label();
        let local = self.label();
        self.push(q.active);
        self.buffer.code.push(Instruction::JumpIfFalse(empty));
        let size = self.int32_temporary().0;
        let index = self.int32_temporary().0;
        let owner = self.heap_cell("async_job_owner", "VRCUdonUdonBehaviour");
        self.abi_extern(KnownExtern::ObjectLength.signature(), &[q.head], size);
        self.abi_extern(KnownExtern::IntSub.signature(), &[size, q.one], index);
        self.abi_extern(KnownExtern::ObjectGet.signature(), &[q.head, index], owner);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[q.owner, owner],
            q.flag,
        );
        let remote = self.label();
        self.push(q.flag);
        self.buffer.code.push(Instruction::JumpIfFalse(remote));
        self.buffer.code.push(Instruction::Jump(local));
        self.mark(&remote);
        let return_to_driver = self.label();
        self.push(shared.driver);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(return_to_driver));
        let stage = self
            .literal(ScalarKind::String, hir::ASYNC_PEER_STAGE_SYMBOL.into())
            .slot;
        let step = self.literal(ScalarKind::String, STEP.into()).slot;
        self.abi_void(
            KnownExtern::InterfacesIUdonEventReceiverSetProgramVariable.signature(),
            &[owner, stage, shared.queue.descriptor],
        );
        self.abi_void(
            KnownExtern::InterfacesIUdonEventReceiverSendCustomEvent.signature(),
            &[owner, step],
        );
        self.buffer.code.push(Instruction::Jump(jobs.again));
        self.mark(&empty);
        self.push(shared.driver);
        self.buffer
            .code
            .push(Instruction::JumpIfFalse(return_to_driver));
        self.store_frame_slot(
            &mut HashMap::default(),
            shared.queue.descriptor,
            SCHEDULED,
            q.falsity,
        )?;
        self.mark(&return_to_driver);
        for slot in [
            q.head,
            q.tail,
            q.node,
            shared.queue.descriptor,
            shared.queue.boxed,
            owner,
        ] {
            self.copy(q.empty, slot);
        }
        self.copy(q.falsity, q.active);
        self.buffer.code.push(Instruction::Jump(exit));
        self.mark(&local);
        Ok(())
    }
}
