//! Udon instructions for a linked continuation queue. The caller owns the
//! cells and labels, and keeps the current node linked until its job finishes.
use super::{Instruction, LabelId, SlotId};
use typeudon_externs::KnownExtern;

#[derive(Clone, Copy)]
pub struct QueueCells {
    pub shared: Option<SharedQueueCells>,
    pub head: SlotId,
    pub tail: SlotId,
    pub node: SlotId,
    pub active: SlotId,
    /// The delayed-event enable flag and the return label for the module drain.
    pub checkpoint: Option<(SlotId, LabelId)>,
    pub flag: SlotId,
    pub empty: SlotId,
    pub zero: SlotId,
    pub one: SlotId,
    pub two: SlotId,
    pub truth: SlotId,
    pub falsity: SlotId,
    pub owner: SlotId,
    pub event_name: SlotId,
    pub timing: SlotId,
}

/// Optional shared descriptor for a queue whose jobs belong to multiple behaviours.
/// The descriptor contains head, tail, active, and the driver-scheduled flag.
#[derive(Clone, Copy)]
pub struct SharedQueueCells {
    pub descriptor: SlotId,
    pub boxed: SlotId,
}

pub fn refresh(code: &mut Vec<Instruction>, q: QueueCells) {
    let Some(shared) = q.shared else { return };
    for (index, slot) in [(q.zero, q.head), (q.one, q.tail)] {
        external(
            code,
            KnownExtern::ObjectGet.signature(),
            &[shared.descriptor, index, slot],
        );
    }
    external(
        code,
        KnownExtern::ObjectGet.signature(),
        &[shared.descriptor, q.two, shared.boxed],
    );
    external(
        code,
        KnownExtern::ConvertToBoolean.signature(),
        &[shared.boxed, q.active],
    );
}

fn publish(code: &mut Vec<Instruction>, q: QueueCells) {
    if let Some(shared) = q.shared {
        for (index, slot) in [(q.zero, q.head), (q.one, q.tail), (q.two, q.active)] {
            external(
                code,
                KnownExtern::ObjectSet.signature(),
                &[shared.descriptor, index, slot],
            );
        }
    }
}

fn external(code: &mut Vec<Instruction>, signature: &str, arguments: &[SlotId]) {
    code.extend(arguments.iter().copied().map(Instruction::Push));
    code.push(Instruction::Extern(signature.into(), arguments.len()));
}

fn copy(code: &mut Vec<Instruction>, source: SlotId, destination: SlotId) {
    code.extend([
        Instruction::Push(source),
        Instruction::Push(destination),
        Instruction::Copy,
    ]);
}

/// Append a payload and schedule a drain only when the queue was idle.
pub fn enqueue(
    code: &mut Vec<Instruction>,
    q: QueueCells,
    payload: SlotId,
    first: LabelId,
    done: LabelId,
) {
    external(code, KnownExtern::ObjectCtor.signature(), &[q.two, q.node]);
    external(
        code,
        KnownExtern::ObjectSet.signature(),
        &[q.node, q.one, payload],
    );
    enqueue_prepared(code, q, first, done);
}

/// Append a fresh node whose first element is null; reusing a linked node can create cycles.
///
/// An idle queue is drained by a delayed custom event, one frame after the entry returns. Node runs
/// the first continuation at the microtask checkpoint straight after the entry, so other Udon
/// events can run in between here; see "Semantics" in `rust/README.md`.
pub fn enqueue_prepared(code: &mut Vec<Instruction>, q: QueueCells, first: LabelId, done: LabelId) {
    refresh(code, q);
    code.extend([Instruction::Push(q.active), Instruction::JumpIfFalse(first)]);
    external(
        code,
        KnownExtern::ObjectSet.signature(),
        &[q.tail, q.zero, q.node],
    );
    copy(code, q.node, q.tail);
    publish(code, q);
    code.push(Instruction::Jump(done));
    code.push(Instruction::Label(first));
    copy(code, q.node, q.head);
    copy(code, q.node, q.tail);
    copy(code, q.truth, q.active);
    if q.shared.is_none() {
        if let Some((delayed, _)) = q.checkpoint {
            code.extend([Instruction::Push(delayed), Instruction::JumpIfFalse(done)]);
        }
        external(
            code,
            KnownExtern::InterfacesIUdonEventReceiverSendCustomEventDelayedFrames.signature(),
            &[q.owner, q.event_name, q.one, q.timing],
        );
    }
    publish(code, q);
    code.push(Instruction::Label(done));
}

/// Remove the just-executed head and continue at `again` while jobs remain.
pub fn advance(code: &mut Vec<Instruction>, q: QueueCells, again: LabelId) {
    refresh(code, q);
    external(
        code,
        KnownExtern::ObjectGet.signature(),
        &[q.head, q.zero, q.head],
    );
    external(
        code,
        KnownExtern::ReferenceEquals.signature(),
        &[q.head, q.empty, q.flag],
    );
    if let Some(shared) = q.shared {
        external(
            code,
            KnownExtern::ObjectSet.signature(),
            &[shared.descriptor, q.zero, q.head],
        );
    }
    code.extend([Instruction::Push(q.flag), Instruction::JumpIfFalse(again)]);
    copy(code, q.head, q.tail);
    copy(code, q.head, q.node);
    copy(code, q.falsity, q.active);
    publish(code, q);
    if q.shared.is_some() {
        code.push(Instruction::Jump(again));
    }
}

/// Move the current job behind every already queued job before resuming the drain.
pub fn defer_current(
    code: &mut Vec<Instruction>,
    q: QueueCells,
    again: LabelId,
    has_next: LabelId,
    done: LabelId,
) {
    rotate_current(code, q, has_next, done);
    code.push(Instruction::Jump(again));
}

pub fn rotate_current(
    code: &mut Vec<Instruction>,
    q: QueueCells,
    has_next: LabelId,
    done: LabelId,
) {
    refresh(code, q);
    copy(code, q.head, q.node);
    external(
        code,
        KnownExtern::ObjectGet.signature(),
        &[q.node, q.zero, q.head],
    );
    external(
        code,
        KnownExtern::ReferenceEquals.signature(),
        &[q.head, q.empty, q.flag],
    );
    code.extend([
        Instruction::Push(q.flag),
        Instruction::JumpIfFalse(has_next),
    ]);
    copy(code, q.node, q.head);
    code.push(Instruction::Jump(done));
    code.push(Instruction::Label(has_next));
    external(
        code,
        KnownExtern::ObjectSet.signature(),
        &[q.node, q.zero, q.empty],
    );
    external(
        code,
        KnownExtern::ObjectSet.signature(),
        &[q.tail, q.zero, q.node],
    );
    copy(code, q.node, q.tail);
    code.push(Instruction::Label(done));
    publish(code, q);
}
