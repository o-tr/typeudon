//! Observable host boundary for ECMAScript completions. Native faults are not
//! language throws; the exported packet preserves even non-Error throw values.
use super::*;
use typeudon_externs::{Element, Scalar};
pub(super) const EXPORTS: [&str; 8] = [
    "__typeudon_completion_kind",
    "__typeudon_error_name",
    "__typeudon_error_message",
    "__typeudon_exception_packet",
    "__typeudon_error_message_encoding",
    "__typeudon_error_argument",
    "__typeudon_error_reason",
    "__typeudon_completion_pending",
];
/// The exported completion cells, shared by every entry of the program.
#[derive(Clone, Copy)]
pub(super) struct CompletionSlots {
    kind: SlotId,
    name: SlotId,
    message: SlotId,
    packet: SlotId,
    encoding: SlotId,
    argument: SlotId,
    reason: SlotId,
    pending: SlotId,
}
pub(super) struct Boundary {
    reset: std::ops::Range<usize>,
    label: LabelId,
    slots: CompletionSlots,
}
impl Emitter<'_> {
    pub(super) fn completion_slots(&mut self) -> CompletionSlots {
        let kind = self.int32_temporary().0;
        let name = self.temporary(ScalarKind::String).slot;
        let message = self.temporary(ScalarKind::String).slot;
        let packet = self.object_slot();
        let encoding = self.int32_temporary().0;
        let argument = self.temporary(ScalarKind::Number).slot;
        let reason = self.int32_temporary().0;
        let pending = self.temporary(ScalarKind::Boolean).slot;
        for (slot, name) in [
            kind, name, message, packet, encoding, argument, reason, pending,
        ]
        .into_iter()
        .zip(EXPORTS)
        {
            self.buffer.heap[slot.0].symbol = name.into();
            self.buffer.heap[slot.0].kind = SlotKind::Exported;
        }
        CompletionSlots {
            kind,
            name,
            message,
            packet,
            encoding,
            argument,
            reason,
            pending,
        }
    }
    pub(super) fn begin_entry_completion(&mut self, slots: CompletionSlots) -> Boundary {
        let CompletionSlots {
            kind,
            name,
            message,
            packet,
            encoding,
            argument,
            reason,
            pending,
        } = slots;
        let reset_start = self.buffer.code.len();
        // The host may write `kind` itself through SetProgramVariable, which cannot set the
        // flag, so `kind` is reset unconditionally. Only a handler dirties the other cells, so
        // an entry that follows a normal completion skips their resets with one test of the flag.
        let normal = self.int32_literal(0);
        self.copy(normal.0, kind);
        let clean = self.label();
        self.push(pending);
        self.buffer.code.push(Instruction::JumpIfFalse(clean));
        let idle = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(idle.slot, pending);
        self.copy(normal.0, encoding);
        self.copy(normal.0, reason);
        let zero = self.number_literal(0.0);
        self.copy(zero.slot, argument);
        let empty = self.literal(ScalarKind::String, String::new());
        self.copy(empty.slot, name);
        self.copy(empty.slot, message);
        let null = self.object_slot();
        self.copy(null, packet);
        self.mark(&clean);
        let label = self.label();
        self.control.exception_exit = Some(self.destination(label));
        Boundary {
            reset: reset_start..self.buffer.code.len(),
            label,
            slots,
        }
    }
    /// `elide_reset` is false when other entries share the exported cells: a handler that is
    /// reachable from any entry leaves them dirty for every later run, so no entry may skip
    /// its reset on the strength of its own handler alone.
    pub(super) fn end_entry_completion(
        &mut self,
        boundary: Boundary,
        elide_reset: bool,
        event: Option<&str>,
    ) -> Result<bool> {
        let CompletionSlots {
            kind,
            name,
            message,
            packet,
            encoding,
            argument,
            reason,
            pending,
        } = boundary.slots;
        self.buffer.code.push(Instruction::Return);
        let reachable = (event.is_some() || (elide_reset && self.optimize_number_inputs))
            && referenced(
                &self.buffer.code[boundary.reset.start..],
                &self.buffer.relocations,
                boundary.label,
            );
        if elide_reset && self.optimize_number_inputs && !reachable {
            // Typed TASM initializers already supply the canonical packet.
            // A reachable handler must keep resets for later normal invocations.
            self.buffer.code.drain(boundary.reset);
            return Ok(false);
        }
        self.mark(&boundary.label);
        let thrown = self.int32_literal(1);
        self.copy(thrown.0, kind);
        self.copy(self.control.pending_exception.0, packet);
        let dirty = self.literal(ScalarKind::Boolean, "true".into());
        self.copy(dirty.slot, pending);
        let discriminator = self.temporary(ScalarKind::Boolean);
        self.error_packet_scalar(
            packet,
            0,
            Element::Scalar(Scalar::Boolean),
            discriminator.slot,
        );
        let done = self.label();
        self.push(discriminator.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(done));
        let error = self.error_packet_object(packet, 1);
        let error_name = self.error_member_slot(BuiltinMember::ErrorName, error);
        let error_message = self.error_member_slot(BuiltinMember::ErrorMessage, error);
        self.copy(error_name.slot, name);
        self.copy(error_message.slot, message);
        for (index, kind, destination) in [
            (2, Element::Scalar(Scalar::Int32), encoding),
            (3, Element::Scalar(Scalar::Double), argument),
            (4, Element::Scalar(Scalar::Int32), reason),
        ] {
            self.error_packet_scalar(error, index, kind, destination);
        }
        self.mark(&done);
        // Only a host entry owns the diagnostic. A typed transport entry must
        // leave the same packet for its caller to consume without logging it.
        if let Some(event) = event.filter(|_| reachable) {
            self.report_uncaught(packet, event)?;
        }
        self.buffer.code.push(Instruction::Return);
        Ok(reachable)
    }
}

fn referenced(
    code: &[Instruction],
    relocations: &[instruction::LabelAddress],
    label: LabelId,
) -> bool {
    code.iter().any(|operation| {
        matches!(operation,
        Instruction::Jump(target) | Instruction::JumpIfFalse(target) if *target == label)
    }) || relocations.iter().any(|address| address.label == label)
}
