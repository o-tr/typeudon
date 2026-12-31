use super::*;
use typeudon_externs::Element;
use typeudon_externs::KnownExtern;

impl Emitter<'_> {
    pub(super) fn store_frame_slots(
        &mut self,
        indices: &mut HashMap<usize, SlotId>,
        frame: SlotId,
        offset: usize,
        slots: &[SlotId],
    ) -> Result<()> {
        for (index, slot) in slots.iter().copied().enumerate() {
            self.store_frame_slot(indices, frame, offset + index, slot)?;
        }
        Ok(())
    }

    pub(super) fn load_frame_slots(
        &mut self,
        indices: &mut HashMap<usize, SlotId>,
        frame: SlotId,
        boxed: SlotId,
        offset: usize,
        slots: &[SlotId],
    ) -> Result<()> {
        for (index, slot) in slots.iter().copied().enumerate() {
            self.load_frame_slot(indices, frame, boxed, offset + index, slot)?;
        }
        Ok(())
    }

    /// One constant cell per index: frames of every call site share the same small indices.
    pub(super) fn frame_index(
        &mut self,
        indices: &mut HashMap<usize, SlotId>,
        index: usize,
    ) -> Result<SlotId> {
        if let Some(slot) = indices.get(&index) {
            return Ok(*slot);
        }
        let slot = self
            .int32_literal(
                i32::try_from(index).context("too many items for an Int32 count or index")?,
            )
            .0;
        indices.insert(index, slot);
        Ok(slot)
    }
    pub(super) fn store_frame_slot(
        &mut self,
        indices: &mut HashMap<usize, SlotId>,
        frame: SlotId,
        index: usize,
        value: SlotId,
    ) -> Result<()> {
        let index = self.frame_index(indices, index)?;
        self.push(frame);
        self.push(index);
        self.push(value);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
        Ok(())
    }
    pub(super) fn load_frame_slot(
        &mut self,
        indices: &mut HashMap<usize, SlotId>,
        frame: SlotId,
        boxed: SlotId,
        index: usize,
        value: SlotId,
    ) -> Result<()> {
        let index = self.frame_index(indices, index)?;
        let kind = self.buffer.heap[value.0].ty.converted();
        let Some(kind) = kind else {
            self.abi_extern(KnownExtern::ObjectGet.signature(), &[frame, index], value);
            return Ok(());
        };
        // The result of Get is stored under its own type, not the slot's declared one
        // (checked through public APIs), so a scalar slot is rebuilt by Convert
        // instead.
        self.abi_extern(KnownExtern::ObjectGet.signature(), &[frame, index], boxed);
        self.abi_extern(&ids::unbox(kind.name()), &[boxed], value);
        if kind == Element::String {
            // Convert.ToString(object) turns a null into "", so a saved null is put back.
            let null = self.null_object();
            let is_null = self.temporary(ScalarKind::Boolean).slot;
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[boxed, null],
                is_null,
            );
            let kept = self.label();
            self.push(is_null);
            self.buffer.code.push(Instruction::JumpIfFalse(kept));
            self.copy(null, value);
            self.mark(&kept);
        }
        Ok(())
    }
    pub(super) fn boxed_slot(&mut self) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__boxed_value_{}", slot.0),
            ty: "SystemObject".into(),
            initializer: None,
        });
        slot
    }
}
