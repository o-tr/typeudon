//! Writes into cells that the same writes may still read: passing the arguments of a call, where
//! the callee's frame is also the frame the arguments are read from.
use super::*;
use instruction::access_at;

impl Emitter<'_> {
    /// Emits `count` writes as one parallel move: each one reads a cell of `destinations` as it was
    /// before the first of them.
    ///
    /// Why on the emitted instructions and not on the values: a write reads more than its source
    /// value names (the tag, an Int32 view, whatever a conversion consults), and every such read
    /// is an operand here.
    /// Why `write` may read what it wrote itself: a conversion can go through its own destination.
    pub(super) fn parallel_move(
        &mut self,
        destinations: &HashSet<SlotId>,
        count: usize,
        mut write: impl FnMut(&mut Self, usize) -> Result<()>,
    ) -> Result<()> {
        let start = self.buffer.code.len();
        let mut ends = Vec::with_capacity(count);
        for index in 0..count {
            write(self, index)?;
            ends.push(self.buffer.code.len());
        }
        let mut overwritten = HashSet::default();
        let mut held = Vec::new();
        let mut begin = start;
        for end in ends {
            let mut written = Vec::new();
            for position in begin..end {
                match &self.buffer.code[position] {
                    Instruction::Copy | Instruction::Extern(..) | Instruction::JumpIfFalse(_) => {}
                    Instruction::Label(_) | Instruction::Push(_) | Instruction::Jump(_) => continue,
                    Instruction::JumpIndirect(_)
                    | Instruction::Return
                    | Instruction::SaveFrame(_)
                    | Instruction::RestoreFrame(_) => {
                        bail!("a parallel move leaves the code that makes it")
                    }
                }
                let access = access_at(&self.buffer.code, position, &self.buffer.extern_inputs)
                    .context("missing operands in a parallel move")?;
                let operands = access.start..access.end;
                let slots: Vec<SlotId> = access.cells().collect();
                // The operands the write certainly overwrites: every other one may be read.
                let results = access.kills().count();
                let reads = slots.len() - results;
                written.extend_from_slice(&slots[reads..]);
                for (at, slot) in operands.zip(slots).take(reads) {
                    if overwritten.contains(&slot) {
                        let temporary = self.held_cell(&mut held, slot);
                        self.buffer.code[at] = Instruction::Push(temporary);
                    }
                }
            }
            overwritten.extend(
                written
                    .into_iter()
                    .filter(|slot| destinations.contains(slot)),
            );
            begin = end;
        }
        if !held.is_empty() {
            let moves = self.buffer.code.split_off(start);
            for (source, temporary) in held {
                self.copy(source, temporary);
            }
            self.buffer.code.extend(moves);
        }
        Ok(())
    }

    /// The cell that keeps the value of `source` across the move that overwrites it.
    fn held_cell(&mut self, held: &mut Vec<(SlotId, SlotId)>, source: SlotId) -> SlotId {
        if let Some((_, temporary)) = held.iter().find(|(held, _)| *held == source) {
            return *temporary;
        }
        let temporary = SlotId(self.buffer.heap.len());
        let ty = self.buffer.heap[source.0].ty.clone();
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__moved_argument_{}", temporary.0),
            ty,
            initializer: None,
        });
        held.push((source, temporary));
        temporary
    }
}
