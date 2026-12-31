use super::*;

/// The cells no instruction refers to and the program does not export.
pub fn unreferenced(
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
) -> HashSet<SlotId> {
    let referenced: HashSet<SlotId> = code
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => Some(*slot),
            _ => None,
        })
        .collect();
    (0..heap.len())
        .map(SlotId)
        .filter(|slot| {
            !referenced.contains(slot) && !exported.contains(heap[slot.0].symbol.as_str())
        })
        .collect()
}

/// Maps pre-compaction slot IDs into the final heap. An empty map is the identity.
#[derive(Default)]
pub struct Compaction(Vec<Option<SlotId>>);

impl Compaction {
    pub fn slot(&self, old: SlotId) -> Option<SlotId> {
        if self.0.is_empty() {
            Some(old)
        } else {
            self.0[old.0]
        }
    }
}

/// Removes the `dead` cells from the heap and numbers the rest again, keeping their order.
/// No instruction refers to a dead cell, and label addresses are already in their cells, so
/// after this a relocation or any other table of slots made before it is stale.
pub fn compact(
    code: &mut [Instruction],
    heap: &mut Vec<HeapSlot>,
    owners: &mut HashSet<SlotId>,
    dead: &HashSet<SlotId>,
) -> Compaction {
    if dead.is_empty() {
        return Compaction::default();
    }
    let mut next = 0;
    let numbers: Vec<Option<SlotId>> = (0..heap.len())
        .map(|index| {
            (!dead.contains(&SlotId(index))).then(|| {
                next += 1;
                SlotId(next - 1)
            })
        })
        .collect();
    for instruction in code {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
            *slot = numbers[slot.0].expect("an instruction refers to a cell that is kept");
        }
    }
    *owners = owners.iter().filter_map(|slot| numbers[slot.0]).collect();
    let mut cells = numbers.iter();
    heap.retain(|_| cells.next().is_some_and(Option::is_some));
    heap.shrink_to_fit();
    Compaction(numbers)
}
