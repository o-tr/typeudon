use super::*;
use crate::facts::cells::constant_cells;
use typeudon_externs::Ty;

/// Redirects every use of a never-written constant cell to the first cell with the same type
/// and value, and returns the cells that no instruction refers to any more.
pub fn merge_constants(
    code: &mut [Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    relocations: &[LabelAddress],
    extern_inputs: &HashMap<String, usize>,
) -> HashSet<SlotId> {
    let constants = constant_cells(code, heap, exported, extern_inputs, relocations);
    let mut canonical = HashMap::<(&SlotType, Option<&str>), SlotId>::default();
    let mut redirect = HashMap::<SlotId, SlotId>::default();
    for (index, slot) in heap.iter().enumerate() {
        let id = SlotId(index);
        let value = slot.initializer.as_deref();
        if !interchangeable(&slot.ty, value) || !constants[index] || slot.kind != SlotKind::Internal
        {
            continue;
        }
        match canonical.entry((&slot.ty, value)) {
            std::collections::hash_map::Entry::Occupied(first) => {
                redirect.insert(id, *first.get());
            }
            std::collections::hash_map::Entry::Vacant(first) => {
                first.insert(id);
            }
        }
    }
    for instruction in code.iter_mut() {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction
            && let Some(first) = redirect.get(slot)
        {
            *slot = *first;
        }
    }
    redirect.into_keys().collect()
}

/// Whether two read-only cells of `ty` that start with `value` cannot be told apart. Numbers,
/// booleans and strings are immutable and compared by value, and every null is the same. Why not an
/// array or an object with a value: it has an identity, and an extern that only reads the cell may
/// change what it refers to.
fn interchangeable(ty: &SlotType, value: Option<&str>) -> bool {
    match ty {
        SlotType::Known(Ty::String) => true,
        SlotType::Known(Ty::Object | Ty::Array(_)) => value.is_none(),
        _ => ty.is_arithmetic() && value.is_some(),
    }
}
