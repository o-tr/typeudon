use super::*;
use crate::facts::cells::constant_cells;
use typeudon_externs::{KnownExtern, SCALAR_TYPES};

/// The cells the pass added whose value the program can always make again: the flag, the array
/// that boxes, the boxes and the return address. A replay of an entry leaves them out, and every
/// entry that still runs the program's code establishes them.
#[derive(Default)]
pub struct Boxes {
    /// Each with the type it holds a box of, for the box cells.
    pub cells: Vec<(SlotId, Option<SlotType>)>,
    /// The one of `cells` that says whether the others are there.
    pub flag: Option<SlotId>,
    pub return_address: Option<SlotId>,
}

/// Makes `ObjectSet` store one box per value-typed constant. A store of a value cell boxes it
/// every time, and so does a store of an Object cell that `COPY` filled, because `COPY` gives the
/// cell the source's type. Only an extern's object result leaves a cell typed Object, so each
/// constant goes into an element and is read back into a cell of its own, once.
///
/// The boxes are made at the exported labels, behind a flag, since any event can be the first one
/// (one sent before `Start` too). Why new labels in front of the entries: a jump inside the
/// program targets the old label and does not test the flag again.
pub fn share(
    code: &mut Vec<Instruction>,
    heap: &mut Vec<HeapSlot>,
    relocations: &mut Vec<LabelAddress>,
    labels: &mut usize,
    extern_inputs: &HashMap<String, usize>,
    serialized: &HashSet<&str>,
    entries: &mut [(LabelId, &str)],
) -> Boxes {
    let constants = constant_cells(code, heap, serialized, extern_inputs, relocations);
    let constant = |slot: SlotId| {
        let cell = &heap[slot.0];
        cell.kind == SlotKind::Internal
            && constants[slot.0]
            && SCALAR_TYPES.contains(&cell.ty.name().as_str())
    };
    // The stores to rewrite: where the value is pushed, and which of `values` it is.
    let mut stores = Vec::new();
    let mut values: Vec<SlotId> = Vec::new();
    let mut known = HashMap::<(SlotType, String), usize>::default();
    for (index, instruction) in code.iter().enumerate() {
        let Instruction::Extern(signature, 3) = instruction else {
            continue;
        };
        if signature.known() != Some(KnownExtern::ObjectSet) {
            continue;
        }
        let Some(Instruction::Push(value)) = index.checked_sub(1).map(|at| &code[at]) else {
            continue;
        };
        let cell = &heap[value.0];
        let Some(initializer) = &cell.initializer else {
            continue;
        };
        if !constant(*value) {
            continue;
        }
        let number = *known
            .entry((cell.ty.clone(), initializer.clone()))
            .or_insert_with(|| {
                values.push(*value);
                values.len() - 1
            });
        stores.push((index - 1, number));
    }
    if stores.is_empty() {
        return Boxes::default();
    }

    let mut added = Vec::new();
    let mut cell = |prefix: &str, ty: SlotType, initializer: Option<&str>| {
        let slot = SlotId(heap.len());
        heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("{prefix}_{}", slot.0),
            ty,
            initializer: initializer.map(Into::into),
        });
        added.push((slot, None));
        slot
    };
    let ready = cell("__boxes_ready", SlotType::BOOLEAN, Some("false"));
    let done = cell("__boxes_done", SlotType::BOOLEAN, Some("true"));
    let holder = cell("__box_holder", SlotType::OBJECT_ARRAY, None);
    let length = cell("__box_length", SlotType::INT32, Some("1"));
    let first = cell("__box_index", SlotType::INT32, Some("0"));
    let boxes: Vec<SlotId> = values
        .iter()
        .map(|_| cell("__boxed_constant", SlotType::OBJECT, None))
        .collect();
    for &(at, number) in &stores {
        code[at] = Instruction::Push(boxes[number]);
    }

    let call = |extern_: KnownExtern, operands: &[SlotId]| {
        operands
            .iter()
            .map(|slot| Instruction::Push(*slot))
            .chain([Instruction::Extern(
                extern_.signature().into(),
                operands.len(),
            )])
            .collect::<Vec<_>>()
    };
    let mut make = call(KnownExtern::ObjectCtor, &[length, holder]);
    for (value, boxed) in values.iter().zip(&boxes) {
        make.extend(call(KnownExtern::ObjectSet, &[holder, first, *value]));
        make.extend(call(KnownExtern::ObjectGet, &[holder, first, *boxed]));
    }
    make.extend([
        Instruction::Push(done),
        Instruction::Push(ready),
        Instruction::Copy,
    ]);

    let mut label = || {
        *labels += 1;
        LabelId(*labels - 1)
    };
    // One guard for each place an export names, in code order, whatever names it has.
    let exported: HashSet<LabelId> = entries.iter().map(|(label, _)| *label).collect();
    let targets: Vec<LabelId> = code
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Label(target) if exported.contains(target) => Some(*target),
            _ => None,
        })
        .collect();
    let guards: HashMap<LabelId, (LabelId, LabelId)> = targets
        .iter()
        .map(|target| (*target, (label(), label())))
        .collect();
    let mut guarded = Vec::with_capacity(code.len() + 3 * targets.len());
    for instruction in code.drain(..) {
        if let Instruction::Label(target) = instruction
            && let Some(&(entry, missing)) = guards.get(&target)
        {
            guarded.extend([
                Instruction::Label(entry),
                Instruction::Push(ready),
                Instruction::JumpIfFalse(missing),
            ]);
        }
        guarded.push(instruction);
    }
    *code = guarded;
    if !matches!(
        code.last(),
        Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return)
    ) {
        code.push(Instruction::Return);
    }

    let mut return_address = None;
    if let [target] = targets[..] {
        code.push(Instruction::Label(guards[&target].1));
        code.append(&mut make);
        code.push(Instruction::Jump(target));
    } else {
        let back = cell("__box_return", SlotType::UINT32, Some("0"));
        return_address = Some(back);
        let shared = label();
        for target in &targets {
            let address = cell("__box_continuation", SlotType::UINT32, Some("0"));
            relocations.push(LabelAddress {
                slot: address,
                label: *target,
            });
            code.extend([
                Instruction::Label(guards[target].1),
                Instruction::Push(address),
                Instruction::Push(back),
                Instruction::Copy,
                Instruction::Jump(shared),
            ]);
        }
        code.push(Instruction::Label(shared));
        code.append(&mut make);
        code.push(Instruction::JumpIndirect(back));
    }
    for (target, _) in entries.iter_mut() {
        if let Some((entry, _)) = guards.get(target) {
            *target = *entry;
        }
    }
    // Why not the continuations: nothing writes them, so their header values stay true.
    added.retain(|(slot, _)| {
        !relocations
            .iter()
            .any(|relocation| relocation.slot == *slot)
    });
    for (slot, holds) in &mut added {
        if let Some(number) = boxes.iter().position(|boxed| boxed == slot) {
            *holds = Some(heap[values[number].0].ty.clone());
        }
    }
    Boxes {
        cells: added,
        flag: Some(ready),
        return_address,
    }
}
