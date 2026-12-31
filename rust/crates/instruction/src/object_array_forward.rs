//! Reads an element of a `SystemObjectArray` from the cell that was just stored into it.
//!
//! Objects, array descriptors and completion records are cell arrays, and a field is often read
//! back right after it was written. On a straight run the `__Get__` then returns what the `__Set__`
//! stored, so it becomes a copy of that cell.
//!
//! Two array cells may hold one array, so a store at an index ends what is known of that index in
//! every array, unless the array was built in the same run: such an array is held by its cell
//! alone until the cell is copied, passed to an extern, or stored into another array, and no other
//! store reaches it. An extern that may write object arrays ends what is known of the others.
//! Why only an index that is a constant cell nothing writes: that is the only index two
//! instructions can be known to share. Why equal heap types: a copy does not convert, and an extern
//! returns an `Object` that the typed cell receives.
use super::facts::cells::int_literal;
use super::facts::effect;
use super::facts::{Parts, Unit};
use super::object_sites::{ArrayWrite, Sites, array_write, store_may_change};
use super::*;
use crate::flow::accesses;
use crate::flow::outside_labels;
use typeudon_externs::KnownExtern;

/// Returns how many reads became copies.
pub fn forward(unit: &mut Unit) -> usize {
    let constants = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        relocations,
        entries,
        ..
    } = unit.edit();
    let mut run = Run::new(code, heap, exported, extern_inputs);
    let mut entered = outside_labels(relocations, entries);
    for instruction in code.iter() {
        if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = instruction {
            entered.insert(*label);
        }
    }
    let index_of = |slot: SlotId| -> Option<i32> {
        if heap[slot.0].ty != SlotType::INT32 {
            return None;
        }
        int_literal(heap, &constants, slot)
    };
    // Each read to rewrite: (index of its extern, the cell that was stored).
    let mut rewrites = Vec::<(usize, SlotId)>::new();
    let mut seen = 0;
    for access in accesses(code, 0..code.len(), extern_inputs) {
        let between = &code[seen..access.start];
        if between.iter().any(|instruction| match instruction {
            Instruction::Label(label) => entered.contains(label),
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => true,
        }) {
            run.clear();
        }
        seen = access.end + 1;
        let index = access.end;
        let operands: Vec<SlotId> = access.cells().collect();
        match &code[index] {
            Instruction::Copy => access.writes().for_each(|to| run.write(to)),
            Instruction::Extern(signature, _) => {
                if signature == KnownExtern::ObjectGet.signature() {
                    if let [array, at, output] = operands[..] {
                        if let Some(at) = index_of(at)
                            && let Some(value) = run.stored.get(&(array, at)).copied()
                            && heap[value.0].ty == heap[output.0].ty
                            && value != output
                        {
                            rewrites.push((index, value));
                        }
                        run.write(output);
                    }
                    continue;
                }
                let pushed = &operands[..];
                match array_write(signature, pushed, |slot| heap[slot.0].ty.is_plain()) {
                    ArrayWrite::Nothing => access.writes().for_each(|to| run.write(to)),
                    ArrayWrite::Element { array, index: at } => {
                        let at = index_of(at);
                        run.forget_stored(array, at);
                        if let (Some(at), Some(value)) = (at, pushed.last()) {
                            run.stored.insert((array, at), *value);
                        }
                    }
                    ArrayWrite::Anything => {
                        run.forget_reached();
                        access.writes().for_each(|to| run.write(to));
                    }
                }
                if !effect(signature).cannot_run_project_code() && !effect(signature).allocates {
                    run.clear();
                }
            }
            Instruction::JumpIndirect(_) => run.clear(),
            _ => {}
        }
    }
    let count = rewrites.len();
    let mut removed = HashSet::<usize>::default();
    for (at, value) in rewrites {
        // Push array, Push index, Push output, Extern -> Push value, Push output, Copy.
        let Instruction::Push(output) = code[at - 1] else {
            continue;
        };
        code[at - 3] = Instruction::Push(value);
        code[at - 2] = Instruction::Push(output);
        code[at - 1] = Instruction::Copy;
        removed.insert(at);
    }
    let mut position = 0;
    code.retain(|_| {
        position += 1;
        !removed.contains(&(position - 1))
    });
    count
}

/// What the current straight run knows about the elements it stored.
struct Run {
    /// Which cells can hold one array, or `None` where any two may.
    sites: Option<Sites>,
    /// The cell stored at a constant index of an array, and unchanged since.
    stored: HashMap<(SlotId, i32), SlotId>,
}

impl Run {
    fn new(
        code: &[Instruction],
        heap: &[HeapSlot],
        exported: &HashSet<&str>,
        extern_inputs: &HashMap<String, usize>,
    ) -> Self {
        Self {
            sites: Sites::analyze(code, heap, exported, extern_inputs),
            stored: HashMap::default(),
        }
    }

    fn clear(&mut self) {
        self.stored.clear();
    }

    /// Forgets the elements a store into `array` can change, at `index` where that is one constant.
    fn forget_stored(&mut self, array: SlotId, index: Option<i32>) {
        let sites = self.sites.as_ref();
        self.stored
            .retain(|(held, at), _| !store_may_change(sites, (array, index), (*held, Some(*at))));
    }

    /// Forgets the elements of the arrays that code not shown them can hold.
    fn forget_reached(&mut self) {
        let sites = self.sites.as_ref();
        self.stored
            .retain(|(held, _), _| sites.is_some_and(|sites| !sites.reached_from_outside(*held)));
    }

    /// The cell holds something else from now on.
    fn write(&mut self, slot: SlotId) {
        self.stored
            .retain(|(held, _), value| *held != slot && *value != slot);
    }
}
