//! Removes arrays that are built and stored into but never read.
//!
//! Once a store has been forwarded to its read (`object_array_forward`), the aggregate that
//! carried it is often left holding values nobody asks for. A cell that is only ever the output of
//! an allocation (a `__ctor__`) or the array of a `__Set__`, and is never read, copied, passed to
//! another extern or stored into an array that is kept, has no observable effect, and neither do
//! its allocation and stores. Cells stored into such an array are examined in turn, so a whole
//! chain disappears together.
//!
//! Why a bound on the length: a very large allocation can fail where the program that skips it
//! does not, and which lengths fail is a property of the host, not something this pass knows.
//! Why a store must follow an allocation on its path: it faults on a cell that holds no array.
//! Why constants are required: an allocation faults on a negative length and a store on an index
//! outside the array. Removing them is only the same program when neither can happen, which holds
//! for a length and an index that are constant cells nothing writes, with the index below every
//! length the cell is allocated with.
use super::facts::effect;
use super::facts::{Parts, Unit};
use super::*;
use crate::facts::cells::int_literal;
use crate::flow::accesses;

/// The largest array whose allocation is removed: it fits in memory on every target.
const MAX_LENGTH: i64 = 1 << 12;

/// Returns how many instructions were removed.
pub fn eliminate(unit: &mut Unit) -> usize {
    let constants = unit.constants();
    let Parts {
        code,
        heap,
        exported,
        relocations,
        extern_inputs,
        ..
    } = unit.edit();
    let constant = |slot: SlotId| -> Option<i64> {
        (heap[slot.0].ty == SlotType::INT32)
            .then(|| int_literal(heap, &constants, slot).map(i64::from))?
    };
    let statements = statements(code, extern_inputs);
    // The operands of every instruction that is not part of a statement, such as a branch test.
    let mut loose = HashSet::<SlotId>::default();
    let mut grouped = HashSet::<usize>::default();
    for statement in &statements {
        grouped.extend(statement.start..=statement.end);
    }
    for (index, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::Push(slot) if !grouped.contains(&index) => {
                loose.insert(*slot);
            }
            Instruction::JumpIndirect(slot) => {
                loose.insert(*slot);
            }
            _ => {}
        }
    }
    loose.extend(relocations.iter().map(|r| r.slot));
    let mut candidates = HashSet::<SlotId>::default();
    // The smallest length a cell is allocated with.
    let mut length = HashMap::<SlotId, i64>::default();
    let mut rejected = loose;
    for statement in &statements {
        let (Kind::Allocation, Some(&array)) = (&statement.kind, statement.operands.last()) else {
            continue;
        };
        candidates.insert(array);
        if let [size, _] = statement.operands[..] {
            match constant(size) {
                Some(size) if (0..=MAX_LENGTH).contains(&size) => {
                    let smallest = length.entry(array).or_insert(size);
                    *smallest = (*smallest).min(size);
                }
                _ => {
                    rejected.insert(array);
                }
            }
        }
    }
    for slot in &candidates {
        if exported.contains(heap[slot.0].symbol.as_str()) {
            rejected.insert(*slot);
        }
    }
    for statement in &statements {
        match (&statement.kind, &statement.operands[..]) {
            // The size of an allocation is only read.
            (Kind::Allocation, _) => {}
            (Kind::Store, [array, at, _]) => {
                let inside = constant(*at)
                    .zip(length.get(array))
                    .is_some_and(|(at, length)| 0 <= at && at < *length);
                if !inside {
                    rejected.insert(*array);
                }
            }
            (_, operands) => rejected.extend(operands.iter().copied()),
        }
    }
    // A store into a cell that holds no array faults, so the store may only go when an
    // allocation of the cell is certain to have run before it: on the straight path since it.
    let mut allocated = HashSet::<SlotId>::default();
    let mut previous_end = None::<usize>;
    for statement in &statements {
        let from = previous_end.map_or(0, |end| end + 1);
        if code[from..statement.start].iter().any(|instruction| {
            !matches!(
                instruction,
                Instruction::Push(_) | Instruction::JumpIfFalse(_)
            )
        }) {
            allocated.clear();
        }
        previous_end = Some(statement.end);
        match (&statement.kind, &statement.operands[..]) {
            (Kind::Allocation, [.., array]) => {
                allocated.insert(*array);
            }
            (Kind::Store, [array, _, _]) if !allocated.contains(array) => {
                rejected.insert(*array);
            }
            _ => {}
        }
    }
    let mut removable: HashSet<SlotId> = candidates.difference(&rejected).copied().collect();
    // A cell stored into an array that stays is read through that array.
    loop {
        let kept: Vec<SlotId> = statements
            .iter()
            .filter_map(
                |statement| match (&statement.kind, &statement.operands[..]) {
                    (Kind::Store, [array, _, value]) if !removable.contains(array) => Some(*value),
                    _ => None,
                },
            )
            .filter(|value| removable.contains(value))
            .collect();
        if kept.is_empty() {
            break;
        }
        for value in kept {
            removable.remove(&value);
        }
    }
    let mut delete = HashSet::<usize>::default();
    for statement in &statements {
        let target = match (&statement.kind, &statement.operands[..]) {
            (Kind::Allocation, [.., array]) | (Kind::Store, [array, _, _]) => *array,
            _ => continue,
        };
        if removable.contains(&target) {
            delete.extend(statement.start..=statement.end);
        }
    }
    let count = delete.len();
    let mut position = 0;
    code.retain(|_| {
        position += 1;
        !delete.contains(&(position - 1))
    });
    count
}

enum Kind {
    /// An array or data container is allocated into the last operand.
    Allocation,
    /// A store into an array: `array, index, value`.
    Store,
    Other,
}

struct Statement {
    start: usize,
    end: usize,
    kind: Kind,
    operands: Vec<SlotId>,
}

/// The `PUSH ... EXTERN` and `PUSH ... COPY` runs of the code.
fn statements(code: &[Instruction], extern_inputs: &HashMap<String, usize>) -> Vec<Statement> {
    accesses(code, 0..code.len(), extern_inputs)
        .filter_map(|access| {
            let kind = match &code[access.end] {
                Instruction::Extern(signature, _) if effect(signature).allocates => {
                    Kind::Allocation
                }
                Instruction::Extern(signature, 3) if effect(signature).array_store => Kind::Store,
                Instruction::Extern(..) | Instruction::Copy => Kind::Other,
                _ => return None,
            };
            Some(Statement {
                start: access.start,
                end: access.end,
                kind,
                operands: access.cells().collect(),
            })
        })
        .collect()
}
