//! A frame slot whose value no activation of a recursion changes need not be saved around a
//! recursive call, whatever reads it afterwards: the argument a function hands on unchanged, such
//! as the array a search works on, is the same in every activation.
//!
//! Such a slot is found on the emitted code, not on the source. The code is cut into bodies at
//! the labels control enters by (functions, shared routines, entries), and what can run between a
//! call of a function and its return is the bodies reachable from its own. Within them a slot keeps
//! its value when every write to it is a copy from a slot of a group that only copies among itself
//! and takes its values from at most one member: either a member nothing in those bodies writes,
//! or the one member read after the entry label before it is rewritten. Every value the group
//! holds and anything reads then descends, copy by copy, from the value that one member had when
//! the recursion was entered from outside.
//!
//! Why a restore is not a write here: it puts back the value the same slot had at its save, which
//! is again a value of the group.
use super::frame_liveness::Routine;
use super::*;
use instruction::BlockEffects;

#[derive(Default)]
struct Body {
    /// Copies between two different slots, as (source, destination).
    copies: Vec<(SlotId, SlotId)>,
    /// Slots written by anything but a copy.
    computed: Vec<SlotId>,
    reaches: Vec<usize>,
    /// Control leaves in a way the bodies do not describe (an exit to the host, a jump through a
    /// cell that is not a return cell, an extern that may run project code), or a write is not
    /// recognised: anything may run or change.
    opaque: bool,
}

fn bodies(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    roots: &HashSet<LabelId>,
    returns: &HashSet<SlotId>,
) -> (Vec<Body>, HashMap<LabelId, usize>) {
    let mut body_of_label = HashMap::<LabelId, usize>::default();
    let mut starts = vec![0];
    for (index, op) in code.iter().enumerate() {
        if let Instruction::Label(label) = op {
            if roots.contains(label) && index > 0 {
                starts.push(index);
            }
            body_of_label.insert(*label, starts.len() - 1);
        }
    }
    starts.push(code.len());
    let mut bodies: Vec<Body> = Vec::with_capacity(starts.len() - 1);
    for (number, range) in starts.windows(2).enumerate() {
        let found = BlockEffects::of(code, range[0]..range[1], extern_inputs);
        // Why an extern that may run project code hides everything: the code it runs is reached
        // through the host, not through a jump, and may call the function again with other
        // arguments.
        let mut body = Body {
            copies: found
                .copies
                .into_iter()
                .filter(|(source, destination)| source != destination)
                .collect(),
            computed: found.computed,
            reaches: Vec::new(),
            opaque: found.runs_project_code || found.unknown_layout,
        };
        for instruction in &code[range[0]..range[1]] {
            match instruction {
                Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                    match body_of_label.get(label) {
                        Some(target) if *target != number => body.reaches.push(*target),
                        Some(_) => {}
                        None => body.opaque = true,
                    }
                }
                Instruction::JumpIndirect(address) => body.opaque |= !returns.contains(address),
                Instruction::Return => body.opaque = true,
                // Why a restore is not a write: it puts back a value the slot already had.
                Instruction::Label(_)
                | Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => {}
            }
        }
        let falls_through = !matches!(
            code[range[0]..range[1]].last(),
            Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return) | None
        );
        if falls_through && range[1] < code.len() {
            body.reaches.push(number + 1);
        }
        bodies.push(body);
    }
    (bodies, body_of_label)
}

fn find(parent: &mut HashMap<SlotId, SlotId>, slot: SlotId) -> SlotId {
    let mut root = slot;
    while let Some(next) = parent.get(&root).copied().filter(|next| *next != root) {
        root = next;
    }
    parent.insert(slot, root);
    root
}

/// For each function of `entry_live` (the saved functions, with their frame slots that are live
/// at the entry label), the frame slots no activation of its recursion changes. A function is left
/// out when what runs during its calls is not known.
pub(super) fn unchanged_slots(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    roots: &HashSet<LabelId>,
    frames: &HashMap<FunctionId, CallFrame>,
    frame_slots: &HashMap<FunctionId, Vec<SlotId>>,
    routines: &[Routine],
    entry_live: &HashMap<FunctionId, HashSet<SlotId>>,
) -> HashMap<FunctionId, HashSet<SlotId>> {
    if entry_live.is_empty() {
        return HashMap::default();
    }
    let returns: HashSet<SlotId> = frames
        .values()
        .map(|frame| frame.return_address)
        .chain(routines.iter().map(|routine| routine.return_address))
        .collect();
    let (bodies, body_of_label) = bodies(code, extern_inputs, roots, &returns);
    let mut unchanged = HashMap::default();
    for (function, live) in entry_live {
        let Some(start) = body_of_label.get(&frames[function].label) else {
            continue;
        };
        let mut seen = vec![false; bodies.len()];
        let mut pending = vec![*start];
        let mut reached = Vec::new();
        while let Some(body) = pending.pop() {
            if !std::mem::replace(&mut seen[body], true) {
                reached.push(body);
                pending.extend(bodies[body].reaches.iter().copied());
            }
        }
        if reached.iter().any(|body| bodies[*body].opaque) {
            continue;
        }
        // The frame slots only copies write, narrowed until every copy into one comes from another.
        let mut group: HashSet<SlotId> = frame_slots[function].iter().copied().collect();
        for body in &reached {
            for slot in &bodies[*body].computed {
                group.remove(slot);
            }
        }
        let copies: Vec<(SlotId, SlotId)> = reached
            .iter()
            .flat_map(|body| bodies[*body].copies.iter().copied())
            .filter(|(_, destination)| group.contains(destination))
            .collect();
        loop {
            let before = group.len();
            for (source, destination) in &copies {
                if !group.contains(source) {
                    group.remove(destination);
                }
            }
            if group.len() == before {
                break;
            }
        }
        let mut parent = HashMap::<SlotId, SlotId>::default();
        let mut copied_into = HashSet::<SlotId>::default();
        for (source, destination) in &copies {
            if group.contains(destination) {
                copied_into.insert(*destination);
                let (a, b) = (find(&mut parent, *source), find(&mut parent, *destination));
                parent.insert(a, b);
            }
        }
        // A member takes its value from outside the group's copies when nothing here writes it,
        // or when it is read after the entry before a copy reaches it.
        let mut origins = HashMap::<SlotId, usize>::default();
        for slot in &group {
            if !copied_into.contains(slot) || live.contains(slot) {
                *origins.entry(find(&mut parent, *slot)).or_default() += 1;
            }
        }
        let kept: HashSet<SlotId> = group
            .iter()
            .copied()
            .filter(|slot| origins.get(&find(&mut parent, *slot)).copied().unwrap_or(0) <= 1)
            .collect();
        unchanged.insert(*function, kept);
    }
    unchanged
}
