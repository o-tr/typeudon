//! A recursive call only has to preserve the caller slots that are read after
//! the call before being rewritten. Calls are modelled as falling through to
//! their continuation, because a callee writes only its own frame, which a
//! recursive callee shares with the caller and restores from the saved set;
//! the one thing a call does define is what the callee returns through.
//! The save itself reads the preserved slots, so a slot rewritten between the
//! save and the call (the return address) stays preserved.
use super::*;
use instruction::liveness::{Live, Prefer, union_words};
use instruction::{access_at, accesses};

type Bits = Vec<u64>;

/// The slots whose liveness is ever asked for, numbered densely. Liveness is a bit-vector
/// analysis, so each slot is independent of the others and dropping every slot nobody asks about
/// leaves the answer for the rest unchanged, while the sets shrink from the whole heap to the
/// written slots of the functions that are saved and restored.
struct Universe {
    index: HashMap<SlotId, usize>,
    words: usize,
}

impl Universe {
    fn new(slots: impl IntoIterator<Item = SlotId>) -> Self {
        let mut index = HashMap::default();
        for slot in slots {
            let next = index.len();
            index.entry(slot).or_insert(next);
        }
        let words = index.len().div_ceil(64);
        Self { index, words }
    }

    fn empty(&self) -> Bits {
        vec![0; self.words]
    }

    fn set(&self, bits: &mut Bits, slot: SlotId) {
        if let Some(&at) = self.index.get(&slot) {
            bits[at / 64] |= 1 << (at % 64);
        }
    }
}

/// The slots written anywhere in `parts`, which are separate bodies of code (the entry code, each
/// outlined routine, the shared initialization), none of which falls through into the next.
pub(super) fn written_slots_across(
    parts: &[&[Instruction]],
    extern_inputs: &HashMap<String, usize>,
) -> Option<HashSet<SlotId>> {
    let mut written = HashSet::default();
    for part in parts {
        written.extend(written_slots(part, extern_inputs)?);
    }
    Some(written)
}

pub(super) fn written_slots(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
) -> Option<HashSet<SlotId>> {
    let (written, described) = may_written_slots(code, extern_inputs);
    described.then_some(written)
}

/// Every slot `code` may write, all operands of a call whose written operands are not described
/// among them, and whether there is no such call.
fn may_written_slots(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
) -> (HashSet<SlotId>, bool) {
    let mut written = HashSet::default();
    let mut described = true;
    for access in accesses(code, 0..code.len(), extern_inputs) {
        described &= access.known;
        written.extend(access.writes());
    }
    (written, described)
}

/// A shared routine reached like a function: the caller copies a continuation address to
/// `return_address`, jumps to `label`, and the routine comes back through that cell.
#[derive(Clone, Copy)]
pub(super) struct Routine {
    pub(super) label: LabelId,
    pub(super) return_address: SlotId,
}

/// What the liveness of the frame slots says about the saves.
#[derive(Default)]
pub(super) struct Preserved {
    /// The slots to preserve at each save and restore, keyed by instruction index.
    pub(super) at: HashMap<usize, Vec<SlotId>>,
    /// For each saved function, its frame slots that are read after its entry label before
    /// being rewritten. A function whose entry label is not in the code is left out.
    pub(super) entry_live: HashMap<FunctionId, HashSet<SlotId>>,
}

/// The slots to preserve at each save and restore, keyed by instruction index.
/// `None` when the code has a control transfer the model does not describe.
pub(super) fn preserved_slots(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    frames: &HashMap<FunctionId, CallFrame>,
    frame_slots: &HashMap<FunctionId, Vec<SlotId>>,
    restore_of: &HashMap<usize, usize>,
    throws: &dyn Fn(FunctionId) -> bool,
    routines: &[Routine],
) -> Option<Preserved> {
    // A cell nothing writes keeps its initial value in every activation.
    let (written, _) = may_written_slots(code, extern_inputs);
    // Only a written slot of a function that is saved and restored is ever kept or dropped, so
    // only those are tracked.
    // Why per function: a recursive function has one save per call site, and filtering its frame
    // again for each of them made the cost the call sites times the frame size.
    let mut written_frame = HashMap::<FunctionId, Vec<SlotId>>::default();
    for save in restore_of.keys() {
        if let Instruction::SaveFrame(function) = &code[*save] {
            written_frame.entry(*function).or_insert_with(|| {
                frame_slots
                    .get(function)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|slot| written.contains(slot))
                    .collect()
            });
        }
    }
    let mut tracked: Vec<SlotId> = written_frame.values().flatten().copied().collect();
    tracked.sort_unstable_by_key(|slot| slot.0);
    let universe = Universe::new(tracked);
    // Looked up once: the rounds below test every slot of a function's frame at every one of its
    // saves, and hashing each slot each time dominated the pass.
    let positions: HashMap<FunctionId, Vec<(SlotId, usize)>> = written_frame
        .iter()
        .map(|(function, slots)| {
            let at = slots
                .iter()
                .map(|slot| (*slot, universe.index[slot]))
                .collect();
            (*function, at)
        })
        .collect();
    // A call writes what the callee returns through (its result, and its thrown flag and packet
    // when it can throw) before the caller reads it. Why assumed for every such slot and then
    // withdrawn, not derived first: in a recursive function the proof that every returning path
    // writes the slot goes through its own calls. The assumption holds for a slot that is not live
    // at the entry of its function (the returns read it, so every path to one writes it), by
    // induction on the calls that return; a slot that fails loses it and the rest is redone.
    let mut returned: HashMap<LabelId, Vec<SlotId>> = frames
        .iter()
        .filter_map(|(function, frame)| {
            let thrown = throws(*function).then_some([frame.thrown, frame.exception_packet.0]);
            let slots: Vec<SlotId> = frame
                .result
                .iter()
                .flat_map(|result| [result.payload, result.tag])
                .flatten()
                .chain(thrown.into_iter().flatten())
                .filter(|slot| universe.index.contains_key(slot))
                .collect();
            (!slots.is_empty()).then_some((frame.label, slots))
        })
        .collect();
    'assumed: loop {
        let mut graph = Graph::new(
            code,
            extern_inputs,
            &universe,
            frames,
            throws,
            routines,
            &returned,
        )?;
        let mut saves = HashMap::<usize, Vec<SlotId>>::default();
        loop {
            let mut next = HashMap::default();
            for (save, restore) in restore_of {
                let Instruction::SaveFrame(function) = &code[*save] else {
                    continue;
                };
                let bits = graph.live_out(*restore);
                let slots: Vec<SlotId> = positions[function]
                    .iter()
                    .filter(|(_, at)| bits[at / 64] >> (at % 64) & 1 == 1)
                    .map(|(slot, _)| *slot)
                    .collect();
                next.insert(*save, slots);
            }
            if next == saves {
                let kept: HashMap<LabelId, Vec<SlotId>> = returned
                    .iter()
                    .map(|(label, slots)| {
                        let bits = graph.labels.get(label).map(|entry| graph.live_in_at(entry));
                        let slots = slots
                            .iter()
                            .copied()
                            .filter(|slot| {
                                let at = universe.index[slot];
                                bits.is_none_or(|bits| bits[at / 64] >> (at % 64) & 1 == 0)
                            })
                            .collect();
                        (*label, slots)
                    })
                    .collect();
                if kept != returned {
                    returned = kept;
                    continue 'assumed;
                }
                let mut preserved = saves;
                for (save, restore) in restore_of {
                    if let Some(slots) = preserved.get(save).cloned() {
                        preserved.insert(*restore, slots);
                    }
                }
                let entry_live = positions
                    .iter()
                    .filter_map(|(function, slots)| {
                        let bits = graph.live_in_at(graph.labels.get(&frames[function].label)?);
                        let live = slots
                            .iter()
                            .filter(|(_, at)| bits[at / 64] >> (at % 64) & 1 == 1)
                            .map(|(slot, _)| *slot)
                            .collect();
                        Some((*function, live))
                    })
                    .collect();
                return Some(Preserved {
                    at: preserved,
                    entry_live,
                });
            }
            for (save, slots) in &next {
                graph.read_at_save(*save, slots);
            }
            graph.solve();
            saves = next;
        }
    }
}

/// What one instruction does to liveness, and where control goes next.
#[derive(Default)]
struct Flow {
    uses: Vec<SlotId>,
    defs: Vec<SlotId>,
    /// The instructions control can reach next.
    next: Vec<usize>,
    /// For a control transfer out of the code, the index into `exits` of what is live where control
    /// goes.
    exit: Option<usize>,
}

/// The liveness at the start of every basic block, kept between the rounds of `preserved_slots`. A
/// round only widens what a save reads: a wider save keeps more slots live after its restore, which
/// only keeps more slots in the save, so the sets grow from round to round. The solution of the
/// previous round therefore lies below the next one and the worklist resumes from it at the saves
/// that changed, instead of rebuilding the graph and solving every block again from empty sets.
///
/// Why blocks and not instructions: a bit set per instruction made the memory grow with the
/// instruction count times the tracked slots, and most instructions only pass liveness on. A save
/// is a block of its own, because what it reads changes between rounds, and a restore ends its
/// block, because its `live_out` is what the rounds ask for.
struct Graph<'a> {
    code: &'a [Instruction],
    extern_inputs: &'a HashMap<String, usize>,
    universe: &'a Universe,
    labels: HashMap<LabelId, usize>,
    entries: HashSet<LabelId>,
    /// The slots a call of the function at each of these entries writes before it returns.
    returned: &'a HashMap<LabelId, Vec<SlotId>>,
    interfaces: HashMap<SlotId, usize>,
    exits: Vec<Bits>,
    /// The tracked slots each instruction reads and writes: `slots[start[i]..mid[i]]` are the
    /// reads and `slots[mid[i]..start[i + 1]]` the writes.
    slots: Vec<SlotId>,
    start: Vec<u32>,
    mid: Vec<u32>,
    /// What a save reads in the current round, in place of the empty set it starts with.
    save_reads: HashMap<usize, Vec<SlotId>>,
    /// The first instruction of each block, and one past the last instruction of the code.
    block_start: Vec<usize>,
    block_of: Vec<u32>,
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    exit: Vec<Option<usize>>,
    /// Per block, the tracked slots read before written and the slots written, `words` words a
    /// block, with what is live where control leaves the code folded into the reads.
    reads: Vec<u64>,
    kill: Vec<u64>,
    /// The solution, which each round resumes from.
    solved: Option<Live>,
    /// The blocks whose rows changed since the last solve.
    changed: Vec<usize>,
}

impl<'a> Graph<'a> {
    fn new(
        code: &'a [Instruction],
        extern_inputs: &'a HashMap<String, usize>,
        universe: &'a Universe,
        frames: &HashMap<FunctionId, CallFrame>,
        throws: &dyn Fn(FunctionId) -> bool,
        routines: &[Routine],
        returned: &'a HashMap<LabelId, Vec<SlotId>>,
    ) -> Option<Self> {
        let labels: HashMap<LabelId, usize> = code
            .iter()
            .enumerate()
            .filter_map(|(index, op)| match op {
                Instruction::Label(label) => Some((*label, index)),
                _ => None,
            })
            .collect();
        let mut entries: HashSet<LabelId> = frames.values().map(|frame| frame.label).collect();
        entries.extend(routines.iter().map(|routine| routine.label));
        let everything = 0;
        let mut exits = vec![vec![u64::MAX; universe.words]];
        let mut interfaces = HashMap::<SlotId, usize>::default();
        for (function, frame) in frames {
            let mut bits = universe.empty();
            let thrown = throws(*function).then_some([frame.thrown, frame.exception_packet.0]);
            for slot in [Some(frame.return_address)]
                .into_iter()
                .chain(thrown.into_iter().flatten().map(Some))
                .chain(
                    frame
                        .result
                        .iter()
                        .flat_map(|result| [result.payload, result.tag]),
                )
                .flatten()
            {
                universe.set(&mut bits, slot);
            }
            interfaces.insert(frame.return_address, exits.len());
            exits.push(bits);
        }
        for routine in routines {
            // Why nothing is live where a routine returns, not every slot as for an unknown
            // transfer: its call falls through to the continuation like a function call, which
            // carries what the caller reads afterwards, and the routine itself calls no function,
            // so no restore whose liveness is asked for lies inside it.
            interfaces.insert(routine.return_address, exits.len());
            exits.push(universe.empty());
        }
        let length = code.len();
        let mut graph = Self {
            code,
            extern_inputs,
            universe,
            labels,
            entries,
            returned,
            interfaces,
            exits,
            slots: Vec::new(),
            start: Vec::with_capacity(length + 1),
            mid: Vec::with_capacity(length),
            save_reads: HashMap::default(),
            block_start: Vec::new(),
            block_of: vec![0; length],
            successors: Vec::new(),
            predecessors: Vec::new(),
            exit: Vec::new(),
            reads: Vec::new(),
            kill: Vec::new(),
            solved: None,
            changed: Vec::new(),
        };
        let everything_exit = everything;
        let mut flow = Flow::default();
        let mut leader = vec![false; length + 1];
        leader[0] = true;
        let mut flows_exit = vec![None; length];
        for index in 0..length {
            graph.flow(index, everything_exit, &mut flow)?;
            graph.start.push(graph.slots.len() as u32);
            graph
                .slots
                .extend(flow.uses.iter().filter(|s| universe.index.contains_key(s)));
            graph.mid.push(graph.slots.len() as u32);
            graph
                .slots
                .extend(flow.defs.iter().filter(|s| universe.index.contains_key(s)));
            let falls_through = flow.next.as_slice() == [index + 1];
            if matches!(code[index], Instruction::Label(_)) {
                leader[index] = true;
            }
            if matches!(
                code[index],
                Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
            ) || !falls_through
            {
                leader[index + 1] = true;
            }
            if matches!(code[index], Instruction::SaveFrame(_)) {
                leader[index] = true;
            }
            flows_exit[index] = flow.exit;
        }
        graph.start.push(graph.slots.len() as u32);
        graph.block_start = (0..length).filter(|index| leader[*index]).collect();
        graph.block_start.push(length);
        let blocks = graph.block_start.len() - 1;
        for block in 0..blocks {
            for index in graph.block_start[block]..graph.block_start[block + 1] {
                graph.block_of[index] = block as u32;
            }
        }
        graph.successors = vec![Vec::new(); blocks];
        graph.predecessors = vec![Vec::new(); blocks];
        graph.exit = vec![None; blocks];
        for block in 0..blocks {
            let last = graph.block_start[block + 1] - 1;
            graph.exit[block] = flows_exit[last];
            graph.flow(last, everything_exit, &mut flow)?;
            for &target in &flow.next {
                let target = graph.block_of[target];
                graph.successors[block].push(target as usize);
                graph.predecessors[target as usize].push(block);
            }
        }
        graph.reads = vec![0; blocks * universe.words];
        graph.kill = vec![0; blocks * universe.words];
        for block in 0..blocks {
            graph.rows(block);
        }
        graph.changed = (0..blocks).collect();
        graph.solve();
        Some(graph)
    }

    /// Describes the instruction at `index` in `flow`, whose buffers the previous call left filled
    /// and this one reuses: a program has hundreds of thousands of instructions and a vector for
    /// each of the three lists was the largest cost of building the graph.
    fn flow(&self, index: usize, everything: usize, flow: &mut Flow) -> Option<()> {
        let code = self.code;
        let length = code.len();
        let Flow {
            uses,
            defs,
            next,
            exit,
        } = flow;
        uses.clear();
        defs.clear();
        next.clear();
        *exit = None;
        next.extend((index + 1 < length).then_some(index + 1));
        match &code[index] {
            Instruction::Copy | Instruction::Extern(..) => {
                // Why nothing is defined by a call whose written operands are not described: it
                // may write any of them, or none, so none of them stops being live.
                let access = access_at(code, index, self.extern_inputs)?;
                uses.extend(access.reads());
                defs.extend(access.kills());
            }
            Instruction::JumpIfFalse(label) => {
                uses.extend(access_at(code, index, self.extern_inputs)?.reads());
                next.push(*self.labels.get(label)?);
            }
            Instruction::Jump(label) => {
                let target = *self.labels.get(label)?;
                if !self.entries.contains(label) {
                    next.clear();
                }
                next.push(target);
                defs.extend(self.returned.get(label).into_iter().flatten());
            }
            Instruction::JumpIndirect(address) => {
                uses.push(*address);
                next.clear();
                *exit = Some(self.interfaces.get(address).copied().unwrap_or(everything));
            }
            Instruction::Return => {
                next.clear();
                *exit = Some(everything);
            }
            Instruction::SaveFrame(_)
            | Instruction::Label(_)
            | Instruction::Push(_)
            | Instruction::RestoreFrame(_) => {}
        }
        Some(())
    }

    /// Makes the save at `save` read `slots`, queuing it when that widens what it reads.
    fn read_at_save(&mut self, save: usize, slots: &[SlotId]) {
        if self.save_reads.get(&save).map(Vec::as_slice).unwrap_or(&[]) != slots {
            self.save_reads.insert(save, slots.to_vec());
            let block = self.block_of[save] as usize;
            self.rows(block);
            self.changed.push(block);
        }
    }

    /// Computes the rows of `block`: walking forward, an instruction reads what it uses that the
    /// block has not written yet, then writes what it defines; a save reads what the round says
    /// in place of its uses. Where control leaves the code, what is live there is read by the
    /// block unless the block wrote it.
    fn rows(&mut self, block: usize) {
        let words = self.universe.words;
        let (mut reads, mut kill) = (self.universe.empty(), self.universe.empty());
        for index in self.block_start[block]..self.block_start[block + 1] {
            let (from, middle, to) = (
                self.start[index] as usize,
                self.mid[index] as usize,
                self.start[index + 1] as usize,
            );
            let uses: &[SlotId] = match self.save_reads.get(&index) {
                Some(reads) => reads,
                None => &self.slots[from..middle],
            };
            for slot in uses {
                if let Some(&at) = self.universe.index.get(slot)
                    && kill[at / 64] >> (at % 64) & 1 == 0
                {
                    reads[at / 64] |= 1 << (at % 64);
                }
            }
            for slot in &self.slots[middle..to] {
                self.universe.set(&mut kill, *slot);
            }
        }
        if let Some(exit) = self.exit[block] {
            for ((read, kill), exit) in reads.iter_mut().zip(&kill).zip(&self.exits[exit]) {
                *read |= exit & !kill;
            }
        }
        self.reads[block * words..][..words].copy_from_slice(&reads);
        self.kill[block * words..][..words].copy_from_slice(&kill);
    }

    /// What is live after the last instruction of `block`.
    fn block_live_out(&self, block: usize) -> Bits {
        let mut bits = match self.exit[block] {
            Some(exit) => self.exits[exit].clone(),
            None => self.universe.empty(),
        };
        let solved = self.solved.as_ref().expect("solved when built");
        for successor in &self.successors[block] {
            union_words(&mut bits, solved.start(*successor));
        }
        bits
    }

    /// What is live before the instruction at `index`, which is the first of its block.
    fn live_in_at(&self, index: &usize) -> &[u64] {
        let block = self.block_of[*index] as usize;
        self.solved
            .as_ref()
            .expect("solved when built")
            .start(block)
    }

    /// What is live after the instruction at `index`, which is the last of its block.
    fn live_out(&self, index: usize) -> Bits {
        self.block_live_out(self.block_of[index] as usize)
    }

    /// Solves from the previous round's solution, queuing the blocks whose rows changed.
    fn solve(&mut self) {
        let words = self.universe.words;
        let changed = std::mem::take(&mut self.changed);
        match &mut self.solved {
            Some(solved) => {
                solved.resume(
                    &self.successors,
                    &self.predecessors,
                    &self.reads,
                    &self.kill,
                    Prefer::Highest,
                    changed,
                );
            }
            None => {
                self.solved = Live::solve(
                    &self.successors,
                    &self.predecessors,
                    words,
                    &self.reads,
                    &self.kill,
                    Prefer::Highest,
                    |_| true,
                );
            }
        }
    }
}
