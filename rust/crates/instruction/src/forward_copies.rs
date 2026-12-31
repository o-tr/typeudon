//! Lets every read of a copied cell read the copy's source instead, when every read can.
//!
//! Inlined calls, joins and loops pass a value through a chain of cells, `x → a → b → c`, each
//! copied from the last just before it is read. Wherever no write to either cell can have run
//! since a copy into `c` on every path that reaches a read of `c`, `c` holds what `x` holds. When
//! every read of `c` is such a read, those reads read the copy's source instead and the copies
//! into `c` are left unread for the unread-store pass to remove.
//!
//! This is the forward dataflow problem of available copies over the blocks the labels and jumps
//! delimit: a block starts from what every predecessor ends with (a join keeps only the copies all
//! of its predecessors hold, so a loop's back edge is accounted for), a write to either cell of a
//! copy ends it, and an extern that may run project code ends them all. A label that a relocation
//! or an event names can be entered from outside the code, so it starts with nothing. Exported
//! cells are left alone, since the host reads them.
use super::facts::Unit;
use super::facts::{effect, inputs};
use super::flow::Graph;
use super::liveness::SparseLive;
use super::shared_map::SharedMap;
use super::*;
use crate::summaries::callee;
use rayon::prelude::*;

pub fn forward(unit: &mut Unit) {
    // Why not treat a frame operation as an ordinary barrier: it reads and writes the frame's
    // cells without naming them, so a read the scan does not see could need the copied cell.
    if unit.code().iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return;
    }
    // Why the shape is not dropped before the scan: a round that rewrites nothing leaves the
    // graph and its linked calls for the next pass that asks for them.
    let mut graph = Graph::clone(&unit.graph(false));
    graph.link_calls(unit.code(), unit.relocations(), unit.entries());
    let (code, heap, extern_inputs) = (unit.code(), unit.heap(), unit.extern_inputs());
    let calls = graph.call_effects(code, unit.relocations(), extern_inputs);
    let live = Live::new(&graph, &calls.returns, code, extern_inputs);
    let starts = graph.available(code, heap, extern_inputs, &live, &calls);
    // Each read that a copy covers: (index of its push, the cell it can read instead).
    let mut covered = Vec::<(usize, SlotId, SlotId)>::new();
    let mut pinned = HashSet::<SlotId>::default();
    // Why chunks of blocks joined in block order: the rewrite below reads `covered` and `pinned`
    // as facts, and the order of the chunks keeps the list the same at any thread count.
    let chunk = starts
        .len()
        .div_ceil(rayon::current_num_threads() * 4)
        .max(64);
    let scan = |(part, starts): (usize, &[Option<Run>])| {
        let mut covered = Vec::<(usize, SlotId, SlotId)>::new();
        let mut pinned = Vec::<SlotId>::new();
        for (offset, start) in starts.iter().enumerate() {
            // A block no path reaches has no copies to rely on.
            let mut run = start.clone().unwrap_or_default();
            graph.walk(
                part * chunk + offset,
                code,
                &mut run,
                heap,
                extern_inputs,
                &mut |run, slot, at| match run.root(slot) {
                    Some(source) => covered.push((at, slot, source)),
                    None => pinned.push(slot),
                },
            );
        }
        (covered, pinned)
    };
    let parts: Vec<_> = if crate::may_fork() {
        starts.par_chunks(chunk).enumerate().map(scan).collect()
    } else {
        starts.chunks(chunk).enumerate().map(scan).collect()
    };
    for (part_covered, part_pinned) in parts {
        covered.extend(part_covered);
        pinned.extend(part_pinned);
    }
    let exported = unit.exported();
    covered.retain(|(_, slot, _)| {
        !pinned.contains(slot) && !exported.contains(heap[slot.0].symbol.as_str())
    });
    if covered.is_empty() {
        return;
    }
    let code = unit.edit().code;
    for (at, _, source) in covered {
        code[at] = match code[at] {
            Instruction::JumpIndirect(_) => Instruction::JumpIndirect(source),
            _ => Instruction::Push(source),
        };
    }
}

impl Graph {
    /// The copies that hold at the start of each block, or none for a block no path reaches.
    ///
    /// Why the blocks are cut into clusters that are solved in order of the calls: a function
    /// starts with the copies every call into it holds, so the solve needs what the callers end
    /// with and not the other way round. The code is cut after every block that ends in a return
    /// or an indirect jump, since no path falls through that, and the clusters are joined into
    /// units where edges between them form a cycle. The units are solved level by level, each
    /// level on every core, where a unit reads only the ends of the levels before it and its own.
    /// A block that can be entered from outside starts with nothing whatever its predecessors end
    /// with, so an edge into it orders nothing.
    fn available(
        &self,
        code: &[Instruction],
        heap: &[HeapSlot],
        extern_inputs: &HashMap<String, usize>,
        live: &Live,
        calls: &Calls,
    ) -> Vec<Option<Run>> {
        let blocks = self.entered.len();
        let mut cluster_of = vec![0usize; blocks];
        let mut clusters = 0;
        for (block, cluster) in cluster_of.iter_mut().enumerate() {
            *cluster = clusters;
            let end = self.bounds[block + 1];
            if end > self.bounds[block]
                && matches!(
                    code[end - 1],
                    Instruction::JumpIndirect(_) | Instruction::Return
                )
            {
                clusters += 1;
            }
        }
        let clusters = cluster_of.last().map_or(0, |last| last + 1);
        // The edges between clusters, each with the block it enters.
        let mut cross = vec![Vec::<(usize, usize)>::new(); clusters];
        for (from, successors) in self.successors.iter().enumerate() {
            for &to in successors.iter().filter(|to| !self.entered[**to]) {
                if cluster_of[from] != cluster_of[to] {
                    cross[cluster_of[from]].push((cluster_of[to], to));
                }
            }
        }
        for (site, points) in &calls.returns {
            for &point in points.iter().filter(|point| !self.entered[**point]) {
                if cluster_of[*site] != cluster_of[point] {
                    cross[cluster_of[*site]].push((cluster_of[point], point));
                }
            }
        }
        let graph_of = |cross: &[Vec<(usize, usize)>], cut: &[bool]| -> Vec<Vec<usize>> {
            cross
                .iter()
                .map(|edges| {
                    edges
                        .iter()
                        .filter(|(_, block)| !cut[*block])
                        .map(|(cluster, _)| *cluster)
                        .collect()
                })
                .collect()
        };
        let mut cut = vec![false; blocks];
        let mut edges = graph_of(&cross, &cut);
        let (mut unit_of, mut units) = strongly_connected(&edges);
        // Why the entry of a cycle of calls is cut: a unit is solved on one core, so a program
        // whose functions all call one another through recursion would be one unit. A block that
        // a back edge of such a cycle enters starts with nothing instead, which only loses copies.
        let mut size = vec![0usize; units];
        for block in 0..blocks {
            size[unit_of[cluster_of[block]]] += self.bounds[block + 1] - self.bounds[block];
        }
        if size.iter().any(|size| *size > LARGEST_UNIT) {
            let mut state = vec![0u8; clusters];
            for root in 0..clusters {
                if state[root] != 0 || size[unit_of[root]] <= LARGEST_UNIT {
                    continue;
                }
                let mut work = vec![(root, 0usize)];
                state[root] = 1;
                while let Some(top) = work.last_mut() {
                    let (node, at) = (top.0, &mut top.1);
                    if let Some(&(to, block)) = cross[node].get(*at) {
                        *at += 1;
                        if unit_of[to] != unit_of[node] || cut[block] {
                            continue;
                        }
                        match state[to] {
                            0 => {
                                state[to] = 1;
                                work.push((to, 0));
                            }
                            1 => cut[block] = true,
                            _ => {}
                        }
                        continue;
                    }
                    state[node] = 2;
                    work.pop();
                }
            }
            edges = graph_of(&cross, &cut);
            (unit_of, units) = strongly_connected(&edges);
        }
        let mut members = vec![Vec::<usize>::new(); units];
        for block in 0..blocks {
            members[unit_of[cluster_of[block]]].push(block);
        }
        let mut unit_edges = vec![Vec::<usize>::new(); units];
        for (from, targets) in edges.iter().enumerate() {
            for &to in targets {
                if unit_of[from] != unit_of[to] {
                    unit_edges[unit_of[from]].push(unit_of[to]);
                }
            }
        }
        let mut level = vec![0usize; units];
        // Every edge goes to a unit of a lower number, so the levels are found from the last unit down.
        for unit in (0..units).rev() {
            for &to in &unit_edges[unit] {
                level[to] = level[to].max(level[unit] + 1);
            }
        }
        let depth = level.iter().copied().max().map_or(0, |deepest| deepest + 1);
        let mut by_level = vec![Vec::<usize>::new(); depth];
        for (unit, level) in level.iter().enumerate() {
            by_level[*level].push(unit);
        }
        let mut starts: Vec<Option<Run>> = vec![None; blocks];
        let mut ends: Vec<Option<Run>> = vec![None; blocks];
        for units in by_level {
            let solve = |&unit: &usize| {
                self.available_in(
                    &members[unit],
                    code,
                    heap,
                    extern_inputs,
                    (live, calls),
                    (&ends, &cut),
                )
            };
            let solved: Vec<Solved> = if crate::may_fork() {
                units.par_iter().map(solve).collect()
            } else {
                units.iter().map(solve).collect()
            };
            for (unit, (unit_starts, unit_ends)) in units.into_iter().zip(solved) {
                for ((&block, start), end) in members[unit].iter().zip(unit_starts).zip(unit_ends) {
                    starts[block] = start;
                    ends[block] = end;
                }
            }
        }
        starts
    }

    /// The starts and ends of `members`, the blocks of one unit in ascending order, where a
    /// predecessor outside the unit has the end it has in `done`.
    fn available_in(
        &self,
        members: &[usize],
        code: &[Instruction],
        heap: &[HeapSlot],
        extern_inputs: &HashMap<String, usize>,
        (live, calls): (&Live, &Calls),
        (done, cut): (&[Option<Run>], &[bool]),
    ) -> Solved {
        let local = |block: usize| members.binary_search(&block);
        let count = members.len();
        let mut starts: Vec<Option<Run>> = vec![None; count];
        let mut ends: Vec<Option<Run>> = vec![None; count];
        let mut queue: std::collections::VecDeque<usize> = (0..count).collect();
        let mut queued = vec![true; count];
        while let Some(at) = queue.pop_front() {
            queued[at] = false;
            let block = members[at];
            let mut start = None;
            if self.entered[block] || cut[block] {
                start = Some(Run::default());
            } else {
                for predecessor in &self.predecessors[block] {
                    let end = match local(*predecessor) {
                        Ok(inside) => &ends[inside],
                        Err(_) => &done[*predecessor],
                    };
                    if let Some(end) = end {
                        start = Some(match start {
                            Some(start) => start.meet(end),
                            None => end.clone(),
                        });
                    }
                }
                // A return point follows each of its calls, after what the callee does.
                for &(site, callee) in &self.calls[block] {
                    let end = match local(site) {
                        Ok(inside) => &ends[inside],
                        Err(_) => &done[site],
                    };
                    if let Some(end) = end {
                        let mut end = end.clone();
                        calls.effects[&callee].apply(&mut end);
                        start = Some(match start {
                            Some(start) => start.meet(&end),
                            None => end,
                        });
                    }
                }
            }
            // Why meet with the previous start: the transfer of a chain's copy depends on what it
            // copies from, so a smaller input need not give a subset, and only the meet makes the
            // starts shrink until nothing changes.
            let start = match (start, &starts[at]) {
                (Some(start), Some(previous)) => Some(start.meet(previous)),
                (Some(start), None) => Some(start),
                (None, previous) => previous.clone(),
            };
            let Some(start) = start else { continue };
            if starts[at].as_ref() == Some(&start) && ends[at].is_some() {
                continue;
            }
            let mut end = start.clone();
            starts[at] = Some(start);
            self.walk(
                block,
                code,
                &mut end,
                heap,
                extern_inputs,
                &mut |_, _, _| {},
            );
            // Why the copies no later read can use are dropped here: a state that keeps every copy
            // ever made grows with the code, and every block's meet and comparison then costs
            // the whole code.
            let after = live.after(block);
            end.retain_live(|slot| after.contains(slot));
            ends[at] = Some(end);
            for successor in self.successors[block]
                .iter()
                .chain(calls.returns.get(&block).into_iter().flatten())
                .filter(|b| !self.entered[**b])
            {
                if let Ok(successor) = local(*successor)
                    && !queued[successor]
                {
                    queued[successor] = true;
                    queue.push_back(successor);
                }
            }
        }
        (starts, ends)
    }
}

/// The starts and the ends of a unit's blocks.
type Solved = (Vec<Option<Run>>, Vec<Option<Run>>);

/// The most instructions a unit of clusters may have before the cycles in it are cut.
// Why not smaller: a cut loses every copy held across it, and a local is copied out wherever it is
// read, so tests that decide later ones on such a copy stay in the program.
const LARGEST_UNIT: usize = 40_000;

/// The strongly connected components of a graph and their number, numbered so that every edge
/// between two components goes from the higher number to the lower.
fn strongly_connected(edges: &[Vec<usize>]) -> (Vec<usize>, usize) {
    let n = edges.len();
    let (mut index, mut low) = (vec![usize::MAX; n], vec![0usize; n]);
    let (mut on_stack, mut component) = (vec![false; n], vec![usize::MAX; n]);
    let (mut stack, mut next, mut count) = (Vec::<usize>::new(), 0usize, 0usize);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        while let Some(top) = work.last_mut() {
            let node = top.0;
            let at = &mut top.1;
            if *at == 0 {
                index[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if let Some(&to) = edges[node].get(*at) {
                *at += 1;
                if index[to] == usize::MAX {
                    work.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(index[to]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index[node] {
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component[member] = count;
                    if member == node {
                        break;
                    }
                }
                count += 1;
            }
        }
    }
    (component, count)
}

impl Graph {
    /// Runs the block's instructions over `run`, reporting each read with the copies at that point.
    fn walk(
        &self,
        block: usize,
        code: &[Instruction],
        run: &mut Run,
        heap: &[HeapSlot],
        extern_inputs: &HashMap<String, usize>,
        read: &mut dyn FnMut(&Run, SlotId, usize),
    ) {
        let mut operands = Vec::<usize>::new();
        for index in self.bounds[block]..self.bounds[block + 1] {
            let slot_at = |at: usize| match code[at] {
                Instruction::Push(slot) => slot,
                _ => unreachable!("operands are pushes"),
            };
            match &code[index] {
                Instruction::Push(_) => operands.push(index),
                Instruction::Copy => {
                    if let [from, to] = operands[..] {
                        let (from, to) = (slot_at(from), slot_at(to));
                        read(run, from, operands[0]);
                        run.copy(from, to, heap);
                    } else {
                        run.clear();
                    }
                    operands.clear();
                }
                Instruction::Extern(signature, count) => {
                    let reads = inputs(extern_inputs, signature, *count).min(operands.len());
                    for &at in &operands[..reads] {
                        read(run, slot_at(at), at);
                    }
                    for &at in &operands[reads..] {
                        run.write(slot_at(at));
                    }
                    if !effect(signature).cannot_run_project_code() {
                        run.clear();
                    }
                    operands.clear();
                }
                Instruction::JumpIfFalse(_) => {
                    for &at in &operands {
                        read(run, slot_at(at), at);
                    }
                    operands.clear();
                }
                Instruction::JumpIndirect(slot) => {
                    read(run, *slot, index);
                    operands.clear();
                }
                _ => operands.clear(),
            }
        }
    }
}

/// What running a function can do to the copies a caller holds.
struct Effects {
    /// Whether it runs project code, after which no copy is known to hold.
    clears: bool,
    writes: Vec<SlotId>,
}

impl Effects {
    fn apply(&self, run: &mut Run) {
        if self.clears {
            run.clear();
        }
        for slot in &self.writes {
            run.write(*slot);
        }
    }
}

/// The calls of a graph whose return points `link_calls` resolved.
struct Calls {
    /// For each block that calls, the return points it comes back to.
    returns: HashMap<usize, Vec<usize>>,
    /// For each function a call enters, what everything it runs can write.
    effects: HashMap<usize, Effects>,
}

impl Graph {
    fn call_effects(
        &self,
        code: &[Instruction],
        relocations: &[LabelAddress],
        extern_inputs: &HashMap<String, usize>,
    ) -> Calls {
        let addresses: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
        let returns = self.returns();
        let mut per_block = HashMap::default();
        let mut effects = HashMap::<usize, Effects>::default();
        for sites in &self.calls {
            for &(_, entry) in sites {
                if effects.contains_key(&entry) {
                    continue;
                }
                let found = callee(
                    self,
                    &returns,
                    entry,
                    code,
                    extern_inputs,
                    &addresses,
                    &mut per_block,
                );
                let mut total = Effects {
                    clears: found.unknown,
                    writes: Vec::new(),
                };
                for block in &found.blocks {
                    let block = &per_block[block];
                    total.clears |= block.runs_project_code;
                    total.writes.extend(block.writes());
                }
                total.writes.sort_unstable_by_key(|slot| slot.0);
                total.writes.dedup();
                effects.insert(entry, total);
            }
        }
        Calls { returns, effects }
    }
}

/// The cells that hold what another cell holds at one point of the code.
#[derive(Clone, Default)]
struct Run {
    /// Each copied cell with the cell it was last copied from.
    // Why the cell copied from and not the first of the chain: a join keeps the copies both paths
    // hold, and a cell copied from a cell that is itself a copy on one path only still holds what
    // that cell holds on both, so only the direct link survives the join.
    // Why a shared map: the solver keeps a run at the start and the end of every block.
    parent: SharedMap,
    /// The entries of `parent` as `(source, cell)`, so that a write finds the copies of the
    /// written cell without looking at the others.
    copies: SharedMap<(SlotId, SlotId), ()>,
}

// `copies` follows from `parent`.
impl PartialEq for Run {
    fn eq(&self, other: &Run) -> bool {
        self.parent == other.parent
    }
}

/// The copied-to cells that a read can reach from the end of each block before a write to them.
///
/// Only a cell some copy writes can be copied to, so only those are numbered. An edge into a
/// block that can be entered from outside is not followed: that block starts with nothing.
// Why sorted lists per block and not a blocks-by-cells bit matrix: the matrix takes memory in
// proportion to the product of the two counts, while the cells live at a block are few.
struct Live {
    /// The number of each cell a copy writes.
    index: HashMap<SlotId, u32>,
    /// The blocks control reaches from each block as far as liveness follows: the successors and
    /// the return points of a call, without the blocks entered from outside.
    flow: Vec<Vec<usize>>,
    solved: SparseLive,
}

/// The cells live at the end of one block.
struct After<'a> {
    index: &'a HashMap<SlotId, u32>,
    bits: Vec<u32>,
}

impl After<'_> {
    /// Whether a read can reach `slot` before a write to it.
    fn contains(&self, slot: SlotId) -> bool {
        self.index
            .get(&slot)
            .is_some_and(|bit| self.bits.binary_search(bit).is_ok())
    }
}

/// Sorts `set` and removes the repeats.
fn normalize(set: &mut Vec<u32>) {
    set.sort_unstable();
    set.dedup();
}

impl Live {
    fn new(
        graph: &Graph,
        returns: &HashMap<usize, Vec<usize>>,
        code: &[Instruction],
        extern_inputs: &HashMap<String, usize>,
    ) -> Self {
        let blocks = graph.entered.len();
        let mut index = HashMap::<SlotId, u32>::default();
        for window in code.windows(3) {
            if let [
                Instruction::Push(_),
                Instruction::Push(to),
                Instruction::Copy,
            ] = window
            {
                let next = index.len() as u32;
                index.entry(*to).or_insert(next);
            }
        }
        // What each block reads before it writes, and what it writes.
        let mut reads = vec![Vec::<u32>::new(); blocks];
        let mut writes = vec![Vec::<u32>::new(); blocks];
        for block in 0..blocks {
            let (reads, writes) = (&mut reads[block], &mut writes[block]);
            let mut written = HashSet::<u32>::default();
            let mut operands = Vec::<SlotId>::new();
            for instruction in &code[graph.bounds[block]..graph.bounds[block + 1]] {
                let mut read = |slot: SlotId, written: &HashSet<u32>| {
                    if let Some(&bit) = index.get(&slot)
                        && !written.contains(&bit)
                    {
                        reads.push(bit);
                    }
                };
                let write = |slot: SlotId, written: &mut HashSet<u32>| {
                    if let Some(&bit) = index.get(&slot) {
                        written.insert(bit);
                    }
                };
                match instruction {
                    Instruction::Push(slot) => operands.push(*slot),
                    Instruction::Copy => {
                        if let [from, to] = operands[..] {
                            read(from, &written);
                            write(to, &mut written);
                        }
                        operands.clear();
                    }
                    Instruction::Extern(signature, count) => {
                        let inputs = inputs(extern_inputs, signature, *count).min(operands.len());
                        for &slot in &operands[..inputs] {
                            read(slot, &written);
                        }
                        for &slot in &operands[inputs..] {
                            write(slot, &mut written);
                        }
                        operands.clear();
                    }
                    Instruction::JumpIfFalse(_) => {
                        for &slot in &operands {
                            read(slot, &written);
                        }
                        operands.clear();
                    }
                    Instruction::JumpIndirect(slot) => {
                        read(*slot, &written);
                        operands.clear();
                    }
                    _ => operands.clear(),
                }
            }
            normalize(reads);
            writes.extend(written);
            normalize(writes);
        }
        let flow = (0..blocks)
            .map(|block| {
                let points = returns.get(&block).into_iter().flatten();
                graph.successors[block]
                    .iter()
                    .chain(points)
                    .copied()
                    .filter(|successor| !graph.entered[*successor])
                    .collect()
            })
            .collect::<Vec<Vec<usize>>>();
        let solved = SparseLive::solve(&flow, reads, &writes);
        Self {
            index,
            flow,
            solved,
        }
    }

    /// The cells a read can reach from the end of `block` before a write to them.
    fn after(&self, block: usize) -> After<'_> {
        After {
            index: &self.index,
            bits: self.solved.end(&self.flow, block),
        }
    }
}

impl Run {
    fn parent_of(&self, cell: SlotId) -> Option<SlotId> {
        self.parent.get(cell)
    }

    /// The first cell of the chain of copies `slot` ends, when it is a copy.
    fn root(&self, slot: SlotId) -> Option<SlotId> {
        let mut root = self.parent_of(slot)?;
        while let Some(next) = self.parent_of(root) {
            root = next;
        }
        Some(root)
    }

    /// What both hold.
    fn meet(&self, other: &Run) -> Run {
        Run {
            parent: self.parent.intersection(&other.parent),
            copies: self.copies.intersection(&other.copies),
        }
    }

    fn write(&mut self, slot: SlotId) {
        self.remove(slot);
        let mut stale = Vec::new();
        self.copies
            .for_range(&|(source, _)| source.cmp(&slot), &mut |(_, cell), ()| {
                stale.push(cell)
            });
        for cell in stale {
            self.remove(cell);
        }
    }

    /// Ends the copy into `cell`.
    fn remove(&mut self, cell: SlotId) {
        if let Some(source) = self.parent.get(cell) {
            self.parent.remove(cell);
            self.copies.remove((source, cell));
        }
    }

    fn copy(&mut self, from: SlotId, to: SlotId, heap: &[HeapSlot]) {
        self.write(to);
        if from != to && heap[from.0].ty == heap[to.0].ty {
            self.parent.insert(to, from);
            self.copies.insert((from, to), ());
        }
    }

    /// Drops the copies of cells for which `live` is false, except those that a copy of a live cell
    /// is reached through.
    fn retain_live(&mut self, live: impl Fn(SlotId) -> bool) {
        let mut keep = HashSet::<SlotId>::default();
        self.parent.for_each(&mut |cell, _| {
            if !live(cell) {
                return;
            }
            let mut at = cell;
            while let Some(parent) = self.parent.get(at) {
                if !keep.insert(at) {
                    break;
                }
                at = parent;
            }
        });
        let copies = &mut self.copies;
        self.parent.retain(&mut |cell, source| {
            let kept = keep.contains(&cell);
            if !kept {
                copies.remove((source, cell));
            }
            kept
        });
    }

    fn clear(&mut self) {
        *self = Run::default();
    }
}
