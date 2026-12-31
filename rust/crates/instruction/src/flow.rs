//! The blocks of an instruction list and the edges between them.
use super::facts::{effect, inputs};
use super::*;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::rc::Rc;

/// The stack part of an instruction, independent of an extern's cell effects.
/// A transfer must leave the operand stack empty. An indirect jump reads a
/// cell directly rather than popping a pushed operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StackEffect {
    Push,
    Consume(usize),
    Transfer(usize),
    Label,
    UnloweredFrame,
}

impl StackEffect {
    pub(crate) fn pushed_operands(self) -> Option<usize> {
        match self {
            Self::Consume(count) | Self::Transfer(count) => Some(count),
            Self::Label => Some(0),
            Self::Push | Self::UnloweredFrame => None,
        }
    }
}

pub(crate) fn stack_effect(instruction: &Instruction) -> StackEffect {
    match instruction {
        Instruction::Push(_) => StackEffect::Push,
        Instruction::Copy => StackEffect::Consume(2),
        Instruction::Extern(_, count) => StackEffect::Consume(*count),
        Instruction::JumpIfFalse(_) => StackEffect::Transfer(1),
        Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return => {
            StackEffect::Transfer(0)
        }
        Instruction::Label(_) => StackEffect::Label,
        Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => StackEffect::UnloweredFrame,
    }
}

/// One operand group: the pushes and the instruction that consumes them.
pub(crate) struct Group {
    /// Index of the first push, and of the consuming instruction.
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) reads: Vec<SlotId>,
    /// The cells the group certainly overwrites.
    pub(crate) kills: Vec<SlotId>,
    /// The cells the group may overwrite.
    pub(crate) writes: Vec<SlotId>,
}

impl Group {
    /// Whether the group calls an extern that can run an event of the project before it returns.
    pub(crate) fn runs_project_code(&self, code: &[Instruction]) -> bool {
        code[self.end]
            .called()
            .is_some_and(|signature| !effect(signature.as_str()).cannot_run_project_code())
    }

    /// A complete, contained extern whose only cell write is its result and
    /// which cannot change referenced storage or fault. A layout recorded by
    /// the emitter must agree with the catalog before the group can move.
    pub(crate) fn movable_extern(
        code: &[Instruction],
        start: usize,
        extern_inputs: &HashMap<String, usize>,
    ) -> Option<(Self, typeudon_externs::Purity)> {
        use crate::facts::{Faults, Reads};
        let mut end = start;
        let mut operands = Vec::new();
        while let Some(Instruction::Push(slot)) = code.get(end) {
            operands.push(*slot);
            end += 1;
        }
        let Instruction::Extern(signature, count) = code.get(end)? else {
            return None;
        };
        let contract = effect(signature.as_str());
        if operands.len() != *count
            || contract.reads != Reads::ResultOnly
            || !contract.leaf
            || contract.reentrant
            || contract.allocates
            || !contract.memory.leaves_state_intact()
            || (contract.faults != Faults::Never && !signature.is_infallible())
        {
            return None;
        }
        let result = operands.pop()?;
        if inputs(extern_inputs, signature.as_str(), *count) != operands.len() {
            return None;
        }
        Some((
            Self {
                start,
                end,
                reads: operands,
                kills: vec![result],
                writes: vec![result],
            },
            contract.memory,
        ))
    }

    /// RAW, WAR and WAW dependencies all prohibit exchanging two groups.
    /// The caller must separately establish their memory and fault effects.
    pub(crate) fn independent_of(&self, other: &Self) -> bool {
        !self
            .writes
            .iter()
            .any(|slot| other.reads.contains(slot) || other.writes.contains(slot))
            && !other.writes.iter().any(|slot| self.reads.contains(slot))
    }
}

/// Which cells one instruction reads and writes: the only reading of its operands.
///
/// The operands of a `COPY`, an `EXTERN` or a conditional jump are the pushes the emitter writes
/// directly ahead of it. A jump through a cell reads that cell and has no push.
#[derive(Clone, Copy)]
pub struct Access<'a> {
    /// The index of the first operand push, or of the instruction without any.
    pub start: usize,
    /// The index of the instruction.
    pub end: usize,
    /// The instructions that name the operands.
    operands: &'a [Instruction],
    /// The leading operands that are only read.
    inputs: usize,
    /// False for an extern whose operand layout is neither recorded nor in the catalog: it may
    /// read and write every operand.
    pub known: bool,
}

impl<'a> Access<'a> {
    pub fn cells(self) -> impl DoubleEndedIterator<Item = SlotId> + ExactSizeIterator + 'a {
        self.operands.iter().map(|operand| match operand {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => *slot,
            Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::Label(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => unreachable!("an operand names a cell"),
        })
    }

    pub fn reads(self) -> impl Iterator<Item = SlotId> + 'a {
        let count = if self.known {
            self.inputs
        } else {
            self.operands.len()
        };
        self.cells().take(count)
    }

    /// The cells the instruction may overwrite.
    pub fn writes(self) -> impl DoubleEndedIterator<Item = SlotId> + 'a {
        self.cells().skip(self.inputs)
    }

    /// The cells the instruction certainly overwrites.
    pub fn kills(self) -> impl Iterator<Item = SlotId> + 'a {
        let count = if self.known { self.operands.len() } else { 0 };
        self.cells().take(count).skip(self.inputs)
    }
}

/// The access of the instruction at `end`, when it has operands.
pub fn access_at<'a>(
    code: &'a [Instruction],
    end: usize,
    extern_inputs: &HashMap<String, usize>,
) -> Option<Access<'a>> {
    let instruction = code.get(end)?;
    let count = stack_effect(instruction).pushed_operands()?;
    let (inputs, known) = match instruction {
        Instruction::Copy | Instruction::JumpIfFalse(_) => (1, true),
        Instruction::Extern(signature, _) => {
            let recorded = extern_inputs.contains_key(signature.as_str());
            (
                inputs(extern_inputs, signature, count),
                effect(signature).writes_known(recorded),
            )
        }
        Instruction::JumpIndirect(_) => {
            return Some(Access {
                start: end,
                end,
                operands: std::slice::from_ref(&code[end]),
                inputs: 1,
                known: true,
            });
        }
        Instruction::Push(_)
        | Instruction::Jump(_)
        | Instruction::Label(_)
        | Instruction::Return
        | Instruction::SaveFrame(_)
        | Instruction::RestoreFrame(_) => return None,
    };
    let start = end.checked_sub(count);
    let operands = start.map(|start| &code[start..end]);
    let operands = operands.filter(|operands| {
        operands
            .iter()
            .all(|operand| matches!(operand, Instruction::Push(_)))
    });
    debug_assert!(
        operands.is_some(),
        "operands are pushed directly ahead of {:?}",
        code[end]
    );
    Some(Access {
        start: start?,
        end,
        operands: operands?,
        inputs,
        known,
    })
}

/// The accesses of the instructions of `range`, in order.
pub fn accesses<'a, 'b>(
    code: &'a [Instruction],
    range: std::ops::Range<usize>,
    extern_inputs: &'b HashMap<String, usize>,
) -> impl Iterator<Item = Access<'a>> + use<'a, 'b> {
    range.filter_map(move |end| access_at(code, end, extern_inputs))
}

/// The cells some instruction of `code` may write, as one flag per heap cell, scanned on every
/// core. A label address stored before the code runs is not an instruction's write.
///
/// Why the parts are cut at labels: an operand group never spans a label.
pub(crate) fn written_flags(
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    cells: usize,
) -> Vec<bool> {
    let scan = |mut written: Vec<bool>, part: &std::ops::Range<usize>| {
        for access in accesses(code, part.clone(), extern_inputs) {
            for slot in access.writes() {
                written[slot.0] = true;
            }
        }
        written
    };
    if crate::may_fork() {
        crate::label_parts(code)
            .par_iter()
            .map(|part| scan(vec![false; cells], part))
            .reduce(
                || vec![false; cells],
                |mut all, part| {
                    for (all, part) in all.iter_mut().zip(part) {
                        *all |= part;
                    }
                    all
                },
            )
    } else {
        crate::label_parts(code)
            .iter()
            .fold(vec![false; cells], scan)
    }
}

/// The cells some instruction writes, or a label address is stored into.
pub(crate) fn written_cells(
    code: &[Instruction],
    relocations: &[LabelAddress],
    extern_inputs: &HashMap<String, usize>,
) -> HashSet<SlotId> {
    let mut written: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
    for access in accesses(code, 0..code.len(), extern_inputs) {
        written.extend(access.writes());
    }
    written
}

pub(crate) fn groups(
    code: &[Instruction],
    range: std::ops::Range<usize>,
    extern_inputs: &HashMap<String, usize>,
) -> Vec<Group> {
    accesses(code, range, extern_inputs)
        .map(|access| Group {
            start: access.start,
            end: access.end,
            reads: access.reads().collect(),
            kills: access.kills().collect(),
            writes: access.writes().collect(),
        })
        .collect()
}

/// The labels control can reach from outside the code: the events', and those whose address is
/// stored in a cell before the code runs.
pub(crate) fn outside_labels(
    relocations: &[LabelAddress],
    entries: &[LabelId],
) -> HashSet<LabelId> {
    relocations
        .iter()
        .map(|relocation| relocation.label)
        .chain(entries.iter().copied())
        .collect()
}

/// Where control goes after `last`, the instruction that ends a block: the place its jump names,
/// then the one that follows. `next` is the following block and `at` finds a label's; a jump
/// through a cell names no place here.
pub(crate) fn follows(
    last: Option<&Instruction>,
    next: Option<usize>,
    at: impl Fn(&LabelId) -> Option<usize>,
) -> [Option<usize>; 2] {
    match last {
        Some(Instruction::Jump(label)) => [at(label), None],
        Some(Instruction::JumpIfFalse(label)) => [at(label), next],
        Some(Instruction::JumpIndirect(_) | Instruction::Return) => [None, None],
        Some(
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Extern(..)
            | Instruction::Label(_)
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_),
        )
        | None => [None, next],
    }
}

/// For each loop header, the blocks that jump back to it and that it dominates.
pub(crate) fn back_edges(
    graph: &Graph,
    dominators: &Dominators,
    blocks: usize,
) -> BTreeMap<usize, Vec<usize>> {
    let mut latches = BTreeMap::<usize, Vec<usize>>::new();
    for (block, successors) in graph.successors.iter().enumerate().take(blocks) {
        for &target in successors {
            if target < blocks && dominators.dominates(target, block) {
                latches.entry(target).or_default().push(block);
            }
        }
    }
    latches
}

/// The blocks that reach one of `latches` without passing `header`, and `header`. Blocks from
/// `limit` on are not followed.
pub(crate) fn loop_body(
    graph: &Graph,
    header: usize,
    latches: &[usize],
    limit: usize,
) -> HashSet<usize> {
    let mut body = HashSet::default();
    body.insert(header);
    let mut stack = latches.to_vec();
    while let Some(block) = stack.pop() {
        if body.insert(block) {
            stack.extend(graph.predecessors[block].iter().filter(|p| **p < limit));
        }
    }
    body
}

#[derive(Clone)]
pub(crate) struct Graph {
    /// The index of each block's first instruction, and one past the last block's end.
    pub(crate) bounds: Vec<usize>,
    pub(crate) successors: Vec<Vec<usize>>,
    pub(crate) predecessors: Vec<Vec<usize>>,
    /// The blocks that can be entered from outside the code: the first, the events' and the
    /// return points.
    pub(crate) entered: Vec<bool>,
    /// For a return point that a call returns to, the calls: the block that makes it and the
    /// block of the function it calls. Empty until `link_calls`.
    pub(crate) calls: Vec<Vec<(usize, usize)>>,
    /// The blocks an event starts at.
    pub(crate) events: Vec<usize>,
    /// The blocks control can leave the code from: the end of an event, an indirect jump and a jump
    /// to a label the code does not hold. What runs next can be any event, which finds in every
    /// cell what was left in it.
    pub(crate) leaves: Vec<usize>,
    /// For a block whose jump targets a label that no block of the code starts, that label. The
    /// jump gets no edge: the code models a call to, or an exit into, code it does not hold.
    pub(crate) external: Vec<Option<LabelId>>,
}

/// Whether any call of `code` has a return point that only that call reaches (`Graph::link_calls`).
/// The passes that follow calls keep facts across exactly those calls, so code in which this is
/// false loses none of them when its functions are optimized apart.
pub fn resolves_calls(
    code: &[Instruction],
    relocations: &[LabelAddress],
    entries: &[LabelId],
) -> bool {
    let mut graph = Graph::new(code, relocations, entries, false);
    graph.link_calls(code, relocations, entries);
    graph.calls.iter().any(|calls| !calls.is_empty())
}

/// The block each label starts, indexed by label number.
// Why a vector and not a map: label numbers are dense and the graph is rebuilt every round.
struct BlockOf(Vec<usize>);

impl BlockOf {
    fn new(code: &[Instruction], starts: &[usize]) -> Self {
        let mut table = Vec::<usize>::new();
        for (block, start) in starts.iter().enumerate() {
            if let Some(Instruction::Label(label)) = code.get(*start) {
                if table.len() <= label.0 {
                    table.resize(label.0 + 1, usize::MAX);
                }
                table[label.0] = block;
            }
        }
        Self(table)
    }

    fn get(&self, label: &LabelId) -> Option<&usize> {
        self.0.get(label.0).filter(|block| **block != usize::MAX)
    }
}

impl Graph {
    /// With `indirect`, an extra empty block follows the last: every indirect jump goes to it and
    /// it goes to every return point, so an analysis that follows control can see a return.
    pub(crate) fn new(
        code: &[Instruction],
        relocations: &[LabelAddress],
        entries: &[LabelId],
        indirect: bool,
    ) -> Self {
        let mut bounds = vec![0];
        for (index, instruction) in code.iter().enumerate() {
            let ends = matches!(
                instruction,
                Instruction::Jump(_)
                    | Instruction::JumpIfFalse(_)
                    | Instruction::JumpIndirect(_)
                    | Instruction::Return
            );
            if matches!(instruction, Instruction::Label(_)) && index > 0 {
                bounds.push(index);
            } else if ends {
                bounds.push(index + 1);
            }
        }
        bounds.push(code.len());
        bounds.dedup();
        if bounds.len() == 1 {
            bounds.push(0);
        }
        let blocks = bounds.len() - 1;
        let block_of = BlockOf::new(code, &bounds[..blocks]);
        let total = blocks + usize::from(indirect);
        let mut entered = vec![false; total];
        entered[0] = true;
        let mut events = vec![0];
        for label in entries {
            if let Some(block) = block_of.get(label) {
                entered[*block] = true;
                events.push(*block);
            }
        }
        let mut returns = Vec::new();
        for relocation in relocations {
            if let Some(block) = block_of.get(&relocation.label) {
                entered[*block] = true;
                returns.push(*block);
            }
        }
        returns.sort_unstable();
        returns.dedup();
        let mut successors = vec![Vec::new(); total];
        let mut predecessors = vec![Vec::new(); total];
        let mut external = vec![None; total];
        let mut edge = |from: usize, to: usize| {
            successors[from].push(to);
            predecessors[to].push(from);
        };
        let mut leaves = Vec::new();
        for block in 0..blocks {
            let last = (bounds[block] < bounds[block + 1]).then(|| &code[bounds[block + 1] - 1]);
            let next = (block + 1 < blocks).then_some(block + 1);
            let mut ends = true;
            for to in follows(last, next, |label| block_of.get(label).copied())
                .into_iter()
                .flatten()
            {
                ends = false;
                edge(block, to);
            }
            match last {
                Some(Instruction::Jump(label) | Instruction::JumpIfFalse(label)) => {
                    if block_of.get(label).is_none() {
                        external[block] = Some(*label);
                        ends = true;
                    }
                }
                Some(Instruction::JumpIndirect(_)) => {
                    ends = true;
                    if indirect {
                        edge(block, blocks);
                    }
                }
                Some(Instruction::Return) => ends = true,
                Some(
                    Instruction::Push(_)
                    | Instruction::Copy
                    | Instruction::Extern(..)
                    | Instruction::Label(_)
                    | Instruction::SaveFrame(_)
                    | Instruction::RestoreFrame(_),
                )
                | None => {}
            }
            if ends {
                leaves.push(block);
            }
        }
        if indirect {
            bounds.push(code.len());
            for block in returns {
                edge(blocks, block);
            }
        }
        Self {
            bounds,
            successors,
            predecessors,
            entered,
            calls: vec![Vec::new(); blocks],
            events,
            leaves,
            external,
        }
    }
}

fn cell_count(code: &[Instruction], relocations: &[LabelAddress]) -> usize {
    code.iter()
        .filter_map(|instruction| match instruction {
            Instruction::Push(slot) | Instruction::JumpIndirect(slot) => Some(slot.0 + 1),
            _ => None,
        })
        .chain(relocations.iter().map(|r| r.slot.0 + 1))
        .max()
        .unwrap_or(0)
}

/// What the cells can hold, found without following control: the return points whose address a
/// cell can hold (`labels`), whether it can hold anything else (`other`), and whether anything
/// other than a copy names it (`touched`).
pub(crate) struct AddressSets {
    pub(crate) labels: HashMap<usize, Rc<[LabelId]>>,
    pub(crate) other: Vec<bool>,
    pub(crate) touched: Vec<bool>,
}

/// The copies between cells, grouped by their source.
struct Copies {
    first: Vec<usize>,
    targets: Vec<usize>,
}

impl Copies {
    fn new(edges: &[(usize, usize)], cells: usize) -> Self {
        let mut first = vec![0usize; cells + 1];
        for (from, _) in edges {
            first[*from + 1] += 1;
        }
        for cell in 0..cells {
            first[cell + 1] += first[cell];
        }
        let mut next = first.clone();
        let mut targets = vec![0usize; edges.len()];
        for (from, to) in edges {
            targets[next[*from]] = *to;
            next[*from] += 1;
        }
        Self { first, targets }
    }

    fn from(&self, cell: usize) -> &[usize] {
        &self.targets[self.first[cell]..self.first[cell + 1]]
    }

    /// The labels each cell can hold once every copy has run any number of times, sorted.
    ///
    /// Why by strongly connected components and not by a worklist over the cells: the return cells
    /// of functions that call one another copy in a cycle, and a worklist sends each growth of a
    /// set of L labels around the whole cycle again. The cells of a component hold the same set,
    /// which is complete once the components that copy into it are, so each copy is read once.
    /// Why one shared set for a component, and for the next one when nothing is added: a chain of
    /// copies would otherwise hold the same labels once per link.
    fn spread(&self, own: HashMap<usize, Vec<LabelId>>) -> HashMap<usize, Rc<[LabelId]>> {
        let components = self.components(own.keys().copied());
        let mut component_of = HashMap::<usize, usize>::default();
        for (index, cells) in components.iter().enumerate() {
            component_of.extend(cells.iter().map(|cell| (*cell, index)));
        }
        let mut incoming = vec![Vec::<Rc<[LabelId]>>::new(); components.len()];
        let mut labels = HashMap::default();
        // A component is listed after every component its cells copy to.
        for (index, cells) in components.iter().enumerate().rev() {
            let mut sets = std::mem::take(&mut incoming[index]);
            sets.extend(
                cells
                    .iter()
                    .filter_map(|cell| own.get(cell))
                    .map(|own| Rc::from(own.as_slice())),
            );
            let set = union(sets);
            let mut targets: Vec<usize> = cells
                .iter()
                .flat_map(|cell| self.from(*cell))
                .map(|to| component_of[to])
                .filter(|to| *to != index)
                .collect();
            targets.sort_unstable();
            targets.dedup();
            for to in targets {
                incoming[to].push(Rc::clone(&set));
            }
            labels.extend(cells.iter().map(|cell| (*cell, Rc::clone(&set))));
        }
        labels
    }

    /// The strongly connected components of the cells reached from `roots`, each after the
    /// components it reaches (Tarjan's algorithm without recursion).
    fn components(&self, roots: impl Iterator<Item = usize>) -> Vec<Vec<usize>> {
        const OPEN: usize = usize::MAX;
        let cells = self.first.len() - 1;
        // The visit order of a cell from 1, 0 before its visit; `low` is `OPEN` once closed.
        let mut order = vec![0usize; cells];
        let mut low = vec![0usize; cells];
        let mut visited = 0;
        let mut stack = Vec::new();
        let mut work = Vec::<(usize, usize)>::new();
        let mut components = Vec::new();
        for root in roots {
            if order[root] != 0 {
                continue;
            }
            work.push((root, 0));
            while let Some((cell, next)) = work.pop() {
                if next == 0 {
                    visited += 1;
                    order[cell] = visited;
                    low[cell] = visited;
                    stack.push(cell);
                } else {
                    // The copy before `next` was followed; its target may have found a way back.
                    let to = self.from(cell)[next - 1];
                    if low[to] != OPEN {
                        low[cell] = low[cell].min(low[to]);
                    }
                }
                let targets = self.from(cell);
                let unvisited = (next..targets.len()).find(|index| {
                    let to = targets[*index];
                    if order[to] == 0 {
                        return true;
                    }
                    if low[to] != OPEN {
                        low[cell] = low[cell].min(order[to]);
                    }
                    false
                });
                if let Some(index) = unvisited {
                    work.push((cell, index + 1));
                    work.push((targets[index], 0));
                    continue;
                }
                if low[cell] == order[cell] {
                    let start = stack.iter().rposition(|held| *held == cell).unwrap_or(0);
                    let members = stack.split_off(start);
                    for member in &members {
                        low[*member] = OPEN;
                    }
                    components.push(members);
                }
            }
        }
        components
    }
}

/// The sorted union of the sets, or one of them where it already holds the others.
fn union(mut sets: Vec<Rc<[LabelId]>>) -> Rc<[LabelId]> {
    let mut seen = HashSet::<*const LabelId>::default();
    sets.retain(|set| seen.insert(set.as_ptr()));
    if sets.len() == 1 && sets[0].is_sorted() {
        return sets.remove(0);
    }
    let mut all: Vec<LabelId> = sets.iter().flat_map(|set| set.iter().copied()).collect();
    all.sort_unstable();
    all.dedup();
    sets.into_iter()
        .find(|set| set.is_sorted() && **set == *all)
        .unwrap_or_else(|| all.into())
}

fn address_sets(
    code: &[Instruction],
    label_of: &HashMap<SlotId, LabelId>,
    cell_count: usize,
) -> AddressSets {
    // The copies as (source, destination), and the cells that anything other than a copy names.
    let mut edges = Vec::<(usize, usize)>::new();
    let mut touched = vec![false; cell_count];
    let mut operands = Vec::<SlotId>::new();
    for instruction in code {
        match instruction {
            Instruction::Push(slot) => {
                operands.push(*slot);
                continue;
            }
            Instruction::Copy if operands.len() == 2 => {
                edges.push((operands[0].0, operands[1].0));
            }
            _ => {
                for slot in &operands {
                    touched[slot.0] = true;
                }
            }
        }
        operands.clear();
    }
    for slot in &operands {
        touched[slot.0] = true;
    }
    // What each cell can hold: the return points whose address it can hold, and whether it
    // can hold anything else.
    let mut labels = HashMap::<usize, Vec<LabelId>>::default();
    for (slot, label) in label_of {
        labels.entry(slot.0).or_default().push(*label);
    }
    let mut destination = vec![false; cell_count];
    let mut member = touched.clone();
    for (from, to) in &edges {
        destination[*to] = true;
        member[*from] = true;
        member[*to] = true;
    }
    for instruction in code {
        if let Instruction::JumpIndirect(cell) = instruction {
            member[cell.0] = true;
        }
    }
    let mut other = vec![false; cell_count];
    for cell in 0..cell_count {
        other[cell] =
            member[cell] && (touched[cell] || !(destination[cell] || labels.contains_key(&cell)));
    }
    let copies = Copies::new(&edges, cell_count);
    // Why the two facts apart: `other` is one bit that each cell takes on once, while the return
    // points a cell holds can be as many as the program's calls.
    let mut pending: Vec<usize> = (0..cell_count).filter(|cell| other[*cell]).collect();
    while let Some(source) = pending.pop() {
        for &to in copies.from(source) {
            if !std::mem::replace(&mut other[to], true) {
                pending.push(to);
            }
        }
    }
    let labels = copies.spread(labels);
    AddressSets {
        labels,
        other,
        touched,
    }
}

impl Graph {
    /// Makes control return to the point after a call, instead of entering it from outside.
    ///
    /// A call copies a return point's address cell into the callee's return cell and jumps to the
    /// callee, which ends with an indirect jump through that cell, possibly after the address was
    /// copied on through further cells. When the address cells are used for nothing else and the
    /// indirect jumps that can use an address are all in the callee (and what it calls), the point
    /// is reached only by that call, so it records the call (`calls`) and is no longer entered from
    /// outside. Why not an edge from each return of the callee: it joins the calls of every
    /// caller, so nothing known at one call survives to its return point; a pass reads what the
    /// callee changes from `summaries::callee` instead.
    pub(crate) fn link_calls(
        &mut self,
        code: &[Instruction],
        relocations: &[LabelAddress],
        entries: &[LabelId],
    ) {
        let blocks = self.entered.len();
        let block_of = BlockOf::new(code, &self.bounds[..blocks]);
        let label_of: HashMap<SlotId, LabelId> =
            relocations.iter().map(|r| (r.slot, r.label)).collect();
        // Why dense per-cell arrays and not maps: a cell number is an index into the heap, and
        // this runs over the whole program once per pass that follows calls.
        let cell_count = cell_count(code, relocations);
        let AddressSets {
            labels,
            other,
            touched,
        } = address_sets(code, &label_of, cell_count);
        let no_labels: Rc<[LabelId]> = Rc::from([]);
        let jumps: Vec<(usize, bool, &[LabelId])> = self
            .bounds
            .windows(2)
            .enumerate()
            .filter_map(|(block, window)| match code[window[0]..window[1]].last() {
                Some(Instruction::JumpIndirect(cell)) => Some((
                    block,
                    other[cell.0],
                    &**labels.get(&cell.0).unwrap_or(&no_labels),
                )),
                _ => None,
            })
            .collect();
        // Why not resolve anything: an indirect jump through a cell that holds something else
        // than addresses can reach any point.
        if jumps.iter().any(|(_, other, _)| *other) {
            return;
        }
        let mut unresolved: HashSet<LabelId> = entries.iter().copied().collect();
        // Why once per set: the cells of a chain of copies share one.
        let mut read = HashSet::<*const LabelId>::default();
        for set in (0..cell_count)
            .filter(|cell| touched[*cell])
            .filter_map(|cell| labels.get(&cell))
        {
            if read.insert(set.as_ptr()) {
                unresolved.extend(set.iter().copied());
            }
        }
        // Each call: the return point whose address the block copies, and the function it jumps to.
        let mut calls = Vec::<(usize, usize, LabelId)>::new();
        let mut placed = HashMap::<LabelId, Vec<usize>>::default();
        for (block, window) in self.bounds.windows(2).enumerate() {
            let range = &code[window[0]..window[1]];
            // Why every direct successor when the block does not end in a plain jump: a call
            // whose callee is entered from several places (a conditional jump, then a fall
            // through to another jump) copies the address in the block that starts the sequence.
            // The facts at the end of that block are what each of those paths starts from, and
            // the callees are everything the paths reach.
            let callees: Vec<usize> = match range.last() {
                Some(Instruction::Jump(label)) => {
                    block_of.get(label).copied().into_iter().collect()
                }
                Some(Instruction::JumpIndirect(_) | Instruction::Return) => Vec::new(),
                _ => self.successors[block].clone(),
            };
            let mut operands = Vec::<SlotId>::new();
            for instruction in range {
                match instruction {
                    Instruction::Push(slot) => operands.push(*slot),
                    Instruction::Copy => {
                        if let [from, to] = operands[..]
                            && let Some(label) = label_of.get(&from)
                        {
                            if callees.is_empty() {
                                // Placement may leave the entire callee in the
                                // block that copies its continuation address.
                                // Unlike an ordinary call, its effects have
                                // already been visited by the graph consumer.
                                if matches!(range.last(), Some(Instruction::JumpIndirect(cell)) if *cell == to)
                                    && labels.get(&to.0).is_some_and(|set| **set == [*label])
                                    && labels.get(&from.0).is_some_and(|set| **set == [*label])
                                    && !other[from.0]
                                {
                                    placed.entry(*label).or_default().push(block);
                                } else {
                                    unresolved.insert(*label);
                                }
                            }
                            for callee in &callees {
                                calls.push((block, *callee, *label));
                            }
                        }
                        operands.clear();
                    }
                    _ => operands.clear(),
                }
            }
        }
        let mut sites = HashMap::<LabelId, Vec<(usize, usize)>>::default();
        for (site, callee, label) in calls {
            sites.entry(label).or_default().push((site, callee));
        }
        for label in label_of.values() {
            if !sites.contains_key(label) && !placed.contains_key(label) {
                unresolved.insert(*label);
            }
        }
        // Why the indirect jumps are grouped by the point they can return to: scanning every jump
        // for every point is points x jumps, and a point is returned to by few of them.
        let mut jumps_to = HashMap::<LabelId, Vec<usize>>::default();
        for (jump, _, values) in &jumps {
            for label in *values {
                jumps_to.entry(*label).or_default().push(*jump);
            }
        }
        // Connect an actual placed return as an ordinary CFG edge only when
        // all its possible indirect entries and address copies agree. This
        // is not a call summary: the instructions are in the predecessor.
        for (label, from) in placed {
            let Some(&target) = block_of.get(&label) else {
                continue;
            };
            let [from] = from.as_slice() else {
                unresolved.insert(label);
                continue;
            };
            if unresolved.contains(&label)
                || sites.contains_key(&label)
                || jumps_to.get(&label).map(Vec::as_slice) != Some(&[*from])
            {
                unresolved.insert(label);
                continue;
            }
            self.successors[*from].push(target);
            self.predecessors[target].push(*from);
            if target != 0 {
                self.entered[target] = false;
            }
        }
        let mut candidates: Vec<(LabelId, usize)> = sites
            .keys()
            .filter(|label| !unresolved.contains(*label))
            .filter_map(|label| block_of.get(label).map(|block| (*label, *block)))
            .collect();
        for (label, block) in &candidates {
            self.calls[*block] = sites[label].clone();
        }
        // Why check where the indirect jumps are: one outside what the point's callees run can
        // come back to the point from another place, with nothing known. Dropping a point can
        // shrink what another point's callees run, so the check repeats.
        // Why reach sets survive a round: dropping a point removes call edges, which only changes
        // the reach of a callee whose reach held a call site of the dropped point.
        // Why bits: every called function keeps one set, each over all the blocks.
        let mut reach = HashMap::<usize, Vec<u64>>::default();
        let words = self.successors.len().div_ceil(64);
        let holds = |set: &[u64], block: usize| set[block / 64] & (1 << (block % 64)) != 0;
        loop {
            let after = self.returns();
            let mut dropped = HashSet::<usize>::default();
            for (label, block) in &candidates {
                let mut contained = true;
                for jump in jumps_to.get(label).into_iter().flatten() {
                    let reaches = sites[label].iter().any(|(_, callee)| {
                        let set = reach.entry(*callee).or_insert_with(|| {
                            let mut set = vec![0u64; words];
                            for block in self.reach_via(&after, *callee) {
                                set[block / 64] |= 1 << (block % 64);
                            }
                            set
                        });
                        holds(set, *jump)
                    });
                    if !reaches {
                        contained = false;
                        break;
                    }
                }
                if !contained {
                    unresolved.insert(*label);
                    self.calls[*block].clear();
                    dropped.insert(*block);
                }
            }
            if dropped.is_empty() {
                break;
            }
            // Why by block and not by label: labels at one block share its `calls` entry, which
            // clearing empties for all of them.
            reach.retain(|_, blocks| {
                !candidates.iter().any(|(label, block)| {
                    dropped.contains(block)
                        && sites[label].iter().any(|(site, _)| holds(blocks, *site))
                })
            });
            candidates.retain(|(label, _)| !unresolved.contains(label));
        }
        for (_, block) in &candidates {
            if *block != 0 {
                self.entered[*block] = false;
            }
        }
    }

    /// Include the continuation of each resolved call in the caller's control flow.
    /// A pass using these edges must account for callee writes separately.
    pub(crate) fn connect_call_sites(&mut self) {
        for (point, calls) in self.calls.iter().enumerate() {
            for &(site, _) in calls {
                self.successors[site].push(point);
                self.predecessors[point].push(site);
            }
        }
    }

    /// Narrows what an indirect jump can reach, in a graph made with `indirect`: a jump through a
    /// cell that holds only return addresses (`address_sets`) goes to the return points of those
    /// addresses, and not to every return point. Why a jump through any other cell keeps the
    /// edge to the last block: it can hold anything and reach any point.
    pub(crate) fn resolve_returns(
        &mut self,
        code: &[Instruction],
        relocations: &[LabelAddress],
        host_visible: impl Fn(SlotId) -> bool,
    ) {
        let sink = self.entered.len() - 1;
        let label_of: HashMap<SlotId, LabelId> =
            relocations.iter().map(|r| (r.slot, r.label)).collect();
        let cells = cell_count(code, relocations);
        let sets = address_sets(code, &label_of, cells);
        let block_of = BlockOf::new(code, &self.bounds[..sink]);
        let mut resolved = vec![false; sink];
        for block in 0..sink {
            let Some(Instruction::JumpIndirect(cell)) =
                code[self.bounds[block]..self.bounds[block + 1]].last()
            else {
                continue;
            };
            // Why a host-visible cell is not resolved: the host can write any address to it.
            if sets.other[cell.0] || host_visible(*cell) {
                continue;
            }
            self.successors[block].retain(|to| *to != sink);
            resolved[block] = true;
            for label in sets
                .labels
                .get(&cell.0)
                .into_iter()
                .flat_map(|set| set.iter())
            {
                if let Some(target) = block_of.get(label) {
                    self.successors[block].push(*target);
                    self.predecessors[*target].push(block);
                }
            }
        }
        self.predecessors[sink].retain(|from| !resolved.get(*from).copied().unwrap_or(false));
    }

    /// For each call site, the return points of its calls; `reach_via` reads it, so a caller that
    /// asks more than once builds it once.
    pub(crate) fn returns(&self) -> HashMap<usize, Vec<usize>> {
        let mut after = HashMap::<usize, Vec<usize>>::default();
        for (point, calls) in self.calls.iter().enumerate() {
            for (site, _) in calls {
                after.entry(*site).or_default().push(point);
            }
        }
        after
    }

    /// The blocks that run once `from` is entered: what follows it, and the return points of the
    /// calls it makes.
    pub(crate) fn reach_via(&self, after: &HashMap<usize, Vec<usize>>, from: usize) -> Vec<usize> {
        // Why a flag per block and not a hashed set: a pass asks this once per called function,
        // and a function reaches much of the program.
        let mut seen = vec![false; self.successors.len()];
        let mut reached = Vec::new();
        let mut stack = vec![from];
        while let Some(block) = stack.pop() {
            if std::mem::replace(&mut seen[block], true) {
                continue;
            }
            reached.push(block);
            stack.extend(self.successors[block].iter().copied());
            stack.extend(after.get(&block).into_iter().flatten().copied());
        }
        reached
    }
}

/// The immediate dominators of the blocks, with every block that can be entered from outside the
/// code taken as an entry.
pub(crate) struct Dominators {
    idom: Vec<usize>,
    rank: Vec<usize>,
}

impl Dominators {
    const NONE: usize = usize::MAX;

    pub(crate) fn new(graph: &Graph, blocks: usize) -> Self {
        // The virtual entry is `blocks`; it continues into every block entered from outside.
        let roots: Vec<usize> = (0..blocks).filter(|block| graph.entered[*block]).collect();
        let mut postorder = Vec::with_capacity(blocks + 1);
        let mut seen = vec![false; blocks + 1];
        seen[blocks] = true;
        let mut stack = vec![(blocks, 0usize)];
        while let Some((node, at)) = stack.last_mut() {
            let next = if *node == blocks {
                roots.get(*at).copied()
            } else {
                graph.successors[*node].get(*at).copied()
            };
            match next {
                Some(target) => {
                    *at += 1;
                    if target < blocks && !seen[target] {
                        seen[target] = true;
                        stack.push((target, 0));
                    }
                }
                None => {
                    postorder.push(*node);
                    stack.pop();
                }
            }
        }
        let mut rank = vec![Self::NONE; blocks + 1];
        for (at, node) in postorder.iter().enumerate() {
            rank[*node] = postorder.len() - 1 - at;
        }
        let mut idom = vec![Self::NONE; blocks + 1];
        idom[blocks] = blocks;
        let mut changed = true;
        while changed {
            changed = false;
            for node in postorder.iter().rev().filter(|node| **node != blocks) {
                let mut new = if graph.entered[*node] {
                    blocks
                } else {
                    Self::NONE
                };
                for pred in &graph.predecessors[*node] {
                    if idom[*pred] == Self::NONE {
                        continue;
                    }
                    new = if new == Self::NONE {
                        *pred
                    } else {
                        Self::meet(&idom, &rank, *pred, new)
                    };
                }
                if idom[*node] != new {
                    idom[*node] = new;
                    changed = true;
                }
            }
        }
        Self { idom, rank }
    }

    /// The block that every path to `block` passes through last, when the code has one.
    pub(crate) fn parent(&self, block: usize) -> Option<usize> {
        let parent = self.idom[block];
        (parent != Self::NONE && parent != self.idom.len() - 1).then_some(parent)
    }

    /// The last block that every path to `x` and every path to `y` passes through.
    pub(crate) fn common(&self, x: usize, y: usize) -> Option<usize> {
        if self.idom[x] == Self::NONE || self.idom[y] == Self::NONE {
            return None;
        }
        let common = Self::meet(&self.idom, &self.rank, x, y);
        (common != self.idom.len() - 1).then_some(common)
    }

    fn meet(idom: &[usize], rank: &[usize], mut x: usize, mut y: usize) -> usize {
        while x != y {
            while rank[x] > rank[y] {
                x = idom[x];
            }
            while rank[y] > rank[x] {
                y = idom[y];
            }
        }
        x
    }

    /// Whether every path from outside the code to `block` passes through `dominator`.
    pub(crate) fn dominates(&self, dominator: usize, block: usize) -> bool {
        let root = self.idom.len() - 1;
        let mut at = block;
        while self.rank[at] != Self::NONE && self.rank[at] >= self.rank[dominator] {
            if at == dominator {
                return true;
            }
            if at == root {
                break;
            }
            at = self.idom[at];
        }
        false
    }
}
