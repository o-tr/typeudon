//! What a function does, in the terms the passes that follow calls read it, for the segments that
//! cannot see the function.
//!
//! `Graph::link_calls` lets a pass keep what it knows across a call: the return point starts with
//! the facts of the call site minus what the callee runs (`reach_via`). A segment does not hold its
//! callees, so a view that stands in for a callee must hold what those passes would have found by
//! scanning it: the cells it writes and reads, the externs that can store into an object array or
//! run project code, and whether it can reach a `Return`. `summarize` finds that once for the
//! whole program, and `segments::transform` writes it into the exit block of a call.
//!
//! Why decide in the flat graph and not in the view: a view cannot see the callee touching its
//! return cell, or another indirect jump that holds the return address, which are the facts
//! `link_calls` checks before it resolves a return point. A return point that the flat graph
//! resolved, whose callers are all in its own segment and whose callees have a summary, is the only
//! one a view may resolve.
use super::facts::effect;
use super::flow::{Graph, access_at, accesses};
use super::*;

/// What one stretch of generated instructions does, and whether control leaves it in a way no
/// summary describes. Every pass that asks what a call writes or runs folds these.
#[derive(Default)]
pub struct BlockEffects {
    /// Copies, as (source, destination).
    pub copies: Vec<(SlotId, SlotId)>,
    /// Cells an extern may write.
    pub computed: Vec<SlotId>,
    pub reads: Vec<SlotId>,
    /// The index of each extern.
    pub externs: Vec<usize>,
    pub runs_project_code: bool,
    /// An extern with no known operand layout: `computed` lists every operand it names.
    pub unknown_layout: bool,
    /// A `Return` or a frame operation: what runs next, or what cells it names, is not said.
    pub unsaid: bool,
}

impl BlockEffects {
    pub fn of(
        code: &[Instruction],
        range: std::ops::Range<usize>,
        extern_inputs: &HashMap<String, usize>,
    ) -> Self {
        let mut effects = Self::default();
        for instruction in &code[range.clone()] {
            match instruction {
                Instruction::Return | Instruction::SaveFrame(_) | Instruction::RestoreFrame(_) => {
                    effects.unsaid = true
                }
                Instruction::Push(_)
                | Instruction::Copy
                | Instruction::Extern(..)
                | Instruction::Jump(_)
                | Instruction::JumpIfFalse(_)
                | Instruction::JumpIndirect(_)
                | Instruction::Label(_) => {}
            }
        }
        for access in accesses(code, range, extern_inputs) {
            effects.reads.extend(access.reads());
            match &code[access.end] {
                Instruction::Copy => effects.copies.extend(access.reads().zip(access.writes())),
                Instruction::Extern(signature, _) => {
                    effects.computed.extend(access.writes());
                    effects.externs.push(access.end);
                    effects.unknown_layout |= !access.known;
                    effects.runs_project_code |= !effect(signature).cannot_run_project_code();
                }
                Instruction::Push(_)
                | Instruction::Jump(_)
                | Instruction::JumpIfFalse(_)
                | Instruction::JumpIndirect(_)
                | Instruction::Label(_)
                | Instruction::Return
                | Instruction::SaveFrame(_)
                | Instruction::RestoreFrame(_) => {}
            }
        }
        effects
    }

    /// Every cell the stretch may write.
    pub fn writes(&self) -> impl Iterator<Item = SlotId> + '_ {
        self.copies
            .iter()
            .map(|(_, to)| *to)
            .chain(self.computed.iter().copied())
    }

    /// Whether it copies a return address that no resolved call of `returns` explains, so that
    /// control continues at a point a walk of the callee does not follow.
    fn leaks_address(
        &self,
        block: usize,
        returns: &HashMap<usize, Vec<usize>>,
        addresses: &HashSet<SlotId>,
    ) -> bool {
        !returns.contains_key(&block)
            && self.copies.iter().any(|(from, _)| addresses.contains(from))
    }
}

/// What a call of one function runs, in a graph whose calls `link_calls` resolved.
pub(crate) struct Callee {
    pub(crate) blocks: Vec<usize>,
    /// Something it runs is not described: it may do anything.
    pub(crate) unknown: bool,
}

/// `per_block` holds the effects already found, for a caller that asks about many functions.
pub(crate) fn callee(
    graph: &Graph,
    returns: &HashMap<usize, Vec<usize>>,
    entry: usize,
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    addresses: &HashSet<SlotId>,
    per_block: &mut HashMap<usize, BlockEffects>,
) -> Callee {
    let blocks = graph.reach_via(returns, entry);
    let mut unknown = false;
    for &block in &blocks {
        let range = graph.bounds[block]..graph.bounds[block + 1];
        let effects = per_block
            .entry(block)
            .or_insert_with(|| BlockEffects::of(code, range, extern_inputs));
        unknown |= effects.unsaid
            || graph.external[block].is_some()
            || effects.leaks_address(block, returns, addresses);
    }
    Callee { blocks, unknown }
}

/// The most items a summary holds. Why a cap: a summary is copied into the exit of every call that
/// reaches it, and a function that touches this many cells gains little from the facts it keeps.
const CAP: usize = 192;

/// One thing a function does: a write of a cell, a read of a cell or an extern that is not inert.
/// The kind is in the top two bits so that the items of one kind sort together.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Item(u64);

pub(crate) enum Kind {
    Write(SlotId),
    Read(SlotId),
    Extern(usize),
}

impl Item {
    fn new(kind: u64, id: usize) -> Item {
        Item(kind << 62 | id as u64)
    }

    pub(crate) fn kind(self) -> Kind {
        let id = (self.0 & !(3 << 62)) as usize;
        match self.0 >> 62 {
            0 => Kind::Write(SlotId(id)),
            1 => Kind::Read(SlotId(id)),
            _ => Kind::Extern(id),
        }
    }
}

/// An extern that a summary keeps: the call and the cells it names, as the program numbers them.
pub(crate) struct ExternCall {
    pub(crate) signature: Signature,
    pub(crate) count: usize,
    pub(crate) operands: Vec<SlotId>,
}

/// What everything a function runs does.
#[derive(Clone, Default)]
pub(crate) struct Effects {
    /// Sorted, without repeats.
    pub(crate) items: Vec<Item>,
    /// More than the summary can hold, or something it cannot say (a frame operation, a copy that
    /// is not between two cells, an address copied by code that is not a resolved call).
    top: bool,
}

pub struct Summaries {
    pub(crate) effects: Vec<Effects>,
    pub(crate) externs: Vec<ExternCall>,
    /// For a label that starts a block, the effects of what runs from there, unless it is top.
    pub(crate) target: HashMap<LabelId, usize>,
    /// For the index of the `Jump` of a call, the return point the call comes back to.
    pub(crate) calls: HashMap<usize, LabelId>,
    /// The return points a view may resolve.
    pub(crate) resolvable: HashSet<LabelId>,
}

impl Summaries {
    /// The return point that the jump at `index` of the flat code calls, if a view may resolve it.
    pub(crate) fn call_at(&self, index: usize) -> Option<LabelId> {
        self.calls.get(&index).copied()
    }

    pub(crate) fn body(&self, target: LabelId) -> Option<&Effects> {
        self.target.get(&target).map(|id| &self.effects[*id])
    }
}

struct Interner {
    externs: Vec<ExternCall>,
    index: HashMap<(String, usize, Vec<usize>), usize>,
}

/// Whether the flat program resolves a call, and what a view needs to keep the facts across the
/// calls it can resolve. No summaries when no call resolves (a view then loses nothing by seeing a
/// call as an exit) or when no return point can be resolved from a view.
pub struct Calls {
    pub resolves: bool,
    pub summaries: Option<Summaries>,
}

pub fn summarize(
    code: &[Instruction],
    cells: usize,
    relocations: &[LabelAddress],
    roots: &HashSet<LabelId>,
    entries: &[LabelId],
    extern_inputs: &HashMap<String, usize>,
) -> Calls {
    let mut graph = Graph::new(code, relocations, entries, false);
    graph.link_calls(code, relocations, entries);
    if graph.calls.iter().all(Vec::is_empty) {
        return Calls {
            resolves: false,
            summaries: None,
        };
    }
    let layout = segments::layout(code, cells, relocations, roots);
    let blocks = graph.entered.len();
    let returns = graph.returns();
    let addresses: HashSet<SlotId> = relocations.iter().map(|r| r.slot).collect();
    let mut interner = Interner {
        externs: Vec::new(),
        index: HashMap::default(),
    };
    let local: Vec<Effects> = (0..blocks)
        .map(|block| {
            block_effects(
                &graph,
                block,
                code,
                extern_inputs,
                &mut interner,
                &returns,
                &addresses,
            )
        })
        .collect();
    let adjacent: Vec<Vec<usize>> = (0..blocks)
        .map(|block| {
            let mut next = graph.successors[block].clone();
            next.extend(returns.get(&block).into_iter().flatten().copied());
            next
        })
        .collect();
    let (component, effects) = fold(&adjacent, &local);
    let mut block_of = HashMap::<LabelId, usize>::default();
    for (block, start) in graph.bounds[..blocks].iter().enumerate() {
        if let Some(Instruction::Label(label)) = code.get(*start) {
            block_of.insert(*label, block);
        }
    }
    let segment_of_block = |block: usize| layout.segment_at(graph.bounds[block]);
    let mut calls = HashMap::<usize, LabelId>::default();
    let mut resolvable = HashSet::<LabelId>::default();
    for (point, sites) in graph.calls.iter().enumerate() {
        let Some(Instruction::Label(label)) = code.get(graph.bounds[point]) else {
            continue;
        };
        if sites.is_empty() {
            continue;
        }
        let jumps: Option<Vec<usize>> = sites
            .iter()
            .map(|&(site, callee)| {
                let last = graph.bounds[site + 1].checked_sub(1)?;
                match &code[last] {
                    Instruction::Jump(target)
                        if block_of.get(target) == Some(&callee)
                            && segment_of_block(site) == segment_of_block(point)
                            && !effects[component[callee]].top =>
                    {
                        Some(last)
                    }
                    _ => None,
                }
            })
            .collect();
        if let Some(jumps) = jumps {
            resolvable.insert(*label);
            for jump in jumps {
                calls.insert(jump, *label);
            }
        }
    }
    if resolvable.is_empty() {
        return Calls {
            resolves: true,
            summaries: None,
        };
    }
    let mut target = HashMap::<LabelId, usize>::default();
    for (label, block) in &block_of {
        let id = component[*block];
        if !effects[id].top {
            target.insert(*label, id);
        }
    }
    Calls {
        resolves: true,
        summaries: Some(Summaries {
            effects,
            externs: interner.externs,
            target,
            calls,
            resolvable,
        }),
    }
}

fn block_effects(
    graph: &Graph,
    block: usize,
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
    interner: &mut Interner,
    returns: &HashMap<usize, Vec<usize>>,
    addresses: &HashSet<SlotId>,
) -> Effects {
    let range = graph.bounds[block]..graph.bounds[block + 1];
    let found = BlockEffects::of(code, range, extern_inputs);
    // Why every cell and not only those that more than one segment names: a block of the callee
    // can lie in the segment of its caller (blocks are placed wherever there was room), and then
    // a cell only that segment names is one the call changes.
    let mut items: Vec<Item> = found
        .writes()
        .map(|slot| Item::new(0, slot.0))
        .chain(found.reads.iter().map(|slot| Item::new(1, slot.0)))
        .collect();
    for &at in &found.externs {
        let (signature, count) = match &code[at] {
            Instruction::Extern(signature, count) => (signature, count),
            Instruction::Push(_)
            | Instruction::Copy
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Label(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => unreachable!("the index of an extern"),
        };
        let row = effect(signature.as_str());
        // Why these are inert: a pass that follows them asks only what they write, which the
        // items above say.
        if row.leaves_object_arrays && row.cannot_run_project_code() && !row.allocates {
            continue;
        }
        let Some(access) = access_at(code, at, extern_inputs) else {
            continue;
        };
        let operands: Vec<SlotId> = access.cells().collect();
        let key = (
            signature.as_str().to_owned(),
            *count,
            operands.iter().map(|slot| slot.0).collect::<Vec<_>>(),
        );
        let id = *interner.index.entry(key).or_insert_with(|| {
            interner.externs.push(ExternCall {
                signature: signature.clone(),
                count: *count,
                operands,
            });
            interner.externs.len() - 1
        });
        items.push(Item::new(2, id));
    }
    items.sort_unstable();
    items.dedup();
    // Why top: a `Return` leaves a block after it unreached from the exit that stands for the
    // callee, so the passes could not follow the call, and a pass that wants a function without
    // one must not.
    Effects {
        items,
        top: found.unsaid || found.leaks_address(block, returns, addresses),
    }
}

/// The effects of everything that runs from each block, shared by the blocks of one cycle, by
/// Tarjan's algorithm over `adjacent`: a component finishes after every component it reaches, so
/// its effects are the union of its members' and of those. Returns each block's component and the
/// effects of the components.
fn fold(adjacent: &[Vec<usize>], local: &[Effects]) -> (Vec<usize>, Vec<Effects>) {
    let n = adjacent.len();
    let none = usize::MAX;
    let mut index = vec![none; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut component = vec![none; n];
    let mut effects = Vec::<Effects>::new();
    let mut stack = Vec::<usize>::new();
    let mut counter = 0;
    for root in 0..n {
        if index[root] != none {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (node, ref mut next)) = work.last_mut() {
            if let Some(&to) = adjacent[node].get(*next) {
                *next += 1;
                if index[to] == none {
                    index[to] = counter;
                    low[to] = counter;
                    counter += 1;
                    stack.push(to);
                    on_stack[to] = true;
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
            if low[node] != index[node] {
                continue;
            }
            let id = effects.len();
            let mut members = Vec::new();
            loop {
                let member = stack.pop().expect("a component's members are on the stack");
                on_stack[member] = false;
                component[member] = id;
                members.push(member);
                if member == node {
                    break;
                }
            }
            let mut total = Effects::default();
            let mut parts: Vec<&Effects> = Vec::new();
            for member in &members {
                parts.push(&local[*member]);
            }
            let mut reached = Vec::<usize>::new();
            for member in &members {
                for to in &adjacent[*member] {
                    if component[*to] != id {
                        reached.push(component[*to]);
                    }
                }
            }
            reached.sort_unstable();
            reached.dedup();
            for component in &reached {
                parts.push(&effects[*component]);
            }
            for part in parts {
                total.top |= part.top;
                if !total.top {
                    total.items.extend_from_slice(&part.items);
                }
            }
            if total.top {
                total.items.clear();
            } else {
                total.items.sort_unstable();
                total.items.dedup();
                if total.items.len() > CAP {
                    total.top = true;
                    total.items.clear();
                }
            }
            effects.push(total);
        }
    }
    (component, effects)
}
