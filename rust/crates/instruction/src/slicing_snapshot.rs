//! The slots a suspended slice of an async function must keep: those some path from the
//! suspension point reads before writing. Every other slot of its frame is dead there, so a
//! snapshot that keeps it only moves bytes.
use super::flow::Graph;
use super::*;
use crate::flow::access_at;
use std::sync::Arc;
use typeudon_externs::Element;
use typeudon_externs::KnownExtern;

/// What a call to another body does to the slots of the region that makes it.
#[derive(Clone)]
pub struct CallEffect {
    /// Every slot the callee, or anything it calls, may read.
    pub uses: Vec<SlotId>,
    /// The cell the callee returns through.
    pub return_address: SlotId,
}

/// The bodies a region can call, and where they come back to.
#[derive(Default)]
pub struct Calls {
    /// By the label a body starts at. A target missing here may read any slot.
    pub effects: HashMap<LabelId, CallEffect>,
    /// The cells nothing writes that hold the address of a label.
    pub addresses: HashMap<SlotId, LabelId>,
}

/// Where a region's guards and suspensions save and restore.
#[derive(Clone)]
pub struct SnapshotPlan {
    /// The slots a full snapshot of the region keeps, in the order it keeps them.
    pub slots: Vec<SlotId>,
    /// Slots every snapshot keeps.
    pub always: Vec<SlotId>,
    /// Slots read after the region returns.
    pub exit: Vec<SlotId>,
    pub return_address: SlotId,
    pub calls: Arc<Calls>,
    /// The job-saving code every snapshot ends in, which expects the array in `snapshot`.
    pub tail: LabelId,
    pub snapshot: SlotId,
    /// The cell a restore reads the array from, and the cell it ends by jumping through.
    pub restore: SlotId,
    pub back: SlotId,
    pub empty: SlotId,
    /// Instructions the scheduler runs to resume a job, which the resumed job pays for beyond its
    /// save and restore.
    pub resume_cost: usize,
}

type Bits = Vec<u64>;
use typeudon_hir::budget::{CompilationBudget, Resource};

/// The most bytes the per-block live sets and call-effect sets (blocks x slots / 8 each) and the
/// per-guard and per-suspension slot lists of one region may take. Above it no analysis runs and
/// every snapshot keeps the whole plan, which is always correct. A region may take this share of
/// the memory limit: one region is analysed at a time, but the program holds other tables beside it.
const ANALYSIS_MEMORY_SHARE: u64 = 4;

use super::liveness::{
    Live, Prefer, clear_bit as clear, set_bit as set, union_words as union_into,
};

fn slot_bits(list: &[SlotId], index: &HashMap<SlotId, usize>, words: usize) -> Bits {
    let mut bits = vec![0; words];
    for slot in list {
        if let Some(i) = index.get(slot) {
            set(&mut bits, *i);
        }
    }
    bits
}

struct Op {
    start: usize,
    reads: Vec<usize>,
    write: Option<usize>,
}

enum End {
    Fall,
    Jump(usize),
    Branch(usize),
    Exit,
    Call(Effect),
}

enum Effect {
    /// The call of the region by itself.
    Recursion,
    Known(Bits),
    Unknown,
    /// The region's own save: control comes back at a resume point.
    Suspend,
}

struct Block {
    ops: Vec<Op>,
    end: End,
    end_at: usize,
    /// The blocks control continues in after a call. The number after the last block stands for
    /// every block of `Analysis::return_points`.
    returns: Vec<usize>,
}

/// How much of a call's effect a solve takes into account. Only the full view decides what a
/// snapshot keeps; the narrower ones exist to say, for a trace, how much of the full answer the
/// effects of calls account for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum View {
    Full,
    /// Effects of callees the plan describes; recursive and undescribed calls read nothing.
    DescribedCalls,
    /// Calls read nothing.
    NoCallReads,
}

struct Analysis {
    view: View,
    words: usize,
    blocks: Vec<Block>,
    exit: Bits,
    everything: Bits,
    recursion: Bits,
    /// The blocks a call may return to. Why one node of the solve that they all follow, and not
    /// an edge from each call to each of them: the edges and the unions grow with the square of
    /// the number of calls, which used up the work allowance of a region with a hundred calls.
    return_points: Vec<usize>,
    /// The blocks that end in the region's own save, in code order, and where that jump is.
    suspends: Vec<(usize, usize)>,
}

/// How the slots a guard keeps divide between what the code after it reads itself and what only
/// the effects of calls make live. A diagnostic split of the modeled set, not a claim that a slot
/// is safe to leave out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallCause {
    /// Live with calls reading nothing.
    pub direct: usize,
    /// Added by the reads of callees the plan describes. Those reads already include what the
    /// callee's own callees read.
    pub described_callee: usize,
    /// Added by a call the plan has no effect for, or by recursion: every slot is assumed read.
    pub open_call: usize,
}

/// What the guards and the saves of one region need to keep.
pub(super) struct LiveSets {
    /// Present only when the trace asked for it.
    pub(super) causes: HashMap<usize, CallCause>,
    pub(super) guards: HashMap<usize, Vec<SlotId>>,
    /// For each jump to the region's save, in code order, what survives it.
    pub(super) suspends: Vec<Vec<SlotId>>,
}

/// Called with each emitted label and the slots its code saves.
type SnapshotObserver<'a> = dyn FnMut(LabelId, &[SlotId]) + 'a;

impl Analysis {
    fn out_of(&self, block: usize, live_in: &Live) -> Bits {
        let count = self.blocks.len();
        let mut out = vec![0; self.words];
        let target = &self.blocks[block];
        match &target.end {
            End::Fall => {
                if block + 1 < count {
                    union_into(&mut out, live_in.start(block + 1));
                }
            }
            End::Jump(to) => {
                union_into(&mut out, live_in.start(*to));
            }
            End::Branch(to) => {
                union_into(&mut out, live_in.start(*to));
                if block + 1 < count {
                    union_into(&mut out, live_in.start(block + 1));
                }
            }
            End::Exit => {
                union_into(&mut out, &self.exit);
            }
            End::Call(_) => {
                for next in &target.returns {
                    union_into(&mut out, live_in.start(*next));
                }
            }
        }
        out
    }

    /// The slots live in front of the block's last instruction, given those live after it.
    fn through_end(&self, block: usize, mut live: Bits) -> Bits {
        if let End::Call(effect) = &self.blocks[block].end {
            let uses = match (effect, self.view) {
                (Effect::Suspend, _) | (_, View::NoCallReads) => return live,
                (Effect::Known(uses), _) => uses,
                (Effect::Unknown | Effect::Recursion, View::DescribedCalls) => return live,
                (Effect::Unknown, View::Full) => &self.everything,
                (Effect::Recursion, View::Full) => &self.recursion,
            };
            union_into(&mut live, uses);
        }
        live
    }

    fn through_op(live: &mut [u64], op: &Op) {
        if let Some(write) = op.write {
            clear(live, write);
        }
        for read in &op.reads {
            set(live, *read);
        }
    }

    /// The slots a block reads before writing them and the slots it writes before reading them,
    /// with its end (an exit, or a call's effect) and its operations folded in.
    fn rows(&self, block: usize, reads: &mut [u64], kill: &mut [u64]) {
        let target = &self.blocks[block];
        reads.fill(0);
        kill.fill(0);
        match &target.end {
            End::Exit => reads.copy_from_slice(&self.exit),
            End::Call(effect) => match effect {
                Effect::Known(uses) if self.view != View::NoCallReads => {
                    reads.copy_from_slice(uses)
                }
                Effect::Unknown if self.view == View::Full => {
                    reads.copy_from_slice(&self.everything)
                }
                Effect::Recursion if self.view == View::Full => {
                    reads.copy_from_slice(&self.recursion)
                }
                Effect::Known(_) | Effect::Unknown | Effect::Recursion | Effect::Suspend => {}
            },
            _ => {}
        }
        for op in target.ops.iter().rev() {
            if let Some(write) = op.write {
                clear(reads, write);
                set(kill, write);
            }
            for read in &op.reads {
                set(reads, *read);
            }
        }
    }

    /// `None` when the budget's `Work` runs out; regions are analysed one after another, so what
    /// one takes is what the next finds left, the same on every run. A visit costs the words it
    /// unions: one set for the node and one for each it returns to, plus an operation each.
    fn solve(&self, budget: &CompilationBudget) -> Option<Live> {
        let count = self.blocks.len();
        let nodes = count + 1;
        let mut successors = vec![Vec::new(); nodes];
        let mut predecessors = vec![Vec::new(); nodes];
        for (block, target) in self.blocks.iter().enumerate() {
            successors[block] = match &target.end {
                End::Fall => (block + 1 < count)
                    .then_some(block + 1)
                    .into_iter()
                    .collect(),
                End::Jump(to) => vec![*to],
                End::Branch(to) => {
                    let mut all = vec![*to];
                    all.extend((block + 1 < count).then_some(block + 1));
                    all
                }
                End::Exit => Vec::new(),
                End::Call(_) => target.returns.clone(),
            };
        }
        successors[count].clone_from(&self.return_points);
        for (node, targets) in successors.iter().enumerate() {
            for target in targets {
                predecessors[*target].push(node);
            }
        }
        let words = self.words;
        let mut reads = vec![0u64; nodes * words];
        let mut kill = vec![0u64; nodes * words];
        for block in 0..count {
            self.rows(
                block,
                &mut reads[block * words..][..words],
                &mut kill[block * words..][..words],
            );
        }
        Live::solve(
            &successors,
            &predecessors,
            words,
            &reads,
            &kill,
            Prefer::Highest,
            |node| {
                let (unions, ops) = self.blocks.get(node).map_or_else(
                    || (self.return_points.len(), 0),
                    |target| (target.returns.len(), target.ops.len()),
                );
                let cost = words * (1 + unions) + ops;
                budget.try_charge(Resource::Work, cost as u64)
            },
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveFallback {
    MemoryLimit,
    UnsupportedControl,
    WorkDenied,
    EmptyFlow,
    RecursiveFixedPoint,
}

/// The address slots of the program's relocations and the labels they name, kept across regions.
/// Why not rebuilt from the relocation list for every region: the list grows with each region's
/// own relocations, so an index per region costs the whole list every time.
#[derive(Default)]
pub struct RelocationIndex {
    by_slot: HashMap<SlotId, LabelId>,
    /// How many slots currently name each label, since a later relocation of a slot replaces its label.
    taken: HashMap<LabelId, usize>,
    seen: usize,
}

impl RelocationIndex {
    /// Takes in the relocations appended since the last call; a later one for a slot wins.
    pub fn sync(&mut self, relocations: &[LabelAddress]) {
        for r in &relocations[self.seen..] {
            if let Some(old) = self.by_slot.insert(r.slot, r.label)
                && let Some(count) = self.taken.get_mut(&old)
            {
                *count -= 1;
                if *count == 0 {
                    self.taken.remove(&old);
                }
            }
            *self.taken.entry(r.label).or_insert(0) += 1;
        }
        self.seen = relocations.len();
    }
}

/// The slots of `plan.slots` live in front of each instruction of `wanted`, which must start an
/// operand group. On failure the caller must retain the existing whole-plan fallback.
#[allow(clippy::too_many_arguments)]
pub(super) fn live_before(
    region: &[Instruction],
    start: LabelId,
    save: LabelId,
    plan: &SnapshotPlan,
    relocations: &RelocationIndex,
    extern_inputs: &HashMap<String, usize>,
    wanted: &HashSet<usize>,
    budget: &typeudon_hir::budget::CompilationBudget,
    explain: bool,
) -> Result<LiveSets, LiveFallback> {
    live_before_within(
        budget.memory_share(ANALYSIS_MEMORY_SHARE),
        budget,
        region,
        start,
        save,
        plan,
        relocations,
        extern_inputs,
        wanted,
        explain,
    )
}

#[allow(clippy::too_many_arguments)]
fn live_before_within(
    limit: usize,
    budget: &CompilationBudget,
    region: &[Instruction],
    start: LabelId,
    save: LabelId,
    plan: &SnapshotPlan,
    relocations: &RelocationIndex,
    extern_inputs: &HashMap<String, usize>,
    wanted: &HashSet<usize>,
    explain: bool,
) -> Result<LiveSets, LiveFallback> {
    let mut mentioned = HashSet::default();
    for op in region {
        if let Instruction::Push(slot) = op {
            mentioned.insert(*slot);
        }
    }
    let exit_slots: HashSet<SlotId> = plan.exit.iter().copied().collect();
    let slots: Vec<SlotId> = plan
        .slots
        .iter()
        .copied()
        .filter(|slot| mentioned.contains(slot) || exit_slots.contains(slot))
        .collect();
    let index: HashMap<SlotId, usize> = slots.iter().enumerate().map(|(i, s)| (*s, i)).collect();
    let words = slots.len().div_ceil(64).max(1);
    let blocks_at_most = 1 + region
        .iter()
        .filter(|op| {
            matches!(
                op,
                Instruction::Label(_)
                    | Instruction::Jump(_)
                    | Instruction::JumpIfFalse(_)
                    | Instruction::JumpIndirect(_)
            )
        })
        .count();
    // The sets, and the slot lists `extract` makes for each guard and suspension. A suspension
    // list stands behind each jump to the save in the region, and there is no list per block, so
    // counting blocks here overstates the lists of a region with many blocks and few suspensions
    // (a long straight run of calls) past the limit and keeps the whole plan at every guard.
    let suspensions = region
        .iter()
        .filter(|op| matches!(op, Instruction::Jump(label) if *label == save))
        .count();
    let lists = wanted.len().saturating_add(suspensions);
    // One live set per block, and the uses of a call effect per block at most. The
    // reads and kill rows of the solve are not counted separately: they replace the per-block
    // queue bookkeeping the old solver held and are the same size as the sets above.
    let bytes = blocks_at_most
        .saturating_mul(words)
        .saturating_mul(3)
        .saturating_add(lists.saturating_mul(slots.len()))
        .saturating_mul(8);
    if bytes > limit {
        return Err(LiveFallback::MemoryLimit);
    }
    let mut everything = vec![0; words];
    for i in 0..slots.len() {
        set(&mut everything, i);
    }
    let mut analysis = Analysis {
        view: View::Full,
        words,
        blocks: Vec::new(),
        exit: slot_bits(&plan.exit, &index, words),
        everything,
        recursion: vec![0; words],
        return_points: Vec::new(),
        suspends: Vec::new(),
    };
    parse(
        &mut analysis,
        region,
        start,
        save,
        plan,
        &index,
        relocations,
        extern_inputs,
        words,
    )?;
    // The entry's live slots are what a recursive call reads; they depend on the call's own
    // effect, so the two are taken to a fixed point.
    for _ in 0..16 {
        let live_in = analysis.solve(budget).ok_or(LiveFallback::WorkDenied)?;
        if analysis.blocks.is_empty() {
            return Err(LiveFallback::EmptyFlow);
        }
        let entry = live_in.start(0).to_vec();
        if entry == analysis.recursion {
            let mut sets = extract(&analysis, &live_in, &slots, wanted);
            if explain {
                sets.causes = explain_calls(&mut analysis, &slots, wanted, &sets.guards);
            }
            return Ok(sets);
        }
        union_into(&mut analysis.recursion, &entry);
    }
    Err(LiveFallback::RecursiveFixedPoint)
}

/// The slots a body reads before it writes them, calls to the bodies `plan.calls` describes
/// included, over `universe`. A jump to `save` keeps what is live where the body resumes and leaves
/// it through `return_address`. `None` when the body's control cannot be followed or the analysis
/// does not fit its memory and work limits.
#[allow(clippy::too_many_arguments)]
pub fn entry_reads(
    body: &[Instruction],
    entry: LabelId,
    return_address: SlotId,
    save: Option<LabelId>,
    universe: &[SlotId],
    calls: &Arc<Calls>,
    relocations: &RelocationIndex,
    extern_inputs: &HashMap<String, usize>,
    budget: &CompilationBudget,
) -> Option<Vec<SlotId>> {
    let limit = budget.memory_share(ANALYSIS_MEMORY_SHARE);
    let none = SlotId(usize::MAX);
    let save = save.unwrap_or(LabelId(usize::MAX));
    let plan = SnapshotPlan {
        slots: universe.to_vec(),
        always: Vec::new(),
        exit: vec![return_address],
        return_address,
        calls: calls.clone(),
        tail: LabelId(usize::MAX),
        snapshot: none,
        restore: none,
        back: none,
        empty: none,
        resume_cost: 0,
    };
    let index: HashMap<SlotId, usize> = universe.iter().enumerate().map(|(i, s)| (*s, i)).collect();
    let words = universe.len().div_ceil(64).max(1);
    let blocks_at_most = 1 + body
        .iter()
        .filter(|op| {
            matches!(
                op,
                Instruction::Label(_)
                    | Instruction::Jump(_)
                    | Instruction::JumpIfFalse(_)
                    | Instruction::JumpIndirect(_)
            )
        })
        .count();
    if blocks_at_most.saturating_mul(words).saturating_mul(24) > limit {
        return None;
    }
    let mut everything = vec![0; words];
    for i in 0..universe.len() {
        set(&mut everything, i);
    }
    let mut analysis = Analysis {
        view: View::Full,
        words,
        blocks: Vec::new(),
        exit: slot_bits(&plan.exit, &index, words),
        everything,
        recursion: vec![0; words],
        return_points: Vec::new(),
        suspends: Vec::new(),
    };
    parse(
        &mut analysis,
        body,
        entry,
        save,
        &plan,
        &index,
        relocations,
        extern_inputs,
        words,
    )
    .ok()?;
    // A call whose return point lies outside the body would leave what follows it unread; a jump
    // to a body nothing describes would read cells outside the universe.
    let inside: HashSet<LabelId> = body
        .iter()
        .filter_map(|op| match op {
            Instruction::Label(label) => Some(*label),
            _ => None,
        })
        .collect();
    let escapes = body.iter().any(|op| {
        matches!(op, Instruction::Jump(label) | Instruction::JumpIfFalse(label)
            if *label != save && !inside.contains(label) && !calls.effects.contains_key(label))
    });
    if escapes
        || analysis.blocks.iter().any(|block| {
            matches!(
                block.end,
                End::Call(Effect::Known(_) | Effect::Unknown | Effect::Suspend)
            ) && block.returns.is_empty()
        })
    {
        return None;
    }
    for _ in 0..16 {
        let live_in = analysis.solve(budget)?;
        if analysis.blocks.is_empty() {
            return None;
        }
        let at_entry = live_in.start(0).to_vec();
        if at_entry == analysis.recursion {
            return Some(
                universe
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| at_entry[i / 64] >> (i % 64) & 1 != 0)
                    .map(|(_, slot)| *slot)
                    .collect(),
            );
        }
        union_into(&mut analysis.recursion, &at_entry);
    }
    None
}

fn extract(
    analysis: &Analysis,
    live_in: &Live,
    slots: &[SlotId],
    wanted: &HashSet<usize>,
) -> LiveSets {
    let members = |bits: &Bits| -> Vec<SlotId> {
        slots
            .iter()
            .enumerate()
            .filter(|(i, _)| bits[i / 64] >> (i % 64) & 1 != 0)
            .map(|(_, slot)| *slot)
            .collect()
    };
    let suspends = analysis
        .suspends
        .iter()
        .map(|(block, _)| members(&analysis.out_of(*block, live_in)))
        .collect();
    let mut found = HashMap::default();
    for (block, target) in analysis.blocks.iter().enumerate() {
        let mut live = analysis.through_end(block, analysis.out_of(block, live_in));
        if wanted.contains(&target.end_at) && !matches!(target.end, End::Fall | End::Branch(_)) {
            found.insert(target.end_at, members(&live));
        }
        for op in target.ops.iter().rev() {
            Analysis::through_op(&mut live, op);
            if wanted.contains(&op.start) {
                found.insert(op.start, members(&live));
            }
        }
    }
    LiveSets {
        causes: HashMap::default(),
        guards: found,
        suspends,
    }
}

/// Re-solves with calls narrowed, on a budget of its own so that the trace charges nothing to the
/// compilation, and counts what each guard's full live set owes to calls.
fn explain_calls(
    analysis: &mut Analysis,
    slots: &[SlotId],
    wanted: &HashSet<usize>,
    full: &HashMap<usize, Vec<SlotId>>,
) -> HashMap<usize, CallCause> {
    let scratch = CompilationBudget::new(typeudon_hir::budget::Limits::default());
    let mut narrowed = |view| {
        analysis.view = view;
        let live_in = analysis.solve(&scratch)?;
        Some(extract(analysis, &live_in, slots, wanted).guards)
    };
    let (Some(described), Some(direct)) =
        (narrowed(View::DescribedCalls), narrowed(View::NoCallReads))
    else {
        return HashMap::default();
    };
    full.iter()
        .filter_map(|(at, all)| {
            let (described, direct) = (described.get(at)?.len(), direct.get(at)?.len());
            Some((
                *at,
                CallCause {
                    direct,
                    described_callee: described.checked_sub(direct)?,
                    open_call: all.len().checked_sub(described)?,
                },
            ))
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn parse(
    analysis: &mut Analysis,
    region: &[Instruction],
    start: LabelId,
    save: LabelId,
    plan: &SnapshotPlan,
    index: &HashMap<SlotId, usize>,
    relocations: &RelocationIndex,
    extern_inputs: &HashMap<String, usize>,
    words: usize,
) -> Result<(), LiveFallback> {
    let graph = Graph::new(region, &[], &[], false);
    let starts = &graph.bounds[..graph.bounds.len() - 1];
    let mut blocks = Vec::new();
    let mut calls = Vec::new();
    let mut labelled = HashMap::default();
    for (number, begin) in starts.iter().copied().enumerate() {
        let finish = starts.get(number + 1).copied().unwrap_or(region.len());
        let mut ops = Vec::new();
        let mut operands = false;
        let mut end = End::Fall;
        let mut end_at = finish.saturating_sub(1);
        for (at, instruction) in region.iter().enumerate().take(finish).skip(begin) {
            let live = |slot: SlotId| index.get(&slot).copied();
            match instruction {
                Instruction::Label(label) => {
                    if operands {
                        return Err(LiveFallback::UnsupportedControl);
                    }
                    if at == begin {
                        labelled.insert(*label, number);
                    }
                }
                Instruction::Push(_) => operands = true,
                Instruction::Copy | Instruction::Extern(..) | Instruction::JumpIfFalse(_) => {
                    let Some(access) = access_at(region, at, extern_inputs) else {
                        return Err(LiveFallback::UnsupportedControl);
                    };
                    // Only one certain output ends a cell's life; otherwise every operand
                    // stays in use.
                    let mut kills = access.kills();
                    let write = kills.next().filter(|_| kills.next().is_none());
                    let reads = if write.is_some() {
                        access.reads().filter_map(live).collect()
                    } else {
                        access.cells().filter_map(live).collect()
                    };
                    ops.push(Op {
                        start: access.start,
                        reads,
                        write: write.and_then(live),
                    });
                    operands = false;
                    match instruction {
                        Instruction::JumpIfFalse(_) => {
                            if graph.external[number].is_some() {
                                return Err(LiveFallback::UnsupportedControl);
                            }
                            end = End::Branch(graph.successors[number][0]);
                            end_at = at;
                        }
                        Instruction::Push(_)
                        | Instruction::Copy
                        | Instruction::Extern(..)
                        | Instruction::Jump(_)
                        | Instruction::JumpIndirect(_)
                        | Instruction::Label(_)
                        | Instruction::Return
                        | Instruction::SaveFrame(_)
                        | Instruction::RestoreFrame(_) => {}
                    }
                }
                Instruction::Jump(label) => {
                    if operands {
                        return Err(LiveFallback::UnsupportedControl);
                    }
                    end_at = at;
                    end = if *label == start {
                        calls.push((blocks.len(), at, *label));
                        End::Call(Effect::Recursion)
                    } else if *label == save {
                        calls.push((blocks.len(), at, *label));
                        analysis.suspends.push((blocks.len(), at));
                        End::Call(Effect::Suspend)
                    } else if graph.external[number].is_none() {
                        End::Jump(graph.successors[number][0])
                    } else {
                        calls.push((blocks.len(), at, *label));
                        End::Call(match plan.calls.effects.get(label) {
                            Some(effect) => Effect::Known(slot_bits(&effect.uses, index, words)),
                            None => Effect::Unknown,
                        })
                    };
                }
                Instruction::JumpIndirect(slot) => {
                    if operands || *slot != plan.return_address {
                        return Err(LiveFallback::UnsupportedControl);
                    }
                    end_at = at;
                    end = End::Exit;
                }
                _ => return Err(LiveFallback::UnsupportedControl),
            }
        }
        if operands {
            return Err(LiveFallback::UnsupportedControl);
        }
        blocks.push(Block {
            ops,
            end,
            end_at,
            returns: Vec::new(),
        });
    }
    // Every point whose address is taken, for the calls that do not say which one they return to.
    let every: Vec<usize> = (0..blocks.len())
        .filter(|block| {
            matches!(region.get(starts[*block]), Some(Instruction::Label(label))
                if relocations.taken.contains_key(label))
        })
        .collect();
    // A suspension resumes at the label that follows it, among those its code takes the address of.
    let resumes_next = |at: usize| -> bool {
        region[at + 1..]
            .iter()
            .take_while(|op| matches!(op, Instruction::Label(_)))
            .any(|op| matches!(op, Instruction::Label(label) if relocations.taken.contains_key(label)))
    };
    let any = if every.is_empty() {
        Vec::new()
    } else {
        vec![blocks.len()]
    };
    for (block, at, callee) in calls {
        let suspends = matches!(blocks[block].end, End::Call(Effect::Suspend));
        blocks[block].returns = if suspends && resumes_next(at) {
            vec![block + 1]
        } else if let Some(point) = comes_back_to(
            &region[starts[block]..at],
            callee,
            &plan.calls,
            extern_inputs,
        )
        .and_then(|label| labelled.get(&label).copied())
        {
            vec![point]
        } else {
            any.clone()
        };
    }
    analysis.return_points = every;
    analysis.blocks = blocks;
    Ok(())
}

/// The label a call comes back to: a callee returns through its return cell, which holds the
/// address the code in front of the jump copied there, or always the same one. `block` is that code,
/// without the jump. `None` when the block does not say which address that is.
fn comes_back_to(
    block: &[Instruction],
    callee: LabelId,
    calls: &Calls,
    extern_inputs: &HashMap<String, usize>,
) -> Option<LabelId> {
    let cell = calls.effects.get(&callee)?.return_address;
    let mut source = cell;
    for (at, instruction) in block.iter().enumerate() {
        match instruction {
            Instruction::Copy | Instruction::Extern(..) => {
                let access = access_at(block, at, extern_inputs)?;
                if access.cells().any(|named| named == cell) {
                    if *instruction != Instruction::Copy || access.kills().next() != Some(cell) {
                        return None;
                    }
                    source = access.reads().next()?;
                }
            }
            Instruction::Push(_)
            | Instruction::Label(_)
            | Instruction::Jump(_)
            | Instruction::JumpIfFalse(_)
            | Instruction::JumpIndirect(_)
            | Instruction::Return
            | Instruction::SaveFrame(_)
            | Instruction::RestoreFrame(_) => {}
        }
    }
    calls.addresses.get(&source).copied()
}

struct Variant {
    slots: Vec<SlotId>,
    save: LabelId,
    restore: LabelId,
    /// Saves of smaller sets that enter this variant instead of emitting their own.
    aliases: Vec<LabelId>,
}

/// How many slots a save may keep beyond what its suspension reads to share another's code.
const SHARED_EXTRA: usize = 3;

/// The part of its own slots a save may keep beyond them to share another's code. Why a part and
/// not only a number: the guards of a long function each keep a set of their own that differs
/// from the next one's in a few slots, and code for every set grows with guards times slots.
const SHARED_PART: usize = 8;

/// How many of the sets kept last a save is compared with. Why not all: the sets of one width
/// would each be compared with every other. Why the last ones: sets of one width come in the order
/// of their guards, and those of neighbouring guards are the ones alike.
const SHARED_WINDOW: usize = 256;

/// The saves and restores of one region, one pair for each distinct set of live slots. Element 0
/// of a snapshot is the address of the restore that reads it, the others its slots in order.
#[derive(Default)]
pub(super) struct Variants {
    by_slots: HashMap<Vec<SlotId>, usize>,
    list: Vec<Variant>,
    indices: HashMap<usize, SlotId>,
}

impl Variants {
    pub(super) fn save_label(
        &mut self,
        b: &mut Builder<'_>,
        plan: &SnapshotPlan,
        live: &[SlotId],
    ) -> (LabelId, usize) {
        let mut slots = live.to_vec();
        for slot in &plan.always {
            if !slots.contains(slot) {
                slots.push(*slot);
            }
        }
        if let Some(found) = self.by_slots.get(&slots) {
            return (self.list[*found].save, slots.len());
        }
        let requested = slots.len();
        let variant = Variant {
            slots: slots.clone(),
            save: b.label(),
            restore: b.label(),
            aliases: vec![],
        };
        let save = variant.save;
        self.by_slots.insert(slots, self.list.len());
        self.list.push(variant);
        (save, requested)
    }

    fn index(&mut self, b: &mut Builder<'_>, value: usize) -> SlotId {
        *self
            .indices
            .entry(value)
            .or_insert_with(|| b.slot("SystemInt32", Some(value.to_string()), None))
    }

    pub(super) fn emit(
        &mut self,
        b: &mut Builder<'_>,
        plan: &SnapshotPlan,
        remaining: SlotId,
        floor: i64,
        mut observer: Option<&mut SnapshotObserver<'_>>,
    ) -> Result<()> {
        let mut variants = std::mem::take(&mut self.list);
        // A set that another variant's set contains with at most SHARED_EXTRA more slots saves
        // those as well and shares its code, and two sets whose union is little larger than the
        // smaller one save the union: the extra slots are dead there, so their restored values are
        // never read. The sets come largest first, so what holds for the one that joins holds for
        // those that joined before.
        variants.sort_by_key(|variant| std::cmp::Reverse(variant.slots.len()));
        let mut kept: Vec<Variant> = Vec::new();
        let mut members: Vec<HashSet<SlotId>> = Vec::new();
        for variant in variants {
            let own = variant.slots.len();
            let window = members.len().saturating_sub(SHARED_WINDOW);
            let host = members.iter().skip(window).position(|host| {
                let extra = host.len().saturating_sub(own);
                if extra > SHARED_EXTRA.max(own / SHARED_PART) {
                    return false;
                }
                let new = variant.slots.iter().filter(|slot| !host.contains(slot));
                // One more than may be missing decides.
                let new = new.take(own / SHARED_PART + 1).count();
                (new == 0 && extra <= SHARED_EXTRA) || host.len() + new - own <= own / SHARED_PART
            });
            let host = host.map(|at| window + at);
            match host {
                Some(host) => {
                    for slot in variant.slots {
                        if members[host].insert(slot) {
                            kept[host].slots.push(slot);
                        }
                    }
                    kept[host].aliases.push(variant.save);
                }
                None => {
                    members.push(variant.slots.iter().copied().collect());
                    kept.push(variant);
                }
            }
        }
        let mut nulls = None;
        for variant in kept {
            let first_op = b.code.len();
            b.mark(variant.save);
            for alias in &variant.aliases {
                b.mark(*alias);
            }
            if let Some(observer) = observer.as_deref_mut() {
                for label in std::iter::once(&variant.save).chain(&variant.aliases) {
                    observer(*label, &variant.slots);
                }
            }
            let size = self.index(b, variant.slots.len() + 1);
            b.external(KnownExtern::ObjectCtor.signature(), &[size], plan.snapshot);
            let address = b.slot("SystemUInt32", Some("0".into()), None);
            b.relocations.push(LabelAddress {
                slot: address,
                label: variant.restore,
            });
            let first = self.index(b, 0);
            b.external_void(
                KnownExtern::ObjectSet.signature(),
                &[plan.snapshot, first, address],
            );
            for (at, slot) in variant.slots.iter().enumerate() {
                let index = self.index(b, at + 1);
                b.external_void(
                    KnownExtern::ObjectSet.signature(),
                    &[plan.snapshot, index, *slot],
                );
            }
            b.code.push(Instruction::Jump(plan.tail));
            b.mark(variant.restore);
            for (at, slot) in variant.slots.iter().enumerate() {
                let index = self.index(b, at + 1);
                self.load(b, plan, index, *slot, &mut nulls);
            }
            // The resumed job pays for the save that suspended it and for this restore, which
            // run once per suspension whatever the slice that follows does.
            let moved = b.code[first_op..]
                .iter()
                .filter(|op| !matches!(op, Instruction::Label(_)))
                .count();
            b.charge_transport(remaining, moved + plan.resume_cost, floor)?;
            b.copy(plan.empty, plan.restore);
            b.code.push(Instruction::JumpIndirect(plan.back));
        }
        Ok(())
    }

    fn load(
        &mut self,
        b: &mut Builder<'_>,
        plan: &SnapshotPlan,
        index: SlotId,
        slot: SlotId,
        nulls: &mut Option<(SlotId, SlotId)>,
    ) {
        let Some(kind) = b.heap[slot.0].ty.converted() else {
            b.external(
                KnownExtern::ObjectGet.signature(),
                &[plan.restore, index],
                slot,
            );
            return;
        };
        let boxed = b.slot("SystemObject", None, None);
        b.external(
            KnownExtern::ObjectGet.signature(),
            &[plan.restore, index],
            boxed,
        );
        let kind_name = kind.name();
        b.external(
            &typeudon_externs::signature(
                "SystemConvert",
                &format!("To{}", kind_name),
                &["SystemObject"],
                &format!("System{}", kind_name),
            ),
            &[boxed],
            slot,
        );
        if kind == Element::String {
            // Convert.ToString(object) turns a null into "", so a saved null is put back.
            let (null, null_string) = *nulls.get_or_insert_with(|| {
                (
                    b.slot("SystemObject", None, None),
                    b.slot("SystemString", None, None),
                )
            });
            let is_null = b.slot("SystemBoolean", None, None);
            b.external(
                KnownExtern::ReferenceEquals.signature(),
                &[boxed, null],
                is_null,
            );
            let kept = b.label();
            b.code
                .extend([Instruction::Push(is_null), Instruction::JumpIfFalse(kept)]);
            b.copy(null_string, slot);
            b.mark(kept);
        }
    }
}
