//! Cooperative suspension after complete VM operand groups. Instrumentation
//! has no source-visible effects and never yields with VM operands outstanding.
use super::*;
use crate::flow::{StackEffect, outside_labels, stack_effect};
use anyhow::{bail, ensure};
use typeudon_externs::KnownExtern;
#[path = "slicing_regions.rs"]
mod regions;
#[path = "slicing_snapshot.rs"]
mod snapshot;
pub use snapshot::{
    CallCause, CallEffect, Calls, LiveFallback, RelocationIndex, SnapshotPlan, entry_reads,
};

#[derive(Clone)]
pub struct AsyncRegion {
    pub start: LabelId,
    pub end: LabelId,
    pub save: LabelId,
    pub atomic: Vec<(LabelId, LabelId)>,
    /// Each guard and each jump to `save` keeps the slots live at it through a snapshot of its
    /// own, or every slot of the plan where the live ones are not known, and nothing reaches
    /// `save` any more.
    ///
    /// Why not code at `save` that keeps the whole frame for the points whose live slots are
    /// unknown: a restore that writes every slot of the frame is a write of each of them from an
    /// address the passes cannot follow, so no slot of a sliced function would have a single
    /// visible writer.
    pub snapshot: SnapshotPlan,
}

#[derive(Clone, Copy)]
pub struct AsyncBudget {
    pub remaining: SlotId,
    pub yielding: SlotId,
    pub awaiting: SlotId,
    pub current: SlotId,
    pub truth: SlotId,
    pub falsity: SlotId,
    pub index: SlotId,
    pub clock: Option<SliceClock>,
    /// Set when a call may enter a function with no job node (`current` is null): a guard that
    /// yields then allocates the node it stores its resume address in.
    pub lazy: Option<LazyNode>,
}

/// What a guard needs to allocate the job node of a function that was called without one.
#[derive(Clone, Copy)]
pub struct LazyNode {
    /// A cell that holds null, which `current` equals while the call has no node.
    pub empty: SlotId,
    /// The Int32 length of the node.
    pub length: SlotId,
    /// With a shared scheduler the node's last cell holds its owner: the Int32 index and the owner.
    pub owner: Option<(SlotId, SlotId)>,
}

/// A slice that ends by time. `start` is read when an event starts; a guard that finds the
/// budget spent reads the clock into `now` and, while less than `limit` seconds have passed,
/// takes a fresh `allowance` and runs on.
///
/// The clock is `Time.realtimeSinceStartupAsDouble`: the Single's step grows with uptime (about
/// 2 ms after eight hours, 8 ms after a day), which would make a 5 ms limit mean "up to 8 ms",
/// and Udon runs the Double read at the same cost.
#[derive(Clone, Copy)]
pub struct SliceClock {
    pub now: SlotId,
    pub start: SlotId,
    pub elapsed: SlotId,
    pub limit: SlotId,
    pub allowance: SlotId,
}

struct Group {
    labels: Vec<Instruction>,
    body: Vec<Instruction>,
    /// Where the body's first instruction was in the code the groups were cut from.
    at: usize,
}
fn groups(code: Vec<Instruction>) -> Result<Vec<Group>> {
    let mut groups = Vec::new();
    let mut current = Group {
        labels: vec![],
        body: vec![],
        at: 0,
    };
    for (at, instruction) in code.into_iter().enumerate() {
        let effect = stack_effect(&instruction);
        match effect {
            StackEffect::Label => {
                ensure!(current.body.is_empty(), "slice label has live VM operands");
                current.labels.push(instruction);
                continue;
            }
            StackEffect::UnloweredFrame => bail!("slice pass requires lowered frames"),
            StackEffect::Push => {}
            StackEffect::Consume(count) | StackEffect::Transfer(count) => {
                ensure!(
                    current.body.len() == count,
                    "slice instruction has unexpected VM operands"
                );
            }
        }
        if current.body.is_empty() {
            current.at = at;
        }
        current.body.push(instruction);
        if effect != StackEffect::Push {
            groups.push(current);
            current = Group {
                labels: vec![],
                body: vec![],
                at: 0,
            };
        }
    }
    ensure!(
        current.body.is_empty(),
        "slice region ends with live VM operands"
    );
    if !current.labels.is_empty() {
        groups.push(current);
    }
    Ok(groups)
}
/// Linear coalescing of verified zero-stack groups. Labels are entry points;
/// transfers end chunks even when their fallthrough would be adjacent.
fn chunks(groups: Vec<Group>, limit: usize) -> Vec<Group> {
    let mut chunks: Vec<Group> = Vec::new();
    for mut group in groups {
        let merge = chunks.last().is_some_and(|previous| {
            group.labels.is_empty()
                && !previous.body.is_empty()
                && previous.body.len() + group.body.len() <= limit
                && !matches!(
                    previous.body.last(),
                    Some(
                        Instruction::Jump(_)
                            | Instruction::JumpIfFalse(_)
                            | Instruction::JumpIndirect(_)
                            | Instruction::Return
                    )
                )
        });
        if merge {
            chunks.last_mut().unwrap().body.append(&mut group.body);
        } else {
            chunks.push(group);
        }
    }
    chunks
}
// Entry is the only preexisting code export; resume is constructed afterwards.
// Keep every relocation target, including targets reached only indirectly.
// Filter after grouping so no label can conceal a nonempty operand boundary.
fn retain_referenced_labels(groups: &mut Vec<Group>, referenced: &HashSet<LabelId>) {
    for group in groups.iter_mut() {
        group.labels.retain(|instruction| {
            matches!(instruction, Instruction::Label(label) if referenced.contains(label))
        });
    }
    groups.retain(|group| !group.labels.is_empty() || !group.body.is_empty());
}

struct Builder<'a> {
    code: Vec<Instruction>,
    heap: &'a mut Vec<HeapSlot>,
    relocations: &'a mut Vec<LabelAddress>,
    next: usize,
}
impl Builder<'_> {
    fn label(&mut self) -> LabelId {
        let label = LabelId(self.next);
        self.next += 1;
        label
    }
    fn slot(&mut self, ty: &str, value: Option<String>, name: Option<&str>) -> SlotId {
        let slot = SlotId(self.heap.len());
        self.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: name
                .map(str::to_owned)
                .unwrap_or_else(|| format!("__slice_{}", slot.0)),
            ty: ty.into(),
            initializer: value,
        });
        slot
    }
    fn int(&mut self, n: i64) -> SlotId {
        self.slot("SystemInt64", Some(n.to_string()), None)
    }
    fn copy(&mut self, a: SlotId, b: SlotId) {
        self.code.extend([
            Instruction::Push(a),
            Instruction::Push(b),
            Instruction::Copy,
        ]);
    }
    fn external(&mut self, name: &str, inputs: &[SlotId], output: SlotId) {
        self.code
            .extend(inputs.iter().copied().map(Instruction::Push));
        self.code.push(Instruction::Push(output));
        self.code
            .push(Instruction::Extern(name.into(), inputs.len() + 1));
    }
    fn external_void(&mut self, name: &str, inputs: &[SlotId]) {
        self.code
            .extend(inputs.iter().copied().map(Instruction::Push));
        self.code
            .push(Instruction::Extern(name.into(), inputs.len()));
    }
    /// Pays `cost` instructions of resumption work out of the slice budget. A budget that is already
    /// spent stays as it is, and the payment never takes one below `floor` (or below what it was, if
    /// that is less): a resumed job must be left room to run before it yields, or a restore dearer
    /// than the allowance would make every slice yield after a single group.
    fn charge_transport(&mut self, remaining: SlotId, cost: usize, floor: i64) -> Result<()> {
        const GREATER: &str = KnownExtern::Int64GreaterThan.signature();
        let one = self.int(1);
        let floor = self.int(floor);
        let flag = self.slot("SystemBoolean", Some("false".into()), None);
        let before = self.slot("SystemInt64", Some("0".into()), None);
        let (charge, done, keep) = (self.label(), self.label(), self.label());
        self.external(GREATER, &[one, remaining], flag);
        self.code
            .extend([Instruction::Push(flag), Instruction::JumpIfFalse(charge)]);
        self.code.push(Instruction::Jump(done));
        self.mark(charge);
        self.copy(remaining, before);
        let cost = self.int(i64::try_from(cost)?);
        self.external(
            KnownExtern::Int64Sub.signature(),
            &[remaining, cost],
            remaining,
        );
        self.external(GREATER, &[floor, remaining], flag);
        self.code
            .extend([Instruction::Push(flag), Instruction::JumpIfFalse(done)]);
        self.external(GREATER, &[floor, before], flag);
        self.code
            .extend([Instruction::Push(flag), Instruction::JumpIfFalse(keep)]);
        self.copy(before, remaining);
        self.code.push(Instruction::Jump(done));
        self.mark(keep);
        self.copy(floor, remaining);
        self.mark(done);
        Ok(())
    }

    fn mark(&mut self, label: LabelId) {
        self.code.push(Instruction::Label(label));
    }
}

/// The cells the code `apply_async` adds reads or writes, apart from those it allocates and the
/// slots it saves: what a pass that runs before the cut must take as read and written elsewhere.
pub fn cut_cells(regions: &[AsyncRegion], slots: &AsyncBudget) -> Vec<SlotId> {
    let mut cells = vec![
        slots.remaining,
        slots.yielding,
        slots.awaiting,
        slots.current,
        slots.truth,
        slots.falsity,
        slots.index,
    ];
    if let Some(lazy) = slots.lazy {
        cells.extend([lazy.empty, lazy.length]);
        cells.extend(
            lazy.owner
                .into_iter()
                .flat_map(|(index, owner)| [index, owner]),
        );
    }
    if let Some(clock) = slots.clock {
        cells.extend([
            clock.now,
            clock.start,
            clock.elapsed,
            clock.limit,
            clock.allowance,
        ]);
    }
    for plan in regions.iter().map(|region| &region.snapshot) {
        cells.extend([plan.snapshot, plan.restore, plan.back, plan.empty]);
    }
    cells.sort_unstable_by_key(|slot| slot.0);
    cells.dedup();
    cells
}

/// Selection at the guard. A modeled live set may include conservatively retained call-effect
/// slots; this does not claim a per-slot origin or that a slot is safe to remove.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardSelection {
    ModeledLiveSet,
    MissingGuardSet,
    WholePlan(LiveFallback),
}

/// Lowering-local identity only. A group offset is in the analyzed region before slicing, not a
/// stable source URL or an identity to join between different compiler modes. The address cell is
/// one the generated guard already needs; its value is a final PC only after relocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardTraceRow {
    /// A unique sourced extern in the first operand group after this guard. The
    /// file driver authenticates the linked position before displaying it as an anchor.
    pub following_origin: Option<u32>,
    pub region: LabelId,
    pub group_offset: usize,
    pub address_cell: SlotId,
    pub timed: bool,
    pub selection: GuardSelection,
    pub selected_slots: usize,
    /// For a modeled set only: how much of it calls account for.
    pub call_cause: Option<CallCause>,
    /// Where this guard sits in terms that do not depend on the slicing mode.
    pub site: Option<SiteKey>,
    /// Selected plus any extra mandatory slots, before sharing a physical save routine.
    pub requested_slots: usize,
    /// These roles come from the frame and the actual snapshot plan, never a heap name.
    pub return_address: Option<SlotRetention>,
    pub pending_exception: Option<SlotRetention>,
    /// Local identity of the chosen save entry, before variant sharing.
    #[doc(hidden)]
    pub save_label: LabelId,
    /// Snapshot fields excluding the restore-address header, after variant sharing.
    /// This is a layout width, not an instruction count.
    pub emitted_slots: Option<usize>,
}

/// A guard's position as a fingerprint of the region's instructions before slicing plus the
/// offset of the guard in them. Two guards of different compilations of one source denote the
/// same site only if their keys are equal, which holds when the slice mode changed nothing
/// before the cut and the groups were chunked alike. The fingerprint ignores slot and label
/// numbers and the operands of pushes and jumps, which a timed build shifts; two regions that differ
/// only there share a key, which the report then withholds, and the offset is no ordinal of the emitted order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SiteKey {
    pub region_shape: u64,
    pub offset: usize,
    /// Groups per chunk; the offsets of guards differ between chunk sizes.
    pub chunk: usize,
}

fn region_shape(code: &[Instruction]) -> u64 {
    // FNV-1a: stable across toolchains, unlike the standard hasher.
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let mut mix = |bytes: &[u8]| {
        for byte in bytes {
            hash = (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for op in code {
        match op {
            Instruction::Label(_) => mix(&[0]),
            Instruction::Push(_) => mix(&[1]),
            Instruction::Copy => mix(&[2]),
            Instruction::Extern(signature, count) => {
                mix(&[3]);
                mix(signature.as_str().as_bytes());
                mix(&count.to_le_bytes());
            }
            Instruction::Jump(_) => mix(&[4]),
            Instruction::JumpIfFalse(_) => mix(&[5]),
            Instruction::JumpIndirect(_) => mix(&[6]),
            Instruction::Return => mix(&[7]),
            Instruction::SaveFrame(_) => mix(&[8]),
            Instruction::RestoreFrame(_) => mix(&[9]),
        }
    }
    hash
}

/// Observed reason for a slot in the requested or shared snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotRetention {
    NotSaved,
    Modeled,
    WholePlan,
    Mandatory,
    SharedVariantPadding,
    Unmapped,
}

impl SlotRetention {
    fn requested(
        slot: SlotId,
        selected: &[SlotId],
        plan: &SnapshotPlan,
        selection: GuardSelection,
    ) -> Self {
        if plan.always.contains(&slot) {
            Self::Mandatory
        } else if !selected.contains(&slot) {
            Self::NotSaved
        } else if selection == GuardSelection::ModeledLiveSet {
            Self::Modeled
        } else {
            Self::WholePlan
        }
    }

    fn emitted(self, saved: bool) -> Self {
        match (self, saved) {
            (Self::NotSaved, true) => Self::SharedVariantPadding,
            (Self::NotSaved, false) => Self::NotSaved,
            (retained, true) => retained,
            (_, false) => Self::Unmapped,
        }
    }
}

/// Bounded diagnostic scratch; dropping a row never affects admission, analysis, or output.
#[derive(Default, Debug)]
pub struct GuardTrace {
    rows: Vec<GuardTraceRow>,
    omitted: usize,
    // The backend declares this role at the same point as the snapshot plan.
    pending_exception: Option<SlotId>,
}

impl GuardTrace {
    pub fn with_pending_exception(slot: SlotId) -> Self {
        Self {
            pending_exception: Some(slot),
            ..Self::default()
        }
    }
}

impl GuardTrace {
    pub fn rows(&self) -> &[GuardTraceRow] {
        &self.rows
    }

    pub fn omitted(&self) -> usize {
        self.omitted
    }

    fn push(&mut self, row: GuardTraceRow) {
        const LIMIT: usize = 8192;
        if self.rows.len() < LIMIT {
            self.rows.push(row);
        } else {
            self.omitted = self.omitted.saturating_add(1);
        }
    }
}

// A repeated start is not an identity, even if only one of the lowered occurrences
// receives a guard. Do not invent a disambiguating ordinal from the emitted order.
fn unique_extern_starts(code: &[Instruction]) -> Option<HashSet<u32>> {
    const LIMIT: usize = 32768;
    let mut count = HashMap::<u32, bool>::default();
    for op in code {
        if let Instruction::Extern(signature, _) = op
            && signature.origin.start < signature.origin.end
        {
            count
                .entry(signature.origin.start)
                .and_modify(|unique| *unique = false)
                .or_insert(true);
            if count.len() > LIMIT {
                return None;
            }
        }
    }
    Some(
        count
            .into_iter()
            .filter_map(|(start, unique)| unique.then_some(start))
            .collect(),
    )
}

fn following_origin(body: &[Instruction], unique: Option<&HashSet<u32>>) -> Option<u32> {
    let first = body.iter().find(|op| !matches!(op, Instruction::Push(_)))?;
    let Instruction::Extern(signature, _) = first else {
        return None;
    };
    (signature.origin.start < signature.origin.end && unique?.contains(&signature.origin.start))
        .then_some(signature.origin.start)
}

fn guard_slots<'a>(
    live: &'a Result<snapshot::LiveSets, LiveFallback>,
    offset: usize,
    plan: &'a [SlotId],
) -> (&'a [SlotId], GuardSelection) {
    match live {
        Ok(sets) => sets
            .guards
            .get(&offset)
            .map_or((plan, GuardSelection::MissingGuardSet), |slots| {
                (slots, GuardSelection::ModeledLiveSet)
            }),
        Err(cause) => (plan, GuardSelection::WholePlan(*cause)),
    }
}

/// Instrument only async bodies; every suspension leaves an empty VM operand stack.
#[allow(clippy::too_many_arguments)]
pub fn apply_async(
    code: &mut Vec<Instruction>,
    heap: &mut Vec<HeapSlot>,
    relocations: &mut Vec<LabelAddress>,
    next_label: &mut usize,
    regions: &[AsyncRegion],
    budget: u32,
    slots: AsyncBudget,
    extern_inputs: &HashMap<String, usize>,
    compile_budget: &typeudon_hir::budget::CompilationBudget,
) -> Result<()> {
    apply_async_with_trace(
        code,
        heap,
        relocations,
        next_label,
        regions,
        budget,
        slots,
        extern_inputs,
        compile_budget,
        None,
    )
}

/// Prototype diagnostic path: no new heap cells, labels, work charges or configuration. The
/// ordinary lowering entry point does not request a trace.
#[allow(clippy::too_many_arguments)]
pub fn apply_async_with_trace(
    code: &mut Vec<Instruction>,
    heap: &mut Vec<HeapSlot>,
    relocations: &mut Vec<LabelAddress>,
    next_label: &mut usize,
    regions: &[AsyncRegion],
    budget: u32,
    slots: AsyncBudget,
    extern_inputs: &HashMap<String, usize>,
    compile_budget: &typeudon_hir::budget::CompilationBudget,
    mut trace: Option<&mut GuardTrace>,
) -> Result<()> {
    ensure!(budget > 0, "slice budget must be positive");
    let labels: HashMap<_, _> = code
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match op {
            Instruction::Label(label) => Some((*label, i)),
            _ => None,
        })
        .collect();
    let bounds = region_bounds(code, &labels, regions)?;
    let referenced = referenced_labels(code, relocations, regions);
    let indirect = indirect_labels(relocations, regions);
    let unique_starts = trace.as_ref().and_then(|_| unique_extern_starts(code));
    // Why counts kept beside `code`: scanning and splicing it per region costs the whole program
    // every time, and a region's guards need the jump targets of the rest of the program.
    let mut jump_targets = count_jump_targets(code);
    let mut reloc_index = snapshot::RelocationIndex::default();
    let mut replacements = Vec::with_capacity(bounds.len());
    for (start, end, region) in bounds {
        let first_trace_row = trace.as_ref().map_or(0, |trace| trace.rows.len());
        let (save, atomic) = (region.save, &region.atomic);
        let original: Vec<_> = code[start..end].to_vec();
        remove_jump_targets(&mut jump_targets, &original);
        let plan = &region.snapshot;
        let analysed = original.clone();
        let shape = trace.as_ref().map(|_| region_shape(&analysed));
        let mut pieces = groups(original)?;
        retain_referenced_labels(&mut pieces, &referenced);
        let pieces = chunks(pieces, budget.min(64) as usize);
        let mut skip_guard =
            regions::guard_placement(&pieces, &indirect, budget.min(1024) as usize);
        let starts: HashSet<_> = atomic.iter().map(|(start, _)| *start).collect();
        let ends: HashSet<_> = atomic.iter().map(|(_, end)| *end).collect();
        let (protected, extra_cost, continuations) = protect_pieces(
            &pieces,
            &jump_targets,
            &mut skip_guard,
            &starts,
            &ends,
            &indirect,
        )?;
        // A guard cannot sit at an entry inside an atomic region (the return point of the child
        // call), so the region's guard pays for the path from it. Why not when that path makes
        // another call before a guard: its return would be an entry that the first entry's
        // path does not cover, and a loop through it would run unpaid.
        let entries: Vec<usize> = continuations.iter().map(|&(_, index)| index).collect();
        let mut charges =
            if regions::calls_before_a_guard(&pieces, &skip_guard, &protected, &entries, save) {
                None
            } else {
                regions::path_charges(&pieces, &skip_guard)
            };
        if let Some(charges) = &mut charges {
            for (entry, index) in continuations {
                charges[entry].debit += charges[index].potential;
            }
        }
        let wanted: HashSet<usize> = pieces
            .iter()
            .enumerate()
            .filter(|(index, piece)| {
                !skip_guard[*index] && !protected[*index] && !piece.body.is_empty()
            })
            .map(|(_, piece)| piece.at)
            .collect();
        reloc_index.sync(relocations);
        let live = snapshot::live_before(
            &analysed,
            region.start,
            region.save,
            plan,
            &reloc_index,
            extern_inputs,
            &wanted,
            compile_budget,
            trace.is_some(),
        );
        let mut b = Builder {
            code: vec![],
            heap,
            relocations,
            next: *next_label,
        };
        let mut variants = snapshot::Variants::default();
        let mut suspensions = 0;
        let one = b.int(1);
        let flag = b.slot("SystemBoolean", Some("false".into()), None);
        let mut adjustments = Vec::new();
        for (index, mut group) in pieces.into_iter().enumerate() {
            let boundary = group
                .labels
                .iter()
                .position(|label| matches!(label, Instruction::Label(id) if starts.contains(id)))
                .map(|index| index + 1)
                .unwrap_or(group.labels.len());
            let after_guard = group.labels.split_off(boundary);
            b.code.extend(group.labels);
            if group.body.is_empty() {
                b.code.extend(after_guard);
                continue;
            }
            if !skip_guard[index] && !protected[index] {
                let guard = b.label();
                let execute = b.label();
                b.mark(guard);
                b.external(
                    KnownExtern::Int64GreaterThan.signature(),
                    &[one, slots.remaining],
                    flag,
                );
                b.code
                    .extend([Instruction::Push(flag), Instruction::JumpIfFalse(execute)]);
                if let Some(clock) = slots.clock {
                    let out_of_time = b.label();
                    b.external(KnownExtern::Clock.signature(), &[], clock.now);
                    b.external(
                        KnownExtern::DoubleSub.signature(),
                        &[clock.now, clock.start],
                        clock.elapsed,
                    );
                    b.external(
                        KnownExtern::DoubleLess.signature(),
                        &[clock.elapsed, clock.limit],
                        flag,
                    );
                    b.code.extend([
                        Instruction::Push(flag),
                        Instruction::JumpIfFalse(out_of_time),
                    ]);
                    b.copy(clock.allowance, slots.remaining);
                    b.code.push(Instruction::Jump(execute));
                    b.mark(out_of_time);
                }
                if let Some(lazy) = slots.lazy {
                    let have = b.label();
                    b.external(
                        KnownExtern::ReferenceEquals.signature(),
                        &[slots.current, lazy.empty],
                        flag,
                    );
                    b.code
                        .extend([Instruction::Push(flag), Instruction::JumpIfFalse(have)]);
                    b.external(
                        KnownExtern::ObjectCtor.signature(),
                        &[lazy.length],
                        slots.current,
                    );
                    if let Some((index, owner)) = lazy.owner {
                        b.external_void(
                            KnownExtern::ObjectSet.signature(),
                            &[slots.current, index, owner],
                        );
                    }
                    b.mark(have);
                }
                let address = b.slot("SystemUInt32", Some("0".into()), None);
                b.relocations.push(LabelAddress {
                    slot: address,
                    label: guard,
                });
                b.external_void(
                    KnownExtern::ObjectSet.signature(),
                    &[slots.current, slots.index, address],
                );
                b.copy(slots.truth, slots.yielding);
                b.copy(slots.falsity, slots.awaiting);
                let (kept, selection) = guard_slots(&live, group.at, &plan.slots);
                let (target, requested_slots) = variants.save_label(&mut b, plan, kept);
                if let Some(trace) = trace.as_deref_mut() {
                    trace.push(GuardTraceRow {
                        following_origin: following_origin(&group.body, unique_starts.as_ref()),
                        region: region.start,
                        group_offset: group.at,
                        address_cell: address,
                        timed: slots.clock.is_some(),
                        selection,
                        selected_slots: kept.len(),
                        call_cause: live
                            .as_ref()
                            .ok()
                            .filter(|_| selection == GuardSelection::ModeledLiveSet)
                            .and_then(|sets| sets.causes.get(&group.at).copied()),
                        site: shape.map(|region_shape| SiteKey {
                            region_shape,
                            offset: group.at,
                            chunk: budget.min(64) as usize,
                        }),
                        requested_slots,
                        return_address: Some(SlotRetention::requested(
                            plan.return_address,
                            kept,
                            plan,
                            selection,
                        )),
                        pending_exception: trace
                            .pending_exception
                            .map(|slot| SlotRetention::requested(slot, kept, plan, selection)),
                        save_label: target,
                        emitted_slots: None,
                    });
                }
                b.code.push(Instruction::Jump(target));
                b.mark(execute);
            }
            if !protected[index] && (charges.is_none() || !skip_guard[index]) {
                let debit = charges
                    .as_ref()
                    .map_or(group.body.len() + extra_cost[index], |values| {
                        values[index].debit
                    });
                let cost = b.int(i64::try_from(debit)?);
                b.external(
                    KnownExtern::Int64Sub.signature(),
                    &[slots.remaining, cost],
                    slots.remaining,
                );
            }
            b.code.extend(after_guard);
            for mut op in group.body {
                if let Some(values) = &charges
                    && let Instruction::JumpIfFalse(target) = op
                    && values[index].when_false > 0
                {
                    let shim = b.label();
                    adjustments.push((shim, target, values[index].when_false));
                    op = Instruction::JumpIfFalse(shim);
                }
                if let Instruction::Jump(label) = &op
                    && *label == save
                {
                    let kept = live
                        .as_ref()
                        .ok()
                        .and_then(|sets| sets.suspends.get(suspensions))
                        .unwrap_or(&plan.slots);
                    op = Instruction::Jump(variants.save_label(&mut b, plan, kept).0);
                    suspensions += 1;
                }
                let conditional = matches!(op, Instruction::JumpIfFalse(_));
                b.code.push(op);
                if conditional
                    && let Some(values) = &charges
                    && values[index].when_true > 0
                {
                    let extra = b.int(i64::try_from(values[index].when_true)?);
                    b.external(
                        KnownExtern::Int64Sub.signature(),
                        &[slots.remaining, extra],
                        slots.remaining,
                    );
                }
            }
        }
        for (label, target, amount) in adjustments {
            b.mark(label);
            let extra = b.int(i64::try_from(amount)?);
            b.external(
                KnownExtern::Int64Sub.signature(),
                &[slots.remaining, extra],
                slots.remaining,
            );
            b.code.push(Instruction::Jump(target));
        }
        let pending_exception = trace.as_ref().and_then(|trace| trace.pending_exception);
        let region_rows = match trace.as_deref_mut() {
            Some(trace) => &mut trace.rows[first_trace_row..],
            None => &mut [],
        };
        emit_variants(
            &mut variants,
            &mut b,
            plan,
            slots.remaining,
            i64::from(budget / 2).max(1),
            pending_exception,
            region_rows,
        )?;
        *next_label = b.next;
        add_jump_targets(&mut jump_targets, &b.code);
        replacements.push((start, end, b.code));
    }
    *code = splice_replacements(code, replacements);
    Ok(())
}

/// The code range of each async region with its region, last first, so a splice does not move the next.
fn region_bounds<'r>(
    code: &[Instruction],
    labels: &HashMap<LabelId, usize>,
    regions: &'r [AsyncRegion],
) -> Result<Vec<(usize, usize, &'r AsyncRegion)>> {
    let mut bounds = Vec::with_capacity(regions.len());
    for region in regions {
        let start = *labels
            .get(&region.start)
            .context("async slice entry missing")?;
        let end = *labels.get(&region.end).context("async slice end missing")?;
        ensure!(start < end, "invalid async slice range");
        ensure!(
            matches!(code.get(end + 1), Some(Instruction::JumpIndirect(_))),
            "async slice has no final return"
        );
        bounds.push((start, end + 2, region));
    }
    bounds.sort_unstable_by_key(|(start, _, _)| std::cmp::Reverse(*start));

    Ok(bounds)
}

fn count_jump_targets(code: &[Instruction]) -> HashMap<LabelId, usize> {
    let mut targets = HashMap::default();
    add_jump_targets(&mut targets, code);
    targets
}

fn add_jump_targets(targets: &mut HashMap<LabelId, usize>, code: &[Instruction]) {
    for label in code.iter().filter_map(jump_target) {
        *targets.entry(label).or_insert(0) += 1;
    }
}

/// Puts each `(start, end, piece)` in place of `code[start..end]`; the regions were taken last
/// first, so the pieces come in reverse order of position.
fn splice_replacements(
    code: &[Instruction],
    replacements: Vec<(usize, usize, Vec<Instruction>)>,
) -> Vec<Instruction> {
    let mut rebuilt = Vec::with_capacity(code.len());
    let mut taken = 0;
    for (start, end, piece) in replacements.into_iter().rev() {
        rebuilt.extend_from_slice(&code[taken..start]);
        rebuilt.extend(piece);
        taken = end;
    }
    rebuilt.extend_from_slice(&code[taken..]);
    rebuilt
}

fn jump_target(op: &Instruction) -> Option<LabelId> {
    match op {
        Instruction::Jump(label) | Instruction::JumpIfFalse(label) => Some(*label),
        _ => None,
    }
}

fn remove_jump_targets(targets: &mut HashMap<LabelId, usize>, code: &[Instruction]) {
    for label in code.iter().filter_map(jump_target) {
        if let Some(count) = targets.get_mut(&label) {
            *count -= 1;
            if *count == 0 {
                targets.remove(&label);
            }
        }
    }
}

/// The labels some jump, relocation or atomic range names.
fn referenced_labels(
    code: &[Instruction],
    relocations: &[LabelAddress],
    regions: &[AsyncRegion],
) -> HashSet<LabelId> {
    let mut referenced: HashSet<_> = relocations.iter().map(|r| r.label).collect();
    for op in code.iter() {
        if let Instruction::Jump(label) | Instruction::JumpIfFalse(label) = op {
            referenced.insert(*label);
        }
    }
    for region in regions {
        referenced.extend(region.atomic.iter().flat_map(|(start, end)| [*start, *end]));
    }
    referenced
}

/// The labels an indirect jump can reach.
fn indirect_labels(relocations: &[LabelAddress], regions: &[AsyncRegion]) -> HashSet<LabelId> {
    let mut indirect = outside_labels(relocations, &[]);
    indirect.extend(
        regions
            .iter()
            .flat_map(|region| region.atomic.iter().map(|(_, end)| *end)),
    );
    indirect
}

/// Which pieces lie inside an atomic region, what they add to the region's guard, and the entries
/// the region's guard pays for.
/// Protected flags, extra cost and continuation pairs of the pieces.
type ProtectedPieces = (Vec<bool>, Vec<usize>, Vec<(usize, usize)>);

fn protect_pieces(
    pieces: &[Group],
    outside_targets: &HashMap<LabelId, usize>,
    skip_guard: &mut [bool],
    starts: &HashSet<LabelId>,
    ends: &HashSet<LabelId>,
    indirect: &HashSet<LabelId>,
) -> Result<ProtectedPieces> {
    let mut protected = Vec::with_capacity(pieces.len());
    let mut extra_cost = vec![0usize; pieces.len()];
    let from_outside = regions::entered_from_outside(pieces);
    let mut continuations = Vec::new();
    // Why a stack and not the outermost region alone: an entry is charged to the innermost
    // region around it, whose guard is the last one passed before the entry and so runs as
    // often as the entry does.
    let mut open = Vec::new();
    for (index, piece) in pieces.iter().enumerate() {
        let mut begins = false;
        // Why a region that starts inside another has no guard of its own: the guard could
        // yield in the middle of the outer region, which runs to its end without a yield.
        let mut nested = false;
        for label in &piece.labels {
            if let Instruction::Label(id) = label {
                if ends.contains(id) {
                    open.pop().context("unbalanced atomic region end")?;
                }
                if starts.contains(id) {
                    nested |= open.last().is_some_and(|&outer| outer != index);
                    open.push(index);
                    begins = true;
                }
            }
        }
        let inside = !open.is_empty() && (!begins || nested);
        protected.push(inside);
        if begins && !nested {
            skip_guard[index] = false;
        }
        if inside {
            skip_guard[index] = true;
            extra_cost[open[0]] += piece.body.len();
            let entered = from_outside[index]
                || piece.labels.iter().any(|label| {
                    matches!(label, Instruction::Label(label)
                        if indirect.contains(label) || outside_targets.contains_key(label))
                });
            if entered {
                // A nested start is its own last open entry, so its path is paid by the one around it.
                let payer = if nested {
                    open.len() - 2
                } else {
                    open.len() - 1
                };
                continuations.push((open[payer], index));
            }
        }
    }
    ensure!(open.is_empty(), "unbalanced atomic region start");
    Ok((protected, extra_cost, continuations))
}

fn emit_variants(
    variants: &mut snapshot::Variants,
    b: &mut Builder<'_>,
    plan: &SnapshotPlan,
    remaining: SlotId,
    floor: i64,
    pending_exception: Option<SlotId>,
    rows: &mut [GuardTraceRow],
) -> Result<()> {
    if rows.is_empty() {
        return variants.emit(b, plan, remaining, floor, None);
    }
    // Only collect the labels of bounded, recorded rows from this region. A suspension can
    // supply the larger shared variant even if that suspension has no diagnostic row.
    let mut saved: HashMap<_, _> = rows.iter().map(|row| (row.save_label, None)).collect();
    variants.emit(
        b,
        plan,
        remaining,
        floor,
        Some(&mut |label, slots| {
            if let Some(observed) = saved.get_mut(&label) {
                *observed = Some((
                    slots.len(),
                    slots.contains(&plan.return_address),
                    pending_exception.is_some_and(|slot| slots.contains(&slot)),
                ));
            }
        }),
    )?;
    for row in rows {
        if let Some(Some((width, return_address, pending))) = saved.get(&row.save_label) {
            row.emitted_slots = Some(*width);
            row.return_address = row
                .return_address
                .map(|value| value.emitted(*return_address));
            row.pending_exception = row.pending_exception.map(|value| value.emitted(*pending));
        } else {
            row.return_address = row.return_address.map(|_| SlotRetention::Unmapped);
            row.pending_exception = row.pending_exception.map(|_| SlotRetention::Unmapped);
        }
    }
    Ok(())
}
