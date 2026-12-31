//! Loads an array's descriptor cell once before a loop that reads it in every iteration.
//!
//! An element read of an array loads the cell that holds its length and the cell that holds its
//! backing storage from the descriptor (a `SystemObjectArray`) each time, so a loop that reads
//! `board[i]` pays two extern calls per read for cells that do not change while the loop runs.
//! The load moves out of the loop to where it is entered, and the loads in the loop go.
//!
//! The move is made only when nothing in the loop can change what the load returns or what its
//! result cell held: the descriptor and the index cells are written nowhere in the loop, no extern
//! in the loop can store into an object array or call back into the program, the loop has no call
//! or return, every write to the result cell in the loop is the same load, and the result cell is
//! dead where the loop is entered and wherever it is left. A loop is the blocks that reach a back
//! edge, an edge to a block that dominates its source, without passing its header. Stores on the
//! paths that leave the loop are not in it. A loop is taken only when its header is its only
//! entry. One block outside it, which continues nowhere else, enters it, and the load goes at the
//! end of that block. Otherwise the load goes at the top of the header, which every way into the
//! loop passes, and the edges that return to the loop jump past it. Back edges that share a
//! header are told apart, so a loop that the code around it re-enters at the same label is hoisted
//! without the stores of that code.
//!
//! Why the load may run when the loop would not have: the descriptor is the cell of an array the
//! program checked to be present when it emitted the read (`array receiver must be present`), so
//! reading its fixed cells cannot fault, and a read the loop never reaches takes the same value
//! unobserved because the result cell is dead around the loop.
//!
//! Why the loads are guarded all the same: the descriptor can be missing or short at the point the
//! loop is entered, where the program has yet to test it. The guard goes where `present_arrays`
//! proves the descriptor is built, written and long enough on every path to the loop. `unguard`
//! removes more once the values have been forwarded.
mod guard_shape;
mod repeated;
mod unguard;

use super::facts::{Faults, effect};
use super::facts::{Parts, Unit};
use super::flow::{Dominators, Graph, Group};
use super::object_sites::{ArrayWrite, Sites, array_write, store_may_change};
use super::present_arrays::{Env, Presence};
use super::*;
use crate::facts::cells::int_literal;
use crate::flow::{back_edges, loop_body};
use typeudon_externs::KnownExtern;
use typeudon_hir::diagnostics::Diagnostics;

/// The cells of the object arrays a loop may store into, or `None` where it runs an extern that
/// may change an array's elements in a way this cannot name: a store into an object array is named
/// by its array, an allocation changes no existing array, and an extern that takes and gives only
/// primitives, strings and arrays of primitives and cannot call back into the program reaches no
/// object array.
fn object_array_stores<'a>(
    code: &[Instruction],
    heap: &[HeapSlot],
    groups: impl Iterator<Item = &'a Group>,
) -> Option<Vec<SlotId>> {
    let mut stores = Vec::new();
    for group in groups {
        let Instruction::Extern(signature, _) = &code[group.end] else {
            continue;
        };
        let pushed: Vec<SlotId> = code[group.start..group.end]
            .iter()
            .filter_map(|instruction| match instruction {
                Instruction::Push(slot) => Some(*slot),
                _ => None,
            })
            .collect();
        match array_write(signature.as_str(), &pushed, |slot| {
            heap[slot.0].ty.is_plain()
        }) {
            ArrayWrite::Nothing => {}
            ArrayWrite::Element { array, .. } => stores.push(array),
            ArrayWrite::Anything => return None,
        }
    }
    Some(stores)
}

/// Whether `array` may be an object that one of `stores` stores into. An analysis that fails keeps
/// the load where it is.
fn stored_into(
    sites: &mut Option<Option<Sites>>,
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
    array: SlotId,
    stores: &[SlotId],
) -> bool {
    let sites = sites
        .get_or_insert_with(|| Sites::analyze(code, heap, exported, extern_inputs))
        .as_ref();

    stores
        .iter()
        .any(|store| store_may_change(sites, (*store, None), (array, None)))
}

/// The source of an element read, by the cell it writes, for a read that an earlier round moved:
/// the moved instruction carries no source of its own. Why not give it one: the source map is
/// built from the origins of the code, which `--why` must not change.
type Carried = HashMap<SlotId, hir::Origin>;

/// Records for `--why` that the work of the extern at `at` stays in its loop. A site made by a
/// pass has no source construct and is not reported, unless `carried` names it.
fn decline(
    diagnostics: &Diagnostics,
    code: &[Instruction],
    carried: &Carried,
    at: usize,
    reason: impl FnOnce() -> String,
) {
    if !diagnostics.missed.enabled() {
        return;
    }
    let Some((origin, copy)) = site_origin(code, carried, at) else {
        return;
    };
    diagnostics.missed.record_copy(
        "hoist",
        origin,
        format!(
            "array element read not hoisted out of its loop: {}",
            reason()
        ),
        None,
        copy,
    );
}

/// The source of the element read whose extern is at `at`, and which emitted copy it is: the
/// cell the read writes, which differs between the copies of an inlined function.
fn site_origin(code: &[Instruction], carried: &Carried, at: usize) -> Option<(hir::Origin, usize)> {
    let Instruction::Extern(signature, _) = &code[at] else {
        return None;
    };
    let Some(Instruction::Push(result)) = code.get(at.checked_sub(1)?) else {
        return None;
    };
    if signature.origin.start < signature.origin.end {
        return Some((signature.origin, result.0 + 1));
    }
    carried.get(result).map(|origin| (*origin, result.0 + 1))
}

/// `decline` for every element read in the blocks of a loop, for a reason that holds for the loop.
fn decline_loop(
    diagnostics: &Diagnostics,
    code: &[Instruction],
    carried: &Carried,
    bounds: &[usize],
    blocks: &[usize],
    reason: &str,
) {
    if !diagnostics.missed.enabled() {
        return;
    }
    for block in blocks {
        for at in bounds[*block]..bounds[*block + 1] {
            if matches!(&code[at], Instruction::Extern(signature, 3) if signature.as_str() == KnownExtern::ObjectGet.signature())
            {
                decline(diagnostics, code, carried, at, || reason.to_owned());
            }
        }
    }
}

/// The guards one `hoist` placed, for `unguard`.
pub struct Guards(Vec<guard_shape::Guard>);

/// Removes the tests of the guards that the code as it now stands proves cannot fail.
pub fn unguard(unit: &mut Unit, guards: &Guards) {
    unguard::mark(unit, &guards.0);
}

/// Takes out the tests `unguard` marked. No pass may need them after this.
pub fn drop_marked_tests(code: &mut Vec<Instruction>) {
    unguard::delete(code);
}

/// `labels` is the count of labels the code has used, which the guard around a hoisted load takes
/// the next of.
pub fn hoist(unit: &mut Unit, diagnostics: &Diagnostics) -> Guards {
    let labels_used = unit.labels();
    let mut rounds = Rounds {
        labels: labels_used,
        ..Rounds::default()
    };
    // A load hoisted out of an inner loop sits in a block of the loop around it, which may take it
    // out in turn, and a load of what that load read follows it one round later. Why a bound that
    // is not small: a nest of loops and a chain of descriptors each take a round, and a load that
    // stops half way out of the nest runs once a pass of the loop it stops in.
    let mut every_hoisted = HashSet::<hir::Origin>::default();
    for _ in 0..16 {
        // Why per round: a loop that declined a read in one round can have it taken out by the
        // loop around it in the next, but a decline made in the round that hoisted it may be of
        // an enclosing loop that still runs the read.
        let declined = diagnostics.missed.mark();
        rounds.hoisted.clear();
        let changed = hoist_once(unit, &mut rounds, diagnostics);
        diagnostics
            .missed
            .retract("hoist", &rounds.hoisted, declined);
        every_hoisted.extend(rounds.hoisted.iter().map(|(origin, _)| *origin));
        if !changed {
            break;
        }
    }
    diagnostics.missed.retract_origins("hoist", &every_hoisted);
    unit.set_labels(rounds.labels);
    repeated::drop_loads(unit, &rounds.guards);
    Guards(rounds.guards)
}

/// What the rounds of one `hoist` share.
#[derive(Default)]
struct Rounds {
    /// A read moved before its original guards can return a different representation on
    /// paths where it never ran. Neither its static slot type nor a null/length test on
    /// its receiver proves that a subsequent operation accepts that representation.
    speculative: HashSet<SlotId>,
    labels: usize,
    /// The guards placed around hoisted loads, which `repeated` reads.
    guards: Vec<guard_shape::Guard>,
    /// Why kept across rounds: a round writes no cell that was unwritten before (a hoisted load
    /// writes the cell it already wrote, and the guard writes only new cells, which hold no
    /// initial value), so the cells that are constants stay the same.
    constant_indices: Option<HashSet<SlotId>>,
    /// The sources of the element reads that a round took out of a loop.
    hoisted: HashSet<(hir::Origin, usize)>,
    carried: Carried,
    /// Why kept across rounds: a round moves loads and scalar operations and adds guards that only
    /// read, so the stores into object arrays and the cells they reach are the ones the first
    /// round saw, and the whole-program analysis costs as much as the rest of a round.
    object_sites: Option<Option<Sites>>,
}

fn hoist_once(unit: &mut Unit, rounds: &mut Rounds, diagnostics: &Diagnostics) -> bool {
    // Why not look inside a frame operation: it reads and writes the frame's cells without
    // naming them, so the liveness below would miss a read.
    if unit.code().iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return false;
    }
    let mut flow = Graph::clone(&unit.graph(false));
    let blocks = flow.bounds.len() - 1;
    flow.link_calls(unit.code(), unit.relocations(), unit.entries());
    // The callee of each call and the point it returns to.
    let mut callees = HashMap::<usize, Vec<usize>>::default();
    let mut call_edges = HashSet::<(usize, usize)>::default();
    flow.connect_call_sites();
    for calls in &flow.calls {
        for &(site, callee) in calls {
            callees.entry(site).or_default().push(callee);
            call_edges.insert((site, callee));
        }
    }
    let after = flow.returns();
    let mut reached = HashMap::<usize, Vec<usize>>::default();
    let loops = natural_loops(
        diagnostics,
        unit.code(),
        &rounds.carried,
        &flow,
        &call_edges,
        blocks,
    );

    if loops.is_empty() {
        return false;
    }
    // No liveness or operand groups are needed in a segment without a loop.
    let graph = unit.graph(true);
    let per_block = unit.block_groups();
    // Why taken out: the round passes `rounds` on whole.
    let flags = unit.constants();
    let constant_indices = rounds.constant_indices.take().unwrap_or_else(|| {
        let flags = unit.constants();
        let heap = unit.heap();
        (0..heap.len())
            .map(SlotId)
            .filter(|slot| {
                heap[slot.0].ty == SlotType::INT32
                    && int_literal(heap, &flags, *slot).is_some_and(|index| index >= 0)
            })
            .collect()
    });
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        ..
    } = unit.edit();
    // The cells a loop writes are the ones whose liveness is asked.
    let mut wanted = vec![false; heap.len()];
    for body in &loops {
        for block in &body.blocks {
            for group in &per_block[*block] {
                for slot in &group.writes {
                    if let Some(flag) = wanted.get_mut(slot.0) {
                        *flag = true;
                    }
                }
            }
        }
    }
    let mut live = Liveness::new(code, &graph, blocks, &per_block, wanted);
    let mut presence = None::<Presence>;
    let mut guard = None::<(SlotId, SlotId, SlotId)>;
    let mut inserts = HashMap::<usize, Vec<Instruction>>::default();
    let mut removed = HashSet::<usize>::default();
    let mut retargets = Vec::<(usize, LabelId)>::new();
    let mut used = HashSet::<usize>::default();
    for body in loops {
        let header = body.header;
        let Some(before) = body.entry else { continue };
        if body.blocks.iter().any(|block| used.contains(block)) || used.contains(&before) {
            continue;
        }
        // What the calls in the loop run is part of what the loop does.
        let mut callee_blocks = HashSet::<usize>::default();
        for block in &body.blocks {
            for callee in callees.get(block).into_iter().flatten() {
                callee_blocks.extend(
                    reached
                        .entry(*callee)
                        .or_insert_with(|| flow.reach_via(&after, *callee))
                        .iter()
                        .copied(),
                );
            }
        }
        callee_blocks.retain(|block| body.blocks.binary_search(block).is_err());
        let confined = |extern_ok: &dyn Fn(&str) -> bool| {
            body.blocks.iter().chain(&callee_blocks).all(|block| {
                let inside = !callee_blocks.contains(block);
                code[graph.bounds[*block]..graph.bounds[*block + 1]]
                    .iter()
                    .all(|instruction| match instruction {
                        Instruction::JumpIndirect(_) => !inside,
                        Instruction::Return
                        | Instruction::SaveFrame(_)
                        | Instruction::RestoreFrame(_) => false,
                        Instruction::Extern(signature, _) => extern_ok(signature.as_str()),
                        _ => true,
                    })
            })
        };
        // Why two checks: an extern that may store into an object array only keeps the element
        // reads in the loop; the scalar operations it leaves alone depend on the cells the loop
        // writes, which `writers` already counts.
        let structured = confined(&|_| true);
        let strict = confined(&|signature: &str| effect(signature).leaves_object_arrays);
        // Why the stores are named: a loop that stores into one array leaves the descriptors of
        // arrays that are not that object alone, so only a load that may read the stored array
        // stays.
        let stores = if strict || !structured {
            Some(Vec::new())
        } else {
            object_array_stores(
                code,
                heap,
                body.blocks
                    .iter()
                    .chain(&callee_blocks)
                    .flat_map(|block| &per_block[*block]),
            )
        };
        let loads_stay = stores.is_none();
        let stores = stores.unwrap_or_default();
        // Why the sources of a store's array cell: a helper that grows any array takes it in a
        // cell that every caller fills, so the cell can hold all of them, while the loop that
        // calls it fills the cell from one. A cell the loop writes before it reads it holds only
        // what the loop copies into it.
        let mut stored_from = Vec::<SlotId>::new();
        for store in &stores {
            let mut sources = Vec::new();
            // Why a write in the loop itself: liveness is computed for the cells it writes.
            let written_here = body.blocks.iter().any(|block| {
                per_block[*block]
                    .iter()
                    .any(|group| group.writes.contains(store))
            });

            if written_here && !live.live_in(header, *store) {
                let writers = || {
                    body.blocks
                        .iter()
                        .chain(&callee_blocks)
                        .flat_map(|block| &per_block[*block])
                        .filter(|group| group.writes.contains(store))
                };

                if writers().all(|group| matches!(code[group.end], Instruction::Copy)) {
                    sources.extend(writers().map(|group| group.reads[0]));
                }
            }
            if sources.is_empty() {
                sources.push(*store);
            }
            stored_from.extend(sources);
        }
        if (!structured || loads_stay) && diagnostics.missed.enabled() {
            let reason = body
                .blocks
                .iter()
                .chain(&callee_blocks)
                .find_map(|block| {
                    let inside = !callee_blocks.contains(block);
                    code[graph.bounds[*block]..graph.bounds[*block + 1]]
                        .iter()
                        .find_map(|instruction| match instruction {
                            Instruction::JumpIndirect(_) if inside => {
                                Some("the loop calls a function or jumps indirectly".to_owned())
                            }
                            Instruction::Return => Some("the loop returns".to_owned()),
                            Instruction::Extern(signature, _)
                                if !effect(signature.as_str()).leaves_object_arrays =>
                            {
                                Some(format!(
                                    "the loop calls `{}`, which may store into an array or call back into the program",
                                    signature.as_str()
                                ))
                            }
                            _ => None,
                        })
                })
                .unwrap_or_default();
            decline_loop(
                diagnostics,
                code,
                &rounds.carried,
                &graph.bounds,
                &body.blocks,
                &reason,
            );
        }
        if !structured {
            continue;
        }
        let latches: Vec<usize> = body
            .blocks
            .iter()
            .copied()
            .filter(|block| flow.successors[*block].contains(&header))
            .collect();
        let every_iteration = every_iteration_blocks(&body, &latches, &flow);
        let mut scan = scan_loop(code, &per_block, &body, &callee_blocks, &every_iteration);
        let hoisted_pure = hoist_pure(
            &scan,
            &body,
            &every_iteration,
            code,
            heap,
            exported,
            &rounds.speculative,
            &mut live,
            &per_block,
            &mut inserts,
            &mut removed,
        );
        if loads_stay {
            scan.loads.clear();
        }
        let hoisted = hoist_loads(
            &mut scan,
            &stored_from,
            &body,
            &flow,
            &per_block,
            &mut live,
            code,
            heap,
            exported,
            extern_inputs,
            &constant_indices,
            &flags,
            rounds,
            diagnostics,
            &mut inserts,
            &mut removed,
        );
        if hoisted.is_empty() && !hoisted_pure {
            continue;
        }
        used.extend(body.blocks.iter().copied());
        used.insert(before);
        // Why the loads are guarded: an object array is also an object with a few fields, or the
        // backing storage of an array that a test in the loop finds empty, and a load run before
        // the loop would fault on a missing or short one. Where the guard fails the loop never
        // reads the results: its own loads ran only after such a test, and the length of a
        // `System` array never changes, so a load that ran in the loop passes the guard.
        let at = body.insert;
        place_loads(
            hoisted,
            before,
            &body,
            code,
            heap,
            exported,
            extern_inputs,
            &flow,
            &per_block,
            &flags,
            &mut rounds.object_sites,
            &mut rounds.labels,
            &mut rounds.guards,
            &mut presence,
            &mut guard,
            &mut inserts,
        );
        if !body.retarget.is_empty() {
            let top = LabelId(rounds.labels);
            rounds.labels += 1;
            inserts.entry(at).or_default().push(Instruction::Label(top));
            retargets.extend(body.retarget.iter().map(|jump| (*jump, top)));
        }
    }
    rounds.constant_indices = Some(constant_indices);
    if inserts.is_empty() {
        return false;
    }
    apply_edits(code, retargets, inserts, removed);
    true
}

/// Moves the scalar operations of the loop whose operands it never changes to where the loop is
/// entered. Answers whether it moved any.
#[allow(clippy::too_many_arguments)]
fn hoist_pure(
    scan: &LoopScan,
    body: &Loop,
    every_iteration: &HashSet<usize>,
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    speculative: &HashSet<SlotId>,
    live: &mut Liveness,
    per_block: &[Vec<Group>],
    inserts: &mut HashMap<usize, Vec<Instruction>>,
    removed: &mut HashSet<usize>,
) -> bool {
    let header = body.header;
    let LoopScan {
        written,
        writers,
        foreign_cells,
        reenters,
        ..
    } = scan;
    let mut hoisted_pure = false;
    // Only a block every iteration runs: one that every path from the header to a back edge
    // passes through, so a loop that runs once or never pays for no more than it saves.
    let mut candidates = Vec::<(usize, usize, Vec<SlotId>, SlotId)>::new();
    for block in &body.blocks {
        if !every_iteration.contains(block) {
            continue;
        }
        // Why only the groups before the first one that is not a scalar operation: the loop
        // runs its header first on entry, so a conversion that can fault is moved ahead of
        // nothing but operations that cannot.
        let mut leading = *block == header;
        for group in &per_block[*block] {
            let movable = match &code[group.end] {
                Instruction::Extern(signature, _) => {
                    let infallible = effect(signature.as_str()).pure_scalar();
                    if !infallible
                        && !(leading && (effect(signature.as_str()).faults == Faults::Narrowing))
                    {
                        leading = false;
                    }
                    infallible || leading
                }
                _ => {
                    leading = false;
                    false
                }
            };
            if let Instruction::Extern(_, count) = &code[group.end]
                && movable
                && group.end - group.start == *count
                && group.writes.len() == 1
                && group.reads.len() + 1 == *count
                && (group.start..group.end).all(|index| matches!(code[index], Instruction::Push(_)))
            {
                candidates.push((group.start, group.end, group.reads.clone(), group.writes[0]));
            }
        }
    }
    let mut chosen = Vec::<usize>::new();
    let mut is_chosen = vec![false; candidates.len()];
    let mut invariant = HashSet::<SlotId>::default();
    let mut progress = true;
    while progress {
        progress = false;
        for (index, (_, _, reads, result)) in candidates.iter().enumerate() {
            if is_chosen[index]
                || writers.get(result) != Some(&1)
                || foreign_cells.contains(result)
                || exported.contains(heap[result.0].symbol.as_str())
                || reads.contains(result)
                || reads.iter().any(|slot| speculative.contains(slot))
                // Why exported cells too: another behaviour can set one while the program runs
                // its event, with no store in this program.
                || (*reenters
                    && reads
                        .iter()
                        .any(|slot| exported.contains(heap[slot.0].symbol.as_str())))
                || reads
                    .iter()
                    .any(|slot| written.contains(slot) && !invariant.contains(slot))
                || live.live_in(header, *result)
                || body.exits.iter().any(|exit| live.live_in(*exit, *result))
            {
                continue;
            }
            chosen.push(index);
            is_chosen[index] = true;
            invariant.insert(*result);
            progress = true;
        }
    }
    if !chosen.is_empty() {
        // Not sorted by position: a product may read another hoisted result placed later in the
        // code, and `chosen` is already in dependency order.
        let moved = inserts.entry(body.insert).or_default();
        for index in &chosen {
            let (start, end, _, _) = candidates[*index];
            moved.extend(code[start..=end].iter().map(crate::claims::unclaimed));
            removed.extend(start..=end);
        }
        hoisted_pure = true;
    }
    hoisted_pure
}

/// What one pass over the blocks of a loop and of the functions it calls finds.
struct LoopScan {
    written: HashSet<SlotId>,
    loads: HashMap<SlotId, Vec<(usize, usize, SlotId, SlotId)>>,
    foreign: HashSet<SlotId>,
    leading_loads: HashSet<usize>,
    copy_writes: HashMap<SlotId, Vec<(usize, usize, SlotId)>>,
    store_sites: Vec<StoreSite>,
    writers: HashMap<SlotId, usize>,
    foreign_cells: HashSet<SlotId>,
    /// Whether an extern of the loop or its callees can run project code.
    reenters: bool,
}

/// The cells the loop writes, the element reads and copies it runs, and the stores into object arrays.
fn scan_loop(
    code: &[Instruction],
    per_block: &[Vec<Group>],
    body: &Loop,
    callee_blocks: &HashSet<usize>,
    every_iteration: &HashSet<usize>,
) -> LoopScan {
    let header = body.header;
    let mut written = HashSet::<SlotId>::default();
    let mut loads = HashMap::<SlotId, Vec<(usize, usize, SlotId, SlotId)>>::default();
    let mut foreign = HashSet::<SlotId>::default();
    for block in callee_blocks {
        for group in &per_block[*block] {
            written.extend(group.writes.iter().copied());
            foreign.extend(group.writes.iter().copied());
        }
    }
    // The loads the header runs on every entry before anything that can fault or be seen.
    let mut leading_loads = HashSet::<usize>::default();
    // The copies into a cell and the stores into object arrays that the loop itself runs, which
    // let a load keep its result cell up to date across a store into the same descriptor cell.
    let mut copy_writes = HashMap::<SlotId, Vec<(usize, usize, SlotId)>>::default();
    let mut store_sites = Vec::<StoreSite>::new();
    for block in callee_blocks {
        for group in &per_block[*block] {
            if let Some(site) = store_site(code, group, *block, 0) {
                store_sites.push(StoreSite {
                    in_loop: false,
                    ..site
                });
            }
        }
    }
    for block in &body.blocks {
        let mut leading = *block == header;
        for (position, group) in per_block[*block].iter().enumerate() {
            written.extend(group.writes.iter().copied());
            if let Some(site) = store_site(code, group, *block, position) {
                store_sites.push(site);
            }
            // Why a loop entered at its top runs the loads there each time it is entered: a
            // load that only some iterations run would be paid for on every entry, which the
            // loop around the loop can make more often than the load ran.
            let runs_every_time = body.retarget.is_empty() || every_iteration.contains(block);
            let load = match (&code[group.end], group.writes.as_slice()) {
                (Instruction::Extern(signature, 3), [result])
                    if signature.as_str() == KnownExtern::ObjectGet.signature()
                        && !signature.is_exceptional()
                        && runs_every_time =>
                {
                    match (&code[group.start], &code[group.start + 1]) {
                        (Instruction::Push(array), Instruction::Push(index)) => {
                            Some((*array, *index, *result))
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            // Why only an unbroken run of loads, copies and scalar operations that cannot
            // fault: the loop would run these on entry whatever happens, so a load moved ahead
            // of them cannot fault where the loop would not, or show an effect first.
            if leading {
                match &code[group.end] {
                    Instruction::Copy => {}
                    Instruction::Extern(signature, _)
                        if effect(signature.as_str()).pure_scalar() => {}
                    _ if load.is_some() => {
                        leading_loads.insert(group.start);
                    }
                    _ => leading = false,
                }
            }
            match load {
                Some((array, index, result)) => {
                    loads
                        .entry(result)
                        .or_default()
                        .push((group.start, group.end, array, index))
                }
                None => match (
                    &code[group.end],
                    group.writes.as_slice(),
                    group.reads.as_slice(),
                ) {
                    (Instruction::Copy, [target], [source]) => copy_writes
                        .entry(*target)
                        .or_default()
                        .push((*block, position, *source)),
                    _ => foreign.extend(group.writes.iter().copied()),
                },
            }
        }
    }
    // The scalar operations of the loop whose operands the loop never changes.
    let mut writers = HashMap::<SlotId, usize>::default();
    let mut foreign_cells = HashSet::<SlotId>::default();
    let reached = || body.blocks.iter().chain(callee_blocks);
    // Why the whole program: an extern that can run project code, such as `SetActive` running
    // `OnEnable`, runs code that no block of the loop or of its callees leads to.
    let reenters = reached().any(|block| {
        per_block[*block]
            .iter()
            .any(|group| group.runs_project_code(code))
    });
    let writing: Vec<usize> = if reenters {
        (0..per_block.len()).collect()
    } else {
        reached().copied().collect()
    };
    for block in writing {
        for group in &per_block[block] {
            for slot in &group.writes {
                *writers.entry(*slot).or_default() += 1;
            }
        }
    }
    if reenters {
        written.extend(writers.keys().copied());
    }
    for block in callee_blocks {
        for group in &per_block[*block] {
            foreign_cells.extend(group.reads.iter().chain(&group.writes).copied());
        }
    }
    LoopScan {
        written,
        loads,
        foreign,
        leading_loads,
        copy_writes,
        store_sites,
        writers,
        foreign_cells,
        reenters,
    }
}

/// Takes the element reads of the loop out of it where nothing the loop does changes what they
/// read, and answers them by array.
#[allow(clippy::too_many_arguments)]
fn hoist_loads(
    scan: &mut LoopScan,
    stored_from: &[SlotId],
    body: &Loop,
    flow: &Graph,
    per_block: &[Vec<Group>],
    live: &mut Liveness,
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
    constant_indices: &HashSet<SlotId>,
    flags: &[bool],
    rounds: &mut Rounds,
    diagnostics: &Diagnostics,
    inserts: &mut HashMap<usize, Vec<Instruction>>,
    removed: &mut HashSet<usize>,
) -> Vec<Hoisted> {
    let header = body.header;
    // Hash order lets an unrelated slot allocation change which copies
    // survive when later passes combine reads. The scan visits sorted
    // blocks and their instructions in order, so sites[0] is the first read.
    let mut loads: Vec<_> = std::mem::take(&mut scan.loads).into_iter().collect();
    loads.sort_unstable_by_key(|(_, sites)| sites[0].0);
    let LoopScan {
        written,
        foreign,
        leading_loads,
        copy_writes,
        store_sites,
        ..
    } = &*scan;
    // The largest index of the array, which the length has to exceed.
    // Each array with its largest hoisted index, its loads, and the largest index among the loads
    // that the loop runs on entry.
    let mut hoisted = Vec::<(SlotId, SlotId, Vec<Instruction>, Option<SlotId>, bool)>::new();
    for (result, sites) in loads {
        let (_, _, array, index) = sites[0];
        let mut tracked = Vec::<StoreSite>::new();
        let why = if foreign.contains(&result) {
            Some("its result cell is also written by other work in the loop")
        } else if exported.contains(heap[result.0].symbol.as_str()) {
            Some("its result cell is exported")
        } else if sites.iter().any(|site| site.2 != array || site.3 != index) {
            Some("the loop reads different elements into the same cell")
        } else if !stored_from.is_empty()
            && stored_into(
                &mut rounds.object_sites,
                code,
                heap,
                exported,
                extern_inputs,
                array,
                stored_from,
            )
            && !tracked_stores(
                &mut rounds.object_sites,
                code,
                heap,
                exported,
                extern_inputs,
                (array, index, result),
                store_sites,
                (constant_indices, flags),
                &mut tracked,
            )
        {
            Some("the loop may store into the array")
        } else if !copies_follow_stores(
            copy_writes.get(&result),
            result,
            &tracked,
            per_block,
            &flow.predecessors,
        ) || !dead_after_stores(live, flow, per_block, &tracked, result)
        {
            Some("its result cell is also written by other work in the loop")
        } else if rounds.speculative.contains(&array) {
            Some("the receiver of a speculative read need not be an array before the loop")
        } else if written.contains(&array) {
            Some("the array is assigned in the loop")
        } else if written.contains(&index) {
            Some("the index changes in the loop")
        } else if !constant_indices.contains(&index) {
            Some("the index is not a compile-time constant, and only constant indices are hoisted")
        } else if live.live_in(header, result)
            || body.exits.iter().any(|exit| live.live_in(*exit, result))
        {
            Some("its result is still needed where the loop is entered or left")
        } else {
            None
        };
        if let Some(why) = why {
            for site in &sites {
                decline(diagnostics, code, &rounds.carried, site.1, || {
                    why.to_owned()
                });
            }
            continue;
        }
        // Why a copy after the store: the load no longer runs in the loop, so the cell that held
        // its result is brought up to date where the loop stores the value the load would
        // have read next.
        for site in &tracked {
            let followed = per_block[site.block]
                .get(site.position + 1)
                .is_some_and(|next| {
                    matches!(code[next.end], Instruction::Copy)
                        && next.reads == [site.value]
                        && next.writes == [result]
                });
            if !followed && site.value != result {
                inserts.entry(site.end + 1).or_default().extend([
                    Instruction::Push(site.value),
                    Instruction::Push(result),
                    Instruction::Copy,
                ]);
            }
        }
        // Why every site: one read of an element of a user array is enough for the length to
        // matter.
        let in_range = sites.iter().all(
            |site| matches!(&code[site.1], Instruction::Extern(signature, _) if signature.is_in_range()),
        );
        // An entry read witnesses its result type even when the loop exits immediately.
        // Otherwise the same field offset can, for example, hold a scalar in another
        // union arm. Keep its consumers behind their original tests in later rounds.
        let entered = sites
            .iter()
            .any(|site| leading_loads.contains(&site.0))
            .then_some(index);
        let exact = sites.iter().all(
            |site| matches!(&code[site.1], Instruction::Extern(signature, _) if signature.is_exact()),
        );
        if entered.is_none() && !exact {
            rounds.speculative.insert(result);
        }
        let present = (entered.is_some() || exact) && sites.iter().all(
            |site| matches!(&code[site.1], Instruction::Extern(signature, _) if signature.is_present()),
        );
        let mut signature = if in_range {
            Signature::from(KnownExtern::ObjectGet.signature()).proven_in_range()
        } else {
            Signature::from(KnownExtern::ObjectGet.signature())
        };
        if present {
            signature = signature.proven_present();
        }
        if exact {
            signature = signature.proven_exact();
        }
        let load = [
            Instruction::Push(array),
            Instruction::Push(index),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
        ];
        match hoisted.iter_mut().find(|(owner, ..)| *owner == array) {
            Some((_, largest, loads, known, all_in_range)) => {
                *all_in_range &= in_range;
                if int_literal(heap, flags, index) > int_literal(heap, flags, *largest) {
                    *largest = index;
                }
                if entered.is_some_and(|entered| {
                    int_literal(heap, flags, entered)
                        > known.and_then(|known| int_literal(heap, flags, known))
                }) {
                    *known = entered;
                }
                loads.extend(load);
            }
            None => hoisted.push((array, index, load.to_vec(), entered, in_range)),
        }
        for (start, end, _, _) in sites {
            if diagnostics.missed.enabled()
                && let Some((origin, copy)) = site_origin(code, &rounds.carried, end)
            {
                rounds.hoisted.insert((origin, copy));
                rounds.carried.insert(result, origin);
            }
            removed.extend(start..=end);
        }
    }
    hoisted
}

/// An array with its largest hoisted index, its loads, the largest index among the loads the loop
/// runs on entry, and whether every load is in range.
type Hoisted = (SlotId, SlotId, Vec<Instruction>, Option<SlotId>, bool);

/// Puts each hoisted load at the entry of the loop, behind a test that the array is long enough
/// unless the program proves that it is.
#[allow(clippy::too_many_arguments)]
fn place_loads(
    hoisted: Vec<Hoisted>,
    before: usize,
    body: &Loop,
    code: &[Instruction],
    heap: &mut Vec<HeapSlot>,
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
    flow: &Graph,
    per_block: &[Vec<Group>],
    constants: &[bool],
    object_sites: &mut Option<Option<Sites>>,
    labels: &mut usize,
    guards: &mut Vec<guard_shape::Guard>,
    presence: &mut Option<Presence>,
    guard: &mut Option<(SlotId, SlotId, SlotId)>,
    inserts: &mut HashMap<usize, Vec<Instruction>>,
) {
    let at = body.insert;
    for (array, largest, loads, known, in_range) in hoisted {
        // Why no guard: the loop loads this array on entry anyway, so the array is present and
        // its length exceeds the index of that load, and the loads here are not above it.
        if let (Some(largest), Some(known)) = (
            int_literal(heap, constants, largest),
            known.and_then(|known| int_literal(heap, constants, known)),
        ) && largest <= known
        {
            inserts
                .entry(at)
                .or_default()
                .extend(loads.iter().map(crate::claims::unclaimed));
            continue;
        }
        // Why no guard either: the array is one the program built, written on every path to
        // here, and long enough.
        if let Some(length) =
            int_literal(heap, constants, largest).and_then(|index| index.checked_add(1))
            && let Some(sites) = object_sites
                .get_or_insert_with(|| Sites::analyze(code, heap, exported, extern_inputs))
                .as_ref()
            && presence
                .get_or_insert_with(|| Presence::new(code, heap, exported, per_block, constants))
                .holds(&Env { flow, sites }, array, length, before, body.insert)
        {
            inserts
                .entry(at)
                .or_default()
                .extend(loads.iter().map(crate::claims::unclaimed));
            continue;
        }
        let (null, flag, length) = *guard.get_or_insert_with(|| {
            let mut slot = |symbol: &str, ty: &str| {
                heap.push(HeapSlot {
                    kind: SlotKind::Internal,
                    symbol: format!("__{symbol}_{}", heap.len()),
                    ty: ty.into(),
                    initializer: None,
                });
                SlotId(heap.len() - 1)
            };
            (
                slot("null", "SystemObject"),
                slot("hoist_flag", "SystemBoolean"),
                slot("hoist_length", "SystemInt32"),
            )
        });
        let (present, skip) = (LabelId(*labels), LabelId(*labels + 1));
        *labels += 2;
        let guard = guard_shape::Guard {
            array,
            null,
            present,
            skip,
        };
        guards.push(guard);
        let guarded = inserts.entry(at).or_default();
        guard.emit_head(guarded, flag);
        // Why a test before each index and not one for the largest: the loop reads the
        // elements of an object array that a test in the loop selects (a function value is
        // an array whose length depends on the class that made it), so a shorter array has
        // the lower elements read in the loop and fails only the test of the larger ones. A
        // single test on the largest index would drop the lower loads too, and the loop would
        // read their stale cells.
        if in_range {
            guarded.extend(loads);
        } else {
            let mut loads = loads.chunks(guard_shape::LOAD_WIDTH).collect::<Vec<_>>();
            loads.sort_by_key(|load| match load[1] {
                Instruction::Push(index) => int_literal(heap, constants, index),
                _ => None,
            });
            let mut tested = None::<SlotId>;
            for load in loads {
                let Instruction::Push(index) = load[1] else {
                    unreachable!("a hoisted load pushes its index second")
                };
                if tested.is_none_or(|tested| {
                    int_literal(heap, constants, tested) != int_literal(heap, constants, index)
                }) {
                    guard.emit_length(guarded, index, length, flag);
                    tested = Some(index);
                }
                guarded.extend(load.iter().map(crate::claims::unclaimed));
            }
        }
        guarded.push(Instruction::Label(skip));
    }
}

/// Applies the retargeted jumps, then inserts and removes instructions in one pass.
fn apply_edits(
    code: &mut Vec<Instruction>,
    retargets: Vec<(usize, LabelId)>,
    inserts: HashMap<usize, Vec<Instruction>>,
    removed: HashSet<usize>,
) {
    for (at, label) in retargets {
        code[at] = match &code[at] {
            Instruction::JumpIfFalse(_) => Instruction::JumpIfFalse(label),
            _ => Instruction::Jump(label),
        };
    }
    // Why the instructions are moved and not cloned: a clone copies each call's signature and
    // proof state.
    // Why runs between the changed positions: the program has hundreds of thousands of
    // instructions and a round changes a few loops.
    let mut at = inserts.into_iter().collect::<Vec<_>>();
    at.sort_unstable_by_key(|(position, _)| *position);
    let mut removed = removed.into_iter().collect::<Vec<_>>();
    removed.sort_unstable();
    let mut at = at.into_iter().peekable();
    let mut removed = removed.into_iter().peekable();
    let mut rewritten = Vec::with_capacity(code.len());
    let mut rest = std::mem::take(code).into_iter();
    let mut cursor = 0;
    loop {
        let next = match (at.peek(), removed.peek()) {
            (Some((insert, _)), Some(drop)) => *insert.min(drop),
            (Some((insert, _)), None) => *insert,
            (None, Some(drop)) => *drop,
            (None, None) => break,
        };
        rewritten.extend(rest.by_ref().take(next - cursor));
        cursor = next;
        if at.peek().is_some_and(|(insert, _)| *insert == next) {
            rewritten.extend(at.next().unwrap().1);
        }
        if removed.peek() == Some(&next) {
            removed.next();
            rest.next();
            cursor += 1;
        }
    }
    rewritten.extend(rest);
    *code = rewritten;
}

struct Loop {
    header: usize,
    blocks: Vec<usize>,
    /// The one block outside the loop that continues into the header, when there is exactly one.
    entry: Option<usize>,
    /// Where the hoisted instructions go: before this position.
    insert: usize,
    /// The blocks outside the loop that a block of the loop continues into.
    exits: Vec<usize>,
    /// The jumps back to the header that skip what is inserted: empty when the loop has the one
    /// block `entry` before it, continuing nowhere else, which takes the insertion at its end.
    /// Otherwise the insertion is
    /// at the top of the header, which every way into the loop passes.
    retarget: Vec<usize>,
}

/// The blocks of the loop that every path from the header to a back edge passes through: the
/// dominators of the back edges, found once for the loop.
fn every_iteration_blocks(body: &Loop, latches: &[usize], flow: &Graph) -> HashSet<usize> {
    if latches.is_empty() {
        return HashSet::default();
    }
    let local: HashMap<usize, usize> = body
        .blocks
        .iter()
        .enumerate()
        .map(|(at, block)| (*block, at))
        .collect();
    let (header, sink) = (local[&body.header], body.blocks.len());
    let latches: HashSet<usize> = latches.iter().copied().collect();
    let successors = |node: usize| -> Vec<usize> {
        if node == sink {
            return Vec::new();
        }
        let mut next: Vec<usize> = flow.successors[body.blocks[node]]
            .iter()
            .filter_map(|target| local.get(target).copied())
            .collect();
        if latches.contains(&body.blocks[node]) {
            next.push(sink);
        }
        next
    };
    // Reverse postorder from the header.
    let mut order = Vec::new();
    let mut seen = vec![false; sink + 1];
    let mut stack = vec![(header, successors(header), 0)];
    seen[header] = true;
    while let Some((node, next, at)) = stack.last_mut() {
        if let Some(&target) = next.get(*at) {
            *at += 1;
            if !seen[target] {
                seen[target] = true;
                stack.push((target, successors(target), 0));
            }
        } else {
            order.push(*node);
            stack.pop();
        }
    }
    if !seen[sink] {
        // No back edge is reached from the header, so no path passes a block.
        return body.blocks.iter().copied().collect();
    }
    order.reverse();
    let mut rank = vec![usize::MAX; sink + 1];
    for (at, node) in order.iter().enumerate() {
        rank[*node] = at;
    }
    let mut preds = vec![Vec::new(); sink + 1];
    for node in &order {
        for target in successors(*node) {
            preds[target].push(*node);
        }
    }
    let mut idom = vec![usize::MAX; sink + 1];
    idom[header] = header;
    let mut changed = true;
    while changed {
        changed = false;
        for node in order.iter().skip(1) {
            let mut new = usize::MAX;
            for pred in &preds[*node] {
                if idom[*pred] == usize::MAX {
                    continue;
                }
                new = if new == usize::MAX {
                    *pred
                } else {
                    let (mut x, mut y) = (*pred, new);
                    while x != y {
                        while rank[x] > rank[y] {
                            x = idom[x];
                        }
                        while rank[y] > rank[x] {
                            y = idom[y];
                        }
                    }
                    x
                };
            }
            if idom[*node] != new {
                idom[*node] = new;
                changed = true;
            }
        }
    }
    let mut result = HashSet::default();
    let mut node = idom[sink];
    loop {
        result.insert(body.blocks[node]);
        if node == header {
            break;
        }
        node = idom[node];
    }
    result
}

fn natural_loops(
    diagnostics: &Diagnostics,
    code: &[Instruction],
    carried: &Carried,
    graph: &Graph,
    call_edges: &HashSet<(usize, usize)>,
    blocks: usize,
) -> Vec<Loop> {
    // Why dominance and not the layout order: a pass that moves the first iteration of a loop out
    // of line leaves an edge that enters the loop at its top from a later block. Taken as a back
    // edge, it makes everything that reaches it part of the loop, the code before the loop and the
    // loop around it included, and the loop then has more than one entry.
    let dominators = Dominators::new(graph, blocks);
    let in_layout =
        |header: usize, latch: usize| header <= latch && !call_edges.contains(&(latch, header));
    let by_header: HashMap<usize, HashSet<usize>> = back_edges(graph, &dominators, blocks)
        .into_iter()
        .filter_map(|(header, latches)| {
            let latches: HashSet<usize> = latches
                .into_iter()
                .filter(|latch| in_layout(header, *latch))
                .collect();
            (!latches.is_empty()).then_some((header, latches))
        })
        .collect();
    // The edges back in layout order that the header does not dominate: ways into the loop, kept
    // to say so when a loop has no back edge of its own.
    let mut entries = HashMap::<usize, HashSet<usize>>::default();
    for (block, successors) in graph.successors.iter().enumerate().take(blocks) {
        for &target in successors {
            if target < blocks && in_layout(target, block) && !dominators.dominates(target, block) {
                entries.entry(target).or_default().insert(block);
            }
        }
    }
    let mut headers: Vec<usize> = by_header.keys().chain(entries.keys()).copied().collect();
    headers.sort_unstable();
    headers.dedup();
    let mut result = Vec::new();
    for header in headers {
        let entered = graph.entered[header];
        if entered && !diagnostics.missed.enabled() {
            continue;
        }
        let reached = |from: &[usize]| loop_body(graph, header, from, graph.successors.len());
        let Some(back) = by_header.get(&header) else {
            if diagnostics.missed.enabled() {
                let mut from: Vec<usize> = entries[&header].iter().copied().collect();
                from.sort_unstable();
                let mut blocks: Vec<usize> = reached(&from)
                    .into_iter()
                    .filter(|block| *block < blocks)
                    .collect();
                blocks.sort_unstable();
                decline_loop(
                    diagnostics,
                    code,
                    carried,
                    &graph.bounds,
                    &blocks,
                    "the loop has an entry besides its top",
                );
            }
            continue;
        };
        let mut latches: Vec<usize> = back.iter().copied().collect();
        latches.sort_unstable();
        // Why the loops of one header are told apart: a loop whose first iteration was entered
        // past its test shares its header with the loop around it, and the blocks of the outer
        // loop run stores that the inner loop never reaches. The blocks that reach every back
        // edge, the test that both loops pass, do not tie two back edges to one loop; what else
        // they reach in common does.
        let mut groups = Vec::<Vec<usize>>::new();
        if latches.len() > 1 && latches.len() <= MAX_SHARED_LATCHES {
            let bodies: Vec<HashSet<usize>> = latches.iter().map(|l| reached(&[*l])).collect();
            let common: HashSet<usize> = bodies[0]
                .iter()
                .copied()
                .filter(|block| bodies.iter().all(|body| body.contains(block)))
                .collect();
            let mut component: Vec<usize> = (0..latches.len()).collect();
            for first in 0..latches.len() {
                for second in first + 1..latches.len() {
                    if bodies[first]
                        .intersection(&bodies[second])
                        .any(|block| !common.contains(block))
                    {
                        let (keep, merged) = (component[first], component[second]);
                        for tag in component.iter_mut().filter(|tag| **tag == merged) {
                            *tag = keep;
                        }
                    }
                }
            }
            // Only the smallest: the loops around it each run the loads on every way in, and the
            // loop that most iterations return to is not told apart from them by its blocks.
            let innermost = (0..latches.len())
                .map(|tag| {
                    let group: Vec<usize> = (0..latches.len())
                        .filter(|at| component[*at] == tag)
                        .map(|at| latches[at])
                        .collect();
                    let blocks = reached(&group).len();
                    (blocks, group)
                })
                .filter(|(_, group)| !group.is_empty() && group.len() < latches.len())
                .min_by_key(|(blocks, group)| (*blocks, group.clone()));
            groups.extend(innermost.map(|(_, group)| group));
        }
        groups.push(latches.clone());
        for group in groups {
            let whole = group.len() == latches.len();
            let body = reached(&group);
            let reject = |body: &HashSet<usize>, reason: &str| {
                if !diagnostics.missed.enabled() || !whole {
                    return;
                }
                let mut blocks: Vec<usize> = body.iter().copied().filter(|b| *b < blocks).collect();
                blocks.sort_unstable();
                decline_loop(diagnostics, code, carried, &graph.bounds, &blocks, reason);
            };
            if entered {
                reject(&body, "the loop can be entered other than at its top");
                continue;
            }
            let mut sound = true;
            let mut outside = Vec::new();
            for block in &body {
                if *block >= blocks {
                    sound = false;
                    continue;
                }
                for predecessor in &graph.predecessors[*block] {
                    if body.contains(predecessor) {
                        continue;
                    }
                    if *block == header {
                        outside.push(*predecessor);
                    } else {
                        sound = false;
                    }
                }
                if *block != header && graph.entered[*block] {
                    sound = false;
                }
            }
            outside.sort_unstable();
            outside.dedup();
            if !sound {
                reject(&body, "the loop has an entry besides its top");
                continue;
            }
            if outside.is_empty() {
                continue;
            }
            let mut exits = Vec::new();
            for block in &body {
                for target in &graph.successors[*block] {
                    if !body.contains(target) {
                        exits.push(*target);
                    }
                }
            }
            exits.sort_unstable();
            exits.dedup();
            let before = match outside.as_slice() {
                [before] if *before < blocks && graph.successors[*before] == [header] && whole => {
                    Some(*before)
                }
                _ => None,
            };
            let (entry, insert, retarget) = if let Some(before) = before {
                let end = graph.bounds[before + 1];
                let insert = if matches!(code.get(end.wrapping_sub(1)), Some(Instruction::Jump(_)))
                {
                    end - 1
                } else {
                    end
                };
                (before, insert, Vec::new())
            } else {
                // The loads run at the top of the header, on every way in, and the edges that
                // return to the loop jump past them.
                let Some(Instruction::Label(top)) = code.get(graph.bounds[header]) else {
                    reject(&body, "the loop's top has no label");
                    continue;
                };
                let retarget: Vec<usize> = group
                    .iter()
                    .map(|latch| graph.bounds[*latch + 1] - 1)
                    .collect();
                if !retarget.iter().all(|at| {
                    matches!(&code[*at], Instruction::Jump(label) | Instruction::JumpIfFalse(label) if label == top)
                }) {
                    reject(&body, "a jump back to the loop is not to its top");
                    continue;
                }
                (header, graph.bounds[header] + 1, retarget)
            };
            let mut ordered: Vec<usize> = body.into_iter().collect();
            ordered.sort_unstable();
            result.push(Loop {
                header,
                blocks: ordered,
                entry: Some(entry),
                insert,
                exits,
                retarget,
            });
        }
    }
    result
}

/// The most latches of one header that are told apart: each costs a walk of the loop.
const MAX_SHARED_LATCHES: usize = 16;

/// What a block does first to a cell it names.
#[derive(Clone, Copy)]
enum Touch {
    Read,
    /// A certain overwrite, and whether an extern that can run an event came before it.
    Kill {
        after_event: bool,
    },
}

/// Where cells are live, asked one cell at a time: whether anything can read what a cell holds
/// before it is overwritten, in this event or in a later one.
///
/// Why the events are joined here and not by each pass that asks: the graph has no edge from the
/// end of one event to the start of the next, or from an extern that runs an event to that event,
/// so a cell that only the next event reads looks dead to a pass that follows the edges alone.
///
/// Why not the live set of every block: a program with tens of thousands of blocks and cells
/// holds blocks times cells entries, which ran past 13 GB on a large behaviour class. Only the
/// result cells of loads in loops are asked about, and a cell costs one bit per block.
pub(crate) struct Liveness<'a> {
    code: &'a [Instruction],
    graph: &'a Graph,
    blocks: usize,
    per_block: &'a [Vec<Group>],
    /// Per cell, the blocks that read it or certainly overwrite it, with what each does first.
    touches: Option<Vec<Vec<(usize, Touch)>>>,
    /// The blocks a cell that an event reads at its start is live in unless they name it: those
    /// that control can leave the code from and those that run an extern that can run an event.
    /// Empty until `touches` is filled.
    before_events: Vec<usize>,
    /// The cells whose touches `touches` keeps, and the count of cells of the program.
    wanted: Vec<bool>,
    cells: usize,
    by_cell: HashMap<SlotId, Vec<u64>>,
}

impl<'a> Liveness<'a> {
    pub(crate) fn new(
        code: &'a [Instruction],
        graph: &'a Graph,
        blocks: usize,
        per_block: &'a [Vec<Group>],
        wanted: Vec<bool>,
    ) -> Self {
        Self {
            code,
            graph,
            blocks,
            per_block,
            touches: None,
            before_events: Vec::new(),
            cells: wanted.len(),
            wanted,
            by_cell: HashMap::default(),
        }
    }

    /// Whether `slot` may be read from the start of `block` before it is overwritten.
    pub(crate) fn live_in(&mut self, block: usize, slot: SlotId) -> bool {
        let (code, graph, blocks, per_block) = (self.code, self.graph, self.blocks, self.per_block);
        let cells = self.cells;
        let touches = self.touches.get_or_insert_with(|| {
            self.before_events.clone_from(&graph.leaves);
            // Only the cells a loop writes are asked about, so only their touches are kept; a
            // table for every cell of the program is what this index costs otherwise.
            let mut touches = vec![Vec::<(usize, Touch)>::new(); cells];
            let mut stamp = vec![usize::MAX; cells];
            for (block, groups) in per_block.iter().enumerate() {
                let mut after_event = false;
                for group in groups {
                    for read in &group.reads {
                        if read.0 < cells && self.wanted[read.0] && stamp[read.0] != block {
                            stamp[read.0] = block;
                            touches[read.0].push((block, Touch::Read));
                        }
                    }
                    after_event |= group.runs_project_code(code);
                    for kill in &group.kills {
                        if kill.0 < cells && self.wanted[kill.0] && stamp[kill.0] != block {
                            stamp[kill.0] = block;
                            touches[kill.0].push((block, Touch::Kill { after_event }));
                        }
                    }
                }
                if after_event {
                    self.before_events.push(block);
                }
            }
            touches
        });
        let unlisted;
        let listed = if slot.0 < cells && self.wanted[slot.0] {
            &touches[slot.0]
        } else {
            // A cell nobody announced: scan for it.
            let mut found = Vec::<(usize, Touch)>::new();
            for (block, groups) in per_block.iter().enumerate() {
                let mut after_event = false;
                for group in groups {
                    if group.reads.contains(&slot) {
                        found.push((block, Touch::Read));
                        break;
                    }
                    after_event |= group.runs_project_code(code);
                    if group.kills.contains(&slot) {
                        found.push((block, Touch::Kill { after_event }));
                        break;
                    }
                }
            }
            unlisted = found;
            &unlisted
        };
        let before_events = &self.before_events;
        let bits = self.by_cell.entry(slot).or_insert_with(|| {
            let total = blocks + 1;
            let mut bits = vec![0u64; total.div_ceil(64)];
            let mut work = Vec::new();
            let mut pass = vec![true; total];
            let mut killed_after_event = Vec::new();
            for (block, touch) in listed {
                if *block >= total {
                    continue;
                }
                pass[*block] = false;
                match touch {
                    Touch::Read => {
                        bits[block / 64] |= 1 << (block % 64);
                        work.push(*block);
                    }
                    Touch::Kill { after_event: true } => killed_after_event.push(*block),
                    Touch::Kill { after_event: false } => {}
                }
            }
            let mut read_by_event = false;
            while let Some(block) = work.pop() {
                let mut mark = |block: usize| {
                    if bits[block / 64] >> (block % 64) & 1 == 0 {
                        bits[block / 64] |= 1 << (block % 64);
                        work.push(block);
                    }
                };
                for predecessor in &graph.predecessors[block] {
                    if *predecessor < total && pass[*predecessor] {
                        mark(*predecessor);
                    }
                }
                if !read_by_event && graph.entered[block] && graph.events.contains(&block) {
                    read_by_event = true;
                    for before in before_events {
                        if pass[*before] {
                            mark(*before);
                        }
                    }
                    for before in &killed_after_event {
                        mark(*before);
                    }
                }
            }
            bits
        });
        bits[block / 64] >> (block % 64) & 1 == 1
    }
}

/// The compile-time integer a cell holds.
/// A store into an object array: `array[index] = value`, run by the group at `position` of `block`.
#[derive(Clone, Copy)]
struct StoreSite {
    array: SlotId,
    index: SlotId,
    value: SlotId,
    block: usize,
    position: usize,
    end: usize,
    /// Whether the loop itself runs it, and not a function it calls.
    in_loop: bool,
}

fn store_site(
    code: &[Instruction],
    group: &Group,
    block: usize,
    position: usize,
) -> Option<StoreSite> {
    let Instruction::Extern(signature, 3) = &code[group.end] else {
        return None;
    };
    if signature.as_str() != KnownExtern::ObjectSet.signature() || group.end - group.start != 3 {
        return None;
    }
    match (
        &code[group.start],
        &code[group.start + 1],
        &code[group.start + 2],
    ) {
        (Instruction::Push(array), Instruction::Push(index), Instruction::Push(value)) => {
            Some(StoreSite {
                array: *array,
                index: *index,
                value: *value,
                block,
                position,
                end: group.end,
                in_loop: true,
            })
        }
        _ => None,
    }
}

/// Whether every store that may reach the array of a load is a store of a fixed cell of that very
/// descriptor, so that a store of the cell the load reads can be followed by a copy of the value
/// into the cell that holds the load's result. Fills `tracked` with those stores.
#[allow(clippy::too_many_arguments)]
fn tracked_stores(
    sites: &mut Option<Option<Sites>>,
    code: &[Instruction],
    heap: &[HeapSlot],
    exported: &HashSet<&str>,
    extern_inputs: &HashMap<String, usize>,
    (array, index, result): (SlotId, SlotId, SlotId),
    stores: &[StoreSite],
    (constant_indices, flags): (&HashSet<SlotId>, &[bool]),
    tracked: &mut Vec<StoreSite>,
) -> bool {
    tracked.clear();
    for store in stores {
        if !stored_into(
            sites,
            code,
            heap,
            exported,
            extern_inputs,
            array,
            &[store.array],
        ) {
            continue;
        }
        if !store.in_loop || store.array != array || !constant_indices.contains(&store.index) {
            return false;
        }
        if int_literal(heap, flags, store.index) == int_literal(heap, flags, index) {
            if heap[store.value.0].ty != heap[result.0].ty {
                return false;
            }
            tracked.push(*store);
        }
    }
    true
}

/// Whether the result cell of a load is not read between a tracked store and the next load of it,
/// which the copy after the store would change: a read there is of the value the load returned
/// before the store.
fn dead_after_stores(
    live: &mut Liveness,
    flow: &Graph,
    per_block: &[Vec<Group>],
    tracked: &[StoreSite],
    result: SlotId,
) -> bool {
    tracked.iter().all(|store| {
        // A store of the result cell itself leaves the cell equal to the descriptor's.
        if store.value == result {
            return true;
        }
        for group in &per_block[store.block][store.position + 1..] {
            if group.reads.contains(&result) {
                return false;
            }
            if group.writes.contains(&result) {
                return true;
            }
        }
        flow.successors[store.block]
            .iter()
            .all(|next| !live.live_in(*next, result))
    })
}

/// Whether every copy into the result cell of a load, other than the copies the loop makes after
/// the stores, is one of those: a copy of the value a tracked store just stored, in the block of
/// the store or in the block that only the block of the store continues into, with nothing
/// between the two that writes the value.
fn copies_follow_stores(
    copies: Option<&Vec<(usize, usize, SlotId)>>,
    result: SlotId,
    tracked: &[StoreSite],
    per_block: &[Vec<Group>],
    predecessors: &[Vec<usize>],
) -> bool {
    copies
        .into_iter()
        .flatten()
        .all(|(block, position, source)| {
            let keeps =
                |groups: &[Group]| groups.iter().all(|group| !group.writes.contains(source));
            tracked.iter().any(|store| {
                // The copy fills the cell with the value that a store after it, in its block,
                // stores.
                (store.value == result
                    && store.block == *block
                    && store.position > *position
                    && per_block[*block][*position + 1..store.position]
                        .iter()
                        .all(|group| !group.writes.contains(&result)))
                    || store.value == *source
                        && if store.block == *block {
                            store.position < *position
                                && keeps(&per_block[*block][store.position + 1..*position])
                        } else {
                            predecessors[*block] == [store.block]
                                && keeps(&per_block[store.block][store.position + 1..])
                                && keeps(&per_block[*block][..*position])
                        }
            })
        })
}
