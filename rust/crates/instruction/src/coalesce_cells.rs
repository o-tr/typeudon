//! Gives a cell and the cell it is copied into one cell when no point of the code needs both.
//!
//! Chains of copies pass a value from one cell to the next, such as a return address forwarded to
//! a tail-called function. Where the two cells never hold different live values at the same time,
//! the copy between them is a no-op once they are one cell, and it is removed.
//!
//! Two cells conflict when one is written while the other is live, and a copy's destination does
//! not conflict with its source at the copy itself, since both then hold the same value. Liveness
//! follows control: an indirect jump may go to any return point.
//!
//! Only cells the code owns are merged: a cell another event or the host can see would keep a
//! value beyond the code that writes it. Those are the cells some event reads before writing,
//! the cells the host names, the cells with a stored initial value and the cells live across an
//! extern that may run project code, whose events write cells the scan cannot follow.
use super::facts::effect;
use super::facts::{Parts, Unit};
use super::flow::Graph;
use super::liveness::{Bits, Live, Prefer};
use super::*;
use crate::flow::accesses;

pub fn coalesce(unit: &mut Unit, budget: &typeudon_hir::budget::CompilationBudget) {
    // Why a cancelled compile keeps the program as it was: coalescing only removes copies, so
    // skipping it is the sound optional answer, and no window is solved for a dead compile.
    if budget.check_cancelled().is_err() {
        return;
    }
    if unit.code().iter().any(|instruction| {
        matches!(
            instruction,
            Instruction::SaveFrame(_) | Instruction::RestoreFrame(_)
        )
    }) {
        return;
    }
    let mut graph = Graph::clone(&unit.graph(true));
    let Parts {
        code,
        heap,
        exported,
        extern_inputs,
        relocations,
        ..
    } = unit.edit();
    graph.resolve_returns(code, relocations, |cell| {
        exported.contains(heap[cell.0].symbol.as_str())
    });
    let blocks: Vec<_> = (0..graph.entered.len())
        .map(|block| ops(&graph, block, code, extern_inputs))
        .collect();
    // Why dense numbering of the cells some copy names: only a copy's two cells can be merged, and
    // only conflicts among them are asked about. Liveness bits per block over every cell of a
    // program with thousands of constants and blocks would be quadratic in its size.
    //
    // Why a copy from a cell nothing writes, or between cells of two types, names no cell: the
    // source of the first is live at every event's start, so it is never owned, and the second is
    // never merged. Nothing asks about their conflicts, and each cell kept out of the numbering
    // spares every window the bits and the rows it would have held.
    let mut written = vec![false; heap.len()];
    for op in blocks.iter().flatten() {
        match op {
            Op::Copy { to, .. } => written[to.0] = true,
            Op::Extern { writes, .. } => {
                for slot in writes {
                    written[slot.0] = true;
                }
            }
            Op::Read(_) => {}
        }
    }
    let mut dense = vec![usize::MAX; heap.len()];
    let mut named = Vec::<usize>::new();
    let mut copied = Vec::<(usize, usize)>::new();
    for op in blocks.iter().flatten() {
        if let Op::Copy { from, to } = op
            && written[from.0]
            && heap[from.0].ty == heap[to.0].ty
        {
            for slot in [from.0, to.0] {
                if dense[slot] == usize::MAX {
                    dense[slot] = named.len();
                    named.push(slot);
                }
            }
            copied.push((dense[from.0], dense[to.0]));
        }
    }
    // Why the cells are numbered again with the cells that copies connect side by side, and cut
    // into windows of whole words: a merge only ever joins two cells linked by a chain of copies of
    // one type, so only the conflicts inside such a group are asked about, and each window keeps
    // rows as wide as itself, not as wide as the program. A cell's liveness and conflicts never
    // depend on another cell's, so each window also runs the whole analysis over its own bits, in
    // cache-sized rows, and the results are joined in window order.
    let (cells, windows) = group_cells(&named, &copied);
    dense.fill(usize::MAX);
    for (cell, slot) in cells.iter().enumerate() {
        if *slot != usize::MAX {
            dense[*slot] = cell;
        }
    }
    let blocks: Vec<Vec<Op>> = blocks
        .into_iter()
        .map(|ops| ops.into_iter().map(|op| op.remap(&dense)).collect())
        .collect();
    let mut kept = Vec::<usize>::new();
    for (cell, slot) in cells.iter().enumerate() {
        if *slot != usize::MAX && exported.contains(heap[*slot].symbol.as_str()) {
            kept.push(cell);
        }
    }
    for relocation in relocations {
        if dense[relocation.slot.0] != usize::MAX {
            kept.push(dense[relocation.slot.0]);
        }
    }
    let mut copies = Vec::<(SlotId, SlotId)>::new();
    for ops in &blocks {
        for op in ops.iter().rev() {
            if let Op::Copy { from, to } = op {
                copies.push((*from, *to));
            }
        }
    }
    let memory = budget.memory_share(1);
    let (rows, liveness) = estimated_bytes(&windows, graph.entered.len());
    // Why only one window's liveness decides whether the pass runs: how many windows are solved at
    // once is a way of running it, and a result that depended on it would depend on the machine's
    // core count. The windows run as many at a time as the rest of the limit holds.
    if rows.saturating_add(liveness) > memory {
        return;
    }
    // The width is a function of the limit and the estimate alone. Why not capped by the thread
    // count as well: the pool already bounds how many tasks run at once, and a width read from
    // the machine would make the admission answer depend on it even though the result does not.
    let concurrent = (memory - rows)
        .checked_div(liveness)
        .unwrap_or(usize::MAX)
        .min(windows.len())
        .max(1);
    // Why one window at a time inside a pool: the caller (a segment of the sharing phase)
    // already runs beside the other segments, so forking here would multiply the windows in
    // flight by the segments in flight and charge for a width nobody may use. Parallelism is
    // taken at the outermost dispatch only; see `may_fork` in the crate root.
    let width = if crate::may_fork() { concurrent } else { 1 };
    let wanted = |running: usize| rows.saturating_add(liveness.saturating_mul(running)) as u64;
    // Admission is taken before any dispatch, never waited for inside a worker: see `try_hold`.
    // A pass that does not fit beside the others solves one window at a time on this thread,
    // with no dispatch at all, and counts what it holds anyway. The overshoot of that fallback
    // is one single-window item per concurrent invocation, and the item itself fits the limit
    // by the check above, so the counted peak stays within the limit plus one such item per
    // invocation that fell back; `peak` on the budget is where that is measured.
    let (parallel, _held) =
        match budget.try_hold(typeudon_hir::budget::Resource::Memory, wanted(width)) {
            Some(held) => (width > 1, held),
            None => (
                false,
                budget.hold_regardless(typeudon_hir::budget::Resource::Memory, wanted(1)),
            ),
        };
    let (mut conflicts, owned) = solve(&graph, &blocks, &windows, &kept, width, parallel);

    // Why not merge cells of different types: no supported contract guarantees that one cell may hold values of two types.
    let mut class: Vec<usize> = (0..cells.len()).collect();
    fn find(class: &mut [usize], mut slot: usize) -> usize {
        while class[slot] != slot {
            class[slot] = class[class[slot]];
            slot = class[slot];
        }
        slot
    }
    // Why the rows keep the original cell numbers and each class lists its members: relabelling
    // a merged cell in every row that names it is one random write per set bit, which with a dense
    // matrix of tens of thousands of cells took more time than the rest of the pass.
    let mut members: Vec<Vec<usize>> = (0..cells.len()).map(|cell| vec![cell]).collect();
    let mut rejected = HashSet::<(usize, usize)>::default();
    for (from, to) in copies {
        let (a, b) = (find(&mut class, from.0), find(&mut class, to.0));
        if a == b
            || !owned.get(from.0)
            || !owned.get(to.0)
            || heap[cells[from.0]].ty != heap[cells[to.0]].ty
        {
            continue;
        }
        // A row holds every cell that conflicts with a member of its class, so the classes
        // conflict when the row of one names a member of the other.
        let (small, large) = if members[a].len() <= members[b].len() {
            (a, b)
        } else {
            (b, a)
        };
        // Why rejected pairs are remembered: many copies can join the same two large classes, and
        // a class only gains conflicts when it grows, so a rejection holds for the rest of the pass.
        let pair = (a.min(b), a.max(b));
        if rejected.contains(&pair) {
            continue;
        }
        if members[small]
            .iter()
            .any(|&cell| conflicts[large].get(cell))
        {
            rejected.insert(pair);
            continue;
        }
        let moved = std::mem::replace(&mut conflicts[b], Bits::new(0));
        conflicts[a].union(&moved);
        // Why the shorter list is the one appended: a chain of merges that always grows the same
        // class would otherwise copy the long list every time.
        let mut joined = std::mem::take(&mut members[b]);
        if members[a].len() < joined.len() {
            std::mem::swap(&mut members[a], &mut joined);
        }
        members[a].extend(joined);
        class[b] = a;
    }
    let cells: Vec<usize> = (0..heap.len())
        .map(|slot| match dense[slot] {
            usize::MAX => slot,
            cell => cells[find(&mut class, cell)],
        })
        .collect();
    for instruction in code.iter_mut() {
        if let Instruction::Push(slot) | Instruction::JumpIndirect(slot) = instruction {
            *slot = SlotId(cells[slot.0]);
        }
    }
    let mut index = 0;
    let identities: HashSet<usize> = (0..code.len().saturating_sub(2))
        .filter(|start| {
            matches!(
                &code[*start..*start + 3],
                [Instruction::Push(from), Instruction::Push(to), Instruction::Copy] if from == to
            )
        })
        .flat_map(|start| start..start + 3)
        .collect();
    code.retain(|_| {
        index += 1;
        !identities.contains(&(index - 1))
    });
}

/// Why the pass is skipped when the estimate exceeds the memory limit, and a group is not split: a group of cells linked
/// by copies is one window whatever its size, since a merge may join any two of its cells, so its
/// rows grow with the square of the group and its liveness with blocks times cells.
///
/// The bytes the rows of every window hold at once, and the liveness tables (reads, kill and
/// start, one word per block per window word) of the widest window, which each window being
/// solved holds in the worst case.
///
/// The estimate is measured from the structures themselves, not from a remembered constant:
/// a row is a `Bits` header plus its words, and the side table `symmetrize` holds beside the
/// rows is the triangular half of the same matrix, one allocation header per row of blocks.
/// The allocator's own slack on each allocation stays outside, as it does for every charge;
/// what a fallback hold may overshoot by is this estimate, so leaving the headers out would
/// understate the very number the overshoot bound is stated in.
fn estimated_bytes(windows: &[(usize, usize)], blocks: usize) -> (usize, usize) {
    let word = std::mem::size_of::<u64>();
    let block_bytes = 64 * word;
    let rows = windows.iter().fold(0usize, |sum, (_, words)| {
        let matrix = words
            .saturating_mul(64)
            .saturating_mul(std::mem::size_of::<Bits>().saturating_add(words.saturating_mul(word)));
        let triangular = words.saturating_mul(words.saturating_add(1)) / 2;
        let side = triangular
            .saturating_mul(block_bytes)
            .saturating_add(words.saturating_mul(std::mem::size_of::<Vec<[u64; 64]>>()));
        sum.saturating_add(matrix).saturating_add(side)
    });
    let widest = windows.iter().map(|(_, words)| *words).max().unwrap_or(0);
    // The three tables of `Live::solve` (reads, kill and start, the first two dropped once it returns) plus the bitsets one sweep of a window holds beside
    // them (`owned`, `now`, `across`); no window, no sweep, nothing held.
    let liveness = if widest == 0 {
        0
    } else {
        widest
            .saturating_mul(blocks)
            .saturating_mul(3 * word)
            .saturating_add(3usize.saturating_mul(
                std::mem::size_of::<Bits>().saturating_add(widest.saturating_mul(word)),
            ))
    };
    (rows, liveness)
}

/// The cells a window holds are about this many; a group of cells linked by copies larger than
/// that is a window of its own.
const WINDOW_CELLS: usize = 512;

/// The cells numbered so that the groups linked by `copied` (pairs of cell numbers in `named`) lie
/// side by side, and the windows of whole words that tile them as `(first cell, words)`. A cell
/// number that stands for no slot, padding to a whole word, holds `usize::MAX`.
fn group_cells(named: &[usize], copied: &[(usize, usize)]) -> (Vec<usize>, Vec<(usize, usize)>) {
    fn find(class: &mut [usize], mut slot: usize) -> usize {
        while class[slot] != slot {
            class[slot] = class[class[slot]];
            slot = class[slot];
        }
        slot
    }
    let mut class: Vec<usize> = (0..named.len()).collect();
    for (from, to) in copied {
        let (a, b) = (find(&mut class, *from), find(&mut class, *to));
        if a != b {
            class[a.max(b)] = a.min(b);
        }
    }
    let mut groups = vec![Vec::new(); named.len()];
    for cell in 0..named.len() {
        let root = find(&mut class, cell);
        groups[root].push(cell);
    }
    let mut groups: Vec<Vec<usize>> = groups.into_iter().filter(|g| !g.is_empty()).collect();
    // Largest first, so the windows fill evenly; a stable sort keeps the order reproducible.
    groups.sort_by_key(|group| std::cmp::Reverse(group.len()));
    let mut cells = Vec::with_capacity(named.len());
    let mut windows = Vec::new();
    let mut first = 0;
    let mut close = |cells: &mut Vec<usize>, first: &mut usize| {
        if cells.len() > *first {
            cells.resize(cells.len().next_multiple_of(64), usize::MAX);
            windows.push((*first, (cells.len() - *first) / 64));
            *first = cells.len();
        }
    };
    for group in groups {
        cells.extend(group.into_iter().map(|cell| named[cell]));
        if cells.len() - first >= WINDOW_CELLS {
            close(&mut cells, &mut first);
        }
    }
    close(&mut cells, &mut first);
    (cells, windows)
}

/// A receipt is not a scheduling decision or a timing probe. Reserve it only for
/// the admitted outermost dispatch and sample a fixed prefix of window ordinals.
const DISPATCH_SAMPLE: usize = 8;
const DISPATCH_RECEIPTS: usize = 32;
const UNOBSERVED: usize = usize::MAX;
const CALLER: usize = usize::MAX - 1;

struct DispatchWitness {
    workers: [std::sync::atomic::AtomicUsize; DISPATCH_SAMPLE],
}

impl DispatchWitness {
    fn start(parallel: bool) -> Option<Self> {
        use std::sync::{
            OnceLock,
            atomic::{AtomicUsize, Ordering},
        };
        if !parallel {
            return None;
        }
        static ENABLED: OnceLock<bool> = OnceLock::new();
        if !*ENABLED.get_or_init(|| {
            std::env::var_os("TYPEUDON_TRACE_PARALLEL_DISPATCH").as_deref()
                == Some(std::ffi::OsStr::new("1"))
        }) {
            return None;
        }
        static REMAINING: AtomicUsize = AtomicUsize::new(DISPATCH_RECEIPTS);
        REMAINING
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
                left.checked_sub(1)
            })
            .ok()?;
        Some(Self::new())
    }

    fn new() -> Self {
        Self {
            workers: [const { std::sync::atomic::AtomicUsize::new(UNOBSERVED) }; DISPATCH_SAMPLE],
        }
    }

    fn observe(&self, sampled: &[(usize, usize)], first: usize) {
        // Window starts are unique within a dispatch. Only the ordinal is reported.
        if let Some(ordinal) = sampled
            .iter()
            .take(DISPATCH_SAMPLE)
            .position(|&(base, _)| base == first)
        {
            self.workers[ordinal].store(
                rayon::current_thread_index().unwrap_or(CALLER),
                std::sync::atomic::Ordering::Relaxed,
            );
        }
    }

    fn write(
        &self,
        mut sink: impl std::io::Write,
        width: usize,
        windows: usize,
    ) -> std::io::Result<()> {
        let samples = windows.min(DISPATCH_SAMPLE);
        write!(
            sink,
            "typeudon-parallel-dispatch/v1 pass=coalesce_cells path=admitted_outermost width={width} eligible={windows} sampled={samples}",
        )?;
        for (ordinal, worker) in self.workers.iter().take(samples).enumerate() {
            match worker.load(std::sync::atomic::Ordering::Relaxed) {
                CALLER => write!(sink, " {ordinal}=caller")?,
                UNOBSERVED => {}
                index => write!(sink, " {ordinal}={index}")?,
            }
        }
        writeln!(sink)
    }

    fn report(&self, width: usize, windows: usize) {
        // Ignore stderr errors, like the driver timings. Workers never write to it.
        let _ = self.write(std::io::stderr().lock(), width, windows);
    }
}

/// The ownership of every cell and, for each cell, the cells it conflicts with that lie in its
/// window, from `windows` solved on their own.
fn solve(
    graph: &Graph,
    blocks: &[Vec<Op>],
    windows: &[(usize, usize)],
    kept: &[usize],
    width: usize,
    parallel: bool,
) -> (Vec<Bits>, Bits) {
    use rayon::prelude::*;
    let cell_count = windows
        .last()
        .map_or(0, |(first, words)| first + words * 64);
    let order = Order::new(graph);
    let witness = DispatchWitness::start(parallel);
    let solve_one = |window: &(usize, usize)| {
        if let Some(witness) = &witness {
            witness.observe(windows, window.0);
        }
        let mut part = solve_window(graph, blocks, &order, *window, cell_count, kept);
        symmetrize(&mut part.conflicts);
        part
    };
    // Why batches at the admitted width, and a plain loop when not parallel: a batch is
    // collected before the next starts, so the windows in flight never pass the width the
    // hold was taken for; the sequential loop dispatches nothing at all, which is the
    // fallback for a pass that holds no admission and for a caller already inside a pool.
    let parts: Vec<Window> = if parallel {
        windows
            .chunks(width.max(1))
            .flat_map(|batch| batch.par_iter().map(solve_one).collect::<Vec<_>>())
            .collect()
    } else {
        windows.iter().map(solve_one).collect()
    };
    if let Some(witness) = witness {
        witness.report(width, windows.len());
    }
    let owned = Bits(
        parts
            .iter()
            .flat_map(|part| part.owned.0.iter().copied())
            .collect(),
        0,
    );
    let conflicts = parts.into_iter().flat_map(|part| part.conflicts).collect();
    (conflicts, owned)
}

/// The result of the analysis over the cells of one window.
struct Window {
    owned: Bits,
    conflicts: Vec<Bits>,
}

/// Liveness, ownership and conflicts for the cells in `window`, given as the first cell (a multiple
/// of 64) and the number of 64-bit words.
fn solve_window(
    graph: &Graph,
    blocks: &[Vec<Op>],
    order: &Order,
    window: (usize, usize),
    cell_count: usize,
    kept: &[usize],
) -> Window {
    let (base, words) = window;
    let (reads, kill) = block_rows(blocks, order, base, words);
    let live = Live::solve(
        &order.successors,
        &order.predecessors,
        words,
        &reads,
        &kill,
        Prefer::Lowest,
        |_| true,
    )
    .expect("an unconditional charge never stops the solve");
    drop((reads, kill));
    let mut owned = Bits(vec![0; words], base);
    for cell in base..(base + words * 64).min(cell_count) {
        owned.set(cell);
    }
    for event in &graph.events {
        for (word, live) in owned.0.iter_mut().zip(live.start(order.finish[*event])) {
            *word &= !live;
        }
    }
    for cell in kept {
        owned.clear(*cell);
    }
    // Why a bit matrix and not a set per cell: thousands of cells are live at once, and one set
    // entry per live cell per write took gigabytes. Each write records the cells live at it in its
    // own row, and the rows are made symmetric once the sweep is done, which nothing reads before.
    let mut conflicts = vec![Bits(vec![0; words], base); words * 64];
    let row_of = |cell: usize| cell.checked_sub(base).filter(|row| *row < words * 64);
    let mut now = Bits(vec![0; words], base);
    let mut across = Bits(vec![0; words], base);
    for (block, ops) in blocks.iter().enumerate() {
        live.end_into(&order.successors, order.finish[block], &mut now.0);
        for op in ops.iter().rev() {
            match op {
                Op::Copy { from, to } => {
                    // Why the two bits are restored and `now` is not cloned: a copy of the whole
                    // live set per write is an allocation each.
                    if let Some(row) = row_of(to.0) {
                        let row = &mut conflicts[row];
                        let (had_to, had_from) = (row.get(to.0), row.get(from.0));
                        row.union(&now);
                        row.assign(to.0, had_to);
                        row.assign(from.0, had_from);
                    }
                }
                Op::Extern {
                    writes, reentrant, ..
                } => {
                    if *reentrant {
                        across.0.copy_from_slice(&now.0);
                        for write in writes {
                            across.clear(write.0);
                        }
                        owned.subtract(&across);
                    }
                    for write in writes {
                        if let Some(row) = row_of(write.0) {
                            let row = &mut conflicts[row];
                            let had = row.get(write.0);
                            row.union(&now);
                            row.assign(write.0, had);
                        }
                    }
                }
                Op::Read(_) => {}
            }
            op.apply(&mut now);
        }
    }
    Window { owned, conflicts }
}

/// Makes the bit matrix symmetric: each row gains the bits of its column. Why by 64 by 64 blocks
/// and not a visit of every set bit: a program with tens of thousands of cells has most of a
/// dense matrix set, and the visit is one random write per set bit.
///
/// Why two passes: the final value of block `(row, column)` reads the old `(row, column)` and
/// `(column, row)`, so writing in place from several threads would race. The first pass computes
/// the final blocks on and above the diagonal into a side table without touching the matrix; the
/// second fills each 64-row band from that table, transposing the blocks below the diagonal.
fn symmetrize(matrix: &mut [Bits]) {
    use rayon::prelude::*;
    let rows = matrix.len();
    let words = rows.div_ceil(64);
    let fetch = |matrix: &[Bits], row: usize, column: usize| -> [u64; 64] {
        let mut block = [0u64; 64];
        for (offset, word) in block.iter_mut().enumerate() {
            if let Some(bits) = matrix.get(row * 64 + offset) {
                *word = bits.0[column];
            }
        }
        block
    };
    fn fill_band(band: usize, rows: &mut [Bits], upper: &[Vec<[u64; 64]>]) {
        for column in 0..upper.len() {
            let block = if column >= band {
                upper[band][column - band]
            } else {
                let mut block = upper[column][band - column];
                transpose(&mut block);
                block
            };
            for (bits, word) in rows.iter_mut().zip(&block) {
                bits.0[column] = *word;
            }
        }
    }
    // Why sequential inside a pool: this runs inside the window being solved, which a pool
    // already runs beside the other windows (or the other segments). Forking here would put a
    // second dispatch under every window in flight — the side tables multiplying past the
    // admitted width — for no extra cores. Outside a pool the caller is the outermost
    // dispatch and may fork. The two ways compute the same blocks into the same table.
    let upper: Vec<Vec<[u64; 64]>> = {
        let matrix: &[Bits] = matrix;
        let compute = |row: usize| {
            (row..words)
                .map(|column| {
                    let mut upper = fetch(matrix, row, column);
                    let mut lower = fetch(matrix, column, row);
                    transpose(&mut lower);
                    for (word, other) in upper.iter_mut().zip(&lower) {
                        *word |= other;
                    }
                    upper
                })
                .collect::<Vec<_>>()
        };
        if crate::may_fork() {
            (0..words).into_par_iter().map(compute).collect()
        } else {
            (0..words).map(compute).collect()
        }
    };
    if crate::may_fork() {
        matrix
            .par_chunks_mut(64)
            .enumerate()
            .for_each(|(band_index, rows)| fill_band(band_index, rows, &upper));
    } else {
        for (band_index, rows) in matrix.chunks_mut(64).enumerate() {
            fill_band(band_index, rows, &upper);
        }
    }
}

/// Transposes a 64 by 64 bit matrix whose row `r` is `block[r]` with bit `c` the element at column `c`.
fn transpose(block: &mut [u64; 64]) {
    let mut size = 32;
    let mut mask = 0x0000_0000_FFFF_FFFFu64;
    while size != 0 {
        let mut row = 0;
        while row < 64 {
            let swap = ((block[row] >> size) ^ block[row + size]) & mask;
            block[row] ^= swap << size;
            block[row + size] ^= swap;
            row = (row + size + 1) & !size;
        }
        size >>= 1;
        mask ^= mask << size;
    }
}

/// What one instruction group does to cells.
enum Op {
    Copy {
        from: SlotId,
        to: SlotId,
    },
    Extern {
        reads: Vec<SlotId>,
        /// The cells the extern writes, or may write.
        writes: Vec<SlotId>,
        reentrant: bool,
    },
    Read(SlotId),
}

impl Op {
    /// The same group over dense cell numbers; cells without a number never matter and are dropped.
    fn remap(self, dense: &[usize]) -> Op {
        let cells = |slots: Vec<SlotId>| -> Vec<SlotId> {
            slots
                .into_iter()
                .filter(|slot| dense[slot.0] != usize::MAX)
                .map(|slot| SlotId(dense[slot.0]))
                .collect()
        };
        match self {
            Op::Copy { from, to } => match (dense[from.0], dense[to.0]) {
                (usize::MAX, usize::MAX) => Op::Extern {
                    reads: Vec::new(),
                    writes: Vec::new(),
                    reentrant: false,
                },
                (usize::MAX, to) => Op::Extern {
                    reads: Vec::new(),
                    writes: vec![SlotId(to)],
                    reentrant: false,
                },
                (from, usize::MAX) => Op::Read(SlotId(from)),
                (from, to) => Op::Copy {
                    from: SlotId(from),
                    to: SlotId(to),
                },
            },
            Op::Extern {
                reads,
                writes,
                reentrant,
            } => Op::Extern {
                reads: cells(reads),
                writes: cells(writes),
                reentrant,
            },
            Op::Read(slot) => match dense[slot.0] {
                usize::MAX => Op::Extern {
                    reads: Vec::new(),
                    writes: Vec::new(),
                    reentrant: false,
                },
                cell => Op::Read(SlotId(cell)),
            },
        }
    }
    /// Records the cells the group overwrites, the counterpart of `apply` for a set of cells
    /// that are not live whatever follows.
    fn unapply(&self, dead: &mut Bits) {
        match self {
            Op::Copy { from, to } => {
                dead.set(to.0);
                dead.clear(from.0);
            }
            Op::Extern { reads, writes, .. } => {
                for write in writes {
                    dead.set(write.0);
                }
                for read in reads {
                    dead.clear(read.0);
                }
            }
            Op::Read(slot) => dead.clear(slot.0),
        }
    }
    /// Turns the cells live after the group into those live before it.
    fn apply(&self, live: &mut Bits) {
        match self {
            Op::Copy { from, to } => {
                live.clear(to.0);
                live.set(from.0);
            }
            Op::Extern { reads, writes, .. } => {
                for write in writes {
                    live.clear(write.0);
                }
                for read in reads {
                    live.set(read.0);
                }
            }
            Op::Read(slot) => live.set(slot.0),
        }
    }
}

fn ops(
    graph: &Graph,
    block: usize,
    code: &[Instruction],
    extern_inputs: &HashMap<String, usize>,
) -> Vec<Op> {
    let mut ops = Vec::new();
    let range = graph.bounds[block]..graph.bounds[block + 1];
    for access in accesses(code, range, extern_inputs) {
        match &code[access.end] {
            Instruction::Copy => {
                let (Some(from), Some(to)) = (access.reads().next(), access.writes().next()) else {
                    continue;
                };
                if from != to {
                    ops.push(Op::Copy { from, to });
                }
            }
            Instruction::Extern(signature, _) => ops.push(Op::Extern {
                reads: access.reads().collect(),
                writes: access.writes().collect(),
                reentrant: !effect(signature).cannot_run_project_code(),
            }),
            _ => ops.extend(access.reads().map(Op::Read)),
        }
    }
    ops
}

/// The successor graph liveness runs over, and the order it visits blocks in: by the depth-first
/// finishing order of that graph. Why a heap ordered by it and not a first-in first-out queue:
/// liveness flows from successors to predecessors, so a block is best evaluated after its
/// successors. Taken in queue order, a program of tens of thousands of blocks evaluated each about
/// 65 times; the fixed point is the same in any order. It depends on the graph only, so every
/// window shares one.
///
/// Why blocks with the same many successors share a join node numbered after the blocks: the
/// returns of one function all go to the return points of its every caller, and joining those
/// hundreds of starts again for each return block and each change dominated the pass. The node
/// holds that union once and each such block reads it, which changes no fixed point.
struct Order {
    /// The position of each block in the finishing order; liveness keeps its rows by position, so
    /// that a block and its successors, which finish close by, lie close in memory.
    finish: Vec<usize>,
    /// The positions of the successors and predecessors of the block at each position.
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
}

/// A block with more successors than this reads a shared join node.
const JOIN_FAN_OUT: usize = 3;

impl Order {
    fn new(graph: &Graph) -> Self {
        let mut successors = graph.successors.clone();
        let mut predecessors = graph.predecessors.clone();
        let mut joins = HashMap::<Vec<usize>, usize>::default();
        let mut joined = vec![false; graph.successors.len()];
        for block in 0..graph.successors.len() {
            if successors[block].len() <= JOIN_FAN_OUT {
                continue;
            }
            let mut targets = successors[block].clone();
            targets.sort_unstable();
            targets.dedup();
            let join = match joins.get(&targets) {
                Some(join) => *join,
                None => {
                    let join = successors.len();
                    for target in &targets {
                        predecessors[*target].push(join);
                    }
                    joins.insert(targets.clone(), join);
                    successors.push(targets);
                    predecessors.push(Vec::new());
                    join
                }
            };
            successors[block] = vec![join];
            joined[block] = true;
            predecessors[join].push(block);
        }
        // One pass over the edges: removing each joined block from its targets' lists one block
        // at a time costs the product of the call sites and their return points.
        for from in &mut predecessors[..joined.len()] {
            from.retain(|from| !joined.get(*from).copied().unwrap_or(false));
        }
        let count = successors.len();
        let mut finish = vec![usize::MAX; count];
        let mut finished = 0;
        let mut entered = vec![false; count];
        for root in 0..count {
            if entered[root] {
                continue;
            }
            entered[root] = true;
            let mut stack = vec![(root, 0)];
            while let Some((block, next)) = stack.last_mut() {
                if let Some(&successor) = successors[*block].get(*next) {
                    *next += 1;
                    if !entered[successor] {
                        entered[successor] = true;
                        stack.push((successor, 0));
                    }
                } else {
                    finish[*block] = finished;
                    finished += 1;
                    stack.pop();
                }
            }
        }
        let at = |lists: Vec<Vec<usize>>| {
            let mut by_position = vec![Vec::new(); count];
            for (block, list) in lists.into_iter().enumerate() {
                by_position[finish[block]] = list.into_iter().map(|to| finish[to]).collect();
            }
            by_position
        };
        Self {
            successors: at(successors),
            predecessors: at(predecessors),
            finish,
        }
    }
}

/// The rows of `order`'s blocks that make cells live: what each block reads before writing it, and
/// what it writes before reading it.
fn block_rows(
    blocks: &[Vec<Op>],
    order: &Order,
    base: usize,
    words: usize,
) -> (Vec<u64>, Vec<u64>) {
    let count = order.successors.len();
    // Why each block is reduced to the cells it makes live (`reads`) and the cells it writes
    // before reading (`kill`) once per window: the start of a block is `reads | (end & !kill)`,
    // so evaluating it again after a successor changed costs a few words and does not walk
    // the operations of the block, which are mostly outside a narrow window.
    let mut reads = vec![0u64; count * words];
    let mut kill = vec![0u64; count * words];
    let mut block_reads = Bits(vec![0; words], base);
    let mut block_kill = Bits(vec![0; words], base);
    for (block, ops) in blocks.iter().enumerate() {
        if ops.is_empty() {
            continue;
        }
        block_reads.0.fill(0);
        block_kill.0.fill(0);
        for op in ops.iter().rev() {
            op.apply(&mut block_reads);
            op.unapply(&mut block_kill);
        }
        let position = order.finish[block];
        reads[position * words..][..words].copy_from_slice(&block_reads.0);
        kill[position * words..][..words].copy_from_slice(&block_kill.0);
    }
    (reads, kill)
}
