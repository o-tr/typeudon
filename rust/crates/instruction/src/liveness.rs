//! The backward liveness solver the instruction passes share, and the bit set it works on.
//!
//! A block is described by the cells it reads before writing them (`reads`) and the cells it
//! writes before reading them (`kill`), so the cells live at its start are
//! `reads | (end & !kill)`, where `end` is the union of its successors' starts. A call, a
//! suspension or a program exit is folded into those two rows by the client; the solver knows
//! nothing about instructions, so every pass that asks "is this cell read before it is
//! rewritten" asks it the same way and is bounded the same way.

use crate::HashMap;

/// The most successors a block's end is read from again at each evaluation.
///
/// Why a wider block keeps the union instead: it is evaluated again whenever one of its successors
/// changes, and reading all of them each time costs the square of their number. Starts only grow,
/// so adding the changed one to the kept union gives the same cells.
const DIRECT: usize = 8;

/// How a client numbers its blocks, which is the order the solver prefers to evaluate them in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Prefer {
    /// The lowest-numbered queued block first; fits a numbering where a block comes before the
    /// blocks it flows into.
    Lowest,
    /// The highest-numbered queued block first; fits code order, where control mostly flows to
    /// higher numbers and liveness flows back.
    Highest,
}

/// The cells live at the start of each block, `words` words per block in block order.
pub struct Live {
    words: usize,
    start: Vec<u64>,
}

impl Live {
    /// Solves until nothing changes. `charge` is asked before each evaluation of a block and
    /// stops the solve when it answers `false`, which gives `None`.
    pub fn solve(
        successors: &[Vec<usize>],
        predecessors: &[Vec<usize>],
        words: usize,
        reads: &[u64],
        kill: &[u64],
        prefer: Prefer,
        mut charge: impl FnMut(usize) -> bool,
    ) -> Option<Self> {
        let count = successors.len();
        let mut live = Self {
            words,
            start: vec![0; count * words],
        };
        // Why only the blocks that read a cell are queued: the start of any other block is empty
        // until a successor changes, so evaluating it first finds nothing.
        let seeds =
            (0..count).filter(|block| reads[block * words..][..words].iter().any(|w| *w != 0));
        live.run(
            successors,
            predecessors,
            reads,
            kill,
            prefer,
            seeds,
            &mut charge,
        )
        .then_some(live)
    }

    /// Solves again after the rows of the `changed` blocks grew, from the solution already held.
    /// The starts only grow when rows grow, so the old solution lies below the new one and only
    /// the changed blocks need queuing.
    pub fn resume(
        &mut self,
        successors: &[Vec<usize>],
        predecessors: &[Vec<usize>],
        reads: &[u64],
        kill: &[u64],
        prefer: Prefer,
        changed: impl IntoIterator<Item = usize>,
    ) {
        self.run(
            successors,
            predecessors,
            reads,
            kill,
            prefer,
            changed,
            &mut |_| true,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn run(
        &mut self,
        successors: &[Vec<usize>],
        predecessors: &[Vec<usize>],
        reads: &[u64],
        kill: &[u64],
        prefer: Prefer,
        seeds: impl IntoIterator<Item = usize>,
        charge: &mut impl FnMut(usize) -> bool,
    ) -> bool {
        let (count, words) = (successors.len(), self.words);
        // Why a bitmap over block numbers and not a heap: the next block to evaluate is the
        // extreme queued number, and a heap pays a logarithmic sift on each of the hundreds of
        // thousands of evaluations a window makes. A queued number beyond the cursor moves it.
        let mut pending = vec![0u64; count.div_ceil(64)];
        // The words before `low` and from `high` on are empty.
        let (mut low, mut high) = (pending.len(), 0);
        for block in seeds {
            pending[block / 64] |= 1 << (block % 64);
            low = low.min(block / 64);
            high = high.max(block / 64 + 1);
        }
        let mut now = vec![0u64; words];
        // The union of the successors' starts of each wide block evaluated so far.
        let mut ends = HashMap::<usize, Vec<u64>>::default();
        loop {
            let block = match prefer {
                Prefer::Lowest => {
                    while low < pending.len() && pending[low] == 0 {
                        low += 1;
                    }
                    let Some(&word) = pending.get(low) else {
                        break;
                    };
                    let block = low * 64 + word.trailing_zeros() as usize;
                    pending[low] = word & (word - 1);
                    block
                }
                Prefer::Highest => {
                    while high > 0 && pending[high - 1] == 0 {
                        high -= 1;
                    }
                    if high == 0 {
                        break;
                    }
                    let word = pending[high - 1];
                    let block = (high - 1) * 64 + 63 - word.leading_zeros() as usize;
                    pending[high - 1] = word & !(1 << (block % 64));
                    block
                }
            };
            if !charge(block) {
                return false;
            }
            if successors[block].len() <= DIRECT {
                self.end_into(successors, block, &mut now);
            } else if let Some(end) = ends.get(&block) {
                now.copy_from_slice(end);
            } else {
                self.end_into(successors, block, &mut now);
                ends.insert(block, now.clone());
            }
            let range = block * words..(block + 1) * words;
            let mut changed = false;
            for (((start, end), reads), kill) in self.start[range.clone()]
                .iter_mut()
                .zip(&now)
                .zip(&reads[range.clone()])
                .zip(&kill[range])
            {
                let value = reads | (end & !kill);
                changed |= value != *start;
                *start = value;
            }
            if changed {
                for predecessor in &predecessors[block] {
                    if let Some(end) = ends.get_mut(predecessor) {
                        union_words(end, self.start(block));
                    }
                    pending[predecessor / 64] |= 1 << (predecessor % 64);
                    low = low.min(predecessor / 64);
                    high = high.max(predecessor / 64 + 1);
                }
            }
        }
        true
    }

    /// The cells live at the start of `block`.
    pub fn start(&self, block: usize) -> &[u64] {
        &self.start[block * self.words..][..self.words]
    }

    /// The cells live where control leaves `block`, computed into `now` because stored they would
    /// double the sets.
    pub(crate) fn end_into(&self, successors: &[Vec<usize>], block: usize, now: &mut [u64]) {
        now.fill(0);
        for successor in &successors[block] {
            union_words(now, self.start(*successor));
        }
    }
}

/// The cells live at the start of each block, kept as sorted lists of cell numbers.
///
/// Why a second form next to `Live`: a pass that numbers many cells and keeps few live at a block
/// pays memory in proportion to the blocks-by-cells product with words, and the lists pay for the
/// live cells only.
pub(crate) struct SparseLive {
    start: Vec<Vec<u32>>,
}

impl SparseLive {
    /// Solves until nothing changes. `reads` and `writes` are the sorted cells each block reads
    /// before writing and the cells it writes; `successors` holds only the edges liveness follows.
    pub(crate) fn solve(
        successors: &[Vec<usize>],
        reads: Vec<Vec<u32>>,
        writes: &[Vec<u32>],
    ) -> Self {
        let blocks = successors.len();
        let mut predecessors = vec![Vec::<usize>::new(); blocks];
        for (from, targets) in successors.iter().enumerate() {
            for &to in targets {
                predecessors[to].push(from);
            }
        }
        let mut start = reads.clone();
        let mut queue: Vec<usize> = (0..blocks).collect();
        let mut queued = vec![true; blocks];
        while let Some(block) = queue.pop() {
            queued[block] = false;
            let mut new = Self::end_of(successors, &start, block);
            new.retain(|bit| writes[block].binary_search(bit).is_err());
            let new = merge_sorted(&new, &reads[block]);
            if new != start[block] {
                start[block] = new;
                for &predecessor in &predecessors[block] {
                    if !queued[predecessor] {
                        queued[predecessor] = true;
                        queue.push(predecessor);
                    }
                }
            }
        }
        Self { start }
    }

    fn end_of(successors: &[Vec<usize>], start: &[Vec<u32>], block: usize) -> Vec<u32> {
        let mut out = Vec::new();
        for &successor in &successors[block] {
            out = merge_sorted(&out, &start[successor]);
        }
        out
    }

    /// The sorted cells live where control leaves `block`. Computed when asked, because stored
    /// they would double the lists.
    pub(crate) fn end(&self, successors: &[Vec<usize>], block: usize) -> Vec<u32> {
        Self::end_of(successors, &self.start, block)
    }
}

/// The sorted union of two sorted lists without repeats.
fn merge_sorted(left: &[u32], right: &[u32]) -> Vec<u32> {
    if left.is_empty() {
        return right.to_vec();
    }
    let mut merged = Vec::with_capacity(left.len() + right.len());
    let (mut l, mut r) = (0, 0);
    while l < left.len() && r < right.len() {
        match left[l].cmp(&right[r]) {
            std::cmp::Ordering::Less => {
                merged.push(left[l]);
                l += 1;
            }
            std::cmp::Ordering::Greater => {
                merged.push(right[r]);
                r += 1;
            }
            std::cmp::Ordering::Equal => {
                merged.push(left[l]);
                l += 1;
                r += 1;
            }
        }
    }
    merged.extend_from_slice(&left[l..]);
    merged.extend_from_slice(&right[r..]);
    merged
}

/// Adds `source` to `target`; whether `target` changed.
pub fn union_words(target: &mut [u64], source: &[u64]) -> bool {
    let mut changed = false;
    for (target, source) in target.iter_mut().zip(source) {
        let merged = *target | *source;
        changed |= merged != *target;
        *target = merged;
    }
    changed
}

pub(crate) fn set_bit(words: &mut [u64], bit: usize) {
    words[bit / 64] |= 1 << (bit % 64);
}

pub(crate) fn clear_bit(words: &mut [u64], bit: usize) {
    words[bit / 64] &= !(1 << (bit % 64));
}

#[derive(Clone, PartialEq)]
/// A set of cells held as words; the second field is the first cell the words cover. Cells outside
/// that range are ignored by `set`, `clear` and `get`.
pub(crate) struct Bits(pub(crate) Vec<u64>, pub(crate) usize);

impl Bits {
    pub(crate) fn new(len: usize) -> Self {
        Self(vec![0; len.div_ceil(64)], 0)
    }
    pub(crate) fn word(&self, bit: usize) -> Option<usize> {
        let word = bit.checked_sub(self.1)? / 64;
        (word < self.0.len()).then_some(word)
    }
    pub(crate) fn set(&mut self, bit: usize) {
        if let Some(word) = self.word(bit) {
            self.0[word] |= 1 << (bit % 64);
        }
    }
    pub(crate) fn clear(&mut self, bit: usize) {
        if let Some(word) = self.word(bit) {
            self.0[word] &= !(1 << (bit % 64));
        }
    }
    pub(crate) fn assign(&mut self, bit: usize, value: bool) {
        if value {
            self.set(bit);
        } else {
            self.clear(bit);
        }
    }
    pub(crate) fn get(&self, bit: usize) -> bool {
        self.word(bit)
            .is_some_and(|word| self.0[word] >> (bit % 64) & 1 == 1)
    }
    pub(crate) fn union(&mut self, other: &Bits) {
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word |= other;
        }
    }
    pub(crate) fn subtract(&mut self, other: &Bits) {
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word &= !other;
        }
    }
}
