//! A range for each cell of a short array, beside the one of its family (`element_hypotheses`).
//!
//! ```ts
//! const state: number[] = new Array<number>(4).fill(0); // [0] a side, [2] and [3] squares
//! const side = state[0] ?? 0; // 0 or 1, whatever the squares hold
//! ```
//!
//! A family is split when every one of its allocations writes its length as a literal of at most
//! `CELLS`, nothing but an element access or `fill` writes it, and nothing moves its elements.
//! Cell `i` is position `i` of any array of the family, so aliases share it. A store joins its
//! value into every cell its index may name, and every cell where the index has no range. A read
//! takes the join of the cells its index may name. Positions from `CELLS` up are not tracked, so
//! a read that may name one takes the family's range.
//!
//! The ranges are assumptions of the same solve as the family's, and are kept only once a solve
//! under them finds every store inside them.
use crate::hir::ExprId;
use crate::integer_range::{IntegerKind, Range};
use std::sync::Arc;
use typeudon_hir::{HashMap, HashSet};

/// The assumed range of each cell of one family; `None` for a cell that takes the family's range.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Ranges {
    pub(super) positions: Arc<[Option<Range>]>,
    pub(super) written: Option<Range>,
}

impl Ranges {
    pub(super) fn iter(&self) -> impl Iterator<Item = &Option<Range>> {
        self.positions.iter().chain([&self.written])
    }
}

/// The operands whose cells a solve under `next` may continue from the fixpoint of one under
/// `held` after walking their readers again, or `None` where some cell narrowed.
pub(super) fn widened(
    held: &HashMap<ExprId, Ranges>,
    next: &HashMap<ExprId, Ranges>,
) -> Option<HashSet<ExprId>> {
    if next.keys().any(|key| !held.contains_key(key)) {
        return None;
    }
    let mut moved = HashSet::default();
    for (key, cells) in held {
        match next.get(key) {
            Some(next) if next == cells => continue,
            Some(next) => {
                let covers = cells.iter().zip(next.iter()).all(|pair| match pair {
                    (_, None) => true,
                    (Some(held), Some(next)) => held.join(*next) == *next,
                    (None, Some(_)) => false,
                });
                if !covers {
                    return None;
                }
            }
            None => {}
        }
        moved.insert(*key);
    }
    Some(moved)
}

/// The most cells a family is split into. It bounds what a split costs: a settle visits each
/// store once per cell, and a read joins at most this many ranges.
pub(crate) const CELLS: u32 = 32;

/// How many times a cell's range may change before the cell takes the family's range.
const GROWTH: u8 = 3;

/// The settled round from which every cell takes the family's range, which leaves the families
/// rounds to settle in before they are dropped (`element_hypotheses`'s `ROUNDS`).
pub(super) const CUTOFF: usize = 8;

/// Where one store of a family writes.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    /// An item of an array literal.
    At(u32),
    /// An element access with this index expression.
    Index(ExprId),
    /// A fill of a fresh allocation, before any cursor can count its elements.
    Initial,
    /// `fill` on an existing array.
    All,
}

/// What one store did in a solve.
#[derive(Clone, Copy)]
pub(super) struct Write {
    pub(super) slot: Slot,
    /// The range of the stored value; `None` where the solve has none.
    pub(super) value: Option<Range>,
    /// The range of the index of a `Slot::Index`; `None` where the solve has none.
    pub(super) index: Option<Range>,
}

impl Write {
    /// The cells of `count` the store may write.
    fn cells(self, count: usize) -> std::ops::Range<usize> {
        let at = match (self.slot, self.index) {
            (Slot::At(at), _) => (i64::from(at), i64::from(at)),
            (Slot::Index(_), Some(index)) => (index.min, index.max),
            (Slot::Initial | Slot::All, _) | (Slot::Index(_), None) => return 0..count,
        };
        let clamp =
            |position: i64| usize::try_from(position.max(0)).map_or(count, |p| p.min(count));
        clamp(at.0)..clamp(at.1.saturating_add(1))
    }
    /// Whether the solve left out what the store writes or where.
    fn unknown(self) -> bool {
        self.value.is_none() || matches!(self.slot, Slot::Index(_)) && self.index.is_none()
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Cell {
    /// No store has reached the cell: it is assumed to hold only zeros.
    Unstored,
    /// The range of the stores of the solve before, and how many times it changed.
    Joined(Range, u8),
    /// The cell takes the family's range.
    Wide,
}

impl Cell {
    fn assumed(self) -> Option<Range> {
        match self {
            Self::Unstored => Some(Range {
                min: 0,
                max: 0,
                kind: IntegerKind::Number,
            }),
            Self::Joined(range, _) => Some(range),
            Self::Wide => None,
        }
    }
    /// The cell for the next solve, given the join of the stores that reach it. `partial` says
    /// that some store was left out, so the range may grow and must not shrink.
    fn next(self, grown: Option<Range>, partial: bool) -> Self {
        match (self, grown) {
            (Self::Wide, _) | (Self::Unstored, None) => self,
            (Self::Unstored, Some(grown)) => Self::Joined(grown, 0),
            (Self::Joined(..), None) => self,
            (Self::Joined(held, count), Some(grown)) => {
                let inside = grown.min >= held.min && grown.max <= held.max;
                match inside {
                    true if partial || grown == held || count >= GROWTH => self,
                    true => Self::Joined(grown, count + 1),
                    false if count < GROWTH => Self::Joined(held.join(grown), count + 1),
                    false => Self::Wide,
                }
            }
        }
    }
}

/// The cells of one family.
pub(super) struct Cells {
    positions: Vec<Cell>,
    // A summary of all writes after allocation. Only an independently proved
    // written position may ignore what its allocation put there.
    written: Cell,
}

impl Cells {
    pub(super) fn new(count: u32, written: bool) -> Option<Self> {
        (count > 0 || written).then(|| Self {
            positions: vec![Cell::Unstored; count as usize],
            written: if written { Cell::Unstored } else { Cell::Wide },
        })
    }
    /// The assumed range of each cell.
    pub(super) fn assumed(&self) -> Ranges {
        Ranges {
            positions: self.positions.iter().map(|cell| cell.assumed()).collect(),
            written: self.written.assumed(),
        }
    }
    /// Gives every cell the family's range. Whether an assumption changed.
    pub(super) fn widen(&mut self) -> bool {
        let changed =
            self.written != Cell::Wide || self.positions.iter().any(|cell| *cell != Cell::Wide);
        self.positions.fill(Cell::Wide);
        self.written = Cell::Wide;
        changed
    }
    /// Checks the live stores of the family against the solve that assumed the cells. A store
    /// the solve left a range out of is skipped, as another assumption may give it one; `strict`
    /// is set once nothing else moves, and then counts it as writing anything it may. Whether an
    /// assumption changed.
    pub(super) fn settle(&mut self, writes: &[Write], strict: bool) -> bool {
        let count = self.positions.len();
        let mut grown: Vec<Option<Range>> = vec![None; count + 1];
        let mut unbounded = vec![false; count + 1];
        let mut partial = false;
        for write in writes {
            if write.unknown() && !strict {
                partial = true;
                continue;
            }
            let later = matches!(write.slot, Slot::Index(_) | Slot::All);
            for cell in write.cells(count).chain(later.then_some(count)) {
                match write.value {
                    Some(value) => {
                        grown[cell] = Some(grown[cell].map_or(value, |held| held.join(value)));
                    }
                    None => unbounded[cell] = true,
                }
            }
        }
        let mut changed = false;
        for ((cell, grown), unbounded) in self
            .positions
            .iter_mut()
            .chain([&mut self.written])
            .zip(grown)
            .zip(unbounded)
        {
            let next = match unbounded {
                true => Cell::Wide,
                false => cell.next(grown, partial),
            };
            changed |= next.assumed() != cell.assumed();
            *cell = next;
        }
        changed
    }
}

/// The range of a read at `index` among the assumed `cells`, `None` where the read may name a
/// position outside them or a cell that takes the family's range.
pub(super) fn read(cells: &[Option<Range>], index: Range) -> Option<Range> {
    let first = usize::try_from(index.min).ok()?;
    let last = usize::try_from(index.max).ok()?;
    let mut cells = cells.get(first..=last)?.iter();
    let start = (*cells.next()?)?;
    cells.try_fold(start, |range, cell| Some(range.join((*cell)?)))
}
