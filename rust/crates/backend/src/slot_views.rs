use super::*;

/// The native cell cannot go through an Object[] frame. Only direct private
/// copies of its numeric view can keep it live through a preserving extern.
#[derive(Clone, Copy)]
pub(super) struct EnumView {
    pub cell: SlotId,
    pub start: usize,
    pub private: bool,
}

impl Emitter<'_> {
    pub(super) fn private_enum_copy(&mut self, source: Value, destination: Value) {
        if let (Some(from), Some(to)) = (source.payload, destination.payload)
            && let Some(view) = self.proof.enum_views.get(&from).copied()
            && let Some(copy) = self.proof.enum_views.get_mut(&to)
            && copy.cell == view.cell
        {
            copy.private = view.private;
        }
    }
}

/// The Double slots that were produced from an Int32 or UInt32 cell, with the cell: a reader that
/// wants the integer takes the cell instead of converting the Double again. A view is valid within
/// one statement, so the table is cleared per statement. The cell of a view holds one value for as
/// long as the view is read: a mutable local is named by the copy its read made
/// (`read_integer_cell`), never by its own cell.
/// Why the maps are private: every reader and writer goes through these methods, so each one of
/// them can be audited and ablated here.
#[derive(Default, Clone)]
pub(super) struct DoubleViews {
    int32: HashMap<SlotId, SlotId>,
    uint32: HashMap<SlotId, SlotId>,
}

impl DoubleViews {
    pub(super) fn int32_cell(&self, double: SlotId) -> Option<SlotId> {
        self.int32.get(&double).copied()
    }
    pub(super) fn uint32_cell(&self, double: SlotId) -> Option<SlotId> {
        self.uint32.get(&double).copied()
    }
    pub(super) fn record_int32(&mut self, double: SlotId, cell: SlotId) {
        self.int32.insert(double, cell);
    }
    pub(super) fn record_uint32(&mut self, double: SlotId, cell: SlotId) {
        self.uint32.insert(double, cell);
    }
    /// Records the view unless the Double already has one.
    pub(super) fn keep_int32(&mut self, double: SlotId, cell: SlotId) {
        self.int32.entry(double).or_insert(cell);
    }
    pub(super) fn keep_uint32(&mut self, double: SlotId, cell: SlotId) {
        self.uint32.entry(double).or_insert(cell);
    }
    pub(super) fn clear(&mut self) {
        self.int32.clear();
        self.uint32.clear();
    }
    pub(super) fn is_empty(&self) -> bool {
        self.int32.is_empty() && self.uint32.is_empty()
    }
    /// The views of both kinds, as pairs of a Double and its cell.
    pub(super) fn pairs(&self) -> impl Iterator<Item = (SlotId, SlotId)> + '_ {
        self.int32.iter().chain(&self.uint32).map(|(a, b)| (*a, *b))
    }
    /// Puts back the views of `outer` that nothing in `written` touched.
    pub(super) fn restore(&mut self, outer: DoubleViews, written: &HashSet<SlotId>) {
        for (double, cell) in outer.int32 {
            if !written.contains(&double) && !written.contains(&cell) {
                self.keep_int32(double, cell);
            }
        }
        for (double, cell) in outer.uint32 {
            if !written.contains(&double) && !written.contains(&cell) {
                self.keep_uint32(double, cell);
            }
        }
    }
}
