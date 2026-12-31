use super::index::Write;
use crate::*;

/// What a loop does to the locals it holds, in the order the walk met it.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Write {
        binding: BindingId,
        write: Write,
    },
    /// A promise handler names the local in its capture list.
    Capture {
        binding: BindingId,
        then: ExprId,
    },
}

impl Event {
    pub fn binding(self) -> BindingId {
        match self {
            Self::Write { binding, .. } | Self::Capture { binding, .. } => binding,
        }
    }
}

/// The writes and captures of a program in walk order, and the stretch each loop covers. It owns
/// its data, so a pass that rewrites the program can keep it after the `Index` it came from, which
/// borrows the program, has gone.
#[derive(Clone, Debug, Default)]
pub struct Events {
    pub(super) list: Vec<Event>,
    pub(super) loops: HashMap<StmtId, (usize, usize)>,
}

impl Events {
    /// Everything inside the loop `stmt`, its header and handlers included; empty for any other
    /// statement. A repeated statement identity covers the stretch from the first to the last.
    pub fn within(&self, stmt: StmtId) -> &[Event] {
        self.loops
            .get(&stmt)
            .map_or(&[], |&(start, end)| &self.list[start..end])
    }

    /// The locals that some promise handler names in its capture list.
    pub fn captures(&self) -> impl Iterator<Item = BindingId> + '_ {
        self.list.iter().filter_map(|event| match event {
            Event::Capture { binding, .. } => Some(*binding),
            Event::Write { .. } => None,
        })
    }

    pub(super) fn span(&mut self, stmt: StmtId, start: usize) {
        let end = self.list.len();
        self.loops
            .entry(stmt)
            .and_modify(|span| *span = (span.0.min(start), span.1.max(end)))
            .or_insert((start, end));
    }
}
