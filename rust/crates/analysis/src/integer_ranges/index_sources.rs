//! Which locals of a function an array position is computed from. A relation about any other local
//! proves an access only where an `if` compares both with one bound, so a full table
//! (`relations::FACTS`) keeps such relations apart, in places of their own.
use super::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// What a full table asks of the function its relations are about.
#[derive(Debug, Default)]
pub(super) struct Positions {
    /// The locals that an index of an element or the test of a loop depends on
    /// (`dependencies::Graph::sources`). Without it every local may be one.
    sources: Option<HashSet<BindingId>>,
    /// Whether a table dropped a relation that could be about a position.
    dropped: AtomicBool,
}
// Why not `dropped`: it says what a walk met, not what holds.
impl PartialEq for Positions {
    fn eq(&self, other: &Self) -> bool {
        self.sources == other.sources
    }
}
impl Eq for Positions {}
impl Positions {
    pub(super) fn new(sources: HashSet<BindingId>) -> Arc<Self> {
        Arc::new(Self {
            sources: Some(sources),
            dropped: AtomicBool::new(false),
        })
    }
    pub(super) fn is_idle(&self, local: BindingId) -> bool {
        self.sources
            .as_ref()
            .is_some_and(|sources| !sources.contains(&local))
    }
    pub(super) fn note_dropped(&self) {
        self.dropped.store(true, Ordering::Relaxed);
    }
    pub(super) fn dropped(&self) -> bool {
        self.dropped.load(Ordering::Relaxed)
    }
}
