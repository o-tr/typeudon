//! How often an analysis gave up at one of its size limits. Giving up only weakens a result, so
//! nothing else makes a program that outgrew a limit visible. The counters exist only with the
//! `budget-counter` feature, which the root crate's tests enable, so a shipped compiler carries no
//! process-wide state for them.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    ReadonlySteps,
    ReadonlyCallDepth,
    CallContexts,
    FiniteNumbers,
    LoopRelations,
}

#[cfg(feature = "budget-counter")]
mod counter {
    use super::Budget;
    use std::sync::atomic::{AtomicUsize, Ordering};

    const ALL: [Budget; 5] = [
        Budget::ReadonlySteps,
        Budget::ReadonlyCallDepth,
        Budget::CallContexts,
        Budget::FiniteNumbers,
        Budget::LoopRelations,
    ];

    static HITS: [AtomicUsize; ALL.len()] = [const { AtomicUsize::new(0) }; ALL.len()];

    pub fn hit(budget: Budget) {
        HITS[budget as usize].fetch_add(1, Ordering::Relaxed);
    }

    /// Every budget with the number of times it was reached since the process started.
    pub fn hits() -> Vec<(Budget, usize)> {
        ALL.iter()
            .map(|budget| (*budget, HITS[*budget as usize].load(Ordering::Relaxed)))
            .collect()
    }
}

#[cfg(feature = "budget-counter")]
pub use counter::hits;

#[cfg(feature = "budget-counter")]
pub(crate) use counter::hit;

#[cfg(not(feature = "budget-counter"))]
pub(crate) fn hit(_: Budget) {}
