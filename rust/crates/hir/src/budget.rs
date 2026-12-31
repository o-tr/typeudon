//! One budget for a whole compilation, shared by every pass that can grow or run long.
//!
//! The driver owns a `CompilationBudget` and hands `&CompilationBudget` down, so passes that feed
//! each other draw on the same allowance instead of each keeping a private cap whose product is
//! unbounded. Four resources are counted, none of them time, so a result does not depend on how
//! fast the machine is:
//!
//! - `Memory`: bytes of long-lived compiler data (tables, heaps) that a pass holds; released again
//!   with `release` when the data is dropped.
//! - `Work`: steps of a search or iteration (one recomputation of a fixed-point key, the words
//!   one worklist visit unions). What a step is stays with the pass that charges it, and a pass
//!   that runs per segment counts against the limit with its own `Meter`, not cumulatively.
//! - `Expansion`: nodes the compiler produces beyond the source it was given (lowered nodes,
//!   inlined or specialised copies).
//! - `Text`: bytes of source the frontend's rewrites copy beyond the author's text.
//!
//! What a pass does when the budget is out depends on whether its output is needed:
//!
//! - A mandatory pass calls `charge` and returns the `BudgetError` it gets; the driver reports it
//!   as `BUDGET_EXCEEDED`. Why not weaken the result: the pass has no weaker answer that is still
//!   correct.
//! - An optional optimisation calls `try_charge`, and on `false` keeps the program as it was
//!   before the step. A refused
//!   `try_charge` changes nothing, so a later, smaller request may still succeed.
//!
//! Two things in a compilation do not take from the shared counters, because which of two
//! concurrent takers is refused would then depend on scheduling:
//!
//! - `allows` asks whether one piece (an analysis's tables) fits under a resource's limit, and
//!   takes nothing. An analysis that runs on many segments at once asks per segment, so each
//!   segment's answer is its own.
//! - `meter` gives an analysis a counter of its own, limited by the resource's limit, for work it
//!   does on its own thread (a worklist's steps).
//!
//! Counting is exact and order independent for a total, but under parallel passes which of two
//! concurrent charges is refused depends on scheduling. A pass that runs in parallel and must
//! stay deterministic charges once, before it forks, for the whole of its work.
//!
//! Which limits are hard and which are soft is part of the contract, not an implementation
//! detail a caller may guess:
//!
//! - Hard, counted: a `charge`/`try_charge` total never passes its limit, and the successful
//!   `try_hold`s taken together never do either; the counter moves by compare-and-swap, so this
//!   holds however many passes contend. A single item gated by `allows`/`memory_share` is hard
//!   on its own: it fits the limit by itself or the pass does not run it.
//! - Soft, measured: a `hold_regardless` may take the counted total past the limit. That is the
//!   only way past it, and by how much is bounded by the callers: each fallback holds at most
//!   the largest single item its pass already proved fits (`allows`), so the peak is at most
//!   the limit plus one such item per concurrently running fallback. `peak` reports the
//!   highest counted total so tests can check that bound instead of trusting it.
//! - External, not counted: allocations nobody charges stay outside the counters — the host
//!   allocator's slack on a charged buffer, thread stacks, data a pass retains as its result
//!   rather than as working space, and the fold VM's heaps, whose per-heap limits are the
//!   VM's own and are owned separately. A soft limit therefore bounds charged bytes, never a
//!   process memory promise; what is excluded and who owns it is listed with the budget's
//!   other owners rather than silently charged twice or not at all.
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, LazyLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    Memory,
    Work,
    Expansion,
    /// Bytes of source the frontend's rewrites copy beyond the author's text.
    Text,
    /// Programs a batch derives from its sources. A batch resource: the sibling budgets of one
    /// batch count it together.
    Programs,
    /// Bytes of derived program source a batch holds. A batch resource.
    DerivedText,
    /// Rounds of derivation a batch runs. A batch resource.
    Rounds,
    /// Weight of what the process-wide caches of a batch keep (analysed files, remembered answers).
    /// A batch resource: it sizes the caches, which evict beyond it and never refuse.
    Cache,
}

impl Resource {
    const ALL: [Resource; 8] = [
        Resource::Memory,
        Resource::Work,
        Resource::Expansion,
        Resource::Text,
        Resource::Programs,
        Resource::DerivedText,
        Resource::Rounds,
        Resource::Cache,
    ];

    /// Counters of the resources that belong to one compilation come first.
    const PER_SOURCE: usize = 4;

    fn name(self) -> &'static str {
        match self {
            Resource::Memory => "memory (bytes)",
            Resource::Work => "work (steps)",
            Resource::Expansion => "expansion (nodes)",
            Resource::Text => "copied source text (bytes)",
            Resource::Programs => "derived programs",
            Resource::DerivedText => "derived program source (bytes)",
            Resource::Rounds => "derivation rounds",
            Resource::Cache => "cache weight (bytes)",
        }
    }
}

/// The allowance of each resource; `None` is unbounded.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    pub memory: Option<u64>,
    pub work: Option<u64>,
    pub expansion: Option<u64>,
    pub text: Option<u64>,
    pub programs: Option<u64>,
    pub derived_text: Option<u64>,
    pub rounds: Option<u64>,
    pub cache: Option<u64>,
}

impl Limits {
    /// What the command line compiles with. Only the limits that replaced a pass's own cap or bound
    /// an unbounded loop are set: the other resources stay unbounded until their consumers have
    /// measured limits.
    pub const fn standard() -> Self {
        Self {
            memory: Some(1 << 30),
            // Words unioned by the slicing liveness analyses together, and bytes of program text
            // the frontend stages pass over, per attempt; not measured against a workload, only a
            // bound on work that would otherwise iterate without end. The same limit caps one
            // shared-fixpoint solve's recomputations, on a meter of that solve's own.
            work: Some(1 << 32),
            expansion: None,
            // Source text the frontend's rewrite stages copy, over every round.
            text: Some(4 << 20),
            // A batch that keeps deriving new names fails instead of compiling without bound.
            programs: Some(10_000),
            // The batch keeps the text of every derived program to compare repeated requests for
            // one name, so the count alone would let each program be as large as a source file.
            derived_text: Some(128 << 20),
            // Programs derived from programs that are themselves derived are compiled in later
            // rounds; a longer chain is a loop of sources that keep deriving new ones.
            rounds: Some(32),
            // Twice the project byte limit for each of the two caches of project loading.
            cache: Some(4 * (128 << 20)),
        }
    }

    fn of(&self, resource: Resource) -> Option<u64> {
        match resource {
            Resource::Memory => self.memory,
            Resource::Work => self.work,
            Resource::Expansion => self.expansion,
            Resource::Text => self.text,
            Resource::Programs => self.programs,
            Resource::DerivedText => self.derived_text,
            Resource::Rounds => self.rounds,
            Resource::Cache => self.cache,
        }
    }
}

/// Why a mandatory pass could not continue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetError {
    Exceeded {
        resource: Resource,
        limit: u64,
        requested: u64,
        used: u64,
    },
    Cancelled,
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BudgetError::Exceeded {
                resource,
                limit,
                requested,
                used,
            } => write!(
                f,
                "the program exceeds the compilation budget for {}: {requested} more on top of {used} used passes the limit of {limit}",
                resource.name()
            ),
            BudgetError::Cancelled => f.write_str("the compilation was cancelled"),
        }
    }
}

impl std::error::Error for BudgetError {}

pub struct CompilationBudget {
    limits: Limits,
    used: [AtomicU64; Resource::PER_SOURCE],
    /// The counters of the batch resources, shared by the siblings of one batch.
    batch_used: Arc<[AtomicU64; Resource::ALL.len() - Resource::PER_SOURCE]>,
    /// The highest counted total of each resource, so a soft overshoot can be measured where it
    /// happens instead of reconstructed from who held what.
    peak: [AtomicU64; Resource::PER_SOURCE],
    batch_peak: Arc<[AtomicU64; Resource::ALL.len() - Resource::PER_SOURCE]>,
    cancelled: Arc<AtomicBool>,
}

static UNLIMITED: LazyLock<CompilationBudget> =
    LazyLock::new(|| CompilationBudget::new(Limits::default()));

impl CompilationBudget {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            used: [const { AtomicU64::new(0) }; Resource::PER_SOURCE],
            batch_used: Arc::new(
                [const { AtomicU64::new(0) }; Resource::ALL.len() - Resource::PER_SOURCE],
            ),
            peak: [const { AtomicU64::new(0) }; Resource::PER_SOURCE],
            batch_peak: Arc::new(
                [const { AtomicU64::new(0) }; Resource::ALL.len() - Resource::PER_SOURCE],
            ),
            cancelled: Arc::default(),
        }
    }

    /// A budget with the same limits, empty counters and the same cancellation: the allowance of
    /// one compilation among several (the sources of a batch) that one `cancel` must stop.
    ///
    /// The sibling of the shared unlimited default instead starts a new batch with standard
    /// limits and independent cancellation. Subsequent siblings of that batch share its scope.
    pub fn sibling(&self) -> Self {
        if self.is_unlimited_default() {
            return Self::new(Limits::standard());
        }
        Self {
            cancelled: Arc::clone(&self.cancelled),
            batch_used: Arc::clone(&self.batch_used),
            batch_peak: Arc::clone(&self.batch_peak),
            ..Self::new(self.limits)
        }
    }

    /// A budget with this one's limits and cancellation that counts apart from it, the batch
    /// resources too: for work done ahead of a pass that charges those for what it keeps.
    #[must_use]
    pub fn apart(&self) -> Self {
        let apart = self.sibling();
        Self {
            batch_used: Arc::default(),
            batch_peak: Arc::default(),
            ..apart
        }
    }

    fn counter(&self, resource: Resource) -> &AtomicU64 {
        let index = resource as usize;
        match index.checked_sub(Resource::PER_SOURCE) {
            None => &self.used[index],
            Some(batch) => &self.batch_used[batch],
        }
    }

    fn peak_counter(&self, resource: Resource) -> &AtomicU64 {
        let index = resource as usize;
        match index.checked_sub(Resource::PER_SOURCE) {
            None => &self.peak[index],
            Some(batch) => &self.batch_peak[batch],
        }
    }

    /// Notes a counted total in the peak. Why the total is handed in rather than read back:
    /// another pass may release between the taking and the reading, and the peak would then
    /// miss the very overshoot it exists to measure.
    fn record_peak(&self, resource: Resource, total: u64) {
        self.peak_counter(resource)
            .fetch_max(total, Ordering::Relaxed);
    }

    /// The allowance of one attempt of a compilation: the same limits exactly, empty counters of its
    /// own and the same cancellation. Why a budget per attempt and not refunds on a shared one: the
    /// attempts of one compile (helper links) each lower the
    /// program again, and the limits are the size of a program, not that size times the attempts.
    /// An attempt that owns its counters has nothing to give back, and concurrent compiles that
    /// share one budget cannot refund or exhaust each other's charges; only cancellation is shared.
    /// Every resource is per attempt, including `Memory` and `Work`.
    ///
    /// The attempt of `unlimited()` stays unlimited and cannot be cancelled.
    pub fn attempt(&self) -> Self {
        if self.is_unlimited_default() {
            return Self::new(self.limits);
        }
        Self {
            cancelled: Arc::clone(&self.cancelled),
            ..Self::new(self.limits)
        }
    }

    /// Whether this is the budget of a caller that set none. Why not just default to the standard
    /// limits: the counters of a shared default would add up over every compile of the process.
    pub fn is_unlimited_default(&self) -> bool {
        std::ptr::eq(self, &*UNLIMITED)
    }

    /// A budget without limits, shared by every caller that sets none. It counts nothing, and it
    /// cannot be cancelled, so sharing it between compilations is harmless.
    pub fn unlimited() -> &'static Self {
        &UNLIMITED
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Asks every pass that checks the budget to stop. Passes notice at their next charge.
    pub fn cancel(&self) {
        if !self.is_unlimited_default() {
            self.cancelled.store(true, Ordering::Relaxed);
        }
    }

    pub fn check_cancelled(&self) -> Result<(), BudgetError> {
        if self.cancelled.load(Ordering::Relaxed) {
            Err(BudgetError::Cancelled)
        } else {
            Ok(())
        }
    }

    pub fn used(&self, resource: Resource) -> u64 {
        self.counter(resource).load(Ordering::Relaxed)
    }

    /// What is left of a bounded resource.
    pub fn remaining(&self, resource: Resource) -> Option<u64> {
        self.limits
            .of(resource)
            .map(|limit| limit.saturating_sub(self.used(resource)))
    }

    /// The highest counted total of `resource` so far, overshoot included. Zero for a resource
    /// without a limit, whose counter never moves.
    pub fn peak(&self, resource: Resource) -> u64 {
        self.peak_counter(resource).load(Ordering::Relaxed)
    }

    /// Takes `amount` for a mandatory step. On failure nothing is taken.
    pub fn charge(&self, resource: Resource, amount: u64) -> Result<(), BudgetError> {
        self.check_cancelled()?;
        let Some(limit) = self.limits.of(resource) else {
            return Ok(());
        };
        // `try_update` hands back the total before the taking, so the new total is exact
        // however the closure was retried under contention.
        self.counter(resource)
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                used.checked_add(amount).filter(|total| *total <= limit)
            })
            .map(|previous| self.record_peak(resource, previous + amount))
            .map_err(|_| BudgetError::Exceeded {
                resource,
                limit,
                requested: amount,
                used: self.used(resource),
            })
    }

    /// Takes `amount` for an optional step; `false` means the step must not run and nothing was
    /// taken. A cancelled budget refuses every optional step.
    pub fn try_charge(&self, resource: Resource, amount: u64) -> bool {
        self.charge(resource, amount).is_ok()
    }

    /// Whether `amount` of `resource` fits under its limit by itself. Takes nothing, so a result
    /// is the same however many callers ask at once; a cancelled budget allows nothing.
    pub fn allows(&self, resource: Resource, amount: u64) -> bool {
        !self.cancelled.load(Ordering::Relaxed)
            && self.limits.of(resource).is_none_or(|limit| amount <= limit)
    }

    /// The bytes an analysis may take when it is allowed `1/parts` of the memory limit, for a
    /// pass that sizes its tables before building them; `usize::MAX` without a limit.
    pub fn memory_share(&self, parts: u64) -> usize {
        self.limits.memory.map_or(usize::MAX, |limit| {
            usize::try_from(limit / parts).unwrap_or(usize::MAX)
        })
    }

    /// A counter of its own for one analysis, limited by the limit of `resource`.
    pub fn meter(&self, resource: Resource) -> Meter {
        Meter {
            limit: self.limits.of(resource),
            spent: 0,
            cancelled: Arc::clone(&self.cancelled),
        }
    }

    /// Returns `amount` taken earlier, for a resource that is held and then dropped (`Memory`).
    pub fn release(&self, resource: Resource, amount: u64) {
        if self.limits.of(resource).is_some() {
            let _ =
                self.counter(resource)
                    .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                        Some(used.saturating_sub(amount))
                    });
        }
    }

    /// Takes `amount` of `resource` for as long as the returned `Hold` lives, and `None` when the
    /// other holds leave no room. Why not wait for room: a task of the rayon pool that waits can
    /// have another task of the same pool stacked on top of it, the one that would release, and
    /// then nothing ever does. Why not refuse the pass: which of two passes that run at once would
    /// be refused depends on scheduling, so a pass decides whether to run from its own size
    /// (`allows`) and only chooses how to run from the answer of this.
    pub fn try_hold(&self, resource: Resource, amount: u64) -> Option<Hold<'_>> {
        // Why a cancelled budget holds nothing: a hold is how a pass runs, and a cancelled
        // compilation must not start running on this answer. `hold_regardless` still counts,
        // because a pass that already runs and must finish releasing needs the symmetry; it
        // checks cancellation itself before it starts.
        if self.cancelled.load(Ordering::Relaxed) {
            return None;
        }
        let Some(limit) = self.limits.of(resource) else {
            return Some(Hold::new(self, resource, 0));
        };
        self.counter(resource)
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                used.checked_add(amount).filter(|total| *total <= limit)
            })
            .ok()
            .map(|previous| {
                self.record_peak(resource, previous + amount);
                Hold::new(self, resource, amount)
            })
    }

    /// Takes `amount` whether or not it fits, so that it is counted: the holds taken after it see
    /// less room. For a pass that has to run and has no smaller way to.
    pub fn hold_regardless(&self, resource: Resource, amount: u64) -> Hold<'_> {
        if self.limits.of(resource).is_none() {
            return Hold::new(self, resource, 0);
        }
        let taken =
            self.counter(resource)
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                    Some(used.saturating_add(amount))
                });
        // `try_update` cannot fail here (the closure never refuses) except on interleaving the
        // hardware retries past; its error is the current total. Record the taken total either
        // way so an overshoot shows in `peak`.
        let total = match taken {
            Ok(previous) => previous.saturating_add(amount),
            Err(current) => current,
        };
        self.record_peak(resource, total);
        Hold::new(self, resource, amount)
    }
}

/// An amount of a resource held for as long as this value lives, from `CompilationBudget::hold`.
pub struct Hold<'a> {
    budget: &'a CompilationBudget,
    resource: Resource,
    amount: u64,
}

impl<'a> Hold<'a> {
    fn new(budget: &'a CompilationBudget, resource: Resource, amount: u64) -> Self {
        Self {
            budget,
            resource,
            amount,
        }
    }
}

impl Drop for Hold<'_> {
    fn drop(&mut self) {
        self.budget.release(self.resource, self.amount);
    }
}

/// A counter of one analysis, from `CompilationBudget::meter`.
pub struct Meter {
    limit: Option<u64>,
    spent: u64,
    cancelled: Arc<AtomicBool>,
}

impl Meter {
    /// Counts `steps`; `false` once the total passes the limit or the compilation is cancelled,
    /// and the analysis then gives up its result.
    pub fn spend(&mut self, steps: u64) -> bool {
        self.spent = self.spent.saturating_add(steps);
        !self.cancelled.load(Ordering::Relaxed)
            && self.limit.is_none_or(|limit| self.spent <= limit)
    }
}

impl fmt::Debug for CompilationBudget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut shown = f.debug_struct("CompilationBudget");
        for resource in Resource::ALL {
            shown.field(
                resource.name(),
                &format_args!("{} of {:?}", self.used(resource), self.limits.of(resource)),
            );
        }
        shown.finish()
    }
}
