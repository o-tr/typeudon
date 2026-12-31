//! Per-pass compile cost attribution under `TYPEUDON_TIMINGS`.
//!
//! The root binary built with its `cost-trace` feature wraps the allocator and feeds the allocation
//! counters here. A pass boundary reports the bytes allocated since the previous boundary, the
//! highest live heap above the live bytes at the previous boundary, and the work steps this
//! attempt charged to `CompilationBudget::Work`. The counters are process-wide and the trace state
//! is per compile thread, so per-pass allocation numbers describe one compile at a time; a batch
//! with `--jobs` above one runs several compiles together and reports their allocations together.

use std::cell::RefCell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::budget::{CompilationBudget, Resource};

static INSTRUMENTED: AtomicBool = AtomicBool::new(false);
static TOTAL_ALLOCATED: AtomicU64 = AtomicU64::new(0);
static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static PEAK_LIVE: AtomicU64 = AtomicU64::new(0);
static PEAK_EVER: AtomicU64 = AtomicU64::new(0);

#[derive(Default)]
struct Last {
    total: u64,
    live: u64,
    work: u64,
    budget: usize,
}

thread_local! {
    static LAST: RefCell<Last> = RefCell::new(Last::default());
}

/// Enables emission; the root binary calls this only in builds with its `cost-trace` feature.
/// Why this is separate from the allocator wrapper: the library can be linked by tests or tools
/// without allocation counters, and they must not print zeroed cost lines.
pub fn instrument() {
    INSTRUMENTED.store(true, Ordering::Relaxed);
}

/// Whether the root binary is built for cost tracing and `TYPEUDON_TIMINGS` is set.
pub fn is_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    INSTRUMENTED.load(Ordering::Relaxed)
        && *ENABLED.get_or_init(|| std::env::var_os("TYPEUDON_TIMINGS").is_some())
}

/// Starts one compile's attribution baseline on this thread. A retry stays in the same compile,
/// so it keeps the baseline; a new attempt changes the budget pointer and starts its work at 0.
pub fn begin() {
    if !is_enabled() {
        return;
    }
    let total = TOTAL_ALLOCATED.load(Ordering::Relaxed);
    let live = LIVE_BYTES.load(Ordering::Relaxed);
    PEAK_LIVE.store(live, Ordering::Relaxed);
    LAST.with(|last| {
        *last.borrow_mut() = Last {
            total,
            live,
            work: 0,
            budget: 0,
        };
    });
}

/// Starts counting work from zero for a fresh attempt budget.
pub fn watch_budget(budget: &CompilationBudget) {
    if !is_enabled() {
        return;
    }
    LAST.with(|last| {
        let mut last = last.borrow_mut();
        last.budget = budget as *const CompilationBudget as usize;
        last.work = 0;
    });
}

/// Records a successful allocation of `bytes`.
#[inline]
pub fn record_alloc(bytes: usize) {
    let bytes = bytes as u64;
    if bytes == 0 {
        return;
    }
    TOTAL_ALLOCATED.fetch_add(bytes, Ordering::Relaxed);
    let live = LIVE_BYTES.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK_LIVE.fetch_max(live, Ordering::Relaxed);
    PEAK_EVER.fetch_max(live, Ordering::Relaxed);
}

/// Records an allocation that was freed.
#[inline]
pub fn record_dealloc(bytes: usize) {
    let bytes = bytes as u64;
    if bytes != 0 {
        LIVE_BYTES.fetch_sub(bytes, Ordering::Relaxed);
    }
}

/// Process lifetime allocation totals since the counting allocator was installed.
pub fn totals() -> (u64, u64, u64) {
    (
        TOTAL_ALLOCATED.load(Ordering::Relaxed),
        PEAK_EVER.load(Ordering::Relaxed),
        LIVE_BYTES.load(Ordering::Relaxed),
    )
}

/// The deltas one boundary reports from the previous state: allocated bytes, peak live bytes above
/// the previous live heap, and work steps charged to the budget of this attempt.
fn deltas(
    last: &mut Last,
    total: u64,
    live: u64,
    peak: u64,
    work_now: u64,
    budget_key: usize,
) -> (u64, u64, u64) {
    let allocated = total.saturating_sub(last.total);
    let peak_live = peak.saturating_sub(last.live);
    let work = if last.budget == budget_key {
        work_now.saturating_sub(last.work)
    } else {
        work_now
    };
    last.total = total;
    last.live = live;
    last.work = work_now;
    last.budget = budget_key;
    (allocated, peak_live, work)
}

/// Emits one `typeudon-timing cost` line for the interval since the previous boundary.
pub fn boundary(pass: &str, budget: &CompilationBudget) {
    if !is_enabled() {
        return;
    }
    let total = TOTAL_ALLOCATED.load(Ordering::Relaxed);
    let live = LIVE_BYTES.load(Ordering::Relaxed);
    // Why swap: PEAK_LIVE is the highest live total in the current interval, and the next pass
    // starts from the live heap this one left behind.
    let peak = PEAK_LIVE.swap(live, Ordering::Relaxed);
    let work_now = budget.used(Resource::Work);
    let budget_key = budget as *const CompilationBudget as usize;
    let (allocated, peak_live, work) = LAST.with(|last| {
        deltas(
            &mut last.borrow_mut(),
            total,
            live,
            peak,
            work_now,
            budget_key,
        )
    });
    use std::io::Write as _;
    let _ = writeln!(
        std::io::stderr(),
        "typeudon-timing cost {pass} work={work} allocated={allocated} peak_live={peak_live}"
    );
    // The line itself may allocate; start the next pass after it so logging is not attributed to
    // the pass that follows.
    let total_after = TOTAL_ALLOCATED.load(Ordering::Relaxed);
    let live_after = LIVE_BYTES.load(Ordering::Relaxed);
    PEAK_LIVE.store(live_after, Ordering::Relaxed);
    LAST.with(|last| {
        let mut last = last.borrow_mut();
        last.total = total_after;
        last.live = live_after;
    });
}
