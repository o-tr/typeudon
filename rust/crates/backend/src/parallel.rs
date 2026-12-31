//! Runs independent roots of the emitter on every core, in the order of the roots.
use rayon::prelude::*;

/// Why a pool kept for the process and not a scope of threads per call: a program has more than a
/// thousand roots and the spawn of a thread costs as much as a small one. Why the stack size: a
/// root recurses as deep as the program nests, like the compile thread that asks.
const STACK_BYTES: usize = 256 << 20;

/// Why the count is checked before the pool exists: a program with few roots should not start a
/// thread per core and reserve a stack for each.
const PARALLEL_MINIMUM: usize = 8;

fn pool() -> Option<&'static rayon::ThreadPool> {
    static POOL: std::sync::OnceLock<Option<rayon::ThreadPool>> = std::sync::OnceLock::new();
    POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .stack_size(STACK_BYTES)
            .thread_name(|index| format!("backend-{index}"))
            .build()
            .ok()
    })
    .as_ref()
}

/// Runs `work` on the pool, so that the `join` and `fork!` calls inside it share the pool's
/// threads and their large stacks. Why not the global rayon pool: its stacks are too small for
/// an analysis that recurses as deep as the program nests.
pub(crate) fn install<R: Send>(work: impl FnOnce() -> R + Send) -> R {
    // Why not under `expansion-counter`: its counters are per thread, and a test reads them on its own.
    if cfg!(feature = "expansion-counter") {
        return work();
    }
    match pool() {
        Some(pool) => pool.install(work),
        None => work(),
    }
}

/// Both closures, side by side when called inside `install`; otherwise one after the other.
pub(crate) fn join<A: Send, B: Send>(
    a: impl FnOnce() -> A + Send,
    b: impl FnOnce() -> B + Send,
) -> (A, B) {
    if cfg!(feature = "expansion-counter") || rayon::current_thread_index().is_none() {
        return (a(), b());
    }
    rayon::join(a, b)
}

/// Every closure side by side, results nested as `(first, (second, (third, ...)))`.
macro_rules! fork {
    ($only:expr) => { $only() };
    ($first:expr, $($rest:expr),+ $(,)?) => {
        $crate::parallel::join($first, || $crate::parallel::fork!($($rest),+))
    };
}
pub(crate) use fork;

/// `work` over `items`, results in the order of `items`.
pub(crate) fn map<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync + Send) -> Vec<R> {
    // Why not under `expansion-counter`: its counters are per thread, and a test reads them on its own.
    if items.len() < PARALLEL_MINIMUM || cfg!(feature = "expansion-counter") {
        return items.iter().map(work).collect();
    }
    match pool() {
        Some(pool) => pool.install(|| items.par_iter().map(&work).collect()),
        None => items.iter().map(work).collect(),
    }
}
