//! Values indexed by a key, each computed from others, iterated until nothing changes.
//!
//! Every value starts at its strongest claim and `compute` is monotone, so the values only
//! weaken and the fixed point is the strongest consistent answer. Intermediate values are
//! unsound and never leave `solve`. Why a dependency worklist and not rounds over all keys: a
//! change re-queues exactly the keys that read it, so a key nothing refutes is computed once.
//!
//! Cost: every key is computed once in the order given, which also discovers what it reads.
//! The keys a change reached are then recomputed in callee-first order of that dependency graph
//! (the post-order of a depth-first walk), so a change crosses an acyclic stretch in one sweep
//! and a cycle needs a number of sweeps bounded by its back edges rather than its length. A
//! FIFO queue in caller-first order recomputed a chain of n keys n times over, n² recomputes.
//! Termination: a value only weakens along a finite lattice, so a key is requeued at most as
//! often as the lattice is high times the number of keys it reads.
//!
//! `solve_within` additionally counts one work step per recomputation on the budget's own
//! meter for this solve. When the meter runs out (or the compilation is cancelled) the keys
//! still pending and every key that read one, directly or through other keys, hold `weakest`
//! instead of their intermediate values, which are stronger than the fixed point and so
//! unsound to keep. The count is this solve's alone, so the answer is the same however many
//! solves run at once.
use crate::budget::{CompilationBudget, Meter, Resource};
use crate::{HashMap, HashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::hash::Hash;
use std::sync::Arc;

pub trait Equations {
    type Key: Copy + Eq + Hash;
    type Value: PartialEq;
    /// The strongest claim about `key`: the value before anything refutes it.
    fn start(&self, key: Self::Key) -> Self::Value;
    /// The weakest claim about `key`: weaker than (or equal to) every value `compute` can
    /// reach for it, so a key left at `weakest` by an exhausted `solve_within` is still a
    /// sound, if imprecise, answer. Why weaker than the fixed point and not the fixed point
    /// itself: the fixed point is what the exhausted solve could not afford to compute.
    fn weakest(&self, key: Self::Key) -> Arc<Self::Value>;
    /// Recomputes `key`. Reads other keys only through `get`, which records the dependency and
    /// shares the stored value instead of copying it; a key that `get` meets for the first time
    /// is computed too. A key's dependencies are exactly what its latest computation read.
    fn compute(
        &self,
        key: Self::Key,
        get: &mut dyn FnMut(Self::Key) -> Arc<Self::Value>,
    ) -> Self::Value;
}

pub struct Solution<E: Equations> {
    index: HashMap<E::Key, usize>,
    values: Vec<Arc<E::Value>>,
    /// Whether the work meter ran out, so that the keys it left pending hold `weakest`.
    exhausted: bool,
}

impl<E: Equations> Solution<E> {
    /// The value of a key that `solve` computed, or that a computation read.
    pub fn get(&self, key: E::Key) -> Option<&E::Value> {
        self.index.get(&key).map(|slot| &*self.values[*slot])
    }

    /// Like `get`, sharing the stored value: keys left at `weakest` by an exhausted solve all
    /// hold one allocation, which a caller that keeps a value per key should keep shared.
    pub fn get_shared(&self, key: E::Key) -> Option<&Arc<E::Value>> {
        self.index.get(&key).map(|slot| &self.values[*slot])
    }

    /// Whether the solve stopped at its work limit instead of reaching the fixed point, so
    /// that the pending keys (and their readers) hold `weakest`.
    pub fn exhausted(&self) -> bool {
        self.exhausted
    }
}

struct State<E: Equations> {
    index: HashMap<E::Key, usize>,
    keys: Vec<E::Key>,
    values: Vec<Arc<E::Value>>,
    /// What each key's latest computation read, sorted.
    reads: Vec<Vec<usize>>,
    readers: Vec<HashSet<usize>>,
}

impl<E: Equations> State<E> {
    fn slot(&mut self, equations: &E, key: E::Key) -> (usize, bool) {
        if let Some(slot) = self.index.get(&key) {
            return (*slot, false);
        }
        let slot = self.keys.len();
        self.index.insert(key, slot);
        self.keys.push(key);
        self.values.push(Arc::new(equations.start(key)));
        self.reads.push(Vec::new());
        self.readers.push(HashSet::default());
        (slot, true)
    }

    /// Recomputes one key and replaces its dependencies by what it read this time. Returns
    /// whether its value changed.
    fn recompute(&mut self, equations: &E, slot: usize) -> bool {
        let mut read = Vec::new();
        let key = self.keys[slot];
        let new = {
            let mut get = |other: E::Key| {
                let (other, _) = self.slot(equations, other);
                read.push(other);
                self.values[other].clone()
            };
            equations.compute(key, &mut get)
        };
        read.sort_unstable();
        read.dedup();
        if read != self.reads[slot] {
            for old in std::mem::take(&mut self.reads[slot]) {
                if read.binary_search(&old).is_err() {
                    self.readers[old].remove(&slot);
                }
            }
            for other in &read {
                self.readers[*other].insert(slot);
            }
            self.reads[slot] = read;
        }
        if *self.values[slot] == new {
            return false;
        }
        self.values[slot] = Arc::new(new);
        true
    }

    /// Gives `seeds` and every key that read one, directly or through other keys, `weakest`.
    /// A reader's stored value was computed from the seeded keys' intermediate values, which
    /// are stronger than their fixed points, so it is unsound to keep any of them.
    fn weaken(&mut self, equations: &E, seeds: Vec<usize>) {
        let mut seen = HashSet::default();
        let mut stack = seeds;
        while let Some(slot) = stack.pop() {
            if !seen.insert(slot) {
                continue;
            }
            self.values[slot] = equations.weakest(self.keys[slot]);
            stack.extend(self.readers[slot].iter().copied());
        }
    }

    /// Ranks every key by the post-order of a depth-first walk along what it reads: a key comes
    /// after all that it reads, except across a back edge.
    fn callee_first_ranks(&self) -> Vec<usize> {
        let mut rank = vec![usize::MAX; self.keys.len()];
        let mut seen = vec![false; self.keys.len()];
        let mut next = 0;
        let mut stack: Vec<(usize, usize)> = Vec::new();
        for root in 0..self.keys.len() {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            stack.push((root, 0));
            while let Some((slot, edge)) = stack.pop() {
                if let Some(other) = self.reads[slot].get(edge).copied() {
                    stack.push((slot, edge + 1));
                    if !seen[other] {
                        seen[other] = true;
                        stack.push((other, 0));
                    }
                } else {
                    rank[slot] = next;
                    next += 1;
                }
            }
        }
        rank
    }
}

/// Solves `equations` for the keys in `order` and every key they read, starting the work in that
/// order, with no limit but cancellation of the unlimited budget (which never fires).
pub fn solve<E: Equations>(equations: &E, order: &[E::Key]) -> Solution<E> {
    let mut meter = CompilationBudget::unlimited().meter(Resource::Work);
    solve_metered(equations, order, &mut meter)
}

/// Solves like `solve`, but counts one work step per recomputation on a meter of its own from
/// `budget`, limited by the budget's `Work` limit. At most that many recomputations run; after
/// that, every key still pending and every key that read one, directly or through other keys,
/// holds `weakest`, and `Solution::exhausted` is true. The meter is this solve's alone, so
/// concurrent solves from one budget each weaken at the same count on every run.
pub fn solve_within<E: Equations>(
    equations: &E,
    order: &[E::Key],
    budget: &CompilationBudget,
) -> Solution<E> {
    let mut meter = budget.meter(Resource::Work);
    solve_metered(equations, order, &mut meter)
}

fn solve_metered<E: Equations>(equations: &E, order: &[E::Key], meter: &mut Meter) -> Solution<E> {
    let mut state = State::<E> {
        index: HashMap::default(),
        keys: Vec::new(),
        values: Vec::new(),
        reads: Vec::new(),
        readers: Vec::new(),
    };
    for key in order {
        state.slot(equations, *key);
    }
    // First sweep: each key once, in the order given and then in discovery order. A key that
    // reads a value changed after it ran is requeued for the second phase.
    let mut dirty: Vec<usize> = Vec::new();
    let mut queued: HashSet<usize> = HashSet::default();
    let mut slot = 0;
    while slot < state.keys.len() {
        if !meter.spend(1) {
            // Not yet computed in this sweep, and the readers a change already queued: all
            // of them may still weaken, so all of them weaken now.
            let mut seeds: Vec<usize> = (slot..state.keys.len()).collect();
            seeds.extend(dirty.iter().copied());
            state.weaken(equations, seeds);
            return Solution {
                index: state.index,
                values: state.values,
                exhausted: true,
            };
        }
        if state.recompute(equations, slot) {
            for reader in state.readers[slot].iter().copied().collect::<Vec<_>>() {
                if reader <= slot && queued.insert(reader) {
                    dirty.push(reader);
                }
            }
        }
        slot += 1;
    }
    let mut rank = state.callee_first_ranks();
    let mut heap: BinaryHeap<Reverse<(usize, usize)>> = dirty
        .into_iter()
        .map(|slot| Reverse((rank[slot], slot)))
        .collect();
    while let Some(Reverse((_, slot))) = heap.pop() {
        if !meter.spend(1) {
            let mut seeds = vec![slot];
            seeds.extend(heap.into_iter().map(|Reverse((_, pending))| pending));
            state.weaken(equations, seeds);
            return Solution {
                index: state.index,
                values: state.values,
                exhausted: true,
            };
        }
        queued.remove(&slot);
        let known = state.keys.len();
        let changed = state.recompute(equations, slot);
        // A key first read in this phase has no rank yet and is computed after everything ranked.
        rank.resize(state.keys.len(), usize::MAX);
        for fresh in known..state.keys.len() {
            if queued.insert(fresh) {
                heap.push(Reverse((usize::MAX, fresh)));
            }
        }
        if changed {
            for reader in state.readers[slot].iter().copied().collect::<Vec<_>>() {
                if queued.insert(reader) {
                    heap.push(Reverse((rank[reader], reader)));
                }
            }
        }
    }
    Solution {
        index: state.index,
        values: state.values,
        exhausted: false,
    }
}
