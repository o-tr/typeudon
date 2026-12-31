//! Reclaiming reference cycles among arrays.
//!
//! Arrays are reference counted, so a group that refers only to itself is never dropped. Every
//! array charged to a heap is therefore remembered, weakly, by one tracker per thread, shared by all heaps: an
//! array can be held by several heaps, and its cycle must still be found after the heap
//! it was charged to is gone. A collection counts, for each remembered node, the
//! references that come from other remembered nodes. A node with more strong references
//! than that is held from outside the group (a heap slot or the host
//! itself) and is live, as is everything it reaches. The rest can
//! only be reached from each other, and their contents are cleared so the cycle falls
//! apart.
//!
//! A collection runs when a charge does not fit, when a heap is dropped, and when the
//! tracker has doubled since the last one.
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::{Rc, Weak};

use crate::containers::Storage;
use crate::error::{Error, ErrorKind, Result};
use crate::value::Value;

type Node = Weak<RefCell<Storage>>;

// Conservative per-entry allowance for the hash table, including spare buckets.
pub(crate) const TRACKED_NODE_BYTES: usize =
    2 * (std::mem::size_of::<Node>() + 2 * std::mem::size_of::<usize>());

/// Fewest entries at which growth starts a collection.
const MIN_COLLECT_AT: usize = 4096;

/// The arrays the heaps have seen, keyed by address. A dead entry keeps its
/// allocation reserved through its weak reference, so an address is never reused while
/// its entry exists.
struct Tracker {
    nodes: RefCell<HashMap<usize, Node>>,
    /// Entry count at which dead entries are next dropped.
    prune_at: Cell<usize>,
    /// Entry count at which the next collection runs.
    collect_at: Cell<usize>,
}

thread_local! {
    static TRACKER: Tracker = Tracker {
        nodes: RefCell::new(HashMap::new()),
        prune_at: Cell::new(0),
        collect_at: Cell::new(MIN_COLLECT_AT),
    };
}

/// Make room for `additional` entries, so that tracking them cannot fail.
pub(crate) fn reserve(additional: usize) -> Result<()> {
    TRACKER.with(|tracker| {
        let mut nodes = tracker.nodes.borrow_mut();
        if nodes.len() + additional > tracker.prune_at.get() {
            nodes.retain(|_, node| node.strong_count() > 0);
            tracker.prune_at.set((nodes.len() * 2).max(64));
        }
        nodes
            .try_reserve(additional)
            .map_err(|_| Error::new(ErrorKind::ResourceLimit, "allocation failed"))
    })
}

pub(crate) fn track_array(storage: &Rc<RefCell<Storage>>) {
    TRACKER.with(|tracker| {
        tracker.nodes.borrow_mut().insert(
            Rc::as_ptr(storage) as *const () as usize,
            Rc::downgrade(storage),
        );
    });
}

/// Collect if the tracker has doubled since the last collection.
pub(crate) fn collect_if_grown() {
    let due = TRACKER.with(|tracker| tracker.nodes.borrow().len() >= tracker.collect_at.get());
    if due {
        collect();
    }
}

fn child_id(value: &Value) -> Option<usize> {
    match value {
        Value::Array(array) => Some(array.values_id()),
        _ => None,
    }
}

/// A vector of `len` copies of `value`, or `None` if it cannot be allocated.
fn filled<T: Clone>(len: usize, value: T) -> Option<Vec<T>> {
    let mut vec = Vec::new();
    vec.try_reserve_exact(len).ok()?;
    vec.resize(len, value);
    Some(vec)
}

/// Clear every remembered node that only other remembered nodes can reach. If the
/// bookkeeping cannot be allocated nothing is cleared: keeping garbage is safe, aborting
/// the host is not.
pub(crate) fn collect() {
    // A heap dropped while the thread's locals are torn down may outlive the tracker;
    // its cycles then go with the thread.
    if TRACKER.try_with(|_| ()).is_err() {
        return;
    }
    let mut released = Vec::new();
    // `live` is dropped before `released`, so cleared contents go only after every
    // reference the collector took is gone.
    let _ = sweep(&mut released);
    drop(released);
    TRACKER.with(|tracker| {
        let mut nodes = tracker.nodes.borrow_mut();
        nodes.retain(|_, node| node.strong_count() > 0);
        if nodes.is_empty() {
            *nodes = HashMap::new();
        } else if nodes.capacity() > nodes.len().saturating_mul(4) {
            // Rebuild fallibly: a failed shrink must not turn a collection into
            // an abort. Keep the old table if scratch allocation fails.
            let mut smaller = HashMap::new();
            if smaller.try_reserve(nodes.len()).is_ok() {
                smaller.extend(nodes.drain());
                *nodes = smaller;
            }
        }
        tracker
            .collect_at
            .set((nodes.len() * 2).max(MIN_COLLECT_AT));
    });
}

fn sweep(released: &mut Vec<Vec<Value>>) -> Option<()> {
    let mut live: Vec<(usize, Rc<RefCell<Storage>>)> = Vec::new();
    TRACKER.with(|tracker| {
        let nodes = tracker.nodes.borrow();
        live.try_reserve_exact(nodes.len()).ok()?;
        live.extend(
            nodes
                .iter()
                .filter_map(|(&id, node)| Some((id, node.upgrade()?))),
        );
        Some(())
    })?;
    let mut index: HashMap<usize, usize> = HashMap::new();
    index.try_reserve(live.len()).ok()?;
    index.extend(
        live.iter()
            .enumerate()
            .map(|(position, (id, _))| (*id, position)),
    );
    let mut internal = filled(live.len(), 0usize)?;
    let mut edges: Vec<Vec<usize>> = filled(live.len(), Vec::new())?;
    let mut reached = filled(live.len(), false)?;
    for (position, (_, node)) in live.iter().enumerate() {
        // A node whose contents cannot be read now is in use, so it is treated as held
        // from outside.
        let mut children = Vec::new();
        match node.try_borrow() {
            Ok(storage) => {
                if let Some(values) = storage.values.general() {
                    children.try_reserve_exact(values.len()).ok()?;
                    children.extend(values.iter().cloned());
                }
            }
            Err(_) => {
                reached[position] = true;
                continue;
            }
        }
        for child in children.iter().filter_map(child_id) {
            if let Some(&target) = index.get(&child) {
                internal[target] += 1;
                edges[position].try_reserve(1).ok()?;
                edges[position].push(target);
            }
        }
    }
    // Every child value read above has been dropped, so the counts below include only
    // real holders plus the one reference `live` keeps.
    let mut stack = Vec::new();
    stack.try_reserve_exact(live.len()).ok()?;
    for (position, (_, node)) in live.iter().enumerate() {
        let strong = Rc::strong_count(node) - 1;
        if reached[position] || strong > internal[position] {
            reached[position] = true;
            stack.push(position);
        }
    }
    // Each node is pushed at most once, so `stack` never outgrows its reservation.
    while let Some(position) = stack.pop() {
        for &target in &edges[position] {
            if !reached[target] {
                reached[target] = true;
                stack.push(target);
            }
        }
    }
    let unreached = reached.iter().filter(|&&reached| !reached).count();
    released.try_reserve_exact(unreached).ok()?;
    for (position, (_, node)) in live.iter().enumerate() {
        if reached[position] {
            continue;
        }
        if let Ok(mut storage) = node.try_borrow_mut() {
            released.push(storage.values.take_general());
        }
    }
    Some(())
}
