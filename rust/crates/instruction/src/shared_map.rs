//! An ordered map over cells whose clones share their entries: a change copies only the path to it.
//!
//! The shape is a treap whose priorities come from the keys, so two maps with the same entries
//! have the same shape, and a comparison or an intersection stops at the subtrees two maps share.
//! Why not `Vec`: the copies a run holds mostly pass through a block unchanged, and a vector per
//! block holds every one of them again, which is quadratic in the code.
use super::SlotId;
use std::cmp::Ordering;
use std::sync::Arc;

/// The key of a [`SharedMap`]: an order, and the priority its node has in the treap.
pub(crate) trait Key: Copy + Ord {
    fn priority(self) -> u64;
}

impl Key for SlotId {
    fn priority(self) -> u64 {
        scramble(self.0 as u64)
    }
}

impl Key for (SlotId, SlotId) {
    fn priority(self) -> u64 {
        scramble(scramble(self.0.0 as u64).wrapping_add(self.1.0 as u64))
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct SharedMap<K = SlotId, V = SlotId>(Option<Arc<Node<K, V>>>);

impl<K, V> Default for SharedMap<K, V> {
    fn default() -> Self {
        Self(None)
    }
}

#[derive(PartialEq, Eq)]
pub(crate) struct Node<K, V> {
    key: K,
    value: V,
    left: SharedMap<K, V>,
    right: SharedMap<K, V>,
}

/// A fixed scramble of the key (the finalizer of splitmix64, a bijection, so distinct keys keep
/// distinct priorities). Why not a multiplication alone: keys a constant stride apart, as inlined
/// copies of one body have, then give a tree as deep as twice the stride.
fn scramble(key: u64) -> u64 {
    let mut bits = key.wrapping_add(0x9e37_79b9_7f4a_7c15);
    bits = (bits ^ (bits >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    bits = (bits ^ (bits >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    bits ^ (bits >> 31)
}

impl<K: Key, V: Copy + Eq> SharedMap<K, V> {
    fn node(key: K, value: V, left: Self, right: Self) -> Self {
        Self(Some(Arc::new(Node {
            key,
            value,
            left,
            right,
        })))
    }

    fn same(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(one), Some(other)) => Arc::ptr_eq(one, other),
            (one, other) => one.is_none() && other.is_none(),
        }
    }

    /// The node `of` with these children: `of` itself when they are the ones it has.
    fn with(&self, of: &Node<K, V>, left: Self, right: Self) -> Self {
        if left.same(&of.left) && right.same(&of.right) {
            self.clone()
        } else {
            Self::node(of.key, of.value, left, right)
        }
    }

    pub(crate) fn get(&self, key: K) -> Option<V> {
        let mut at = self;
        while let Some(node) = &at.0 {
            at = match key.cmp(&node.key) {
                Ordering::Less => &node.left,
                Ordering::Greater => &node.right,
                Ordering::Equal => return Some(node.value),
            };
        }
        None
    }

    /// The entries below `key`, the value at it and the entries above it.
    fn split(&self, key: K) -> (Self, Option<V>, Self) {
        let Some(node) = &self.0 else {
            return Default::default();
        };
        match key.cmp(&node.key) {
            Ordering::Less => {
                let (below, value, above) = node.left.split(key);
                (below, value, self.with(node, above, node.right.clone()))
            }
            Ordering::Greater => {
                let (below, value, above) = node.right.split(key);
                (self.with(node, node.left.clone(), below), value, above)
            }
            Ordering::Equal => (node.left.clone(), Some(node.value), node.right.clone()),
        }
    }

    /// Two maps in one, every key of `self` below every key of `above`.
    fn join(&self, above: &Self) -> Self {
        match (&self.0, &above.0) {
            (None, _) => above.clone(),
            (_, None) => self.clone(),
            (Some(low), Some(high)) => {
                if low.key.priority() > high.key.priority() {
                    self.with(low, low.left.clone(), low.right.join(above))
                } else {
                    above.with(high, self.join(&high.left), high.right.clone())
                }
            }
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        if self.get(key) == Some(value) {
            return;
        }
        let (below, _, above) = self.split(key);
        *self = below
            .join(&Self::node(key, value, Self::default(), Self::default()))
            .join(&above);
    }

    pub(crate) fn remove(&mut self, key: K) {
        if self.get(key).is_some() {
            let (below, _, above) = self.split(key);
            *self = below.join(&above);
        }
    }

    pub(crate) fn retain(&mut self, keep: &mut impl FnMut(K, V) -> bool) {
        if let Some(kept) = self.retained(keep) {
            *self = kept;
        }
    }

    /// The entries `keep` accepts, or `None` when it accepts them all, which then costs no copy.
    fn retained(&self, keep: &mut impl FnMut(K, V) -> bool) -> Option<Self> {
        let node = self.0.as_ref()?;
        let left = node.left.retained(keep);
        let kept = keep(node.key, node.value);
        let right = node.right.retained(keep);
        if kept && left.is_none() && right.is_none() {
            return None;
        }
        let left = left.unwrap_or_else(|| node.left.clone());
        let right = right.unwrap_or_else(|| node.right.clone());
        Some(if kept {
            Self::node(node.key, node.value, left, right)
        } else {
            left.join(&right)
        })
    }

    /// The entries both maps hold.
    pub(crate) fn intersection(&self, other: &Self) -> Self {
        if self.same(other) {
            return self.clone();
        }
        let (Some(one), Some(two)) = (&self.0, &other.0) else {
            return Self::default();
        };
        // The key of the higher priority is at the root of the result if both hold it.
        let (high, node, low) = if one.key.priority() >= two.key.priority() {
            (self, one, other)
        } else {
            (other, two, self)
        };
        let (below, value, above) = low.split(node.key);
        let left = node.left.intersection(&below);
        let right = node.right.intersection(&above);
        if value == Some(node.value) {
            high.with(node, left, right)
        } else {
            left.join(&right)
        }
    }

    /// Calls `visit` with each entry whose key `place` puts at `Equal`, in key order. `place`
    /// must agree with the order of the keys: it looks at no other subtree.
    pub(crate) fn for_range(&self, place: &impl Fn(K) -> Ordering, visit: &mut impl FnMut(K, V)) {
        if let Some(node) = &self.0 {
            let at = place(node.key);
            if at != Ordering::Less {
                node.left.for_range(place, visit);
            }
            if at == Ordering::Equal {
                visit(node.key, node.value);
            }
            if at != Ordering::Greater {
                node.right.for_range(place, visit);
            }
        }
    }

    /// Calls `visit` with each entry, in key order.
    pub(crate) fn for_each(&self, visit: &mut impl FnMut(K, V)) {
        if let Some(node) = &self.0 {
            node.left.for_each(visit);
            visit(node.key, node.value);
            node.right.for_each(visit);
        }
    }
}
