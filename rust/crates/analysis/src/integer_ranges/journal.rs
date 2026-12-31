//! A map whose writes can be taken back to an earlier point without copying it.
//!
//! Why not clone the table at the point: a walk saves the tables before it tries a hypothesis and
//! restores them when it fails, and a function with many loops would copy every table that earlier
//! loops filled once per loop. The log holds only what a walk wrote since the point.
use super::{ExprId, HashMap};
use std::hash::Hash;
use std::ops::Deref;

#[derive(Clone)]
pub(super) struct Journal<K, V> {
    map: HashMap<K, V>,
    /// The key and the value it had before each write made while a mark is held.
    log: Vec<(K, Option<V>)>,
    marks: usize,
}

impl<K, V> Default for Journal<K, V> {
    fn default() -> Self {
        Self {
            map: HashMap::default(),
            log: Vec::new(),
            marks: 0,
        }
    }
}

impl<K, V> Deref for Journal<K, V> {
    type Target = HashMap<K, V>;
    fn deref(&self) -> &Self::Target {
        &self.map
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for Journal<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<K, V> std::fmt::Debug for Journal<K, V>
where
    K: std::fmt::Debug,
    V: std::fmt::Debug,
{
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.map.fmt(formatter)
    }
}

impl<K: Copy + Eq + Hash, V: Clone> Journal<K, V> {
    pub(super) fn insert(&mut self, key: K, value: V) {
        let old = self.map.insert(key, value);
        if self.marks > 0 {
            self.log.push((key, old));
        }
    }

    pub(super) fn remove(&mut self, key: &K) {
        if let Some(old) = self.map.remove(key)
            && self.marks > 0
        {
            self.log.push((*key, Some(old)));
        }
    }

    /// Runs `write` on the value of `key` if there is one, taking back the change with the rest.
    pub(super) fn update(&mut self, key: &K, write: impl FnOnce(&mut V)) {
        let marked = self.marks > 0;
        if let Some(value) = self.map.get_mut(key) {
            let old = marked.then(|| value.clone());
            write(value);
            if marked {
                self.log.push((*key, old));
            }
        }
    }

    /// Runs `write` on the value of `key`, which is `init` before it if there is none.
    pub(super) fn upsert(&mut self, key: K, init: V, write: impl FnOnce(&mut V)) {
        let marked = self.marks > 0;
        let old = if marked {
            self.map.get(&key).cloned()
        } else {
            None
        };
        write(self.map.entry(key).or_insert(init));
        if marked {
            self.log.push((key, old));
        }
    }

    /// Whether `key` is held; the reading of a journal that is used as a set.
    pub(super) fn contains(&self, key: &K) -> bool {
        self.map.contains_key(key)
    }

    pub(super) fn into_map(self) -> HashMap<K, V> {
        self.map
    }

    /// Holds a mark: the position to `rollback` to. Every `mark` is paired with one `release`.
    pub(super) fn mark(&mut self) -> usize {
        self.marks += 1;
        self.log.len()
    }

    /// Takes back every write since `mark`; the mark stays held.
    pub(super) fn rollback(&mut self, mark: usize) {
        while self.log.len() > mark {
            let (key, old) = self.log.pop().expect("the log is longer than the mark");
            match old {
                Some(old) => {
                    self.map.insert(key, old);
                }
                None => {
                    self.map.remove(&key);
                }
            }
        }
    }

    pub(super) fn release(&mut self) {
        self.marks -= 1;
        if self.marks == 0 {
            self.log.clear();
        }
    }
}

/// A fact that holds at every visit of the walk, by the expression it is about: the greatest value
/// the visits found, or nothing once a visit found none. Why one type for the access gap, the
/// presence of an element and the like: each is a bound of a value that is joined over visits.
#[derive(Clone)]
pub(super) struct Joined<K = ExprId> {
    known: Journal<K, i64>,
    unknown: Journal<K, ()>,
}
// Why not derived: a derive would not bound the key by what the journal needs.
impl<K> Default for Joined<K> {
    fn default() -> Self {
        Self {
            known: Journal::default(),
            unknown: Journal::default(),
        }
    }
}
impl<K: Eq + Hash> PartialEq for Joined<K> {
    fn eq(&self, other: &Self) -> bool {
        self.known == other.known && self.unknown == other.unknown
    }
}
impl<K: std::fmt::Debug> std::fmt::Debug for Joined<K> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Joined")
            .field("known", &self.known)
            .field("unknown", &self.unknown)
            .finish()
    }
}
impl<K: Copy + Eq + Hash> Joined<K> {
    /// Holds a point to `rollback` to, which `release` gives up; see `Journal`.
    pub(super) fn mark(&mut self) -> (usize, usize) {
        (self.known.mark(), self.unknown.mark())
    }
    pub(super) fn rollback(&mut self, mark: (usize, usize)) {
        self.known.rollback(mark.0);
        self.unknown.rollback(mark.1);
    }
    pub(super) fn release(&mut self) {
        self.known.release();
        self.unknown.release();
    }
    pub(super) fn get(&self, array: K) -> Option<i64> {
        self.known.get(&array).copied()
    }
    /// The sites no visit gave up, each with the weakest room over the visits.
    pub(super) fn known(&self) -> impl Iterator<Item = (&K, &i64)> {
        self.known.iter()
    }
    pub(super) fn record(&mut self, array: K, room: Option<i64>) {
        if self.unknown.contains(&array) {
            return;
        }
        match room {
            Some(room) => {
                self.known
                    .upsert(array, room, |old| *old = (*old).max(room));
            }
            None => {
                self.known.remove(&array);
                self.unknown.insert(array, ());
            }
        }
    }
    pub(super) fn forget(&mut self, array: K) {
        self.record(array, None);
    }
    pub(super) fn merge(&mut self, other: &Self) {
        for id in other.unknown.keys() {
            self.record(*id, None);
        }
        for (id, room) in other.known.iter() {
            self.record(*id, Some(*room));
        }
    }
}
