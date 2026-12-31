//! The view of each type that is held as one.

use crate::hir::ViewId;
use tsrs_checker::{Type, TypeFlags};
use tsrs_core::P;
use typeudon_hir::{HashMap, HashSet};

// Why the narrowed unions are answered and not listed: a test of the tag narrows a union of n
// records to any of its 2^n subsets, and a program meets only a few of them.
#[derive(Default)]
pub struct ViewTypes {
    named: HashMap<P<Type>, ViewId>,
    /// Counts the changes to what `get` answers.
    generation: u64,
    /// The discriminated unions that count, in the order that decides which one a subset of the
    /// arms of several takes its view from.
    narrowable: Vec<(ViewId, HashSet<P<Type>>)>,
    by_arm: HashMap<P<Type>, Vec<usize>>,
    /// The arms of the unions that are written, indexed by each arm.
    written: HashMap<P<Type>, Vec<Vec<P<Type>>>>,
}

impl ViewTypes {
    pub fn new(named: HashMap<P<Type>, ViewId>) -> Self {
        Self {
            named,
            ..Self::default()
        }
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    pub fn clear_narrowable(&mut self) {
        self.generation += 1;
        self.narrowable.clear();
        self.by_arm.clear();
        self.written.clear();
    }

    /// Lets every union of some of `arms` take `view`, unless an earlier union has those arms.
    pub fn add_narrowable(&mut self, view: ViewId, arms: &[P<Type>]) {
        let index = self.narrowable.len();
        for arm in arms {
            self.by_arm.entry(*arm).or_default().push(index);
        }
        self.narrowable.push((view, arms.iter().copied().collect()));
    }

    // Why the arms and not the type: `Exclude<Outcome, { type: "abort" }>` and the union that
    // narrowing leaves are two types of the same arms, and a value of either must have the view
    // of the one that is written, or a lookup of it in a container (the type of which is a third
    // union with `undefined`) is given a view that its declaration does not have.
    pub fn add_written(&mut self, arms: &[P<Type>]) {
        for arm in arms {
            self.written.entry(*arm).or_default().push(arms.to_vec());
        }
    }

    fn written(&self, arms: &[P<Type>]) -> bool {
        arms.first()
            .and_then(|first| self.written.get(first))
            .is_some_and(|unions| {
                unions.iter().any(|written| {
                    written.len() == arms.len() && arms.iter().all(|arm| written.contains(arm))
                })
            })
    }

    // Why a union that narrowing leaves takes the view of the first union that has it, unless a
    // union is written as it: a value of it holds one of the arms, which every view that lists
    // them dispatches on alike. Refusing it a view made a read of a value narrowed out of one
    // union fail because another union, which nothing may hold, lists the same arms.
    /// The view of a union of some, not all, of the arms of a discriminated union.
    pub fn narrowed(&self, arms: &[P<Type>]) -> Option<&ViewId> {
        if arms.len() < 2 || self.written(arms) {
            return None;
        }
        self.by_arm.get(&arms[0])?.iter().find_map(|&index| {
            let (view, all) = &self.narrowable[index];
            (arms.len() < all.len() && arms.iter().all(|arm| all.contains(arm))).then_some(view)
        })
    }

    pub fn get(&self, ty: &P<Type>) -> Option<&ViewId> {
        self.named.get(ty).or_else(|| {
            (ty.flags() == TypeFlags::Union)
                .then(|| self.narrowed(ty.types()))
                .flatten()
        })
    }

    pub fn contains_key(&self, ty: &P<Type>) -> bool {
        self.get(ty).is_some()
    }

    pub fn insert(&mut self, ty: P<Type>, view: ViewId) {
        if self.named.insert(ty, view) != Some(view) {
            self.generation += 1;
        }
    }

    pub fn remove(&mut self, ty: &P<Type>) {
        if self.named.remove(ty).is_some() {
            self.generation += 1;
        }
    }

    pub fn is_empty(&self) -> bool {
        self.named.is_empty()
    }

    /// The types that were named one by one, without the narrowed unions.
    pub fn named(&self) -> impl Iterator<Item = (&P<Type>, &ViewId)> {
        self.named.iter()
    }
}
