//! The layouts made so far, found by the owner of their methods and their fields.

use super::{FieldKey, ShapeId};
use typeudon_hir::HashMap;

pub type Layout = (Option<u32>, Vec<FieldKey>, ShapeId);

#[derive(Default)]
pub struct Layouts {
    list: Vec<Layout>,
    /// The first layout of each key.
    exact: HashMap<Option<u32>, HashMap<Vec<FieldKey>, ShapeId>>,
    /// The layouts whose keys differ at most in the literals of their fields.
    bare: HashMap<Option<u32>, HashMap<Vec<FieldKey>, Vec<usize>>>,
}

fn bare_key(key: &[FieldKey]) -> Vec<FieldKey> {
    key.iter()
        .map(|field| FieldKey {
            literal: None,
            ..field.clone()
        })
        .collect()
}

impl Layouts {
    pub fn push(&mut self, layout: Layout) {
        self.index(self.list.len(), &layout);
        self.list.push(layout);
    }

    pub fn clear(&mut self) {
        self.list.clear();
        self.exact.clear();
        self.bare.clear();
    }

    /// Lets `change` rewrite the layouts in place, and indexes what it leaves.
    pub fn rewrite(&mut self, change: impl FnMut(&mut Layout)) {
        let mut list = std::mem::take(&mut self.list);
        list.iter_mut().for_each(change);
        self.clear();
        for layout in list {
            self.push(layout);
        }
    }

    pub fn find(&self, owner: Option<u32>, key: &[FieldKey]) -> Option<ShapeId> {
        self.exact.get(&owner)?.get(key).copied()
    }

    /// The layouts that have the fields of `key` whatever their literals, in the order made.
    pub fn alike(&self, owner: Option<u32>, key: &[FieldKey]) -> impl Iterator<Item = &Layout> {
        self.bare
            .get(&owner)
            .and_then(|keys| keys.get(&bare_key(key)))
            .into_iter()
            .flatten()
            .map(|&index| &self.list[index])
    }

    fn index(&mut self, at: usize, (owner, key, shape): &Layout) {
        self.exact
            .entry(*owner)
            .or_default()
            .entry(key.clone())
            .or_insert(*shape);
        self.bare
            .entry(*owner)
            .or_default()
            .entry(bare_key(key))
            .or_default()
            .push(at);
    }
}

impl std::ops::Deref for Layouts {
    type Target = [Layout];
    fn deref(&self) -> &[Layout] {
        &self.list
    }
}

impl<'a> IntoIterator for &'a Layouts {
    type Item = &'a Layout;
    type IntoIter = std::slice::Iter<'a, Layout>;
    fn into_iter(self) -> Self::IntoIter {
        self.list.iter()
    }
}
