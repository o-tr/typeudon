//! What a program asks the driver to provide, recorded as data while the program is lowered.
//! A refusal then means "unsupported" and never "compile again".

use std::collections::BTreeSet;

use crate::{HelperAsk, HelperSet, ShapeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Demand {
    /// A helper source the lowering of a construct calls into.
    Helper(HelperAsk),
    /// An object of the record `held` is stored where the record `declared` is expected, so the
    /// two share a layout. Equal shapes stand for a record of unknown width.
    Width { held: ShapeId, declared: ShapeId },
}

/// Ordered, so the output never depends on the order the demands were found in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DemandSet(BTreeSet<Demand>);

impl DemandSet {
    /// Whether `demand` is new.
    pub fn insert(&mut self, demand: Demand) -> bool {
        self.0.insert(demand)
    }

    pub fn iter(&self) -> impl Iterator<Item = Demand> + '_ {
        self.0.iter().copied()
    }

    pub fn helpers(&self) -> HelperSet {
        let mut set = HelperSet::default();
        for demand in self.iter() {
            if let Demand::Helper(ask) = demand {
                set.insert_ask(ask);
            }
        }
        set
    }
}
