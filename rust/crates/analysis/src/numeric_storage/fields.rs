//! The cell of a mutable Number field of class instances.
//!
//! A field is a locus like a local: the Value every store keeps (`RangeFacts::field`) and the
//! demand of its readers (`numeric_demand`) decide which carrier is legal. A shape whose instances
//! something copies whole has `Exact` demand, which keeps its fields in Double cells.
use super::{Carrier, RangeFacts, Sites};
use crate::hir::*;
use crate::integer_range::{IntegerKind, Range};
use crate::numeric_demand::{Demand, Demands, Locus};
use typeudon_hir::{HashMap, HashSet};

type Key = (ShapeId, FieldId);

/// Only zero-relaxed candidates need conversion prices. Behaviour fields have a separate
/// consumer even if they are not candidates for boxed storage.
#[derive(Default)]
pub(super) struct Selection {
    chosen: HashMap<Key, Carrier>,
    wide: Vec<Locus>,
    relaxed: HashSet<Key>,
    sites: HashMap<Key, Sites>,
}

pub(super) fn select(
    facts: &dyn RangeFacts,
    demands: &Demands,
    candidates: &HashSet<Key>,
) -> Selection {
    let mut selection = Selection::default();
    for &key @ (shape, field) in candidates {
        let locus = Locus::Field(shape, field);
        let demand = demands.of(locus);
        let value = facts.field(shape, field);
        let fits = value.is_some_and(|value| int32_number(value.range));
        if fits && value.is_some_and(|value| !value.may_be_negative_zero) {
            selection.chosen.insert(key, Carrier::Int32);
        } else if matches!(demand, Demand::Bits(_)) {
            selection.chosen.insert(key, Carrier::Int32Bits);
            if !fits {
                selection.wide.push(locus);
            }
        } else if fits && demand != Demand::Exact {
            selection.relaxed.insert(key);
        }
    }
    selection
}

impl Selection {
    pub(super) fn priced(&self, key: Key) -> bool {
        key.0 == crate::behaviour_object::SHAPE || self.relaxed.contains(&key)
    }

    /// The field's demand does not cover a reader of the assignment result itself.
    pub(super) fn observe_zero(&mut self, key: Key) {
        self.relaxed.remove(&key);
    }

    pub(super) fn sites(&mut self, key: Key) -> &mut Sites {
        self.sites.entry(key).or_default()
    }

    pub(super) fn install(self, storage: &mut super::Storage) -> Vec<Locus> {
        storage.fields = self.chosen;
        for (key, sites) in self.sites {
            if key.0 == crate::behaviour_object::SHAPE {
                storage.behaviour_sites.insert(key.1, sites);
            }
            if self.relaxed.contains(&key) {
                storage.relaxed_fields.insert(key, sites);
            }
        }
        self.wide
    }
}

fn int32_number(range: Range) -> bool {
    range.kind == IntegerKind::Number && range.fits_int32()
}
