//! Array fields whose array no other name can reach, and objects no other binding names.
//!
//! A field is a *slot* when no second name reaches the arrays it holds (`private_arrays`). Two
//! different slots then hold different arrays, and a slot array differs from every array another
//! place names. Why a program-wide fact and no per-function walk: a push to `a.cells` leaves
//! `b.cells` alone only if no store anywhere made the two fields share one array, which is a
//! statement about every function.
//!
//! The slots of two objects are different when the objects are: a local that starts as the
//! result of a construction, or of a function that returns only such results, names an object
//! that was built after everything else the function can name. What a call changes is not asked
//! here: the callee's footprint says which slots it resizes (`effects::Resizes`) and which it
//! assigns (`effects::Effects::touches`).
use crate::effects::Reference;
use crate::hir::{BindingId, FieldId, Program};
use crate::private_arrays::Names;
use typeudon_hir::HashSet;

#[derive(Default)]
pub(super) struct Analysis {
    /// The fields of the slots.
    slots: HashSet<FieldId>,
    /// The immutable locals that start as an object built by a construction or a call.
    objects: HashSet<BindingId>,
}

impl Analysis {
    pub(super) fn new(program: &Program, names: &Names) -> Self {
        let fresh = crate::object_writes::FreshObjects::of(program);
        Self {
            slots: names.fields().collect(),
            objects: fresh.bindings().clone(),
        }
    }

    fn slot<'r>(&self, reference: &'r Reference) -> Option<(&'r Reference, FieldId)> {
        match reference {
            Reference::Field(root, _, field) if self.slots.contains(field) => Some((root, *field)),
            _ => None,
        }
    }
    /// Whether the two names are different objects: each is the receiver or a local that starts
    /// as an object built in the function.
    fn objects_differ(&self, first: &Reference, second: &Reference) -> bool {
        let built = |reference: &Reference| match reference {
            Reference::This => true,
            Reference::Local(id) => self.objects.contains(id),
            _ => false,
        };
        first != second && built(first) && built(second)
    }
    /// Whether `first` and `second` cannot name one array because one of them is a slot.
    pub(super) fn distinct(&self, first: &Reference, second: &Reference) -> bool {
        match (self.slot(first), self.slot(second)) {
            (None, None) => false,
            (Some(_), None) | (None, Some(_)) => true,
            (Some((first_root, first_field)), Some((second_root, second_field))) => {
                first_field != second_field || self.objects_differ(first_root, second_root)
            }
        }
    }
}
