//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::*;
pub use typeudon_frontend_check::check::class_keys::ListedClass;
pub(crate) use typeudon_frontend_check::check::class_keys::{
    Class, KeyListings, Member, keys_of, members,
};

impl registration::Registration<'_> {
    /// Records the keys of each class, before the tests that answer from them.
    pub(super) fn class_keys(&mut self) {
        let hierarchy = &self.project.class_bases;
        for (class, _, shape) in &self.project.source_shapes {
            if class.kind() != Kind::ClassDeclaration {
                continue;
            }
            let mut initialized = HashMap::default();
            let Some(keys) = keys_of(hierarchy, *class, &mut initialized) else {
                continue;
            };
            let extended = hierarchy.iter().any(|(_, base)| base == class)
                || super::class_instanceof::extended_by_a_class(self.checker, *class);
            let found = self
                .listings
                .classes
                .entry(*class)
                .or_insert_with(|| Class {
                    listed: ListedClass {
                        keys,
                        shapes: Vec::new(),
                    },
                    initialized,
                    extended,
                });
            found.listed.shapes.push(*shape);
        }
    }
}
