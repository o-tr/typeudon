//! Whether an object is unshared: every use of it, from the literal that makes it, is one this
//! walk understands, and then which writes its holders make.
//!
//! Why a proof and not a list of holders: a list that misses one holder misses its writes. The
//! proof is the flow walk's ([`whole`]); this is the question put to it.
//!
//! Why apart from `analyze`'s escape analysis, which answers the same kind of question: that one
//! reads the lowered program, to choose where objects are stored; this one reads the checked
//! source, to decide whether the program is accepted at all, before anything is lowered.

use super::{HeldObjects, Object};
use crate::check::member_writes::plain_properties;
use crate::check::shared_writes::flow::whole::{StoredWrite, Writes, is_primitive_at};
use crate::check::{Checker, Kind, Node, P, Type, element_types};

/// What is known of the objects an expression can hold, each of them unshared.
pub struct Facts {
    literals: Vec<P<Node>>,
    writes: Writes,
}

impl Facts {
    /// Whether no holder writes or deletes a member of any of them.
    pub(in crate::check) fn never_written(&self) -> bool {
        !self.writes.any && self.writes.names.is_empty()
    }

    /// Exact stores into the unique object of primitives, if the proof listed every store.
    pub(in crate::check) fn single_stores(&self) -> Option<(P<Node>, &[StoredWrite])> {
        let &[literal] = self.literals.as_slice() else {
            return None;
        };
        (!self.writes.any && !self.writes.unlisted)
            .then_some((literal, self.writes.stored.as_slice()))
    }

    /// Whether none of them has a member `name`, nor comes to have one.
    pub(in crate::check) fn never_has(&self, checker: &mut Checker, name: &str) -> bool {
        self.member_fits(checker, name, None)
    }

    /// An unwritten member is absent or its creation type fits the requested slot.
    /// A holder's view can omit it entirely, or declare an optional member that
    /// was never created, so only the allocation literals supply values here.
    pub(in crate::check) fn member_fits(
        &self,
        checker: &mut Checker,
        name: &str,
        slot: Option<P<Type>>,
    ) -> bool {
        !self.writes.any
            && !self.writes.names.contains(name)
            && self.literals.iter().all(|&literal| {
                let ty = checker.get_type_at_location(literal);
                // Why the lookup: it also finds what every object has from `Object`.
                let Some(property) = checker.get_property_of_type_exported(ty, name) else {
                    return true;
                };
                slot.is_some_and(|target| {
                    let source = element_types::symbol_type(checker, property);
                    checker.is_type_assignable_to_exported(source, target)
                })
            })
    }
}

#[derive(Default)]
pub(in crate::check) struct Unshared {
    objects: HeldObjects,
}

impl Unshared {
    /// The facts of the objects `expression` can hold, its value being neither `null` nor
    /// `undefined`; `None` where one of them is not an unshared object of primitives. `nodes` are
    /// those of the whole program.
    pub(in crate::check) fn of(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Option<Facts> {
        let objects = self.objects.of(checker, nodes, expression)?;
        let mut facts = Facts {
            literals: Vec::new(),
            writes: Writes::default(),
        };
        for object in objects {
            let Object::Literal(literal) = object else {
                return None;
            };
            let writes = self.literal(checker, nodes, literal)?;
            facts.literals.push(literal);
            facts.writes.any |= writes.any;
            facts.writes.unlisted |= writes.unlisted;
            facts.writes.names.extend(writes.names);
            if facts.literals.len() == 1 {
                facts.writes.stored = writes.stored;
            } else {
                facts.writes.stored.clear();
            }
        }
        (!facts.literals.is_empty()).then_some(facts)
    }

    /// A new optional primitive member, checked against every actual holder
    /// and write of the same literal. Unlike `never_has`, this admits an actual
    /// store only when no other view can observe an incompatible value.
    pub(in crate::check) fn accepts_new_member(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        name: &str,
        given: P<Type>,
    ) -> bool {
        self.objects
            .accepts_new_member(checker, nodes, literal, name, given)
    }

    fn literal(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
    ) -> Option<Writes> {
        // Why primitives alone: a member that holds an object hands it to whoever reads it, and
        // that object has holders of its own. Why no method: it would be handed `this`.
        let primitives = plain_properties(literal).is_some_and(|properties| {
            properties.into_iter().all(|(_, value)| {
                value.kind() != Kind::MethodDeclaration && is_primitive_at(checker, value)
            })
        });
        primitives
            .then(|| self.objects.writes_to(checker, nodes, literal))
            .flatten()
    }
}
