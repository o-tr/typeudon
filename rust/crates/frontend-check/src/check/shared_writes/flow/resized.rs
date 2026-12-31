//! A change of a tuple through its own type, which hands no value to a wider type for the rest of
//! [`super`] to follow: TypeScript lets `t.push(3)`, `t.pop()` and `t[i] = 3` leave a
//! `[number, number]` with another length, lets `t.reverse()`, `t.fill(undefined)` and
//! `t.copyWithin(0, 1)` put an absent value first in a `[number, number?]`, and types what `t.reverse()` answers and what
//! `t.forEach` passes on as a `number[]`, though each is `t` itself.

use super::*;
use crate::check::value_flow::{Accessed, accessed_names, written_by};

impl Flow<'_> {
    /// Refuses `access`, a member or element of `receiver`, where it can give a tuple a length, or
    /// one of its positions a value, that its type excludes.
    ///
    /// Why a method is refused uncalled: what holds it can call it on the tuple.
    pub(super) fn resized(&mut self, access: P<Node>, receiver: P<Node>) -> Result<()> {
        let held = element_types::type_at(self.checker, receiver);
        let tuples = self.limited_arms(held);
        if tuples.is_empty() {
            return Ok(());
        }
        let accessed = accessed_names(self.checker, access);
        let written = written_by(access).is_some();
        let broken = tuples.into_iter().find(|&tuple| {
            written && self.breaks_tuple(tuple, &accessed)
                || match &accessed {
                    Accessed::Element(_) => false,
                    Accessed::Members(names) => names.iter().any(|name| {
                        Method::of(name).is_some_and(|method| self.call_breaks_tuple(tuple, method))
                    }),
                    Accessed::Any => true,
                }
        });
        let Some(tuple) = broken else {
            return Ok(());
        };
        let node = access.parent().unwrap_or(access);
        Err(crate::files::at_node(
            typeudon_hir::Unsupported::reject(format!(
                "{}, `{}`; write its elements at constant positions, or declare an array",
                breaks_tuple(node),
                self.checker.type_to_string_exported(tuple),
            )),
            access,
        ))
    }

    /// Follows the tuple that `call` is made on to where a library method hands it on as a plain
    /// array: its answer, or a parameter of its callback.
    pub(in super::super) fn follow_receiver(&mut self, call: P<Node>) -> Result<()> {
        let Some(found) = CollectionCall::of(self.checker, call) else {
            return Ok(());
        };
        let held = element_types::type_at(self.checker, found.receiver);
        for tuple in self.limited_arms(held) {
            let value = Value::of(tuple);
            if found.method == Method::Chains {
                self.push(Holder::Expression(call), value);
            } else if let Some(at) = found.method.receiver_parameter()
                && let Err(reason) = self.callback(call.arguments().first(), &[(at, &value)])
            {
                return Err(refusal(found.receiver, &reason));
            }
            self.drain(found.receiver)?;
        }
        Ok(())
    }

    /// The tuples among the members of `held` that exclude some length, or some value in one position
    /// that another can have. Why each: the tuple can be
    /// the one that a receiver of type `held` holds.
    fn limited_arms(&mut self, held: P<Type>) -> Vec<P<Type>> {
        let mut arms = self.arms(held);
        arms.retain(|&arm| {
            widening::limits_length(arm) || widening::positions_differ(self.checker, arm)
        });
        arms
    }
}
