//! Exact carriers at ordinary entry. The demand solver visits all closed synchronous
//! functions before checking any calls, so a later declaration cannot undo a rejection.
use super::{RangeFacts, bigint};
use crate::hir::*;
use typeudon_hir::HashSet;

pub(crate) struct ExactEntries<'a> {
    facts: &'a dyn RangeFacts,
    pub(super) int32: HashSet<BindingId>,
    pub(super) int64: HashSet<BindingId>,
}

impl<'a> ExactEntries<'a> {
    pub(super) fn new(facts: &'a dyn RangeFacts) -> Self {
        Self {
            facts,
            int32: HashSet::default(),
            int64: HashSet::default(),
        }
    }

    pub(crate) fn seed(&mut self, function: &Function) {
        for parameter in &function.parameters {
            match &parameter.initialization {
                ParameterInit::Required => {}
                ParameterInit::Optional | ParameterInit::Default(_) => continue,
            }
            if parameter.ty == ValueType::plain(ScalarKind::Number)
                && self.facts.binding_never_negative_zero(parameter.binding)
            {
                self.int32.insert(parameter.binding);
            }
            if parameter.ty == ValueType::plain(ScalarKind::BigInt) {
                self.int64.insert(parameter.binding);
            }
        }
    }

    pub(crate) fn constrain(&mut self, callee: &Function, arguments: &[Expr]) {
        // Iterate parameters so a missing argument also disqualifies its cell.
        for (index, parameter) in callee.parameters.iter().enumerate() {
            let argument = arguments.get(index);
            if self.int32.contains(&parameter.binding)
                && !argument.is_some_and(|argument| {
                    self.facts
                        .interval(argument)
                        .is_some_and(|range| range.fits_int32())
                })
            {
                self.int32.remove(&parameter.binding);
            }
            if self.int64.contains(&parameter.binding)
                && !argument.is_some_and(|argument| bigint::safe_bigint(self.facts, argument))
            {
                self.int64.remove(&parameter.binding);
            }
        }
    }
}
