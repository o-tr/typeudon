//! The built-ins that take a range of an array clamp each bound to the array and drop an empty
//! range. Where the relations place a bound inside the array, or order two bounds, at every visit,
//! the clamp or test is decided and the emitted call leaves it out.

use super::lengths::Reference;
use super::relations::{self, Form, Term};
use super::{State, Walk};
use crate::hir::*;

impl Walk<'_> {
    /// Records, for a `slice`, `subarray`, `fill` or `copyWithin` call, which of its bounds lie
    /// between zero and the length, and whether the range it names is one the call takes as it is.
    pub(super) fn record_clamps(&mut self, call: &Expr, state: &State) {
        let ExprKind::Call {
            target: CallTarget::Host(host),
            receiver: Some(receiver),
            arguments,
        } = &call.kind
        else {
            return;
        };
        // The position of the first bound, and of the start of the copied or viewed range.
        let (first, start) = match host {
            HostCall::ArraySlice | HostCall::TypedArraySubarray => (0, 0),
            HostCall::ArrayFill => (1, 1),
            HostCall::ArrayCopyWithin => (0, 1),
            _ => return,
        };
        // Why every operand is pure: the forms below read the state after all of them ran, so an
        // operand that writes what an earlier one read would make them describe other values.
        let readable = (crate::effects::reads_only(receiver)
            && arguments.iter().all(crate::effects::reads_only))
        .then(|| Reference::array(receiver))
        .flatten();
        let length = readable.map(|array| Form::term(Term::Length(array)));
        // An omitted bound is zero or the length, by its position.
        let bound = |index: usize, omitted: &Form| match arguments.get(index) {
            None => Some(omitted.clone()),
            Some(operand) if matches!(operand.kind, ExprKind::Literal(Literal::Undefined)) => {
                Some(omitted.clone())
            }
            Some(operand) => self.linear(operand, &mut None, true),
        };
        let at_most = |small: &Form, large: &Form| {
            let mut gap = small.clone();
            gap.add(large, -1).is_some()
                && self
                    .upper(&gap, state, relations::DEPTH)
                    .is_some_and(|gap| gap <= 0)
        };
        let zero = Form::default();
        let within: Vec<(ExprId, bool)> = arguments
            .iter()
            .enumerate()
            .skip(first)
            .map(|(index, operand)| {
                let inside = length.as_ref().is_some_and(|length| {
                    bound(index, &zero)
                        .is_some_and(|form| at_most(&zero, &form) && at_most(&form, length))
                });
                (operand.id, inside)
            })
            .collect();
        let ordered = length.as_ref().is_some_and(|length| {
            let (Some(begin), Some(end)) = (bound(start, &zero), bound(start + 1, length)) else {
                return false;
            };
            if !at_most(&begin, &end) {
                return false;
            }
            // `copyWithin` also stops at the end of the array it writes into.
            *host != HostCall::ArrayCopyWithin
                || bound(0, &zero).is_some_and(|mut reach| {
                    reach.add(&end, 1).is_some()
                        && reach.add(&begin, -1).is_some()
                        && at_most(&reach, length)
                })
        });
        for (operand, inside) in within {
            self.analysis
                .bound_room
                .record(operand, inside.then_some(0));
        }
        self.analysis
            .range_room
            .record(call.id, ordered.then_some(0));
    }
}
