//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::registration::Registration;
use crate::wrappers;
use tsrs_ast::Node;
use tsrs_core::P;
pub(crate) use typeudon_frontend_check::check::operand_effects::{classify, tsrs_source_span};

/// Record the checked evaluation of one operand whose consumer may read it more than once. A
/// repeatable occurrence keeps its checked expression fingerprint; any other occurrence is
/// marked for the shared single-evaluation spill with its checked carrier recorded so the ordered
/// normalizer can bind it where it stands. The caller owns which operand its lowering repeats.
pub(super) fn record_operand(registration: &mut Registration<'_>, index: P<Node>) {
    let input = registration.input;
    let code = registration.code.clone();
    let host = registration.host;
    let project = registration.project;
    let source = input.text;
    let Some(outer_span) = tsrs_source_span(source, index) else {
        return;
    };
    let inner = wrappers::skip_outer_expressions(index, wrappers::ANY);
    let Some(canonical_span) = tsrs_source_span(source, inner) else {
        return;
    };
    let checker = &mut *registration.checker;
    let checked = &mut *registration.checked;
    if checked.erased.operand_effects.contains_key(&canonical_span) {
        return;
    }
    let effect = classify(
        checker,
        &code,
        index,
        source,
        host.core.array_targets,
        &host.library,
    );
    if effect.is_single_evaluation() {
        super::operand_types::record_operands(
            checker,
            index,
            host.core.udon_int,
            host.core.array_targets,
            &project.source_shapes,
            &project.records,
            source,
            checked,
        );
        if inner != index {
            super::operand_types::record_operands(
                checker,
                inner,
                host.core.udon_int,
                host.core.array_targets,
                &project.source_shapes,
                &project.records,
                source,
                checked,
            );
        }
        // Without a checked carrier the ordered normalizer cannot bind this operand; leave it
        // unmarked so the lookup refuses with its ordinary diagnostic.
        if !checked.erased.spilled_operands.contains_key(&outer_span)
            && !checked
                .erased
                .spilled_operands
                .contains_key(&canonical_span)
        {
            return;
        }
    }
    checked
        .erased
        .operand_effects
        .insert(canonical_span, effect);
}
