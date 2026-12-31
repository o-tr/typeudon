//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::*;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;
pub use typeudon_frontend_check::check::held_generators::Held;
pub(crate) use typeudon_frontend_check::check::held_generators::{
    capture_callers, closed_capture_activation, is_generator, ordinary_generator_identity, targets,
};

/// A copied parameter becomes a local before any later default reads
/// it. Require every entrance to have the checked initialization order and
/// to be copied directly, with no suspended or enclosing generator.
pub(super) fn copied_parameter_cell(
    reg: &mut registration::Registration<'_>,
    owner: P<Node>,
) -> bool {
    let source = reg.input.text;
    let Some(name) = owner.name().and_then(|name| offset_of(name, source)) else {
        return false;
    };
    let target = InstancePosition::authored(name);
    let checked = &reg.checked;
    let plans = &checked.project_calls;
    let references = reg.input.references(reg.checker);
    capture_callers(
        reg.checker,
        &reg.input.source_nodes,
        owner,
        references,
        &mut reg.calls,
        |_, call, home| {
            let (Some(start), Some(end)) = (offset_of(call, source), call.global_end()) else {
                return false;
            };
            let site = InstancePosition::authored(start);
            home.is_some_and(|home| !value_flow::is_generator(home))
                && !checked
                    .held_iterators
                    .calls
                    .contains_key(&InstanceSpan::authored(start, end))
                && plans.generator_calls.get(&site) == Some(&target)
                && plans
                    .generator_default_entries
                    .get(&site)
                    .is_some_and(|plan| plan.supplied == call.arguments().len())
        },
    )
}
