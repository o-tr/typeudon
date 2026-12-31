//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::*;
pub(crate) use typeudon_frontend_check::check::set_iterators::{
    Carried, CollectionTargets, ProveAuthorities, prove,
};
pub use typeudon_frontend_check::check::set_iterators::{
    Facts, ImmediateCollectionValue, ImmediateRead, ImmediateSource, Read, ReadSite, ResultRead,
};

/// A checked consumption is an ordered, loop-backed operand. Its prefix
/// uses the same type census and completed ancestor frontier as the other
/// ordered preparations; the iterator itself is not a storable value.
fn record_consumer_operands(registration: &mut registration::Registration<'_>, facts: &Facts) {
    let mut frontier = HashSet::default();
    let source = registration.input.text;
    let mut consumers: Vec<_> = facts
        .skip
        .iter()
        .copied()
        .filter_map(|node| {
            let span = mixed_reads::span(node, source)?;
            (node.kind() == Kind::Identifier && facts.consumers.contains_key(&span))
                .then_some((span, node))
        })
        .collect();
    consumers.sort_unstable_by_key(|(span, _)| (span.start, span.end));
    for (_, node) in consumers {
        super::operand_types::record_operands_with_frontier(
            registration.checker,
            node,
            registration.host.core.udon_int,
            registration.host.core.array_targets,
            &registration.project.source_shapes,
            &registration.project.records,
            source,
            registration.checked,
            Some(&registration.closed_index_records),
            Some(&mut frontier),
        );
    }
}

pub(super) fn register(
    registration: &mut registration::Registration<'_>,
    nodes: &[P<Node>],
    generic: bool,
) -> Carried {
    let input = registration.input;
    // A copied scope may be only part of a function. Only a generic
    // declaration contains every reference to its local bindings.
    let carried = generic.then(|| {
        &*registration
            .checked
            .object_facts
            .record_seed
            .as_ref()
            .expect("generic instance seed")
            .set_iterators
    });
    let targets = CollectionTargets {
        map: [
            registration.host.core.map_target,
            registration.host.core.readonly_map_target,
        ],
        set: [
            registration.host.core.set_target,
            registration.host.core.readonly_set_target,
        ],
    };
    let authorities = ProveAuthorities {
        library: &registration.host.library,
        records: &registration.project.records,
        targets,
        array_constructor_symbol: registration.host.core.array_constructor_symbol,
    };
    let (mut facts, seed) = prove(
        registration.checker,
        if generic { nodes } else { &input.source_nodes },
        &authorities,
        input.text,
        carried,
    );
    if let Some(carried) = carried {
        carried.apply(&mut facts, &input.registered_nodes, input.text);
    }
    record_consumer_operands(registration, &facts);
    registration.checked.set_iterators = facts;
    seed
}
