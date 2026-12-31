//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::mixed_reads::read_span;
use super::registration::MemberAccess;
use super::value_flow::HeldObjects;
use super::*;
pub(crate) use typeudon_frontend_check::check::literal_reads::{FreshRecordProof, check_node};

/// Records the member reads of a fresh constructed record whose actual checked value origin,
/// exact field identity and unchanged field value prove the literal type still holds.
pub(super) fn record_fresh_record_reads(registration: &mut super::registration::Registration) {
    let source = registration.input.text;
    let mut candidates = Vec::new();
    for &node in &registration.input.registered_nodes {
        if node.kind() != Kind::PropertyAccessExpression
            && node.kind() != Kind::ElementAccessExpression
        {
            continue;
        }
        let Some(span) = read_span(node, source) else {
            continue;
        };
        if !registration.checked.literal_reads.contains(&span) {
            continue;
        }
        let Some(member) = MemberAccess::checked(node, registration.checker) else {
            continue;
        };
        candidates.push((
            node,
            span,
            member.expression(),
            member.name(),
            member.name_text(),
        ));
    }
    if candidates.is_empty() {
        return;
    }
    let mut held = HeldObjects::default();
    let mut proven = Vec::new();
    {
        let mut proof = FreshRecordProof {
            checker: registration.checker,
            nodes: &registration.input.nodes,
            source,
            records: &registration.project.records,
            facts: &registration.checked.object_facts,
            held: &mut held,
        };
        for (node, span, receiver, name, member) in candidates {
            if proof.member(node, receiver, name, &member) {
                proven.push(span);
            }
        }
    }
    for span in proven {
        registration.checked.fresh_record_reads.insert(span);
    }
}
