//! Native lexical-owner transport cannot make an unprojected callable
//! capture printable. Follow the actual holder origins, not nested syntax.
use super::*;
use crate::check::value_flow::{HeldObjects, Object};
use crate::site::InstanceSpan;

impl Registration<'_> {
    pub(super) fn require_owner_capture_projection(
        &mut self,
        functions: &HashMap<InstanceSpan, ClosureFunction>,
        closures: &[ClosureSignature],
    ) {
        let native: HashSet<_> = functions
            .iter()
            .filter(|(_, function)| function.owner.is_some_and(|owner| owner.native().is_some()))
            .map(|(&site, _)| site)
            .collect();
        if native.is_empty() {
            return;
        }
        let native_views: HashSet<_> = native
            .iter()
            .flat_map(|site| {
                let signature = functions[site].signature;
                std::iter::once(signature)
                    .chain(self.checked.function_tags.supers_of(signature))
                    .filter_map(|signature| closures.get(signature).map(|closure| closure.view))
            })
            .collect();
        let mut candidates =
            functions
                .values()
                .flat_map(|function| &function.captures)
                .filter_map(|capture| {
                    let Some(crate::hir::PayloadKind::View(view)) = capture.ty.payload else {
                        return None;
                    };
                    if capture
                        .printable
                        .as_ref()
                        .is_some_and(|projection| projection.compatible_with(capture.ty))
                    {
                        return None;
                    }
                    let possible =
                        native_views.contains(&view)
                            || self.checked.view_facts.union_views.get(&view).is_some_and(
                                |parts| parts.views.iter().any(|view| native_views.contains(view)),
                            );
                    let callable =
                        possible || self.checked.view_facts.function_members.contains_key(&view);
                    callable.then_some(capture.reads.iter().map(move |read| (*read, possible)))
                })
                .flatten()
                .fold(HashMap::default(), |mut reads, (read, possible)| {
                    *reads.entry(read).or_insert(false) |= possible;
                    reads
                });
        if candidates.is_empty() {
            return;
        }
        let source = self.input.text;
        let nodes = &self.input.source_nodes;
        let mut objects = HeldObjects::default();
        for &node in nodes {
            if !tsrs_ast::is_identifier(node) {
                continue;
            }
            let Some(start) = super::super::views::offset(node, source).ok() else {
                continue;
            };
            let Some(end) = node.global_end() else {
                continue;
            };
            let Some(possible) = candidates.remove(&InstanceSpan::authored(start, end)) else {
                continue;
            };
            let known = objects.of(self.checker, nodes, node);
            let reaches = known.map_or(possible, |origins| {
                origins.iter().any(|origin| {
                    let Object::Function(function) = *origin else {
                        return false;
                    };
                    crate::check::value_methods::function_span(self.checker, source, function)
                        .is_some_and(|(_, span)| {
                            native.contains(&InstanceSpan::authored(span.start, span.end))
                        })
                })
            });
            if reaches {
                self.checked
                    .function_tags
                    .required_callable_capture_reads
                    .insert(InstanceSpan::authored(start, end));
            }
        }
        self.checked
            .function_tags
            .required_callable_capture_reads
            .extend(
                candidates
                    .into_iter()
                    .filter_map(|(read, possible)| possible.then_some(read)),
            );
    }
}
