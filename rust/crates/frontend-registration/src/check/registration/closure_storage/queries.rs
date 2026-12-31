//! Reconciles the type arguments of the retained queries of one closure-storage component.
use super::*;

/// Reconcile the two directions of the graph. Every retained argument's
/// query must belong to this component, and every argument use discovered
/// by the source census must have an actual retained instantiation.
pub(super) fn closed_arguments(component: &ClosureStorageComponent) -> bool {
    if component.queries.is_empty() {
        return true;
    }
    if component.ordered.is_none() && component.origins.len() != 1 {
        return false;
    }
    let mut consumers = HashMap::default();
    let mut roots = HashMap::default();
    for query in &component.queries {
        // Without an ordered proof there is exactly one origin for
        // the entire component. Otherwise compare the actual query facts.
        let root = if let Some(ordered) = &component.ordered {
            let Some((_, origin)) = ordered
                .query_origins
                .iter()
                .find(|(site, _)| *site == query.query)
            else {
                return false;
            };
            Some(origin)
        } else {
            None
        };
        if roots.insert(query.query, root).is_some() {
            return false;
        }
        for alias in &query.aliases {
            for usage in &alias.instantiations {
                for argument in &usage.arguments {
                    if argument.queries.is_empty() {
                        continue;
                    }
                    if consumers
                        .insert(argument.span, (root, &argument.queries))
                        .is_some()
                    {
                        return false;
                    }
                }
            }
        }
    }
    consumers
        .values()
        .all(|(root, queries)| queries.iter().all(|site| roots.get(site) == Some(root)))
        && component.queries.iter().all(|query| {
            query.argument_uses.iter().all(|site| {
                consumers
                    .get(site)
                    .is_some_and(|(_, queries)| queries.contains(&query.query))
            })
        })
}
