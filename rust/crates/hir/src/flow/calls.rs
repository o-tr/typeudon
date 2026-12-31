use crate::*;

/// The strongly connected components of the call graph.
#[derive(Default)]
pub(crate) struct Components {
    pub of: HashMap<FunctionId, usize>,
    pub recursive: HashSet<FunctionId>,
    /// Callers before callees; the members of one component in ascending identity.
    pub caller_first: Vec<FunctionId>,
}

/// `ids` ascending; `graph[i]` the callees of `ids[i]` as positions in `ids`.
pub(crate) fn components(ids: &[FunctionId], graph: &[Vec<usize>]) -> Components {
    let mut reverse = vec![Vec::new(); ids.len()];
    for (caller, callees) in graph.iter().enumerate() {
        for callee in callees {
            reverse[*callee].push(caller);
        }
    }
    // Iterative Kosaraju avoids recursion on the compiler's own call stack.
    let mut visited = vec![false; ids.len()];
    let mut order = Vec::new();
    for root in 0..ids.len() {
        let mut pending = vec![(root, false)];
        while let Some((node, exit)) = pending.pop() {
            if exit {
                order.push(node);
                continue;
            }
            if std::mem::replace(&mut visited[node], true) {
                continue;
            }
            pending.push((node, true));
            pending.extend(graph[node].iter().rev().map(|child| (*child, false)));
        }
    }
    visited.fill(false);
    let mut result = Components::default();
    for root in order.into_iter().rev() {
        if visited[root] {
            continue;
        }
        let mut members = Vec::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if std::mem::replace(&mut visited[node], true) {
                continue;
            }
            members.push(node);
            pending.extend(reverse[node].iter().copied());
        }
        let recursive = members.len() > 1 || graph[root].contains(&root);
        members.sort_unstable();
        for node in members {
            result.caller_first.push(ids[node]);
            result.of.insert(ids[node], root);
            if recursive {
                result.recursive.insert(ids[node]);
            }
        }
    }
    result
}
