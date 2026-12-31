//! Resolve synchronous typed calls in one complete importer plan. An ordinary
//! Inspector reference has no destination here, even with a unique ABI match.
use super::{Program, Warning};
use crate::behaviour_abi::{CallSite, StaticTarget};
use std::collections::HashMap;
use typeudon_hir::BehaviourExportAbi;

struct Section<'a> {
    program: &'a Program,
    export: &'a BehaviourExportAbi,
    offset: usize,
}

fn edge<'a>(
    caller: &Section<'a>,
    call: &CallSite,
    sections: &HashMap<&str, Section<'a>>,
    parents: &HashMap<&str, Option<&str>>,
) -> Option<(usize, usize)> {
    let work = caller.program.work.as_ref()?;
    let from = work.sites.get(&(call.expression?, call.function))?;
    let target = if let Some(delivered) = &call.delivered_programs {
        let mut present = delivered
            .iter()
            .filter(|program| sections.contains_key(program.as_str()));
        let program = present.next()?;
        if present.next().is_some() {
            return None;
        }
        sections.get(program.as_str())?
    } else {
        let targets = call.targets.as_ref()?;
        if targets.len() != 1 {
            return None;
        }
        match targets.first()? {
            StaticTarget::Owned(child) => {
                let target = sections.get(child.program.as_str())?;
                if !target.program.sub_behaviour || target.export.own_prefix != child.prefix {
                    return None;
                }
                target
            }
            StaticTarget::WiredField(field) => {
                let owner = caller.program.owner.as_ref()?;
                if owner.field != *field {
                    return None;
                }
                let parent = parents.get(caller.program.stem.as_str())?.as_ref()?;
                let target = sections.get(parent)?;
                if !target.export.advertises_class(&owner.type_id) {
                    return None;
                }
                target
            }
            _ => return None,
        }
    };
    let function = call.abi.nominal_target(target.export).ok()?;
    let to = target.program.work.as_ref()?.functions.get(&function)?;
    Some((
        caller.offset + from.0 as usize,
        target.offset + to.0 as usize,
    ))
}

pub(super) fn warning(
    root: usize,
    children: &[usize],
    programs: &[Program],
    exports: &HashMap<&str, &BehaviourExportAbi>,
) -> Option<Warning> {
    let members = std::iter::once(root).chain(children.iter().copied());
    let mut sections = HashMap::new();
    let mut parents = HashMap::new();
    let mut graph = Vec::new();
    let mut atomic = Vec::new();
    let mut pending = Vec::new();
    let mut loops = Vec::new();
    for index in members {
        let program = &programs[index];
        // A section can be shared under different parents. Never conflate
        // their owner slots in a single diagnostic graph.
        for (child, _) in &program.children {
            parents
                .entry(child.as_str())
                .and_modify(|p| *p = None)
                .or_insert(Some(program.stem.as_str()));
        }
        let (Some(work), Some(&export)) = (&program.work, exports.get(program.stem.as_str()))
        else {
            continue;
        };
        if !work.loops.is_disjoint(&work.jobs) {
            // The existing local warning already has the highest priority.
            return None;
        }
        let offset = graph.len();
        sections.insert(
            program.stem.as_str(),
            Section {
                program,
                export,
                offset,
            },
        );
        graph.extend(work.edges.iter().map(|row| {
            row.iter()
                .map(|id| offset + id.0 as usize)
                .collect::<Vec<_>>()
        }));
        atomic.extend_from_slice(&work.atomic);
        pending.extend(work.jobs.iter().map(|id| offset + id.0 as usize));
        loops.extend(work.loops.iter().map(|id| offset + id.0 as usize));
    }
    if pending.is_empty() || graph.len() > u32::MAX as usize {
        return None;
    }
    let mut linked = false;
    for section in sections.values() {
        for call in &section.program.abi_calls {
            if let Some((from, to)) = edge(section, call, &sections, &parents) {
                graph[from].push(to);
                linked = true;
            }
        }
    }
    if !linked {
        return None;
    }
    let mut reachable = vec![false; graph.len()];
    while let Some(id) = pending.pop() {
        if !std::mem::replace(&mut reachable[id], true) {
            pending.extend(graph[id].iter().copied());
        }
    }
    if loops.into_iter().any(|id| reachable[id]) {
        return typeudon_backend::atomic_work_warning(true, false);
    }
    // A sliced boundary can lead to atomic work, but cannot close an atomic cycle.
    for (id, edges) in graph.iter_mut().enumerate() {
        if !reachable[id] || !atomic[id] {
            edges.clear();
        }
    }
    typeudon_backend::atomic_work_warning(
        false,
        typeudon_hir::flow::recursive_positions(&graph)
            .next()
            .is_some(),
    )
}
