//! Resolve a receiver read from a normal Behaviour argument wire using the live call sites
//! that delivered their own handle to the exact published method. A declared parameter type
//! alone is not an origin, and an ambiguous or dead delivery proves no target.
use super::{PreparedProgram, accounting::ProgramOrigin};
use crate::behaviour_abi::StaticTarget;
use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};
use typeudon_hir::BehaviourExportAbi;

pub(super) fn resolve(
    programs: &mut [(ProgramOrigin, PreparedProgram)],
    exports: &[(String, BehaviourExportAbi)],
) {
    if !programs.iter().any(|(_, program)| {
        program.staged.is_ok()
            && program.abi_calls.iter().any(|call| {
                !call.abi.own_handle_arguments.is_empty() || call.receiver_inputs.is_some()
            })
    }) {
        return;
    }
    let names: HashMap<&str, usize> = programs
        .iter()
        .enumerate()
        .filter(|(_, (_, program))| program.staged.is_ok())
        .map(|(index, (_, program))| (program.stem.as_str(), index))
        .collect();
    let exports_by_stem: HashMap<&str, &BehaviourExportAbi> = exports
        .iter()
        .map(|(stem, export)| (stem.as_str(), export))
        .collect();
    let mut parents: HashMap<&str, Option<&str>> = HashMap::default();
    for (_, program) in programs.iter() {
        // A section can be shared under different parents; never conflate their owner slots.
        for (child, _) in &program.children {
            parents
                .entry(child.as_str())
                .and_modify(|parent| *parent = None)
                .or_insert(Some(program.stem.as_str()));
        }
    }
    let mut delivered: HashMap<(usize, String), BTreeSet<usize>> = HashMap::default();
    for (sender, (_, program)) in programs.iter().enumerate() {
        if program.staged.is_err() {
            continue;
        }
        let Some(work) = program.work.as_ref() else {
            continue;
        };
        for call in &program.abi_calls {
            if call.abi.own_handle_arguments.is_empty() {
                continue;
            }
            let Some(expression) = call.expression else {
                continue;
            };
            if !work.sites.contains_key(&(expression, call.function)) {
                continue;
            }
            let Some(targets) = call.targets.as_ref().filter(|targets| targets.len() == 1) else {
                continue;
            };
            let (recipient_stem, owned_prefix, owner_type) = match targets.first() {
                Some(StaticTarget::Owned(child)) => {
                    (child.program.as_str(), Some(child.prefix.as_str()), None)
                }
                Some(StaticTarget::WiredField(field)) => {
                    let Some(owner) = program.owner.as_ref() else {
                        continue;
                    };
                    if owner.field != *field {
                        continue;
                    }
                    let Some(parent) = parents
                        .get(program.stem.as_str())
                        .and_then(|parent| *parent)
                    else {
                        continue;
                    };
                    (parent, None, Some(owner.type_id.as_str()))
                }
                _ => continue,
            };
            let Some(&recipient) = names.get(recipient_stem) else {
                continue;
            };
            if owned_prefix.is_some() && !programs[recipient].1.sub_behaviour {
                continue;
            }
            let Some(export) = exports_by_stem.get(recipient_stem) else {
                continue;
            };
            if owned_prefix.is_some_and(|prefix| export.own_prefix != prefix)
                || owner_type.is_some_and(|owner| !export.advertises_class(owner))
            {
                continue;
            }
            let Ok(method) = call.abi.nominal_method(export) else {
                continue;
            };
            for &position in &call.abi.own_handle_arguments {
                let Some(input) = method
                    .handle_inputs
                    .iter()
                    .find(|input| input.position == position)
                else {
                    continue;
                };
                delivered
                    .entry((recipient, input.wire.clone()))
                    .or_default()
                    .insert(sender);
            }
        }
    }
    if delivered.is_empty() {
        return;
    }
    let mut resolved = Vec::new();
    for (recipient, (_, program)) in programs.iter().enumerate() {
        if program.staged.is_err() {
            continue;
        }
        let Some(work) = program.work.as_ref() else {
            continue;
        };
        for (index, call) in program.abi_calls.iter().enumerate() {
            let Some(inputs) = call.receiver_inputs.as_ref() else {
                continue;
            };
            let Some(expression) = call.expression else {
                continue;
            };
            if !work.sites.contains_key(&(expression, call.function)) {
                continue;
            }
            let mut senders = BTreeSet::new();
            let mut complete = true;
            for wire in inputs.iter() {
                let Some(found) = delivered
                    .get(&(recipient, wire.clone()))
                    .filter(|found| !found.is_empty())
                else {
                    complete = false;
                    break;
                };
                let mut matched = false;
                for &sender in found {
                    let stem = programs[sender].1.stem.clone();
                    let Some(export) = exports_by_stem.get(stem.as_str()) else {
                        continue;
                    };
                    if call.abi.nominal_target(export).is_ok() {
                        senders.insert(stem);
                        matched = true;
                    }
                }
                if !matched {
                    complete = false;
                    break;
                }
            }
            if !complete || senders.is_empty() {
                continue;
            }
            resolved.push((recipient, index, senders));
        }
    }
    for (recipient, index, senders) in resolved {
        programs[recipient].1.abi_calls[index].delivered_programs = Some(Arc::new(senders));
    }
}
