//! Bind an owner-result demand to the actual transported allocation owner. A
//! declared callback type or an advertised owner prefix alone is not an origin.
use super::{PreparedProgram, abi_index::ExportIndex, accounting::ProgramOrigin};
use crate::behaviour_abi::{CallSite, OwnerSource, StaticTarget};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    sync::Arc,
};
use typeudon_hir::BehaviourExportAbi;

#[derive(Clone)]
struct Edge {
    sender: usize,
    source: Option<OwnerSource>,
}

type Ingress = (usize, String);

struct OwnerGraph {
    incoming: HashMap<Ingress, Vec<Edge>>,
    programs: Vec<String>,
    prefixes: HashMap<usize, String>,
}

impl OwnerGraph {
    fn add_call(
        &mut self,
        sender: usize,
        call: &CallSite,
        index: &ExportIndex<'_>,
        names: &HashMap<String, usize>,
    ) {
        for (target, export) in
            index.candidates(&self.programs[sender], call, call.has_open_origin())
        {
            let Some(&recipient) = names.get(target) else {
                continue;
            };
            let matched: Vec<_> = export
                .methods
                .iter()
                .filter(|method| method.label == call.abi.label && call.abi.accepts_layout(method))
                .collect();
            for method in &matched {
                for input in &method.owner_inputs {
                    let mut transfers = call
                        .owner_transfers
                        .iter()
                        .filter(|transfer| transfer.wire == input.wire);
                    // An unresolved receiver or an ambiguous layout/transfer is not an
                    // actual incoming owner proof, even if a compatible program exists.
                    let sources = if call.targets.is_some() && matched.len() == 1 {
                        transfers.next().and_then(|transfer| {
                            transfers
                                .next()
                                .is_none()
                                .then_some(transfer.sources.as_deref())
                                .flatten()
                        })
                    } else {
                        None
                    };
                    let edges = self
                        .incoming
                        .entry((recipient, input.wire.clone()))
                        .or_default();
                    if let Some(sources) = sources {
                        edges.extend(sources.iter().cloned().map(|source| Edge {
                            sender,
                            source: Some(source),
                        }));
                    } else {
                        edges.push(Edge {
                            sender,
                            source: None,
                        });
                    }
                }
            }
        }
    }

    fn owners(
        &self,
        recipient: usize,
        origins: &BTreeSet<OwnerSource>,
    ) -> Option<(BTreeSet<StaticTarget>, BTreeSet<String>)> {
        let mut pending: Vec<_> = origins
            .iter()
            .cloned()
            .map(|source| (recipient, source))
            .collect();
        let mut seen = HashSet::new();
        let mut owners = BTreeSet::new();
        let mut dependencies = BTreeSet::new();
        while let Some((program, source)) = pending.pop() {
            match source {
                OwnerSource::OwnProgram => {
                    let prefix = self.prefixes.get(&program)?.clone();
                    let program = self.programs[program].clone();
                    dependencies.insert(program.clone());
                    owners.insert(StaticTarget::OwnerProgram { program, prefix });
                }
                OwnerSource::Ingress(wire) => {
                    let key = (program, wire);
                    if !seen.insert(key.clone()) {
                        continue;
                    }
                    for edge in self.incoming.get(&key)? {
                        // A forwarding program must also have a published artifact;
                        // result closure cannot retain a root that lost this path.
                        dependencies.insert(self.programs[edge.sender].clone());
                        pending.push((edge.sender, edge.source.clone()?));
                    }
                }
            }
        }
        // A seedless cycle or wholly absent owner is not a provider.
        (!owners.is_empty()).then_some((owners, dependencies))
    }
}

pub(super) fn resolve(
    programs: &mut [(ProgramOrigin, PreparedProgram)],
    exports: &[(String, BehaviourExportAbi)],
) {
    // A raw program-variable write can alter an incoming owner wire of another
    // program. No per-program local census can certify a closed cross-program
    // owner graph in its presence.
    if programs
        .iter()
        .any(|(_, program)| program.staged.is_ok() && program.owner_raw_program_write)
    {
        for (_, program) in programs {
            program.work = None;
        }
        return;
    }
    if !programs.iter().any(|(_, program)| {
        program
            .abi_calls
            .iter()
            .any(|call| call.abi.requires_result_presence && call.abi.owner_reference.is_some())
    }) {
        return;
    }
    let names: HashMap<_, _> = programs
        .iter()
        .enumerate()
        .map(|(i, (_, program))| (program.stem.clone(), i))
        .collect();
    let prefixes: HashMap<_, _> = exports
        .iter()
        .filter_map(|(stem, export)| Some((*names.get(stem)?, export.own_prefix.clone())))
        .collect();
    let mut graph = OwnerGraph {
        incoming: HashMap::new(),
        programs: programs
            .iter()
            .map(|(_, program)| program.stem.clone())
            .collect(),
        prefixes,
    };
    let index = ExportIndex::new(exports);
    for (sender, (_, program)) in programs.iter().enumerate() {
        if !graph.prefixes.contains_key(&sender) {
            continue;
        }
        for call in &program.abi_calls {
            graph.add_call(sender, call, &index, &names);
        }
    }
    for (recipient, (_, program)) in programs.iter_mut().enumerate() {
        let mut completed = HashMap::new();
        for call in &mut program.abi_calls {
            if !call.abi.requires_result_presence || call.abi.owner_reference.is_none() {
                continue;
            }
            if let Some(origins) = &call.owner_origins
                && let Some((owners, dependencies)) = completed
                    .entry(origins.clone())
                    .or_insert_with(|| {
                        graph
                            .owners(recipient, origins)
                            .map(|(targets, dependencies)| (Arc::new(targets), dependencies))
                    })
                    .as_ref()
            {
                call.targets = Some(owners.clone());
                call.owner_dependencies = dependencies.clone();
            }
        }
    }
}
