//! Resolve each root's complete sub-behaviour graph before publishing any bytes.
mod atomic;
use super::{
    Failure, Output,
    accounting::{CommittedArtifact, ProgramOrigin, SkippedProgram},
    file_identity,
};
use crate::{
    Code, Warning,
    files::{StagedWrite, StagingDirectory},
};
use std::{
    collections::{HashMap, HashSet},
    io::{self, Read, Write},
    path::PathBuf,
    sync::Arc,
};

pub(super) struct Program {
    pub work: Option<Box<typeudon_backend::BundleWork>>,
    pub owner: Option<typeudon_backend::OwnerField>,
    pub origin: ProgramOrigin,
    pub output: Output,
    pub stem: String,
    pub sub_behaviour: bool,
    pub children: Vec<(String, String)>,
    pub type_id_prefix: Option<String>,
    pub abi_calls: Vec<crate::behaviour_abi::CallSite>,
    pub staged: Option<StagedWrite>,
}

const MAX_DEPTH: usize = 8;

/// DFS in declaration order. Memoize the longest path below a node, not just whether it
/// was visited, because the same program can appear at different depths in one root.
fn sections(
    index: usize,
    programs: &[Program],
    names: &HashMap<&str, usize>,
    active: &mut HashSet<usize>,
    depths: &mut HashMap<usize, usize>,
    ordered: &mut Vec<usize>,
) -> Result<usize, String> {
    if let Some(&depth) = depths.get(&index) {
        return Ok(depth);
    }
    if !active.insert(index) {
        return Err(format!(
            "cyclic @SubBehaviour program {}",
            programs[index].stem
        ));
    }
    if active.len() > MAX_DEPTH + 1 {
        return Err(format!(
            "@SubBehaviour programs nest deeper than {MAX_DEPTH} levels"
        ));
    }
    let mut depth = 0;
    for (child, expected_prefix) in &programs[index].children {
        let &child_index = names.get(child.as_str()).ok_or_else(|| {
            format!("missing @SubBehaviour program {child}; include its source in the batch")
        })?;
        if !programs[child_index].sub_behaviour {
            return Err(format!(
                "@SubBehaviour program {child} declares @UdonBehaviour"
            ));
        }
        if programs[child_index].type_id_prefix.as_ref() != Some(expected_prefix) {
            return Err(format!(
                "@SubBehaviour program {child} does not match its declared type {expected_prefix}"
            ));
        }
        if !depths.contains_key(&child_index) {
            ordered.push(child_index);
        }
        depth = depth.max(1 + sections(child_index, programs, names, active, depths, ordered)?);
    }
    active.remove(&index);
    if depth > MAX_DEPTH {
        return Err(format!(
            "@SubBehaviour programs nest deeper than {MAX_DEPTH} levels"
        ));
    }
    depths.insert(index, depth);
    Ok(depth)
}

fn bytes<'a>(
    out: &mut dyn Write,
    root: &StagedWrite,
    children: impl Iterator<Item = (&'a str, &'a StagedWrite)>,
) -> io::Result<String> {
    let mut digest = crate::sha256::Sha256::new();
    let mut emit = |chunk: &[u8]| -> io::Result<()> {
        out.write_all(chunk)?;
        digest.update(chunk);
        Ok(())
    };
    let mut buffer = [0u8; 8192];
    let mut newline = false;
    let sections =
        std::iter::once((None, root)).chain(children.map(|(name, file)| (Some(name), file)));
    for (name, file) in sections {
        if let Some(name) = name {
            if !newline {
                emit(b"\n")?;
            }
            emit(b"--- program ")?;
            emit(name.as_bytes())?;
            emit(b"\n")?;
            // An empty child still ends in its header's newline; an empty root does not.
            newline = true;
        }
        let mut reader = file.reader()?;
        loop {
            match reader.read(&mut buffer) {
                Ok(0) => break,
                Ok(n) => {
                    emit(&buffer[..n])?;
                    newline = buffer[..n].ends_with(b"\n");
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(error),
            }
        }
    }
    Ok(digest.finish())
}

pub(super) struct Published {
    pub(super) outputs: Vec<Output>,
    pub(super) committed: Vec<CommittedArtifact>,
}

type RootPlan = (usize, Result<Vec<usize>, String>);

fn root_plans(programs: &[Program]) -> Vec<RootPlan> {
    let names = programs
        .iter()
        .enumerate()
        .filter(|(_, program)| program.staged.is_some())
        .map(|(i, program)| (program.stem.as_str(), i))
        .collect();
    programs
        .iter()
        .enumerate()
        .filter(|(_, program)| !program.sub_behaviour && program.staged.is_some())
        .map(|(i, _)| {
            let mut ordered = Vec::new();
            let result = sections(
                i,
                programs,
                &names,
                &mut HashSet::new(),
                &mut HashMap::new(),
                &mut ordered,
            )
            .map(|_| ordered);
            (i, result)
        })
        .collect()
}

/// Availability is a membership in a complete root plan, not simply a
/// successfully compiled section. Shared children stay available until
/// their last viable owner is withdrawn.
struct PublicationAvailability {
    owners: Vec<Vec<usize>>,
    live: Vec<usize>,
    active: Vec<bool>,
}

impl PublicationAvailability {
    fn new(programs: usize, plans: &[RootPlan]) -> Self {
        let mut owners = vec![Vec::new(); programs];
        let mut active = vec![false; plans.len()];
        for (ordinal, (root, children)) in plans.iter().enumerate() {
            let Ok(children) = children else { continue };
            active[ordinal] = true;
            for member in std::iter::once(*root).chain(children.iter().copied()) {
                owners[member].push(ordinal);
            }
        }
        let live = owners.iter().map(Vec::len).collect();
        Self {
            owners,
            live,
            active,
        }
    }

    fn withdraw(&mut self, program: usize, plans: &[RootPlan]) -> Vec<usize> {
        let mut lost = Vec::new();
        for &owner in &self.owners[program] {
            if !std::mem::take(&mut self.active[owner]) {
                continue;
            }
            let (root, children) = &plans[owner];
            let children = children.as_ref().expect("active root has a complete plan");
            for member in std::iter::once(*root).chain(children.iter().copied()) {
                self.live[member] -= 1;
                if self.live[member] == 0 {
                    lost.push(member);
                }
            }
        }
        lost
    }
}

const MISSING_RESULT_PROVIDER: &str =
    "no complete published provider proves the required array result";

struct ResultDependencies {
    providers: Vec<usize>,
    concrete: HashSet<usize>,
}

/// The existing ABI candidate owner decides actual receiver identity. Every
/// concrete origin must be present; a wired origin must have a real provider.
/// Unknown external origins do not establish this stronger result contract.
fn result_dependencies(
    call: &crate::behaviour_abi::CallSite,
    stem: &str,
    index: &super::abi_index::ExportIndex<'_>,
    available: &HashMap<&str, usize>,
) -> Result<ResultDependencies, String> {
    use crate::behaviour_abi::StaticTarget;
    let Some(origins) = &call.targets else {
        return Err(
            "the receiver has no closed or importer-wired origin for the required array result"
                .to_owned(),
        );
    };
    let candidates: Vec<_> = index
        .candidates(stem, call, call.has_open_origin())
        .filter_map(|(target, export)| Some((*available.get(target)?, target, export)))
        .collect();
    if candidates.is_empty() {
        return Err(MISSING_RESULT_PROVIDER.to_owned());
    }
    let mut concrete = HashSet::new();
    for origin in origins
        .iter()
        .filter(|origin| !matches!(origin, StaticTarget::WiredField(_)))
    {
        let Some((ordinal, _, _)) = candidates
            .iter()
            .find(|(_, target, export)| origin.matches(stem, target, export))
        else {
            return Err(MISSING_RESULT_PROVIDER.to_owned());
        };
        concrete.insert(*ordinal);
    }
    for (_, _, export) in &candidates {
        if let Some(mismatch) = crate::behaviour_abi::incompatibility(call, export) {
            return Err(mismatch.message);
        }
    }
    let mut providers: HashSet<_> = candidates.into_iter().map(|(i, _, _)| i).collect();
    for program in &call.owner_dependencies {
        let Some(&ordinal) = available.get(program.as_str()) else {
            return Err(MISSING_RESULT_PROVIDER.to_owned());
        };
        concrete.insert(ordinal);
        providers.insert(ordinal);
    }
    let mut providers: Vec<_> = providers.into_iter().collect();
    providers.sort_unstable();
    Ok(ResultDependencies {
        providers,
        concrete,
    })
}

fn result_failure(
    program: &Program,
    call: &crate::behaviour_abi::CallSite,
    message: &str,
) -> Failure {
    Failure {
        code: Some(Code::Unsupported),
        source_path: call.position.as_ref().map(|(path, ..)| path.clone()),
        location: call.location.clone(),
        ..Failure::new(
            &program.output.source,
            format!(
                "{}cross-behaviour ABI mismatch for {}: {} ({message})",
                call.place(),
                call.abi.target_prefix,
                call.abi.label
            ),
        )
    }
}

struct ResultDemand {
    caller: usize,
    call: usize,
    remaining: usize,
    failed: bool,
}

struct ResultClosure {
    demands: Vec<ResultDemand>,
    watchers: Vec<Vec<(usize, bool)>>,
    pending: std::collections::VecDeque<(usize, Failure)>,
}

impl ResultClosure {
    fn new(
        programs: &[Program],
        available: &PublicationAvailability,
        exports: &[(String, typeudon_hir::BehaviourExportAbi)],
    ) -> Self {
        let index = super::abi_index::ExportIndex::new(exports);
        let names = programs
            .iter()
            .enumerate()
            .filter(|(i, _)| available.live[*i] != 0)
            .map(|(i, program)| (program.stem.as_str(), i))
            .collect();
        let mut out = Self {
            demands: Vec::new(),
            watchers: vec![Vec::new(); programs.len()],
            pending: Default::default(),
        };
        for (caller, program) in programs
            .iter()
            .enumerate()
            .filter(|(i, _)| available.live[*i] != 0)
        {
            for (ordinal, call) in program
                .abi_calls
                .iter()
                .enumerate()
                .filter(|(_, call)| call.abi.requires_result_presence)
            {
                match result_dependencies(call, &program.stem, &index, &names) {
                    Ok(deps) => {
                        let demand = out.demands.len();
                        for provider in &deps.providers {
                            out.watchers[*provider]
                                .push((demand, deps.concrete.contains(provider)));
                        }
                        out.demands.push(ResultDemand {
                            caller,
                            call: ordinal,
                            remaining: deps.providers.len(),
                            failed: false,
                        });
                    }
                    Err(message) => out
                        .pending
                        .push_back((caller, result_failure(program, call, &message))),
                }
            }
        }
        out
    }

    fn lost(
        &mut self,
        provider: usize,
        programs: &[Program],
        availability: &PublicationAvailability,
    ) {
        for (watcher, required) in std::mem::take(&mut self.watchers[provider]) {
            let demand = &mut self.demands[watcher];
            if demand.failed || availability.live[demand.caller] == 0 {
                continue;
            }
            demand.remaining -= 1;
            if required || demand.remaining == 0 {
                demand.failed = true;
                let program = &programs[demand.caller];
                self.pending.push_back((
                    demand.caller,
                    result_failure(
                        program,
                        &program.abi_calls[demand.call],
                        MISSING_RESULT_PROVIDER,
                    ),
                ));
            }
        }
    }
}

/// Every root membership and provider edge is withdrawn once. A chain of
/// missing providers must not repeatedly walk all other roots or ABI calls.
fn stabilize_result_contracts(
    programs: &mut [Program],
    exports: &[(String, typeudon_hir::BehaviourExportAbi)],
    failures: &mut Vec<Failure>,
) -> Vec<RootPlan> {
    let plans = root_plans(programs);
    if !programs.iter().any(|p| {
        p.staged.is_some()
            && p.abi_calls
                .iter()
                .any(|call| call.abi.requires_result_presence)
    }) {
        return plans;
    }
    let mut available = PublicationAvailability::new(programs.len(), &plans);
    let mut closure = ResultClosure::new(programs, &available, exports);
    if closure.pending.is_empty() {
        return plans;
    }
    while let Some((caller, failure)) = closure.pending.pop_front() {
        if programs[caller].staged.take().is_none() {
            continue;
        }
        failures.push(failure);
        for lost in available.withdraw(caller, &plans) {
            closure.lost(lost, programs, &available);
        }
    }
    root_plans(programs)
}

pub(super) fn publish(
    mut programs: Vec<Program>,
    staging: &io::Result<StagingDirectory>,
    failures: &mut Vec<Failure>,
    skipped: &mut Vec<PathBuf>,
    skipped_programs: &mut Vec<SkippedProgram>,
    inputs: &HashSet<Arc<PathBuf>>,
    exports: &[(String, typeudon_hir::BehaviourExportAbi)],
) -> Published {
    // The same bundle plan that determines publication also decides which
    // provisional result contracts have an actual provider. A pruned provider
    // must not be kept alive by an orphan or by a failed root's children.
    let has_result_contracts = programs.iter().any(|program| {
        program
            .abi_calls
            .iter()
            .any(|call| call.abi.requires_result_presence)
    });
    let plans = stabilize_result_contracts(&mut programs, exports, failures);
    let by_stem: HashMap<_, _> = exports
        .iter()
        .map(|(stem, abi)| (stem.as_str(), abi))
        .collect();
    let mut used = HashSet::new();
    let mut bundled = HashMap::new();
    for (i, plan) in plans {
        let children = match plan {
            Ok(children) => children,
            Err(error) => {
                failures.push(Failure {
                    code: Some(Code::Unsupported),
                    ..Failure::new(&programs[i].output.source, error)
                });
                programs[i].staged.take();
                continue;
            }
        };
        used.extend(
            children
                .iter()
                .map(|&child| file_identity(&programs[child].output.source)),
        );
        if children.is_empty() {
            continue;
        }
        let result = staging
            .as_ref()
            .map_err(|error| io::Error::new(error.kind(), error.to_string()))
            .and_then(|directory| {
                let staged = |index: usize| {
                    programs[index]
                        .staged
                        .as_ref()
                        .expect("unpublished program")
                };
                let sections = children
                    .iter()
                    .map(|&child| (programs[child].stem.as_str(), staged(child)));
                directory.stage_with(&programs[i].output.tasm_path, |out| {
                    bytes(out, staged(i), sections)
                })
            });
        match result {
            Ok((staged, digest)) => {
                let warnings: Vec<_> = children
                    .iter()
                    .flat_map(|&child| {
                        let program = &programs[child];
                        program.output.warnings.iter().map(|warning| Warning {
                            code: warning.code.clone(),
                            message: format!("{}: {}", program.stem, warning.message),
                        })
                    })
                    .collect();
                let calls: Vec<_> = children
                    .iter()
                    .flat_map(|&child| {
                        let program = &programs[child];
                        program.output.abi_calls.iter().cloned().map(|mut call| {
                            call.program = Some(program.stem.clone());
                            call
                        })
                    })
                    .collect();
                programs[i].output.abi_calls.extend(calls);
                programs[i].output.warnings.extend(warnings);
                if let Some(warning) = atomic::warning(i, &children, &programs, &by_stem) {
                    let warnings = &mut programs[i].output.warnings;
                    if let Some(existing) = warnings.iter_mut().find(|w| w.code == warning.code) {
                        // Only a new loop can outrank an existing recursive warning.
                        if typeudon_backend::atomic_work_warning(true, false).as_ref()
                            == Some(&warning)
                        {
                            *existing = warning;
                        }
                    } else {
                        warnings.push(warning);
                    }
                }
                programs[i].output.tasm_sha256 = digest;
                programs[i].staged = Some(staged);
                bundled.insert(
                    i,
                    children
                        .iter()
                        .map(|&child| programs[child].origin)
                        .collect(),
                );
            }
            Err(error) => {
                failures.push(Failure {
                    code: Some(Code::Io),
                    ..Failure::new(
                        &programs[i].output.source,
                        format!("write {}: {error}", programs[i].output.tasm_path.display()),
                    )
                });
                programs[i].staged.take();
            }
        }
    }

    // Bundle staging can itself fail. Recheck the remaining real publication
    // plan before any output is committed, including consumers of its children.
    if has_result_contracts {
        used.clear();
        for (root, plan) in stabilize_result_contracts(&mut programs, exports, failures) {
            match plan {
                Ok(children) => used.extend(
                    children
                        .iter()
                        .map(|&child| file_identity(&programs[child].output.source)),
                ),
                Err(error) => {
                    failures.push(Failure {
                        code: Some(Code::Unsupported),
                        ..Failure::new(&programs[root].output.source, error)
                    });
                    programs[root].staged.take();
                }
            }
        }
    }

    // A specialization can be the only program of its source. Do not demand that
    // its unused, unspecialized program also have an owning field.
    let diagnose_orphans = failures.is_empty();
    let mut outputs = Vec::new();
    let mut committed = Vec::new();
    for (index, mut program) in programs.into_iter().enumerate() {
        if program.sub_behaviour {
            let source = file_identity(&program.output.source);
            if program.output.specializes.is_none() && inputs.contains(&source) {
                if used.contains(&source) {
                    skipped_programs.push(SkippedProgram {
                        skip: skipped.len(),
                        origin: program.origin,
                    });
                    skipped.push(program.output.source);
                } else if diagnose_orphans {
                    failures.push(Failure { code: Some(Code::Unsupported), ..Failure::new(&program.output.source, format!("sub-behaviour {} must be held by a @SubBehaviour field, not attached as a root", program.stem)) });
                }
            }
            continue;
        }
        if let Some(staged) = program.staged.take() {
            match staged.commit() {
                Ok(()) => {
                    committed.push(CommittedArtifact {
                        output: outputs.len(),
                        root: program.origin,
                        children: bundled.remove(&index).unwrap_or_default(),
                    });
                    outputs.push(program.output);
                }
                Err(error) => failures.push(Failure {
                    code: Some(Code::Io),
                    ..Failure::new(
                        &program.output.source,
                        format!("write {}: {error}", program.output.tasm_path.display()),
                    )
                }),
            }
        }
    }
    Published { outputs, committed }
}
