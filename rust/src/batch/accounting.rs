//! Producer-owned entry and program provenance. These receipts are internal;
//! the legacy manifest does not advertise complete input coverage.
use super::{
    DerivedProgram, Job, JobKey, Manifest,
    entries::{FileOutcome, InitialEntries, InitialEntry},
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;

mod wire;
use std::{
    collections::{HashMap, HashSet},
    path::PathBuf,
    sync::Arc,
};
pub(super) use wire::BatchReceipt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", content = "ordinal", rename_all = "camelCase")]
pub(super) enum ProgramOrigin {
    Initial(usize),
    Derived(usize),
}

/// An actual derived worker job can be predicted ahead of its authoritative
/// round. Its existing key, not that prediction's order, binds the result.
pub(super) struct DerivedJobOrigin {
    pub(super) key: JobKey,
    pub(super) ordinal: Option<usize>,
}

struct DerivedReceipt {
    source: PathBuf,
    text: Arc<str>,
    identity: Option<Arc<PathBuf>>,
    first_requester: ProgramOrigin,
    requesters: HashSet<ProgramOrigin>,
}

/// One program for each name, in the order the authoritative rounds requested it.
#[derive(Default)]
pub(super) struct DerivedPrograms {
    names: HashMap<String, usize>,
    programs: Vec<DerivedReceipt>,
    identities: HashSet<Arc<PathBuf>>,
}

impl DerivedPrograms {
    pub(super) fn ordinal(&self, name: &str) -> Option<usize> {
        self.names.get(name).copied()
    }

    pub(super) fn matches(&self, ordinal: usize, program: &DerivedProgram) -> bool {
        let receipt = &self.programs[ordinal];
        receipt.source == program.path && receipt.text.as_ref() == program.text
    }

    pub(super) fn request(&mut self, ordinal: usize, requester: ProgramOrigin) {
        self.programs[ordinal].requesters.insert(requester);
    }

    pub(super) fn insert(&mut self, program: DerivedProgram, requester: ProgramOrigin) -> Job {
        let ordinal = self.programs.len();
        let identity = program.path.canonicalize().ok().map(Arc::new);
        self.identities.insert(
            identity
                .as_ref()
                .map(Arc::clone)
                .unwrap_or_else(|| Arc::new(program.path.clone())),
        );
        let text: Arc<str> = program.text.into();
        self.names.insert(program.name.clone(), ordinal);
        self.programs.push(DerivedReceipt {
            source: program.path.clone(),
            text: Arc::clone(&text),
            identity,
            first_requester: requester,
            requesters: HashSet::from([requester]),
        });
        Job {
            source: program.path,
            text: Some(text),
            name: Some(program.name),
            initial: None,
            derived: Some(ordinal),
        }
    }

    /// Preserve the legacy test for a queued specialization; commitment is a
    /// separate receipt and is never inferred from this set.
    pub(super) fn requested_identity(&self, source: &PathBuf) -> bool {
        self.identities.contains(source)
    }

    pub(super) fn authorize(&self, job: &Job, actual: &DerivedJobOrigin) -> Result<ProgramOrigin> {
        let ordinal = job
            .derived
            .context("a derived batch round must have its authorized ordinal")?;
        let receipt = self
            .programs
            .get(ordinal)
            .context("a derived ordinal must name its program")?;
        let (source, name, text) = &actual.key;
        ensure!(
            actual.ordinal.is_none_or(|actual| actual == ordinal)
                && name.as_ref().and_then(|name| self.ordinal(name)) == Some(ordinal)
                && source == &receipt.source
                && text.as_ref() == Some(&receipt.text),
            "a completed derived job must match its authorized program"
        );
        Ok(ProgramOrigin::Derived(ordinal))
    }
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(super) struct CommittedArtifact {
    pub(super) output: usize,
    pub(super) root: ProgramOrigin,
    pub(super) children: Vec<ProgramOrigin>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub(super) struct SkippedProgram {
    pub(super) skip: usize,
    pub(super) origin: ProgramOrigin,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", content = "value", rename_all = "camelCase")]
enum EntryDisposition {
    Alias(usize),
    Published(usize),
    Helper(usize),
    Bundled {
        outputs: Vec<usize>,
        skip: usize,
    },
    Specialized {
        variants: Vec<usize>,
        skip: Option<usize>,
    },
    Unresolved(Option<FileOutcome>),
}

#[derive(Default)]
struct ArtifactLocations {
    roots: Vec<usize>,
    bundles: Vec<usize>,
}

/// Keep the exact input representatives, actual derivation and committed program
/// graph. A disposition is a projection of those receipts, not of output names.
pub(super) struct Accounting<'a> {
    entries: InitialEntries<'a>,
    derived: DerivedPrograms,
    committed: Vec<CommittedArtifact>,
    skipped: Vec<SkippedProgram>,
    dispositions: Vec<EntryDisposition>,
    authorized: Vec<bool>,
}

/// One canonical receipt projection for both the internal accounting constructor
/// and v2's completeness boundary. It walks only committed/skip/derived receipts,
/// never source syntax, output text, or the compiler's program.
fn resolve_entries(
    entries: &InitialEntries<'_>,
    derived: &DerivedPrograms,
    committed: &[CommittedArtifact],
    skipped: &[SkippedProgram],
    skipped_sources: &[PathBuf],
) -> (Vec<EntryDisposition>, Vec<bool>) {
    let mut locations: HashMap<ProgramOrigin, ArtifactLocations> = HashMap::new();
    for artifact in committed {
        locations
            .entry(artifact.root)
            .or_default()
            .roots
            .push(artifact.output);
        for &child in &artifact.children {
            locations
                .entry(child)
                .or_default()
                .bundles
                .push(artifact.output);
        }
    }
    let mut skips = HashMap::<ProgramOrigin, Vec<usize>>::new();
    for skip in skipped {
        let source = match skip.origin {
            ProgramOrigin::Initial(ordinal) => entries.source(ordinal),
            ProgramOrigin::Derived(ordinal) => {
                derived.programs.get(ordinal).map(|program| &program.source)
            }
        };
        if let (Some(source), Some(actual)) = (source, skipped_sources.get(skip.skip))
            && source.as_os_str() == actual.as_os_str()
        {
            skips.entry(skip.origin).or_default().push(skip.skip);
        }
    }
    // Traverse authorized derived ordinals once, retaining only variants
    // that actually appear in a committed artifact.
    let mut specialized = HashMap::<Arc<PathBuf>, Vec<usize>>::new();
    let mut authorized = Vec::with_capacity(derived.programs.len());
    for (ordinal, receipt) in derived.programs.iter().enumerate() {
        // The first requester is an actual compiled input or an earlier
        // authorized program. Later duplicate requests cannot create an origin.
        let requested = match receipt.first_requester {
            ProgramOrigin::Initial(first) => matches!(
                entries.entries().get(first),
                Some(InitialEntry::Primary(Some(FileOutcome::Compiled)))
            ),
            ProgramOrigin::Derived(first) => authorized.get(first) == Some(&true),
        };
        let requested = requested && receipt.requesters.contains(&receipt.first_requester);
        authorized.push(requested);
        if requested
            && locations.contains_key(&ProgramOrigin::Derived(ordinal))
            && let Some(identity) = &receipt.identity
        {
            specialized
                .entry(Arc::clone(identity))
                .or_default()
                .push(ordinal);
        }
    }
    let dispositions = entries
        .entries()
        .iter()
        .enumerate()
        .map(|(ordinal, entry)| {
            let outcome = match entry {
                InitialEntry::Alias(first) => return EntryDisposition::Alias(*first),
                InitialEntry::Primary(outcome) => *outcome,
            };
            let origin = ProgramOrigin::Initial(ordinal);
            let location = locations.remove(&origin).unwrap_or_default();
            let skip = skips.remove(&origin).unwrap_or_default();
            match (
                outcome,
                location.roots.as_slice(),
                location.bundles.as_slice(),
                skip.as_slice(),
            ) {
                (Some(FileOutcome::Helper), [], [], [skip]) => EntryDisposition::Helper(*skip),
                (Some(FileOutcome::Compiled), [output], [], []) => {
                    EntryDisposition::Published(*output)
                }
                (Some(FileOutcome::Compiled), [], outputs, [skip]) if !outputs.is_empty() => {
                    EntryDisposition::Bundled {
                        outputs: location.bundles,
                        skip: *skip,
                    }
                }
                (Some(FileOutcome::NeedsArguments), [], [], [])
                | (Some(FileOutcome::Compiled), [], [], [_]) => {
                    if let Some(variants) = entries
                        .primary_identity(ordinal)
                        .and_then(|identity| specialized.remove(identity))
                    {
                        EntryDisposition::Specialized {
                            variants,
                            skip: skip.first().copied(),
                        }
                    } else {
                        EntryDisposition::Unresolved(outcome)
                    }
                }
                _ => EntryDisposition::Unresolved(outcome),
            }
        })
        .collect();
    (dispositions, authorized)
}

impl<'a> Accounting<'a> {
    pub(super) fn new(
        entries: InitialEntries<'a>,
        derived: DerivedPrograms,
        committed: Vec<CommittedArtifact>,
        skipped: Vec<SkippedProgram>,
        skipped_sources: &[PathBuf],
    ) -> Self {
        let (dispositions, authorized) =
            resolve_entries(&entries, &derived, &committed, &skipped, skipped_sources);
        Self {
            entries,
            derived,
            committed,
            skipped,
            dispositions,
            authorized,
        }
    }
}

pub(super) struct AccountedBatch<'a> {
    pub(super) manifest: Manifest,
    pub(super) accounting: Accounting<'a>,
}

impl AccountedBatch<'_> {
    /// The legacy API exposes exactly its original manifest, without completeness claims.
    pub(super) fn into_legacy(self) -> Manifest {
        let Self {
            manifest,
            accounting:
                Accounting {
                    entries,
                    derived,
                    committed,
                    skipped,
                    dispositions,
                    authorized,
                },
        } = self;
        drop((
            entries,
            derived,
            committed,
            skipped,
            dispositions,
            authorized,
        ));
        manifest
    }
}
