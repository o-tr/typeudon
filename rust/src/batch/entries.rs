//! The initial file jobs and their representatives in the caller's ordered source list.
//! Derived programs are not another occurrence of an initial file job.
use super::Job;
use anyhow::{Result, ensure};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet, hash_map::Entry},
    path::PathBuf,
    sync::Arc,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) enum FileOutcome {
    Compiled,
    Helper,
    Failed,
    NeedsArguments,
}

/// Exact initial source spelling, moved from the actual completed Job.
pub(super) struct FileJobOrigin {
    ordinal: usize,
    source: PathBuf,
}

impl FileJobOrigin {
    pub(super) fn new(ordinal: usize, source: PathBuf) -> Self {
        Self { ordinal, source }
    }

    pub(super) fn ordinal(&self) -> usize {
        self.ordinal
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitialEntry {
    Primary(Option<FileOutcome>),
    Alias(usize),
}

pub(super) struct InitialEntries<'a> {
    sources: &'a [PathBuf],
    entries: Vec<InitialEntry>,
    identities: HashSet<Arc<PathBuf>>,
    primary_identities: Vec<Option<Arc<PathBuf>>>,
}

impl<'a> InitialEntries<'a> {
    pub(super) fn new(sources: &'a [PathBuf]) -> Self {
        let mut representatives = HashMap::new();
        let mut identities = HashSet::new();
        let mut entries = Vec::with_capacity(sources.len());
        let mut primary_identities = Vec::with_capacity(sources.len());
        for (ordinal, source) in sources.iter().enumerate() {
            // Listing a resolved file twice compiles its first spelling once. An
            // unresolved path stays an independent job so its own failure is reported.
            let (entry, primary) = match source.canonicalize() {
                Ok(real) => {
                    let identity = Arc::new(real);
                    match representatives.entry(Arc::clone(&identity)) {
                        Entry::Occupied(first) => (InitialEntry::Alias(*first.get()), None),
                        Entry::Vacant(first) => {
                            first.insert(ordinal);
                            (InitialEntry::Primary(None), Some(identity))
                        }
                    }
                }
                Err(_) => {
                    identities.insert(Arc::new(source.clone()));
                    (InitialEntry::Primary(None), None)
                }
            };
            entries.push(entry);
            primary_identities.push(primary);
        }
        identities.extend(representatives.into_keys());
        Self {
            sources,
            entries,
            identities,
            primary_identities,
        }
    }

    pub(super) fn jobs(&self) -> Vec<Job> {
        self.entries
            .iter()
            .enumerate()
            .filter_map(|(ordinal, entry)| match entry {
                InitialEntry::Primary(_) => Some(Job::file(&self.sources[ordinal], ordinal)),
                InitialEntry::Alias(_) => None,
            })
            .collect()
    }

    pub(super) fn identities(&self) -> &HashSet<Arc<PathBuf>> {
        &self.identities
    }

    pub(super) fn primary_identity(&self, ordinal: usize) -> Option<&Arc<PathBuf>> {
        self.primary_identities.get(ordinal)?.as_ref()
    }

    pub(super) fn entries(&self) -> &[InitialEntry] {
        &self.entries
    }

    pub(super) fn source(&self, ordinal: usize) -> Option<&PathBuf> {
        self.sources.get(ordinal)
    }

    pub(super) fn record(
        &mut self,
        origin: Option<&FileJobOrigin>,
        outcome: FileOutcome,
    ) -> Result<()> {
        let Some(FileJobOrigin {
            ordinal,
            source: actual,
        }) = origin
        else {
            return Ok(());
        };
        let ordinal = *ordinal;
        ensure!(
            self.sources
                .get(ordinal)
                .is_some_and(|source| source.as_os_str() == actual.as_os_str()),
            "an initial batch job must retain its submitted source"
        );
        let Some(InitialEntry::Primary(recorded)) = self.entries.get_mut(ordinal) else {
            anyhow::bail!("an initial batch job must have a primary source ordinal");
        };
        ensure!(
            recorded.is_none(),
            "an initial batch job must have one outcome"
        );
        *recorded = Some(outcome);
        Ok(())
    }

    /// This checks only the initial file round, not final program publication: a
    /// NeedsArguments outcome still needs a derived program to account for the file.
    pub(super) fn verify_file_jobs(&self) -> Result<()> {
        for (ordinal, entry) in self.entries.iter().enumerate() {
            let representative = match entry {
                InitialEntry::Primary(_) => ordinal,
                InitialEntry::Alias(first) => {
                    ensure!(
                        *first < ordinal,
                        "a batch alias must name an earlier source"
                    );
                    *first
                }
            };
            ensure!(
                matches!(
                    self.entries.get(representative),
                    Some(InitialEntry::Primary(Some(_)))
                ),
                "an initial batch source must have its file-job outcome"
            );
        }
        Ok(())
    }
}
