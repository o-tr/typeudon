//! The opt-in batch result version projects only the actual producer receipts.
use super::*;
use crate::batch::{BatchReport, BatchWireVersion, RECEIPT_SCHEMA_VERSION};
use std::path::Path;

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Entry {
    ordinal: usize,
    source: String,
    disposition: EntryDisposition,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Derived {
    ordinal: usize,
    source: String,
    program: String,
    first_requester: ProgramOrigin,
    requesters: Vec<ProgramOrigin>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(in crate::batch) struct BatchReceipt {
    pub(in crate::batch) complete: bool,
    entries: Vec<Entry>,
    derived: Vec<Derived>,
    committed: Vec<CommittedArtifact>,
    skipped: Vec<SkippedProgram>,
}

impl Accounting<'_> {
    fn source(&self, origin: ProgramOrigin) -> Option<&PathBuf> {
        match origin {
            ProgramOrigin::Initial(ordinal) => self.entries.source(ordinal),
            ProgramOrigin::Derived(ordinal) => {
                self.derived.programs.get(ordinal).map(|p| &p.source)
            }
        }
    }

    fn compiled_origin(&self, origin: ProgramOrigin) -> bool {
        match origin {
            ProgramOrigin::Initial(ordinal) => matches!(
                self.entries.entries().get(ordinal),
                Some(InitialEntry::Primary(Some(FileOutcome::Compiled)))
            ),
            ProgramOrigin::Derived(ordinal) => self.authorized.get(ordinal) == Some(&true),
        }
    }

    fn complete_entries(&self, manifest: &Manifest) -> bool {
        if self.entries.entries().len() != self.dispositions.len()
            || self.skipped.len() != manifest.skipped.len()
        {
            return false;
        }
        let mut skips = vec![None; self.skipped.len()];
        for (ordinal, (entry, disposition)) in self
            .entries
            .entries()
            .iter()
            .zip(&self.dispositions)
            .enumerate()
        {
            // Exact typed disposition and its reverse references were authenticated
            // by the shared resolve_entries projection before this coverage check.
            let representative = match entry {
                InitialEntry::Alias(first) => {
                    *first < ordinal && self.entries.primary_identity(*first).is_some()
                }
                InitialEntry::Primary(_) => self.entries.primary_identity(ordinal).is_some(),
            };
            if !representative {
                return false;
            }
            let skip = match disposition {
                EntryDisposition::Alias(_) | EntryDisposition::Published(_) => None,
                EntryDisposition::Helper(skip) | EntryDisposition::Bundled { skip, .. } => {
                    Some(*skip)
                }
                EntryDisposition::Specialized { skip, .. } => *skip,
                EntryDisposition::Unresolved(_) => return false,
            };
            if let Some(skip) = skip {
                let Some(slot) = skips.get_mut(skip) else {
                    return false;
                };
                if slot.replace(ordinal).is_some() {
                    return false;
                }
            }
        }
        self.skipped.iter().enumerate().all(|(ordinal, receipt)| {
            let Some(primary) = skips[ordinal] else {
                return false;
            };
            receipt.skip == ordinal
                && receipt.origin == ProgramOrigin::Initial(primary)
                && self.entries.source(primary).is_some_and(|source| {
                    source.to_str().is_some()
                        && source.as_os_str() == manifest.skipped[ordinal].as_os_str()
                })
        })
    }

    fn complete_derived(&self) -> bool {
        self.derived.names.len() == self.derived.programs.len()
            && self.authorized.len() == self.derived.programs.len()
            && self.derived.programs.iter().all(|program| {
                program.identity.is_some()
                    && program.source.to_str().is_some()
                    && self.compiled_origin(program.first_requester)
                    && program.requesters.contains(&program.first_requester)
                    && program
                        .requesters
                        .iter()
                        .all(|origin| self.compiled_origin(*origin))
            })
            && self.authorized.iter().all(|authorized| *authorized)
    }

    fn complete_outputs(&self, manifest: &Manifest) -> bool {
        self.committed.len() == manifest.outputs.len()
            && self.committed.iter().enumerate().all(|(ordinal, receipt)| {
                let output = &manifest.outputs[ordinal];
                if receipt.output != ordinal
                    || !self.compiled_origin(receipt.root)
                    || output.tasm_path.to_str().is_none()
                    || self.source(receipt.root).is_none_or(|source| {
                        source.to_str().is_none() || source.as_os_str() != output.source.as_os_str()
                    })
                {
                    return false;
                }
                // A published initial program and derived program have different origins.
                let root = match receipt.root {
                    ProgramOrigin::Initial(primary) => {
                        output.specializes.is_none()
                            && self.dispositions.get(primary)
                                == Some(&EntryDisposition::Published(ordinal))
                    }
                    ProgramOrigin::Derived(derived) => {
                        output.specializes.is_some()
                            && self.derived.ordinal(&output.class_name) == Some(derived)
                    }
                };
                let mut children = HashSet::new();
                root && receipt.children.iter().all(|&child| {
                    child != receipt.root
                        && children.insert(child)
                        && self.compiled_origin(child)
                        && match child {
                            ProgramOrigin::Initial(primary) => matches!(
                                self.dispositions.get(primary),
                                Some(EntryDisposition::Bundled { .. })
                            ),
                            ProgramOrigin::Derived(_) => true,
                        }
                })
            })
    }

    fn complete(&self, manifest: &Manifest) -> bool {
        if !manifest.failures.is_empty() {
            return false;
        }
        let (dispositions, authorized) = resolve_entries(
            &self.entries,
            &self.derived,
            &self.committed,
            &self.skipped,
            &manifest.skipped,
        );
        dispositions == self.dispositions
            && authorized == self.authorized
            && self.complete_entries(manifest)
            && self.complete_derived()
            && self.complete_outputs(manifest)
    }

    fn into_receipt(self, complete: bool) -> Result<BatchReceipt> {
        let Self {
            entries,
            derived,
            committed,
            skipped,
            dispositions,
            authorized: _,
        } = self;
        let entries = dispositions
            .into_iter()
            .enumerate()
            .map(|(ordinal, disposition)| {
                let source = entries
                    .source(ordinal)
                    .context("missing original batch entry")?;
                Ok(Entry {
                    ordinal,
                    source: utf8_path(source)?.to_owned(),
                    disposition,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let DerivedPrograms {
            names,
            programs,
            identities: _,
        } = derived;
        let mut by_ordinal = vec![None; programs.len()];
        for (name, ordinal) in names {
            let slot = by_ordinal
                .get_mut(ordinal)
                .context("invalid derived ordinal")?;
            ensure!(slot.replace(name).is_none(), "duplicate derived ordinal");
        }
        let derived = programs
            .into_iter()
            .zip(by_ordinal)
            .enumerate()
            .map(|(ordinal, (program, name))| {
                let mut requesters: Vec<_> = program.requesters.into_iter().collect();
                requesters.sort_unstable();
                Ok(Derived {
                    ordinal,
                    source: utf8_path(&program.source)?.to_owned(),
                    program: name.context("missing derived program name")?,
                    first_requester: program.first_requester,
                    requesters,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(BatchReceipt {
            complete,
            entries,
            derived,
            committed,
            skipped,
        })
    }
}

fn utf8_path(path: &Path) -> Result<&str> {
    path.to_str()
        .context("batch receipt paths must be valid UTF-8")
}

impl AccountedBatch<'_> {
    pub(in crate::batch) fn into_versioned(self) -> BatchReport {
        let Self {
            mut manifest,
            accounting,
        } = self;
        let complete = accounting.complete(&manifest);
        manifest.schema_version = RECEIPT_SCHEMA_VERSION;
        match accounting.into_receipt(complete) {
            Ok(receipt) => BatchReport {
                manifest,
                version: BatchWireVersion::Receipt,
                receipt: Some(receipt),
                receipt_error: None,
            },
            Err(error) => BatchReport {
                manifest,
                version: BatchWireVersion::Receipt,
                receipt: None,
                receipt_error: Some(error.to_string()),
            },
        }
    }
}
