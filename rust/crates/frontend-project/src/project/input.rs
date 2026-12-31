//! Optional observations of a single CLI process, including the loader's worker threads.
//! These describe project I/O, not a cache key. No path is reopened to collect evidence.
use super::metadata_probe::{self, Absence, Outcome};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs, io,
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock},
};

#[derive(Serialize, Ord, PartialOrd, Eq, PartialEq)]
#[serde(tag = "op", rename_all = "camelCase")]
enum Observation {
    Metadata {
        kind: &'static str,
        size: Option<u64>,
    },
    Symlink {
        link: bool,
    },
    Canonical {
        target: String,
    },
    Open {
        kind: &'static str,
    },
    Read {
        size: usize,
        sha256: String,
    },
    Directory,
    Entry,
}

#[derive(Default, Serialize)]
struct Trace {
    observations: BTreeSet<(String, Observation)>,
    incomplete: bool,
    #[serde(skip)]
    path_bytes: usize,
}

// The CLI calls begin only for a process dedicated to one request. A thread-local
// recorder would omit compiler-stack and speculative Rayon reads. Never start it
// in a batch or use it to combine independent library requests.
static TRACE: OnceLock<Mutex<Trace>> = OnceLock::new();

pub fn begin() {
    TRACE.get_or_init(Mutex::default);
}

pub fn report() -> Option<String> {
    let trace = TRACE.get()?.lock().ok()?;
    serde_json::to_string(&*trace).ok()
}

fn observe(path: &Path, make: impl FnOnce() -> Option<Observation>) {
    let Some(trace) = TRACE.get() else { return };
    let observation = path.to_str().zip(make());
    let mut trace = trace.lock().unwrap_or_else(|err| err.into_inner());
    if trace.incomplete {
        return;
    }
    let Some((path, value)) = observation else {
        trace.incomplete = true;
        trace.observations.clear();
        return;
    };
    let bytes = path.len()
        + match &value {
            Observation::Canonical { target } => target.len(),
            _ => 0,
        };
    if trace.observations.insert((path.to_owned(), value)) {
        trace.path_bytes += bytes;
        // The implementer walk can visit a large tree. Stop collecting rather than
        // letting a diagnostic defeat the compiler's own project limits.
        if trace.observations.len() > 65_536 || trace.path_bytes > 4 << 20 {
            trace.incomplete = true;
            trace.observations.clear();
        }
    }
}

fn absence_label(absence: Absence) -> &'static str {
    match absence {
        Absence::Missing => "missing",
        Absence::NotDirectory => "notDirectory",
    }
}

fn metadata_kind(outcome: Outcome) -> Option<&'static str> {
    match outcome {
        Outcome::File => Some("file"),
        Outcome::Directory => Some("directory"),
        Outcome::Absent(absence) => Some(absence_label(absence)),
        Outcome::Other | Outcome::Unavailable => None,
    }
}

pub(super) fn observe_metadata(path: &Path, result: &io::Result<fs::Metadata>, outcome: Outcome) {
    observe(path, || {
        let kind = metadata_kind(outcome)?;
        Some(Observation::Metadata {
            kind,
            size: result
                .as_ref()
                .ok()
                .filter(|_| outcome == Outcome::File)
                .map(fs::Metadata::len),
        })
    });
}

pub(super) fn metadata(path: &Path) -> io::Result<fs::Metadata> {
    let result = fs::metadata(path);
    if TRACE.get().is_some() {
        observe_metadata(path, &result, Outcome::of_metadata(&result));
    }
    result
}

pub(super) fn symlink_metadata(path: &Path) -> io::Result<fs::Metadata> {
    let result = fs::symlink_metadata(path);
    observe(path, || {
        Some(Observation::Symlink {
            link: result.as_ref().ok()?.is_symlink(),
        })
    });
    result
}

pub(super) fn canonicalize(path: &Path) -> io::Result<PathBuf> {
    let result = fs::canonicalize(path);
    observe(path, || {
        Some(Observation::Canonical {
            target: result.as_ref().ok()?.to_str()?.to_owned(),
        })
    });
    result
}

pub(super) fn read_dir(path: &Path) -> io::Result<impl Iterator<Item = io::Result<fs::DirEntry>>> {
    let result = fs::read_dir(path);
    observe(path, || result.is_ok().then_some(Observation::Directory));
    Ok(result?.inspect(|entry| match entry {
        Ok(entry) => observe(&entry.path(), || Some(Observation::Entry)),
        Err(_) => observe(path, || None),
    }))
}

/// A missing optional input can be a loader decision even when no metadata probe
/// precedes its open. Only a failed open (before reading any bytes) is absence.
pub(super) fn failed_open(path: &Path, error: &io::Error) {
    observe(path, || {
        metadata_probe::absence(error.kind()).map(|absence| Observation::Open {
            kind: absence_label(absence),
        })
    });
}

pub(super) fn read(path: &Path, result: &io::Result<usize>, bytes: &[u8]) {
    observe(path, || match result {
        Ok(_) => Some(Observation::Read {
            size: bytes.len(),
            sha256: format!("{:x}", Sha256::digest(bytes)),
        }),
        Err(_) => None,
    });
}
