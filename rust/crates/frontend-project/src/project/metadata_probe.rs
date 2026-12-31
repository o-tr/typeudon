//! A single interpretation of path metadata for ordered resolver probes and optional diagnostics.
use std::{fs, io, path::Path};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Absence {
    Missing,
    NotDirectory,
}

pub(super) fn absence(error: io::ErrorKind) -> Option<Absence> {
    match error {
        io::ErrorKind::NotFound => Some(Absence::Missing),
        io::ErrorKind::NotADirectory => Some(Absence::NotDirectory),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Existing {
    File,
    Directory,
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    File,
    Directory,
    Other,
    Absent(Absence),
    Unavailable,
}

impl Outcome {
    fn of_result(result: Result<Existing, io::ErrorKind>) -> Self {
        match result {
            Ok(Existing::File) => Self::File,
            Ok(Existing::Directory) => Self::Directory,
            Ok(Existing::Other) => Self::Other,
            Err(error) => absence(error).map_or(Self::Unavailable, Self::Absent),
        }
    }

    pub(super) fn of_metadata(result: &io::Result<fs::Metadata>) -> Self {
        Self::of_result(
            result
                .as_ref()
                .map(|metadata| {
                    if metadata.is_file() {
                        Existing::File
                    } else if metadata.is_dir() {
                        Existing::Directory
                    } else {
                        Existing::Other
                    }
                })
                .map_err(io::Error::kind),
        )
    }

    /// `None` leaves an I/O error to the caller rather than treating it as absence.
    fn regular_file(self) -> Option<bool> {
        match self {
            Self::File => Some(true),
            Self::Directory
            | Self::Other
            | Self::Absent(Absence::Missing | Absence::NotDirectory) => Some(false),
            Self::Unavailable => None,
        }
    }
}

pub(super) fn is_file(path: &Path) -> io::Result<bool> {
    let result = fs::metadata(path);
    let outcome = Outcome::of_metadata(&result);
    #[cfg(feature = "project-input-trace")]
    super::input::observe_metadata(path, &result, outcome);
    match outcome.regular_file() {
        Some(regular) => Ok(regular),
        None => result.map(|_| false),
    }
}
