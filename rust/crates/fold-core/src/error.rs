//! Heap and container errors.
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// A heap address outside the heap.
    HeapAddressOutOfRange,
    /// A heap slot that no value was written to.
    HeapSlotUninitialized,
    /// An array index outside the array (.NET `IndexOutOfRangeException`).
    IndexOutOfRange,
    /// A host resource limit of this VM, not a .NET or Udon limit.
    ResourceLimit,
    /// A case the host does not model, refused instead of guessed.
    NotImplemented,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub kind: ErrorKind,
    pub message: String,
}

impl Error {
    pub fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
}

/// A failure without a modelled kind, as handlers report with `Err("..".into())`.
impl From<&str> for Error {
    fn from(message: &str) -> Self {
        Self::new(ErrorKind::Other, message)
    }
}

impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::new(ErrorKind::Other, message)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;
