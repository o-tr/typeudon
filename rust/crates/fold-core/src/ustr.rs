//! Managed `System.String`: an immutable sequence of UTF-16 code units.
//!
//! Rust's `str` cannot hold unpaired surrogates, so the unit sequence itself is
//! the representation. Equality, ordering by code unit, hashing and indexing then
//! match .NET without any conversion layer.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct UStr(Arc<Text>);

/// A concatenation of at most this many units is copied at once.
const FLAT: usize = 256;

/// The most units two neighbouring pieces are merged into, so that a string built a few units at
/// a time holds one node per piece and not one per append.
const PIECE: usize = 64;

/// One string: a buffer, or two strings joined that become a buffer when the units are read. Why
/// not copy at every concatenation: a string built by appending would be copied whole each time,
/// quadratic in its length.
struct Text {
    len: usize,
    flat: OnceLock<Arc<[u16]>>,
    /// Empty once `flat` is set, so that a string no longer keeps what it was joined from.
    parts: Mutex<Option<(UStr, UStr)>>,
}

impl Text {
    fn new(units: Arc<[u16]>) -> Self {
        Self {
            len: units.len(),
            flat: OnceLock::from(units),
            parts: Mutex::new(None),
        }
    }

    fn parts(&self) -> Option<(UStr, UStr)> {
        self.parts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    fn units(&self) -> &[u16] {
        if let Some(units) = self.flat.get() {
            return units;
        }
        let units = self.flat.get_or_init(|| {
            let mut units = Vec::with_capacity(self.len);
            // Why a stack and not recursion: the pieces nest as deep as the appends that made them.
            let mut pending = Vec::new();
            if let Some((left, right)) = self.parts() {
                pending.extend([right, left]);
            }
            while let Some(UStr(text)) = pending.pop() {
                match (text.flat.get(), text.parts()) {
                    (Some(flat), _) => units.extend_from_slice(flat),
                    (None, Some((left, right))) => pending.extend([right, left]),
                    // Another thread read it in between.
                    (None, None) => units.extend_from_slice(text.units()),
                }
            }
            units.into()
        });
        let parts = self
            .parts
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        drop(parts);
        units
    }
}

impl Drop for Text {
    /// Releases the joined strings one at a time, since a chain of them would overflow the stack.
    fn drop(&mut self) {
        let take = |text: &mut Text| {
            text.parts
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .take()
        };
        let Some((left, right)) = take(self) else {
            return;
        };
        let mut pending = vec![left, right];
        while let Some(UStr(text)) = pending.pop() {
            if let Some(mut text) = Arc::into_inner(text)
                && let Some((left, right)) = take(&mut text)
            {
                pending.extend([left, right]);
            }
        }
    }
}

impl Default for Text {
    fn default() -> Self {
        Self::new(Arc::from([]))
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.units() == other.units()
    }
}

impl Eq for Text {}

impl Hash for Text {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.units().hash(state);
    }
}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Self) -> Ordering {
        self.units().cmp(other.units())
    }
}

impl UStr {
    /// Whether both handles share one fold-VM buffer, not a target runtime identity.
    pub fn ptr_eq(&self, other: &UStr) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    fn wrap(units: Arc<[u16]>) -> Self {
        Self(Arc::new(Text::new(units)))
    }

    pub fn from_units(units: impl Into<Rc<[u16]>>) -> Self {
        let units = units.into();
        Self::wrap(Arc::from(&*units))
    }

    pub fn units(&self) -> &[u16] {
        self.0.units()
    }

    /// Shares the immutable UTF-16 storage with consumers that retain input.
    pub fn shared_units(&self) -> Arc<[u16]> {
        self.units();
        Arc::clone(self.0.flat.get().expect("units were just read"))
    }

    /// The length in code units, which needs no buffer.
    pub fn len(&self) -> usize {
        self.0.len
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Valid UTF-8 text, or `None` when the string holds an unpaired surrogate.
    pub fn to_rust_string(&self) -> Option<String> {
        String::from_utf16(self.units()).ok()
    }

    /// Unpaired surrogates become U+FFFD.
    pub fn to_rust_string_lossy(&self) -> String {
        String::from_utf16_lossy(self.units())
    }
}

impl From<&str> for UStr {
    fn from(text: &str) -> Self {
        Self::wrap(text.encode_utf16().collect::<Vec<_>>().into())
    }
}

impl From<String> for UStr {
    fn from(text: String) -> Self {
        Self::from(text.as_str())
    }
}

impl From<Vec<u16>> for UStr {
    fn from(units: Vec<u16>) -> Self {
        Self::wrap(units.into())
    }
}

impl From<&[u16]> for UStr {
    fn from(units: &[u16]) -> Self {
        Self::wrap(units.into())
    }
}

impl fmt::Display for UStr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_rust_string_lossy())
    }
}

impl fmt::Debug for UStr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.to_rust_string_lossy())
    }
}

impl UStr {
    pub fn concat(&self, other: &UStr) -> UStr {
        let len = self.len() + other.len();
        // Joining nothing shares the other buffer. Why not a node: it would add no length, and
        // the heap charges a string by its length.
        if self.is_empty() {
            return Self::wrap(other.shared_units());
        }
        if other.is_empty() {
            return Self::wrap(self.shared_units());
        }
        if len <= FLAT {
            return self.copied(other);
        }
        // A short piece joins its neighbour in the other string.
        let (left, right) = if let Some((head, tail)) = self.0.parts()
            && tail.len() + other.len() <= PIECE
        {
            (head, tail.copied(other))
        } else if let Some((head, tail)) = other.0.parts()
            && self.len() + head.len() <= PIECE
        {
            (self.copied(&head), tail)
        } else {
            (self.clone(), other.clone())
        };
        Self(Arc::new(Text {
            len,
            flat: OnceLock::new(),
            parts: Mutex::new(Some((left, right))),
        }))
    }

    fn copied(&self, other: &UStr) -> UStr {
        let mut units = Vec::with_capacity(self.len() + other.len());
        units.extend_from_slice(self.units());
        units.extend_from_slice(other.units());
        UStr::from(units)
    }

    /// `String.Substring(start, count)`; `None` when the range is outside the string.
    pub fn substring(&self, start: usize, count: usize) -> Option<UStr> {
        let end = start.checked_add(count)?;
        self.units().get(start..end).map(UStr::from)
    }

    /// Ordinal comparison by UTF-16 code unit (`String.CompareOrdinal`).
    pub fn compare_ordinal(&self, other: &UStr) -> std::cmp::Ordering {
        self.units().cmp(other.units())
    }
}
