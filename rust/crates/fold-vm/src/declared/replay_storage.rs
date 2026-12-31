//! Owns the optional cut's host-side replay storage. The VM heap and analysis
//! are accounted for by their own owners; this is the materialized replay (and
//! its work buffers), not another guest heap or a fuel charge.
use super::{ArrayElement, ArrayWrite, Barrier, Cut, Fold, HeaderText, ReplayedCall, Value, Write};
use std::{fmt, mem::size_of};
use typeudon_fold_core::initializer;

const MAX_RETAINED: usize = 1024 * 1024;
const CUT_BYTES: usize = size_of::<(usize, Cut)>();

#[derive(Default)]
pub(super) struct RetainedCuts {
    owned: usize,
}

impl RetainedCuts {
    pub(super) fn begin(&self) -> Option<ReplayStorage> {
        Some(ReplayStorage {
            room: Some(
                MAX_RETAINED
                    .checked_sub(self.owned)?
                    .checked_sub(CUT_BYTES)?,
            ),
            exhausted: false,
        })
    }

    /// Reconcile with the buffers that actually move to the recorder. Draft
    /// work buffers and the partly built replay of a real failure have gone
    /// out of scope. Neither reduces room for the next candidate.
    pub(super) fn commit(&mut self, draft: ReplayStorage, result: &Result<Fold, Barrier>) -> bool {
        if draft.exhausted {
            return false;
        }
        let owned = match result {
            Ok(fold) => fold.owned_bytes(),
            Err(barrier) => barrier.owned_bytes(),
        };
        let with_cut = self.owned.saturating_add(CUT_BYTES).saturating_add(owned);
        if with_cut > MAX_RETAINED {
            return false;
        }
        self.owned = with_cut;
        true
    }
}

pub(super) struct ReplayStorage {
    room: Option<usize>,
    exhausted: bool,
}

impl ReplayStorage {
    pub(super) fn unlimited() -> Self {
        Self {
            room: None,
            exhausted: false,
        }
    }

    fn refuse<T>(&mut self) -> Result<T, Barrier> {
        self.exhausted = true;
        Err(Barrier::ResourceLimit("optional cut replay storage".into()))
    }

    fn require(&mut self, bytes: usize) -> Result<(), Barrier> {
        if self.room.is_some_and(|room| bytes > room) {
            self.refuse()
        } else {
            Ok(())
        }
    }

    fn charge(&mut self, bytes: usize) -> Result<(), Barrier> {
        self.require(bytes)?;
        if let Some(room) = &mut self.room {
            *room -= bytes;
        }
        Ok(())
    }

    /// Release only buffers built by this draft, at the point they are dropped.
    pub(super) fn release(&mut self, bytes: usize) {
        if let Some(room) = &mut self.room {
            *room += bytes;
        }
    }

    pub(super) fn drop_work<T>(&mut self, work: Vec<T>) {
        let bytes = work.capacity().saturating_mul(size_of::<T>());
        drop(work);
        self.release(bytes);
    }

    fn reserve<T>(&mut self, rows: &mut Vec<T>, need: usize) -> Result<(), Barrier> {
        let old = rows.capacity();
        if old >= need {
            return Ok(());
        }
        if let Some(room) = self.room {
            // On growth, there can be both the old and new allocation briefly.
            // Try amortized growth, but do not reject a row merely because the
            // optional capacity would not fit. No wait or fallback allocation.
            let desired = need.max(old.saturating_mul(2));
            let width = size_of::<T>();
            let capacity = if desired.saturating_mul(width) <= room {
                desired
            } else {
                need
            };
            self.require(capacity.saturating_mul(width))?;
            if rows.try_reserve_exact(capacity - rows.len()).is_err() {
                return self.refuse();
            }
            self.charge(rows.capacity().saturating_sub(old).saturating_mul(width))
        } else {
            rows.reserve(need - rows.len());
            Ok(())
        }
    }

    pub(super) fn vector<T>(&mut self, capacity: usize) -> Result<Vec<T>, Barrier> {
        if self.room.is_none() {
            return Ok(Vec::with_capacity(capacity));
        }
        let mut result = Vec::new();
        self.reserve(&mut result, capacity)?;
        Ok(result)
    }

    pub(super) fn push<T>(&mut self, rows: &mut Vec<T>, row: T) -> Result<(), Barrier> {
        self.reserve(rows, rows.len().saturating_add(1))?;
        rows.push(row);
        Ok(())
    }

    pub(super) fn append<T>(&mut self, rows: &mut Vec<T>, mut tail: Vec<T>) -> Result<(), Barrier> {
        if rows.is_empty() {
            std::mem::swap(rows, &mut tail);
            self.drop_work(tail);
            return Ok(());
        }
        self.reserve(rows, rows.len().saturating_add(tail.len()))?;
        rows.append(&mut tail);
        self.drop_work(tail);
        Ok(())
    }

    fn string_buffer(&mut self, size: usize) -> Result<String, Barrier> {
        self.require(size)?;
        let mut text = String::new();
        if text.try_reserve_exact(size).is_err() {
            return self.refuse();
        }
        self.charge(text.capacity())?;
        Ok(text)
    }

    pub(super) fn text(&mut self, source: &str) -> Result<String, Barrier> {
        let mut text = self.string_buffer(source.len())?;
        text.push_str(source);
        Ok(text)
    }

    pub(super) fn formatted(&mut self, args: fmt::Arguments<'_>) -> Result<String, Barrier> {
        use fmt::Write as _;
        if self.room.is_none() {
            return Ok(args.to_string());
        }
        // The writes here only copy names or spell small structural indices.
        let mut count = TextSize {
            bytes: 0,
            max: self.room.unwrap_or(0),
        };
        if count.write_fmt(args).is_err() {
            return self.refuse();
        }
        let mut text = self.string_buffer(count.bytes)?;
        text.write_fmt(args).expect("writing to a string succeeds");
        Ok(text)
    }

    pub(super) fn fault<T>(&mut self, args: fmt::Arguments<'_>) -> Result<T, Barrier> {
        Err(Barrier::Fault(self.formatted(args)?))
    }

    pub(super) fn invalid<T>(&mut self, args: fmt::Arguments<'_>) -> Result<T, Barrier> {
        Err(Barrier::Invalid(self.formatted(args)?))
    }

    pub(super) fn render(&mut self, ty: &str, value: &Value) -> Result<Option<String>, Barrier> {
        match super::header_text(ty, value) {
            Some(text) => self.materialize(text),
            None => Ok(None),
        }
    }

    pub(super) fn materialize(&mut self, text: HeaderText<'_>) -> Result<Option<String>, Barrier> {
        match text {
            HeaderText::Scalar(text) => {
                self.charge(text.capacity())?;
                Ok(Some(text))
            }
            HeaderText::Utf16(source) if self.room.is_none() => {
                Ok(Some(initializer::of_units(source.units())))
            }
            HeaderText::Utf16(source) => {
                // The text is at least as long as the string has units. Count before building it;
                // even an aliased operand/array element can create an independent allocation in a
                // cut.
                self.require(source.len())?;
                let size = initializer::len_of_units(source.units());
                self.require(size)?;
                let mut result = self.string_buffer(size)?;
                initializer::push_units(&mut result, source.units());
                Ok(Some(result))
            }
        }
    }

    pub(super) fn discard_write(&mut self, write: &Write) {
        self.release(write.owned_bytes());
    }

    pub(super) fn write(
        &mut self,
        symbol: &str,
        ty: &str,
        value: String,
    ) -> Result<Write, Barrier> {
        Ok(Write {
            symbol: self.text(symbol)?,
            ty: self.text(ty)?,
            value,
        })
    }
}

struct TextSize {
    bytes: usize,
    max: usize,
}

impl fmt::Write for TextSize {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.bytes = self.bytes.saturating_add(text.len());
        if self.bytes <= self.max {
            Ok(())
        } else {
            Err(fmt::Error)
        }
    }
}

/// Sizes of owned allocations, not inline fields (unless held by a vector).
/// Shared read-only VM values never reach this representation. Allocation
/// metadata and the recorder's bounded index table are outside this measure.
trait Owned {
    fn owned_bytes(&self) -> usize;
}

impl<T: Owned> Owned for Vec<T> {
    fn owned_bytes(&self) -> usize {
        self.iter().fold(
            self.capacity().saturating_mul(size_of::<T>()),
            |total, value| total.saturating_add(value.owned_bytes()),
        )
    }
}

impl Owned for String {
    fn owned_bytes(&self) -> usize {
        self.capacity()
    }
}

impl Owned for (String, String) {
    fn owned_bytes(&self) -> usize {
        self.0.owned_bytes().saturating_add(self.1.owned_bytes())
    }
}

impl Owned for Write {
    fn owned_bytes(&self) -> usize {
        self.symbol
            .owned_bytes()
            .saturating_add(self.ty.owned_bytes())
            .saturating_add(self.value.owned_bytes())
    }
}

impl Owned for ArrayElement {
    fn owned_bytes(&self) -> usize {
        match self {
            Self::Default | Self::Array(_) => 0,
            Self::Scalar(value) => value.owned_bytes(),
        }
    }
}

impl Owned for ArrayWrite {
    fn owned_bytes(&self) -> usize {
        self.symbol
            .owned_bytes()
            .saturating_add(self.ty.owned_bytes())
            .saturating_add(self.element_ty.owned_bytes())
            .saturating_add(self.elements.owned_bytes())
    }
}

impl Owned for ReplayedCall {
    fn owned_bytes(&self) -> usize {
        self.signature
            .owned_bytes()
            .saturating_add(self.operands.owned_bytes())
    }
}

impl Owned for Fold {
    fn owned_bytes(&self) -> usize {
        let Self {
            steps: _,
            writes,
            boxed,
            nulls,
            cultures,
            arrays,
            array_aliases,
            effects,
        } = self;
        writes
            .owned_bytes()
            .saturating_add(boxed.owned_bytes())
            .saturating_add(nulls.owned_bytes())
            .saturating_add(cultures.owned_bytes())
            .saturating_add(arrays.owned_bytes())
            .saturating_add(array_aliases.owned_bytes())
            .saturating_add(effects.owned_bytes())
    }
}

impl Owned for Barrier {
    fn owned_bytes(&self) -> usize {
        match self {
            Self::Fuel | Self::Diverges | Self::NoFoldableExit => 0,
            Self::Extern {
                signature,
                reason: _,
            }
            | Self::Input(signature)
            | Self::Fault(signature)
            | Self::ResourceLimit(signature)
            | Self::Invalid(signature) => signature.owned_bytes(),
        }
    }
}
