//! A set of text edits applied to a source in one forward pass.
//!
//! Why not `String::replace_range` for each edit, from the last to the first: it moves the whole
//! tail of the text for every edit and so costs the square of the number of edits on a large
//! source. An `EditSet` sorts the edits once and builds the output by appending the untouched text
//! and each replacement in order.
//!
//! Why not `syntax_edits::Edits`: that one serves the same-width syntax phase and drops an
//! overlapping edit, where these rewrites change the width and must not lose one silently.
//!
//! Why overlapping edits are an error and not dropped (`syntax_edits::Edits` drops them): a rule of
//! these stages that records two edits over the same bytes has a bug, and applying either one
//! would write text the other rule did not expect. Edits at one position, such as two insertions
//! at the same offset, are emitted in the order they were recorded.
use anyhow::{Result, bail};
use std::borrow::Cow;
use std::ops::Range;

#[derive(Default)]
pub struct EditSet<'text> {
    edits: Vec<(Range<usize>, Cow<'text, str>)>,
}

impl<'text> EditSet<'text> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Replaces the bytes of `range` with `text`.
    pub fn replace(&mut self, range: Range<usize>, text: impl Into<Cow<'text, str>>) {
        self.edits.push((range, text.into()));
    }

    /// Writes `text` before the byte at `at`.
    pub fn insert(&mut self, at: usize, text: impl Into<Cow<'text, str>>) {
        self.replace(at..at, text);
    }

    /// Removes the bytes of `range`.
    pub fn delete(&mut self, range: Range<usize>) {
        self.replace(range, "");
    }

    /// Whether an edit lies partly or wholly outside `window`.
    pub fn outside(&self, window: Range<usize>) -> bool {
        self.edits
            .iter()
            .any(|(range, _)| range.start < window.start || range.end > window.end)
    }

    /// `source` with every edit applied.
    pub fn apply(&self, source: &str) -> Result<String> {
        self.apply_within(source, 0..source.len())
    }

    /// Writes the source and reports the exact extent of every edit's emitted replacement.
    /// A replacement is not a retained source range; its extent comes from the writer's cursor.
    pub fn apply_recording(
        &self,
        source: &str,
        record: impl FnMut(&Range<usize>, Range<usize>),
    ) -> Result<String> {
        self.write_with(source, 0..source.len(), record)
    }

    /// The text of `window` in `source` with the edits that lie inside it applied; the other edits
    /// are left out. Why the edits are chosen by containing range: the callers cut a member out of
    /// a class and apply the edits recorded for the whole class to that one member.
    pub fn apply_within(&self, source: &str, window: Range<usize>) -> Result<String> {
        self.write_with(source, window, |_, _| {})
    }

    fn write_with(
        &self,
        source: &str,
        window: Range<usize>,
        mut record: impl FnMut(&Range<usize>, Range<usize>),
    ) -> Result<String> {
        let mut inside: Vec<&(Range<usize>, Cow<'text, str>)> = self
            .edits
            .iter()
            .filter(|(range, _)| range.start >= window.start && range.end <= window.end)
            .collect();
        // The sort is stable, so edits at one position keep the order they were recorded in.
        inside.sort_by_key(|(range, _)| (range.start, range.end));
        let added: usize = inside.iter().map(|(_, text)| text.len()).sum();
        let mut output = String::with_capacity(window.len() + added);
        let mut cursor = window.start;
        for (range, text) in inside {
            if range.start < cursor {
                bail!(
                    "two text edits overlap at byte {} of the source (an edit of {}..{} follows one that ends at {cursor})",
                    range.start,
                    range.start,
                    range.end
                );
            }
            output.push_str(&source[cursor..range.start]);
            let start = output.len();
            output.push_str(text);
            record(range, start..output.len());
            cursor = range.end;
        }
        output.push_str(&source[cursor..window.end]);
        Ok(output)
    }
}
