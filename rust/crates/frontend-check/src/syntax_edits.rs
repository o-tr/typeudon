//! Edits collected by several rules over one parse; all but `rewrite` keep the length of the text.
//!
//! A rule of the syntax phase reads the tree of the text and records which bytes to replace; the
//! phase applies every rule's edits once. Why replacements of the same width and not a reprint:
//! every offset later stages report stays a position in the author's file.
use std::ops::Range;

#[derive(Default)]
pub struct Edits {
    replacements: Vec<(Range<usize>, String)>,
}

impl Edits {
    /// Replaces `range` with `text`, which must be as many bytes wide as the range.
    pub fn replace(&mut self, range: Range<usize>, text: String) {
        debug_assert_eq!(range.len(), text.len(), "a syntax edit keeps the width");
        self.replacements.push((range, text));
    }

    /// Replaces `range` with `text` of any width. Why a separate call: the offsets after the edit
    /// shift, so the rule that uses it makes the caller count the text as rewritten.
    pub fn rewrite(&mut self, range: Range<usize>, text: String) {
        self.replacements.push((range, text));
    }

    /// Replaces the ASCII byte at `at` with a space.
    pub fn blank(&mut self, at: usize) {
        self.replace(at..at + 1, " ".to_owned());
    }

    /// The text with every edit applied. Edits are sorted by position; one that overlaps an
    /// earlier one is dropped, and an identical repeat (two rules blanking one parenthesis) is
    /// one edit.
    pub fn apply(self, source: &str) -> Option<String> {
        self.render(source)
    }

    pub fn is_empty(&self) -> bool {
        self.replacements.is_empty()
    }

    // Only the common renderer knows which edits actually won overlaps.
    fn render(mut self, source: &str) -> Option<String> {
        self.replacements
            .sort_by_key(|(range, _)| (range.start, range.end));
        let mut output = String::with_capacity(source.len());
        let mut cursor = 0;
        let mut applied = false;
        for (range, text) in self.replacements {
            if applied && range.start < cursor {
                continue;
            }
            applied = true;
            output.push_str(&source[cursor..range.start]);
            output.push_str(&text);
            cursor = range.end;
        }
        if !applied {
            return None;
        }
        output.push_str(&source[cursor..]);
        Some(output)
    }
}
