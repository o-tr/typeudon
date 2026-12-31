//! What linking does to one file (all of it for a type-only module), said as edits of its text,
//! with which the file joins the program (`as_written`). Why recorded by the linker's own steps
//! and not derived again: each decision has one owner.

use oxc_span::Span;

/// Part of the text that replaces a range.
pub(super) enum Piece {
    Text(String),
    /// A range of the file, under the names the linker gives its identifiers.
    Source(Span),
}

#[derive(Default)]
pub(crate) struct TextForm {
    /// Statements and class members that are gone; a `;` keeps what surrounds them apart.
    pub(super) gone: std::vec::Vec<Span>,
    /// Ranges, empty ones for insertions, and the pieces each one becomes.
    pub(super) replaced: std::vec::Vec<(Span, std::vec::Vec<Piece>)>,
}

impl TextForm {
    pub(super) fn gone(&mut self, span: Span) {
        self.gone.push(span);
    }

    pub(super) fn replace(&mut self, span: Span, text: impl Into<String>) {
        self.replaced.push((span, vec![Piece::Text(text.into())]));
    }

    pub(super) fn splice(&mut self, span: Span, pieces: std::vec::Vec<Piece>) {
        self.replaced.push((span, pieces));
    }

    /// An insertion at `at`.
    pub(super) fn insert(&mut self, at: u32, text: impl Into<String>) {
        self.replace(Span::new(at, at), text);
    }
}
