//! One offset space over the files of a program. A node is identified by its file and its
//! position in it, written as one number: the position plus the file's base, which is where the
//! file starts in the concatenation of the files' texts. Both parsers number nodes this way, so
//! a fact the checker keys by an offset names one node of one file, and a program of one file
//! keeps the offsets of that file.
//! Why not padding each file with blanks up to its base: the text the checker holds would grow
//! with the square of the number of files.
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::ops::Range;

use oxc_allocator::Allocator;
use oxc_ast_visit::VisitMut;
use oxc_parser::{Parser, ParserReturn};
use oxc_span::{SourceType, Span};

/// The name of the only file of a program compiled from one text.
pub const INPUT: &str = "/input.ts";

/// Parses each file of `text` on its own into one program whose spans are offsets in `text`.
pub fn parse<'a>(
    allocator: &'a Allocator,
    text: &'a str,
    files: impl IntoIterator<Item = Range<usize>>,
) -> ParserReturn<'a> {
    let parse_file = |range: Range<usize>| {
        let base = range.start as u32;
        let mut parsed = Parser::new(allocator, &text[range], SourceType::ts()).parse();
        if base != 0 {
            let mut shift = Shift(base);
            shift.visit_program(&mut parsed.program);
            for comment in &mut parsed.program.comments {
                shift.visit_span(&mut comment.span);
                comment.attached_to += base;
            }
        }
        parsed
    };
    let mut files = files.into_iter();
    let mut merged = parse_file(files.next().unwrap_or(0..text.len()));
    for range in files {
        let mut parsed = parse_file(range);
        merged
            .program
            .directives
            .append(&mut parsed.program.directives);
        merged.program.body.append(&mut parsed.program.body);
        merged.program.comments.append(&mut parsed.program.comments);
        merged.diagnostics.append(&mut parsed.diagnostics);
        merged.program.span.end = parsed.program.span.end;
    }
    merged.program.source_text = text;
    merged
}

/// `parse` of a program of one file.
pub fn parse_input<'a>(allocator: &'a Allocator, text: &'a str) -> ParserReturn<'a> {
    parse(allocator, text, std::iter::once(0..text.len()))
}

struct Shift(u32);

impl<'a> VisitMut<'a> for Shift {
    fn visit_span(&mut self, span: &mut Span) {
        *span = Span::new(span.start + self.0, span.end + self.0);
    }
}

thread_local! {
    /// The base of each checked file that does not start its program's offset space, by the
    /// address of its node.
    static BASES: RefCell<HashMap<usize, u32>> = RefCell::new(HashMap::new());
    /// Whether `BASES` has any entry, so a program of one file looks nothing up.
    static BASED: Cell<bool> = const { Cell::new(false) };
}

/// The bases of one checked program's files, known for as long as it is held.
#[derive(Default)]
pub struct Bases(Vec<usize>);

impl Bases {
    pub(crate) fn register<'n>(files: impl IntoIterator<Item = (&'n tsrs_ast::Node, u32)>) -> Self {
        let keys = files
            .into_iter()
            .filter(|(_, base)| *base != 0)
            .map(|(file, base)| {
                let key = std::ptr::from_ref(file) as usize;
                BASES.with_borrow_mut(|bases| bases.insert(key, base));
                BASED.set(true);
                key
            })
            .collect();
        Self(keys)
    }
}

impl Drop for Bases {
    fn drop(&mut self) {
        if self.0.is_empty() {
            return;
        }
        // `try_with`: a program kept in a thread local may be dropped while the thread exits.
        let _ = BASES.try_with(|bases| {
            let mut bases = bases.borrow_mut();
            for key in &self.0 {
                bases.remove(key);
            }
            BASED.set(!bases.is_empty());
        });
    }
}

fn base_of(node: &tsrs_ast::Node) -> u32 {
    if !BASED.get() {
        return 0;
    }
    let mut at = node;
    while let Some(parent) = at.parent() {
        at = parent.get();
    }
    BASES.with_borrow(|bases| {
        bases
            .get(&(std::ptr::from_ref(at) as usize))
            .copied()
            .unwrap_or(0)
    })
}

/// The positions of a checker node in its program's offset space. Every fact keyed by an offset
/// reads them here; a node's own `pos` and `end` are offsets in its file.
pub trait GlobalPosition {
    /// A position of this node's file, such as the end of one of its node lists.
    fn global(&self, local: tsrs_core::TextPos) -> Option<u32>;
    fn global_pos(&self) -> Option<u32>;
    fn global_end(&self) -> Option<u32>;
}

impl GlobalPosition for tsrs_ast::Node {
    #[allow(clippy::disallowed_methods)]
    fn global(&self, local: tsrs_core::TextPos) -> Option<u32> {
        Some(local.source_offset()? + base_of(self))
    }

    fn global_pos(&self) -> Option<u32> {
        self.global(self.pos())
    }

    fn global_end(&self) -> Option<u32> {
        self.global(self.end())
    }
}

/// The first token in the node's own file, in the same coordinate space as a
/// diagnostic attached to that file.
#[allow(clippy::disallowed_methods)]
pub(crate) fn file_start(node: tsrs_core::P<tsrs_ast::Node>) -> Option<u32> {
    let file = tsrs_ast::get_source_file_of_node(node)?;
    Some(tsrs_scanner::skip_trivia(
        file.text(),
        node.pos().source_offset()?,
    ))
}

/// `error`, placed at `node` when it names no construct of its own (`typeudon_hir::placed`).
/// The span starts at the node's first token, which a reprinted text is aligned by.
pub fn at_node(error: anyhow::Error, node: tsrs_core::P<tsrs_ast::Node>) -> anyhow::Error {
    let span = || {
        let start = file_start(node)?;
        Some(typeudon_hir::Origin {
            start: start + base_of(&node),
            end: node.global_end()?,
        })
    };
    match span() {
        Some(origin) => typeudon_hir::placed(error, "construct", origin),
        None => error,
    }
}
