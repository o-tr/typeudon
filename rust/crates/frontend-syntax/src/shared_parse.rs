//! One parse (and one binding pass) of a source text, shared by the stages that only read it.
//!
//! Most stages of the pipeline return `None` for most programs, so the next stage reads the same
//! text; each of them used to parse and bind it again. Why one entry and not a map: the pipeline
//! is a chain, so the only text worth keeping is the one the previous stage read.
//! Why not hand the tree down as an argument: a stage that rewrites produces new text, and which
//! stage that is depends on the program, so a caller could not name the tree to pass on.
use oxc_allocator::Allocator;
use oxc_ast::ast::Program;
use oxc_parser::Parser;
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_span::SourceType;
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

struct Owner {
    source: String,
    allocator: Allocator,
}

/// A syntax or binding diagnostic of the text, formatted for an author and with the span of its
/// certain offending site.
#[derive(Clone)]
pub struct Diagnostic {
    pub span: Option<(u32, u32)>,
    pub message: String,
}

/// The tree of a text. A text with syntax errors has the tree the parser recovered.
pub struct Syntax<'a> {
    pub program: Program<'a>,
    valid: bool,
    parse_error: Option<Diagnostic>,
    scoping: OnceCell<(Scoping, Option<Diagnostic>)>,
}

impl Syntax<'_> {
    /// Whether parsing completed without diagnostics. A recovered tree can still be inspected
    /// for module routing, but only the owning stage may report its syntax errors.
    pub fn is_valid(&self) -> bool {
        self.valid
    }

    fn bound(&self) -> &(Scoping, Option<Diagnostic>) {
        self.scoping.get_or_init(|| {
            let semantic = SemanticBuilder::new().build(&self.program);
            let error = (!semantic.diagnostics.is_empty()).then(|| Diagnostic {
                span: semantic.diagnostics.first().and_then(|diagnostic| {
                    crate::location::offending_span(
                        diagnostic
                            .labels
                            .iter()
                            .map(|label| (label.primary(), label.offset(), label.len())),
                    )
                }),
                message: format!(
                    "Oxc semantic: {}",
                    crate::location::diagnostic_messages(semantic.diagnostics.iter())
                ),
            });
            (semantic.semantic.into_scoping(), error)
        })
    }

    /// The scopes and symbols of the program, bound on first use; `None` when binding reported
    /// a diagnostic.
    pub fn scoping(&self) -> Option<&Scoping> {
        let (scoping, error) = self.bound();
        error.is_none().then_some(scoping)
    }

    /// The scopes and symbols whatever binding reported.
    pub fn scoping_recovered(&self) -> &Scoping {
        &self.bound().0
    }
}

self_cell::self_cell! {
    struct Parsed {
        owner: Owner,
        #[not_covariant]
        dependent: Syntax,
    }
}

thread_local! {
    static LAST: RefCell<Option<Rc<Parsed>>> = const { RefCell::new(None) };
}

/// Releases the tree kept for the next read when its frontend attempt ends.
/// An active reader has its own `Rc`, so releasing the cache does not end that read.
pub fn release() {
    // The attempt's guard can also run while its thread is unwinding.
    let held = LAST.try_with(|last| last.borrow_mut().take());
    drop(held);
}

/// Reads an already parsed, syntactically valid source without populating the cache on a miss.
/// A stage that may need its own mutable tree can use this to avoid a redundant parse only when
/// it knows that it has nothing to rewrite.
pub fn with_cached<R>(source: &str, read: impl FnOnce(&Syntax<'_>) -> R) -> Option<R> {
    let parsed = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|parsed| parsed.borrow_owner().source == source)
            .cloned()
    })?;
    parsed.with_dependent(|_, syntax| syntax.valid.then(|| read(syntax)))
}

/// Runs `read` on the tree of `source`, or on `None` when it has syntax errors.
pub fn with<R>(source: &str, read: impl FnOnce(Option<&Syntax<'_>>) -> R) -> R {
    with_recovered(source, |syntax| read(syntax.valid.then_some(syntax)))
}

/// Runs `read` on the tree of `source` as the parser recovered it from syntax errors.
pub fn with_recovered<R>(source: &str, read: impl FnOnce(&Syntax<'_>) -> R) -> R {
    let parsed = LAST.with(|last| {
        let mut last = last.borrow_mut();
        if let Some(hit) = last.as_ref()
            && hit.borrow_owner().source == source
        {
            return Rc::clone(hit);
        }
        let fresh = parse(source);
        *last = Some(Rc::clone(&fresh));
        fresh
    });
    parsed.with_dependent(|_, tree| read(tree))
}

fn parse(source: &str) -> Rc<Parsed> {
    Rc::new(Parsed::new(
        Owner {
            source: source.to_owned(),
            allocator: Allocator::default(),
        },
        |owner| {
            let parsed = Parser::new(&owner.allocator, &owner.source, SourceType::ts()).parse();
            let parse_error = (!parsed.diagnostics.is_empty()).then(|| Diagnostic {
                span: parsed.diagnostics.errors().next().and_then(|diagnostic| {
                    crate::location::offending_span(
                        diagnostic
                            .labels
                            .iter()
                            .map(|label| (label.primary(), label.offset(), label.len())),
                    )
                }),
                message: format!(
                    "syntax error: {}",
                    crate::location::diagnostic_messages(parsed.diagnostics.iter())
                ),
            });
            Syntax {
                valid: parsed.diagnostics.is_empty(),
                program: parsed.program,
                parse_error,
                scoping: OnceCell::new(),
            }
        },
    ))
}

/// The syntax or binding diagnostic of `source`, if it has one. Parses and binds the text once
/// and keeps the tree for the stages that read it next.
pub fn validate(source: &str) -> Option<Diagnostic> {
    with_recovered(source, |syntax| {
        if let Some(error) = &syntax.parse_error {
            return Some(error.clone());
        }
        syntax.bound().1.clone()
    })
}

/// Inspect a recovered tree and retain a newly parsed tree only when the result
/// indicates that the next stage will read exactly this text. Keep the previous
/// cache entry if the caller took another route or refused the input.
pub fn with_recovered_for_reuse<R>(
    source: &str,
    read: impl FnOnce(&Syntax<'_>) -> R,
    reuse: impl FnOnce(&R) -> bool,
) -> R {
    if let Some(hit) = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|parsed| parsed.borrow_owner().source == source)
            .cloned()
    }) {
        return hit.with_dependent(|_, tree| read(tree));
    }
    let fresh = parse(source);
    let result = fresh.with_dependent(|_, tree| read(tree));
    if reuse(&result) {
        LAST.with(|last| *last.borrow_mut() = Some(fresh));
    }
    result
}
