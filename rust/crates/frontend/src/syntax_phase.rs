//! The syntax phase: the rules that need nothing from the checker and keep every offset, run on
//! one parse of the text before any other stage reads it.
//!
//! Why one phase and not a place in the stage list for each rule: a rule that blanks bytes
//! commutes with every other rule of the phase, so what they read is the parse of the text the
//! linker wrote and what they leave is one text; each stage after the phase sees the forms the
//! rules produce, and none of them has to know which stage produced them. A rule that reprints or
//! shifts offsets does not belong here, since the offsets of the others would no longer index
//! the text it reads. `loop_targets` shifts offsets that way and counts the text as rewritten. `class_literals` is the other exception: it drops an annotation for `satisfies`,
//! which keeps the class as the literal's context, and reports that it did, so the caller counts the
//! text as rewritten; its edits are positions of the text the phase read, like the others.
//! `computed_binding_keys` adds declarations, so it runs after the phase's edits are applied, on a
//! parse of its own, and its output counts as rewritten too. The ordinary argument snapshot
//! rewrite then inserts entry bindings with the same original-source checking obligation.
use crate::{
    bare_parentheses, class_literals, computed_binding_keys, const_arrays, literal_keys,
    loop_targets, settled_chains, shared_parse,
};
use typeudon_frontend_registration::syntax_edits::Edits;

/// What the phase did to a text.
pub struct Applied {
    /// The text after every rule, or `None` when none of them changes it.
    text: Option<String>,
    /// Whether an annotation was dropped (and `satisfies` written), a key expression replaced by
    /// its name or a loop target given a constant, which hides what TypeScript says of the text as written (a write to a `readonly`
    /// member) and shifts the offsets after it: the caller holds the text
    /// before the phase to TypeScript's rules first and counts the text as rewritten. Why the
    /// caller and not the rule: the check needs the checker, which the phase does not have.
    pub hides_errors: bool,
}

impl Applied {
    pub fn text(&self) -> Option<&str> {
        self.text.as_deref()
    }
}

pub fn apply(source: &str) -> Applied {
    // Why first and over its own text: the other rules read the brackets of `a?.["b"]` as
    // those of `a["b"]` once its `?.` is gone.
    let settled = settled_chains::rewrite(source);
    let mut applied = same_offsets(settled.as_deref().unwrap_or(source));
    if applied.text.is_none() {
        applied.text = settled;
    }
    // Flattened last, over the text the rules above leave: it moves every offset after it.
    if let Some(flattened) =
        computed_binding_keys::rewrite(applied.text.as_deref().unwrap_or(source))
    {
        applied = Applied {
            text: Some(flattened),
            hides_errors: true,
        };
    }
    // This rewrite adds immutable entry bindings; the original source must be checked.
    if let Some(snapshots) = typeudon_frontend_rewrites::argument_snapshots::rewrite(
        applied.text.as_deref().unwrap_or(source),
    ) {
        applied = Applied {
            text: Some(snapshots),
            hides_errors: true,
        };
    }
    applied
}

fn same_offsets(source: &str) -> Applied {
    // Every rule reads a quote, a parenthesis, a class or a `const`; a text without them has
    // nothing to parse for.
    if !source.contains(['(', '"', '\'', '`'])
        && !source.contains("class")
        && !source.contains("const")
    {
        return Applied {
            text: None,
            hides_errors: false,
        };
    }
    shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return Applied {
                text: None,
                hides_errors: false,
            };
        };
        let mut edits = Edits::default();
        literal_keys::collect_unquoted(syntax, &mut edits);
        literal_keys::collect_called(syntax, &mut edits);
        bare_parentheses::collect(syntax, &mut edits);
        let annotation_dropped = class_literals::collect(syntax, &mut edits);
        let asserted = const_arrays::collect(syntax, &mut edits);
        let targets = loop_targets::collect(syntax, &mut edits);
        Applied {
            text: edits.apply(source),
            hides_errors: annotation_dropped || asserted || targets,
        }
    })
}
