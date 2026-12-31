//! The input policy for definite-assignment assertions.
//!
//! `name!: T` tells the checker that a value of `T` is there before any read. It is admitted only
//! for a field that `definite_assignment::proven_field` accepts; everything else
//! is refused, so the types the later stages rely on stay true. A variable takes no assertion at
//! all: the checker's own flow analysis already accepts every `let` it can prove.
//!
//! Why not a `protected` or public field, or any field of a class that is extended: a subclass or
//! another class can read it (a subclass reaches a private one as `this["name"]`), and the proof
//! looks at one class only.
//!
//! An `@Owner` field is the other admitted form: the importer assigns it before the program runs,
//! and no initializer can name the owner's component.

use crate::LineIndex;
use crate::definite_assignment::{ClassIndexes, proven_field};
use crate::host_import_bindings::{HostImport, HostImportBindings};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::*;
use oxc_ast_visit::Visit;
use oxc_parser::Parser;
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};
use std::collections::HashSet;

pub fn refuse(source: &str) -> anyhow::Result<()> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    // A source that does not parse is the checker's to report.
    if !parsed.diagnostics.is_empty() {
        return Ok(());
    }
    let semantic = HostImport::OWNER
        .present(&parsed.program)
        .then(|| SemanticBuilder::new().build(&parsed.program));
    let scoping = semantic.as_ref().map(|bound| bound.semantic.scoping());
    let owners = scoping.map_or_else(HostImportBindings::default, |_| {
        HostImport::OWNER.symbols(&parsed.program)
    });
    let mut found = Assertions {
        indexes: ClassIndexes::default(),
        scoping,
        owners,
        first: None,
        extended: HashSet::new(),
        proven: Vec::new(),
    };
    found.visit_program(&parsed.program);
    for (class, offset, subject) in std::mem::take(&mut found.proven) {
        if found.extended.contains(class) {
            found.record(offset, subject);
        }
    }
    let Some((offset, subject)) = found.first else {
        return Ok(());
    };
    let (line, column) = LineIndex::new(source)
        .position(source, offset as usize)
        .unwrap_or_default();
    Err(typeudon_hir::Unsupported::reject_at(
        typeudon_hir::Origin {
            start: offset,
            end: offset + 1,
        },
        format!(
            "{subject} at {line}:{column}: TypeUdon cannot prove that it is assigned before every read; give it an initializer or declare it `T | null`"
        ),
    ))
}

/// Refuses a private `!` field of a class that another class of the linked program extends.
/// Why again here: `refuse` reads one file, and the subclass may be written in another.
pub fn refuse_extended(linked: &str) -> anyhow::Result<()> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, linked, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return Ok(());
    }
    let mut found = Extensions::default();
    found.visit_program(&parsed.program);
    let Some((_, field)) = found
        .asserted
        .iter()
        .find(|(class, _)| found.extended.contains(class))
    else {
        return Ok(());
    };
    typeudon_hir::bail_unsupported!(
        "the `!` field `{field}`: TypeUdon cannot prove that it is assigned before every read in a class that is extended; give it an initializer or declare it `T | null`"
    );
}

#[derive(Default)]
struct Extensions<'a> {
    extended: HashSet<&'a str>,
    /// Private, undecorated `!` fields with the name of their class.
    asserted: Vec<(&'a str, &'a str)>,
}

impl<'a> Visit<'a> for Extensions<'a> {
    fn enter_node(&mut self, kind: AstKind<'a>) {
        let AstKind::Class(class) = kind else {
            return;
        };
        if let Some(base) = extended_name(class) {
            self.extended.insert(base);
        }
        let Some(id) = &class.id else {
            return;
        };
        for element in &class.body.body {
            if let ClassElement::PropertyDefinition(field) = element
                && field.definite
                && field.decorators.is_empty()
                && let PropertyKey::StaticIdentifier(name) = &field.key
            {
                self.asserted.push((id.name.as_str(), name.name.as_str()));
            }
        }
    }
}

/// The class the `extends` clause names. The compiler refuses a class held as a value, so the
/// name is the class's own.
fn extended_name<'a>(class: &Class<'a>) -> Option<&'a str> {
    match &class.heritage.as_ref()?.expression {
        Expression::Identifier(base) => Some(base.name.as_str()),
        _ => None,
    }
}

struct Assertions<'a, 's> {
    indexes: ClassIndexes<'a, 'a>,
    scoping: Option<&'s Scoping>,
    owners: HostImportBindings,
    /// The earliest refused assertion: its offset and what it is written on.
    first: Option<(u32, String)>,
    /// The names that the classes of this source extend.
    extended: HashSet<&'a str>,
    /// Fields their own class proves, with its name: refused if that class is extended.
    proven: Vec<(&'a str, u32, String)>,
}

impl<'a> Assertions<'a, '_> {
    fn record(&mut self, offset: u32, subject: String) {
        if self.first.as_ref().is_none_or(|(first, _)| offset < *first) {
            self.first = Some((offset, subject));
        }
    }

    fn class(&mut self, class: &'a Class<'a>) {
        for element in &class.body.body {
            let ClassElement::PropertyDefinition(field) = element else {
                continue;
            };
            let assigned_by_the_importer = field.decorators.iter().any(|decorator| {
                matches!(&decorator.expression, Expression::Identifier(used)
                if self.scoping.is_some_and(|scoping| {
                    self.owners.names(scoping, used)
                }))
            });
            if !field.definite || assigned_by_the_importer {
                continue;
            }
            let name = match &field.key {
                PropertyKey::StaticIdentifier(name) if !field.computed => Some(name.name.as_str()),
                _ => None,
            };
            let proven = name.is_some_and(|name| {
                proven_field(&self.indexes, class, field, None)
                    && !assigned_by_a_derived_constructor(&self.indexes, class, name)
            });
            let offset = field.span().start;
            let subject = name.map_or_else(
                || "a `!` field".to_owned(),
                |name| format!("the `!` field `{name}`"),
            );
            if !proven {
                self.record(offset, subject);
            } else if let Some(id) = &class.id {
                self.proven.push((id.name.as_str(), offset, subject));
            }
        }
    }
}

/// Whether the constructor of a class with a base mentions the field. Why refuse it: `super()` may
/// run an override that reads the field before the constructor body assigns it. Nothing is lost,
/// as the checker accepts such a field without the `!`.
fn assigned_by_a_derived_constructor<'a>(
    indexes: &ClassIndexes<'a, 'a>,
    class: &'a Class<'a>,
    name: &str,
) -> bool {
    class.heritage.is_some()
        && indexes.of(class).elements_naming(name).any(|element| {
            matches!(element, ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor)
        })
}

impl<'a> Visit<'a> for Assertions<'a, '_> {
    fn enter_node(&mut self, kind: AstKind<'a>) {
        match kind {
            AstKind::Class(class) => {
                if let Some(base) = extended_name(class) {
                    self.extended.insert(base);
                }
                self.class(class);
            }
            AstKind::VariableDeclarator(declarator) if declarator.definite => {
                self.record(declarator.span.start, "a `!` variable".to_owned());
            }
            _ => {}
        }
    }
}
