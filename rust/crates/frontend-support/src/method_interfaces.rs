//! A top-level `type I = { m(): void; }` whose members are all method signatures is written as
//! `interface I { m(): void; }`, before the project is linked.
//!
//! The two declare the same type, but the behaviour-handle rules are stated for interfaces: a serialized field, its
//! implementers' exports and the call graph name an `InterfaceDeclaration`. Why rewrite instead of
//! teaching each of those sites the alias: they would all need the same second spelling, and the
//! type checker sees one declaration either way.
//!
//! Why only method signatures: a property signature of function type is no method (it may be
//! assigned a value that is not a class member), and a data record keeps its record layout.
//!
//! Only the head changes: `interface` replaces the keyword, and the `=` and a closing `;` are
//! blanked. Every line keeps its number, and `Rewritten::replaced` maps the longer keyword back.
use oxc_ast::ast::*;
use std::ops::Range;

pub struct Rewritten {
    pub text: String,
    /// The range of each `interface` in `text` and of the `type` it replaced, in order.
    pub replaced: Vec<(Range<u32>, Range<u32>)>,
}

/// Why not keep the alias and teach the handle rules its identity: they would all need the same
/// second spelling. What the rewrite changes is only what an interface does differently, and
/// neither difference is a program the compiler targets: an interface lacks the implicit index
/// signature of an object literal type (`Port extends Record<string, unknown>`), and two
/// declarations of one name merge, which the alias form rejects (so a name declared twice is left
/// as written for the checker to reject).
///
struct Alias {
    /// Where the `type` keyword starts.
    keyword: usize,
    /// The `=` before the body.
    equals: usize,
    /// The `;` that ends the statement, when there is one.
    semicolon: Option<usize>,
}

fn only_methods(literal: &TSTypeLiteral<'_>) -> bool {
    !literal.members.is_empty()
        && literal.members.iter().all(|member| {
            matches!(
                member,
                TSSignature::TSMethodSignature(method)
                    if !method.computed && method.kind == TSMethodSignatureKind::Method
            )
        })
}

/// Whether the alias is one the rewrite turns into an interface. The loader's inventories use it
/// too, so the files they read and link are decided by the declaration the checker will see.
pub fn is_method_alias(alias: &TSTypeAliasDeclaration<'_>) -> bool {
    !alias.declare
        && alias.type_parameters.is_none()
        && matches!(&alias.type_annotation, TSType::TSTypeLiteral(literal) if only_methods(literal))
}

fn aliases(source: &str) -> Vec<Alias> {
    crate::shared_parse::with(source, |syntax| {
        let Some(syntax) = syntax else {
            return Vec::new();
        };
        // Why not a script: its top-level names are shared with every other script of the project,
        // where two aliases of one name are a duplicate the alias form reports and interfaces would
        // merge, and this pass sees one file.
        if !syntax
            .program
            .body
            .iter()
            .any(|statement| statement.is_module_declaration())
        {
            return Vec::new();
        }
        let mut found = Vec::new();
        let mut declared: Vec<String> = Vec::new();
        for statement in &syntax.program.body {
            let declaration = match statement {
                Statement::ExportDeclaration(export) => Some(&export.declaration),
                _ => None,
            };
            match (statement, declaration) {
                (Statement::TSTypeAliasDeclaration(alias), _)
                | (_, Some(Declaration::TSTypeAliasDeclaration(alias))) => {
                    declared.push(alias.id.name.to_string());
                }
                (Statement::TSInterfaceDeclaration(interface), _)
                | (_, Some(Declaration::TSInterfaceDeclaration(interface))) => {
                    declared.push(interface.id.name.to_string());
                }
                // A class and an enum also take the name in the type space, where an interface would
                // merge with a class and the alias would be refused.
                (Statement::ClassDeclaration(class), _)
                | (_, Some(Declaration::ClassDeclaration(class))) => {
                    declared.extend(class.id.iter().map(|id| id.name.to_string()));
                }
                (Statement::TSEnumDeclaration(declaration), _)
                | (_, Some(Declaration::TSEnumDeclaration(declaration))) => {
                    declared.push(declaration.id.name.to_string());
                }
                _ => {}
            }
        }
        for statement in &syntax.program.body {
            let alias = match statement {
                Statement::TSTypeAliasDeclaration(alias) => alias,
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::TSTypeAliasDeclaration(alias) => alias,
                    _ => continue,
                },
                _ => continue,
            };
            let TSType::TSTypeLiteral(literal) = &alias.type_annotation else {
                continue;
            };
            if !is_method_alias(alias)
                || declared
                    .iter()
                    .filter(|name| **name == alias.id.name.as_str())
                    .count()
                    > 1
            {
                continue;
            }
            // Only trivia lies before the `=` after the name, and before the `;` after the body.
            let equals = tsrs_scanner::skip_trivia(source, alias.id.span.end);
            let semicolon = tsrs_scanner::skip_trivia(source, literal.span.end);
            found.push(Alias {
                keyword: alias.span.start as usize,
                equals: equals as usize,
                semicolon: (semicolon < alias.span.end).then_some(semicolon as usize),
            });
        }
        found
    })
}

/// The text with each such alias rewritten, or `None` where nothing changes.
pub fn normalize(source: &str) -> Option<Rewritten> {
    // The keyword may be followed by any trivia, so only the word itself is looked for.
    if !source.contains("type") {
        return None;
    }
    let found = aliases(source);
    if found.is_empty() {
        return None;
    }
    let mut text = String::with_capacity(source.len() + found.len() * "interface".len());
    let mut replaced = Vec::with_capacity(found.len());
    let mut copied = 0;
    for alias in found {
        text.push_str(&source[copied..alias.keyword]);
        let start = text.len() as u32;
        text.push_str("interface");
        let written = alias.keyword as u32;
        replaced.push((
            start..text.len() as u32,
            written..written + "type".len() as u32,
        ));
        copied = alias.keyword + "type".len();
        for blank in [Some(alias.equals), alias.semicolon].into_iter().flatten() {
            text.push_str(&source[copied..blank]);
            text.push(' ');
            copied = blank + 1;
        }
    }
    text.push_str(&source[copied..]);
    Some(Rewritten { text, replaced })
}
