//! A `const` that a class type annotates and an object literal initializes
//! (`const p: Point = { x: 1, y: 2 }`), written by the syntax phase as
//! `const p = { x: 1, y: 2 } satisfies Point`.
//!
//! The value is the plain object the literal makes, not an instance of the class: it has no
//! prototype of the class, `instanceof` is false for it, and its keys are in the order the literal
//! writes them. Holding it as the annotation's type would make it an instance. With `satisfies`
//! the literal keeps the class as its contextual type (a member typed by a literal union or a
//! function type with an unannotated parameter) and the constant keeps the literal's own record
//! type. A use that needs an instance of the class (an argument or element of the class type) is
//! then refused where the record does not fit. The caller diagnoses the text as written first,
//! which is where the annotation checks the literal and what it forbids (a `readonly` write).
//!
//! Why the edit shifts offsets, unlike the other rules of the phase: dropping the annotation alone
//! would take the contextual type away. The caller counts the text as rewritten, as it does for
//! any stage that reprints.
//!
//! Why only a `const`: a `let` could later hold an instance of the class, which the record type
//! would not describe. An intersection with the class (`P & Extra`), and a name that aliases
//! the class or such an intersection (`type Q = P & {}`), stands for it. A class of
//! declarations only (`class Row { value!: number }`) is left as written: the check layer already
//! holds it as a record, which the annotation names. Why only a class declared in the source with
//! no type arguments: a name that is also an interface or a generic class could give the literal
//! a type the rule does not keep.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SymbolFlags, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{HashMap, HashSet};

/// Drops the annotation of each such declaration and writes `satisfies` after its literal, and
/// returns whether any was found. The caller holds the text to TypeScript as written first, which
/// is where the annotation is checked, and counts the text as rewritten: these edits shift the
/// offsets after them.
pub fn collect(syntax: &Syntax<'_>, edits: &mut Edits) -> bool {
    let Some(scoping) = syntax.scoping() else {
        return false;
    };
    let mut aliases = Aliases {
        scoping,
        found: HashMap::new(),
        data: HashSet::new(),
    };
    aliases.visit_program(&syntax.program);
    let mut finder = Finder {
        scoping,
        aliases: aliases.found,
        data: aliases.data,
        found: Vec::new(),
    };
    finder.visit_program(&syntax.program);
    let source = syntax.program.source_text;
    for found in &finder.found {
        let class = &source[found.class.start as usize..found.class.end as usize];
        edits.rewrite(
            found.annotation.start as usize..found.annotation.end as usize,
            String::new(),
        );
        edits.rewrite(
            found.initializer as usize..found.initializer as usize,
            // An intersection is put in parentheses, which a name needs not.
            if class
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
            {
                format!(" satisfies {class}")
            } else {
                format!(" satisfies ({class})")
            },
        );
    }
    !finder.found.is_empty()
}

struct Found {
    /// The `: Point` of the declarator.
    annotation: Span,
    /// The type in it, which holds the class.
    class: Span,
    /// Where the literal, in any parentheses written around it, ends.
    initializer: u32,
}

struct Finder<'s> {
    scoping: &'s Scoping,
    /// The aliases without type parameters, with the names their type is made of.
    aliases: HashMap<SymbolId, Vec<SymbolId>>,
    data: HashSet<SymbolId>,
    found: Vec<Found>,
}

/// The names an intersection of names is made of (`P`, `P & Extra`, `(P & {})`), through
/// parentheses, with a type literal standing for no name; `None` for any other type, or a name
/// with type arguments. Why only intersections: a value of an intersection is of every member,
/// so one that is a class is checked against it, while a union or a generic type could be
/// another type than the class.
fn constituents(scoping: &Scoping, ty: &TSType<'_>, names: &mut Vec<SymbolId>) -> Option<()> {
    match ty {
        TSType::TSTypeReference(reference) => {
            if reference.type_arguments.is_some() {
                return None;
            }
            let TSTypeName::IdentifierReference(name) = &reference.type_name else {
                return None;
            };
            names.push(
                scoping
                    .get_reference(name.reference_id.get()?)
                    .symbol_id()?,
            );
            Some(())
        }
        TSType::TSIntersectionType(intersection) => intersection
            .types
            .iter()
            .try_for_each(|member| constituents(scoping, member, names)),
        TSType::TSParenthesizedType(inner) => constituents(scoping, &inner.type_annotation, names),
        TSType::TSTypeLiteral(_) => Some(()),
        _ => None,
    }
}

/// The aliases of the program without type parameters, with the names their type is made of.
struct Aliases<'s> {
    scoping: &'s Scoping,
    found: HashMap<SymbolId, Vec<SymbolId>>,
    /// The classes of declarations only, which the check layer already holds as records.
    data: HashSet<SymbolId>,
}

/// A class of field declarations only, each typed, required and without an initializer, with no
/// heritage or type parameters: the check layer's `records::is_data_class`. Such a class describes
/// the record a literal is, so an annotation of it is already the record's type.
fn is_data_class(class: &Class<'_>) -> bool {
    class.type_parameters.is_none()
        && class.heritage.is_none()
        && class.implements.is_empty()
        && !class.r#abstract
        && !class.declare
        && class.decorators.is_empty()
        && !class.body.body.is_empty()
        && class.body.body.iter().all(|member| {
            matches!(member, ClassElement::PropertyDefinition(field)
                if field.value.is_none()
                    && field.type_annotation.is_some()
                    && !field.optional
                    && !field.r#static
                    && !field.computed
                    && !field.declare
                    && field.decorators.is_empty()
                    && matches!(field.key, PropertyKey::StaticIdentifier(_))
                    && field.accessibility.is_none_or(|access| access == TSAccessibility::Public))
        })
}

impl<'a> Visit<'a> for Aliases<'_> {
    fn visit_ts_type_alias_declaration(&mut self, alias: &TSTypeAliasDeclaration<'a>) {
        let mut names = Vec::new();
        if alias.type_parameters.is_none()
            && let Some(symbol) = alias.id.symbol_id.get()
            && constituents(self.scoping, &alias.type_annotation, &mut names).is_some()
        {
            self.found.insert(symbol, names);
        }
        walk::walk_ts_type_alias_declaration(self, alias);
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        if is_data_class(class)
            && let Some(symbol) = class.id.as_ref().and_then(|id| id.symbol_id.get())
        {
            self.data.insert(symbol);
        }
        walk::walk_class(self, class);
    }
}

impl Finder<'_> {
    /// The span of the annotation's type, when it is a class declared in the source, an
    /// intersection with one, or an alias of either, through any number of aliases.
    fn class_in(&self, annotation: &TSTypeAnnotation<'_>) -> Option<Span> {
        let mut names = Vec::new();
        constituents(self.scoping, &annotation.type_annotation, &mut names)?;
        let mut seen = Vec::new();
        names
            .iter()
            .any(|name| self.holds_class(*name, &mut seen))
            .then(|| annotation.type_annotation.span())
    }

    /// Whether the name is a class of the source with no record layout, or an alias that holds
    /// one; the walk ends at a name seen before.
    fn holds_class(&self, symbol: SymbolId, seen: &mut Vec<SymbolId>) -> bool {
        if seen.contains(&symbol) {
            return false;
        }
        seen.push(symbol);
        if let Some(names) = self.aliases.get(&symbol) {
            return names.iter().any(|name| self.holds_class(*name, seen));
        }
        let flags = self.scoping.symbol_flags(symbol);
        flags.contains(SymbolFlags::Class)
            && !flags.intersects(SymbolFlags::Interface | SymbolFlags::TypeAlias)
            && !self.data.contains(&symbol)
    }
}

impl<'a> Visit<'a> for Finder<'_> {
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if declaration.kind == VariableDeclarationKind::Const && !declaration.declare {
            for declarator in &declaration.declarations {
                if let BindingPattern::BindingIdentifier(_) = &declarator.id
                    && let Some(annotation) = &declarator.type_annotation
                    && let Some(class) = self.class_in(annotation)
                    && let Some(initializer) = &declarator.init
                    && let Expression::ObjectExpression(_) = initializer.without_parentheses()
                {
                    self.found.push(Found {
                        annotation: annotation.span(),
                        class,
                        initializer: initializer.span().end,
                    });
                }
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }
}
