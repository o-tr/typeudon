//! What an interface or a class stands on: the class a class extends and the classes above and
//! below it, and the types above an interface or class type. The only reader of heritage clauses
//! and of the checker's base types: a list of what is above or below one is built here.
//!
//! Why the checker's symbol and not the spelling of the clause: parentheses, a type assertion, an
//! import alias or a qualified name leave the class the clause names at run time the same.
//! Whether the pair is lowered is `hierarchy::class_table_admission`'s question.

use crate::check::SourceOffset;
use crate::files::GlobalPosition as _;
use crate::wrappers;
use std::collections::HashSet;
use tsrs_ast::{Kind, Symbol, SymbolFlags};
use tsrs_checker::{Checker, ObjectFlags, Type};
use tsrs_core::P;
use typeudon_hir::HashMap;

use super::element_types::canonical_symbol;

/// What the `extends` clause of a class names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Extends {
    /// There is no `extends` clause, or the node is no class.
    Nothing,
    /// The class declaration it names.
    Class(P<Node>),
    /// Something that no class declaration of a checked file spells, such as a library value or
    /// the result of a call: the symbol the checker gives, where it gives one.
    Other(Option<P<Symbol>>),
}

pub type Node = tsrs_ast::Node;

/// The declaration owner of a member: a constructor parameter property declares a
/// field of the class, not of the constructor. Ordinary parameters are not members.
pub fn member_declaring_owner(declaration: P<Node>) -> Option<P<Node>> {
    let parent = declaration.parent()?;
    if declaration.kind() != Kind::Parameter {
        return Some(parent);
    }
    let class = parent
        .parent()
        .filter(|owner| owner.kind() == Kind::ClassDeclaration)?;
    (parent.kind() == Kind::Constructor
        && tsrs_ast::is_parameter_property_declaration(declaration, parent))
    .then_some(class)
}

/// The shape supplies the instance only for members declared by that receiver.
/// A member inherited from an ordinary base retains the base declaration's identity.
pub fn member_identity(
    receiver: P<Node>,
    shape: crate::hir::ShapeId,
    declaration: P<Node>,
    authored: u32,
) -> u32 {
    if member_declaring_owner(declaration) == Some(receiver) {
        super::shape_member(shape, authored)
    } else {
        authored
    }
}

/// The `extends` clause's entry of a class declaration or expression.
pub fn extends_clause(class: P<Node>) -> Option<P<Node>> {
    tsrs_ast::is_class_like(class)
        .then(|| {
            tsrs_ast::get_extends_heritage_clause_elements(class)
                .first()
                .copied()
        })
        .flatten()
}

/// The expression after `extends`, under the wrappers that have no run-time effect.
pub fn extends_expression(class: P<Node>) -> Option<P<Node>> {
    extends_clause(class)?
        .expression()
        .map(|node| wrappers::skip_outer_expressions(node, wrappers::ANY))
}

pub fn extends(checker: &mut Checker, class: P<Node>) -> Extends {
    if extends_clause(class).is_none() {
        return Extends::Nothing;
    }
    let symbol = extends_expression(class)
        .and_then(|base| checker.get_symbol_at_location_exported(base))
        .map(|symbol| {
            if symbol.flags().contains(SymbolFlags::Alias) {
                checker.get_aliased_symbol(symbol)
            } else {
                symbol
            }
        });
    symbol
        .and_then(declared_class)
        .map_or(Extends::Other(symbol), Extends::Class)
}

/// The class a symbol declares, also when an interface or a namespace is merged into it.
pub(super) fn declared_class(symbol: P<tsrs_ast::Symbol>) -> Option<P<Node>> {
    symbol
        .declarations()
        .iter()
        .copied()
        .find(|declaration| declaration.kind() == Kind::ClassDeclaration)
}

/// The class each class among `nodes` extends, both by where their names start.
pub(super) fn class_bases(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
) -> HashMap<SourceOffset, SourceOffset> {
    let start = |class: P<Node>| {
        let start = class.name()?.global_pos()?;
        Some(SourceOffset(tsrs_scanner::skip_trivia(source, start)))
    };
    let classes: HashSet<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::ClassDeclaration)
        .collect();
    classes
        .iter()
        .filter_map(|&class| {
            // Why not a base outside `nodes`: its position is in another file's offsets.
            let base = base_class(checker, class).filter(|base| classes.contains(base))?;
            Some((start(class)?, start(base)?))
        })
        .collect()
}

/// The class `class` extends.
pub fn base_class(checker: &mut Checker, class: P<Node>) -> Option<P<Node>> {
    match extends(checker, class) {
        Extends::Class(base) => Some(base),
        Extends::Nothing | Extends::Other(_) => None,
    }
}

/// `class` and the classes it extends, nearest first, up to a clause that names no class:
/// `extends` of the last one says why the chain ends.
pub fn chain(checker: &mut Checker, class: P<Node>) -> Vec<P<Node>> {
    let mut chain = vec![class];
    let mut current = class;
    while let Some(base) = base_class(checker, current) {
        if chain.contains(&base) {
            break;
        }
        chain.push(base);
        current = base;
    }
    chain
}

/// Whether `class` is `base` or extends it, directly or through others.
pub fn is_or_extends(checker: &mut Checker, class: P<Node>, base: P<Node>) -> bool {
    chain(checker, class).contains(&base)
}

/// Whether `class` takes the members of `base` over: it extends it, directly or through others.
pub(super) fn takes_members_of(checker: &mut Checker, class: P<Node>, base: P<Node>) -> bool {
    class != base && is_or_extends(checker, class, base)
}

/// Whether an instance of `class` may be one of `base`: what `class` or a class above it names in
/// an `extends` clause that is no class, or in another heritage clause, can be `base`.
pub fn may_be_a(checker: &mut Checker, class: P<Node>, base: P<Node>) -> bool {
    let chain = chain(checker, class);
    chain.contains(&base)
        || chain.iter().any(|&class| {
            clause_entries(class)
                .iter()
                .any(|(token, _)| *token == Kind::ImplementsKeyword)
        })
        || chain
            .last()
            .is_some_and(|&last| matches!(extends(checker, last), Extends::Other(_)))
}

/// The classes among `nodes` that extend `class`, directly or through others.
pub fn below(checker: &mut Checker, nodes: &[P<Node>], class: P<Node>) -> HashSet<P<Node>> {
    descendants(checker, nodes, class).collect()
}

fn descendants<'a>(
    checker: &'a mut Checker,
    nodes: &'a [P<Node>],
    class: P<Node>,
) -> impl Iterator<Item = P<Node>> + 'a {
    nodes.iter().copied().filter(move |&node| {
        node != class
            && node.kind() == Kind::ClassDeclaration
            && is_or_extends(checker, node, class)
    })
}

/// `class` and every class declaration below it.
pub fn with_descendants(
    checker: &mut Checker,
    nodes: &[P<Node>],
    class: P<Node>,
) -> typeudon_hir::HashSet<P<Node>> {
    std::iter::once(class)
        .chain(descendants(checker, nodes, class))
        .collect()
}

/// A heritage clause that names no checked class can still name a class of this program.
fn unresolved_project_base(nodes: &[P<Node>], symbol: Option<P<Symbol>>) -> bool {
    symbol.is_none_or(|symbol| {
        let declarations = symbol.declarations();
        declarations.is_empty()
            || declarations
                .iter()
                .any(|declaration| nodes.contains(declaration))
    })
}

/// Whether this exact instance class can inherit a member of one of `family`.
/// An unresolved project heritage clause cannot exclude it; a library base alone can.
pub(super) fn may_belong_to_family(
    checker: &mut Checker,
    nodes: &[P<Node>],
    class: P<Node>,
    family: &typeudon_hir::HashSet<P<Node>>,
) -> bool {
    if family.contains(&class) {
        return true;
    }
    let chain = chain(checker, class);
    chain.iter().any(|class| family.contains(class))
        || chain.last().is_some_and(|&class| {
            matches!(extends(checker, class), Extends::Other(symbol) if unresolved_project_base(nodes, symbol))
        })
}

/// Every class that a class declaration among `nodes` extends. `None` where one of the clauses
/// may name a class of the program that is not written there.
pub fn extended_classes(checker: &mut Checker, nodes: &[P<Node>]) -> Option<Vec<P<Node>>> {
    let mut bases = Vec::new();
    for &node in nodes
        .iter()
        .filter(|node| node.kind() == Kind::ClassDeclaration)
    {
        match extends(checker, node) {
            Extends::Nothing => {}
            Extends::Class(base) => bases.push(base),
            // A constructor held in a variable of the project can be a class under another name.
            // One that only a library declares (`Error`) is no class of the project.
            Extends::Other(symbol) => {
                if unresolved_project_base(nodes, symbol) {
                    return None;
                }
            }
        }
    }
    Some(bases)
}

/// `class` and the classes above it in `pairs` of (subclass, base), nearest first.
pub fn above_in(pairs: &[(P<Node>, P<Node>)], class: P<Node>) -> Vec<P<Node>> {
    let mut above = vec![class];
    while above.len() <= pairs.len()
        && let Some((_, next)) = pairs.iter().find(|(sub, _)| Some(sub) == above.last())
    {
        above.push(*next);
    }
    above
}

/// The classes below `class` in `pairs` of (subclass, base).
pub fn below_in(pairs: &[(P<Node>, P<Node>)], class: P<Node>) -> Vec<P<Node>> {
    let mut found: Vec<P<Node>> = Vec::new();
    let mut frontier = vec![class];
    while let Some(base) = frontier.pop() {
        for (sub, _) in pairs.iter().filter(|(_, next)| *next == base) {
            if !found.contains(sub) {
                found.push(*sub);
                frontier.push(*sub);
            }
        }
    }
    found
}

/// What the heritage clauses of a class or interface name, in order, each with the keyword that
/// begins its clause.
pub fn clause_entries(owner: P<Node>) -> Vec<(Kind, P<Node>)> {
    let clauses = match owner.kind() {
        Kind::ClassDeclaration | Kind::ClassExpression => owner
            .class_like_data()
            .and_then(|class| class.heritage_clauses()),
        Kind::InterfaceDeclaration => owner.as_interface_declaration().heritage_clauses(),
        _ => None,
    };
    clauses
        .into_iter()
        .flat_map(|clauses| clauses.nodes().to_vec())
        .flat_map(|clause| {
            let clause = clause.as_heritage_clause();
            let token = clause.token();
            clause
                .types()
                .nodes()
                .iter()
                .map(move |entry| (token, *entry))
        })
        .collect()
}

/// The expression a heritage entry names its base by.
pub fn entry_name(entry: P<Node>) -> P<Node> {
    match entry.kind() {
        Kind::TypeReference => entry.as_type_reference_node().type_name(),
        _ => entry.as_expression_with_type_arguments().expression(),
    }
}

/// The types `ty` stands on directly. A reference with type arguments answers with the bases of
/// its generic declaration, written in that declaration's type parameters.
pub(super) fn base_types(checker: &mut Checker, ty: P<Type>) -> &'static [P<Type>] {
    checker.get_base_types_exported(declared(ty))
}

/// The generic declaration's type for a reference to it, and `ty` itself otherwise.
fn declared(ty: P<Type>) -> P<Type> {
    if ty.object_flags().intersects(ObjectFlags::Reference) {
        ty.target().unwrap_or(ty)
    } else {
        ty
    }
}

/// `ty` and every type it stands on, at any depth, each after its own bases. An intersection
/// stands for its members.
pub fn with_bases(checker: &mut Checker, ty: P<Type>) -> Vec<P<Type>> {
    fn visit(
        checker: &mut Checker,
        ty: P<Type>,
        seen: &mut HashSet<P<Type>>,
        out: &mut Vec<P<Type>>,
    ) {
        if ty.is_intersection() {
            for &member in ty.types() {
                visit(checker, member, seen, out);
            }
        } else if seen.insert(declared(ty)) {
            for &base in base_types(checker, ty) {
                visit(checker, base, seen, out);
            }
            out.push(ty);
        }
    }
    let mut found = Vec::new();
    visit(checker, ty, &mut HashSet::new(), &mut found);
    found
}

/// The declarations of every type that the class or interface `declaration` stands on, at any
/// depth, each after those of its own bases.
pub(super) fn declarations_above(checker: &mut Checker, declaration: P<Node>) -> Vec<P<Node>> {
    let Some(symbol) = declaration
        .name()
        .and_then(|name| checker.get_symbol_at_location_exported(name))
    else {
        return Vec::new();
    };
    let declared = checker.get_declared_type_of_symbol_exported(symbol);
    let mut found = Vec::new();
    for ty in with_bases(checker, declared) {
        if let Some(symbol) = ty.symbol() {
            found.extend(
                symbol
                    .declarations()
                    .iter()
                    .copied()
                    .filter(|&above| above != declaration),
            );
        }
    }
    found
}

pub(super) fn heritage_declarations(checker: &mut Checker, owner: P<Node>) -> Vec<P<Node>> {
    declarations_in_heritage(checker, owner, None)
}

/// `heritage_declarations`, of the clauses that begin with `only` where it is given.
pub(super) fn declarations_in_heritage(
    checker: &mut Checker,
    owner: P<Node>,
    only: Option<Kind>,
) -> Vec<P<Node>> {
    let mut found = Vec::new();
    for (token, base) in clause_entries(owner) {
        if only.is_none_or(|only| token == only) {
            let expression = wrappers::skip_outer_expressions(entry_name(base), wrappers::ANY);
            if expression.kind() != Kind::Identifier {
                continue;
            }
            let mut pending = vec![expression];
            let mut seen: Vec<P<Node>> = Vec::new();
            while let Some(name) = pending.pop() {
                let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
                    continue;
                };
                for &declaration in canonical_symbol(checker, symbol).declarations() {
                    if declaration.kind() != Kind::TypeAliasDeclaration {
                        found.push(declaration);
                        continue;
                    }
                    if seen.contains(&declaration) {
                        continue;
                    }
                    seen.push(declaration);
                    let mut parts: Vec<P<Node>> = declaration
                        .as_type_alias_declaration()
                        .type_()
                        .into_iter()
                        .collect();
                    while let Some(ty) = parts.pop() {
                        match ty.kind() {
                            Kind::ParenthesizedType => {
                                parts.push(ty.as_parenthesized_type_node().type_());
                            }
                            Kind::IntersectionType => {
                                parts.extend(ty.as_intersection_type_node().types().nodes());
                            }
                            Kind::TypeLiteral => found.push(ty),
                            Kind::TypeReference
                                if ty.as_type_reference_node().type_name().kind()
                                    == Kind::Identifier =>
                            {
                                pending.push(ty.as_type_reference_node().type_name());
                            }
                            _ => found.push(declaration),
                        }
                    }
                }
            }
        }
    }
    found
}

/// The classes that have a heritage clause, and every declaration that one of them names there.
pub(super) fn in_heritage(checker: &mut Checker, nodes: &[P<Node>]) -> Vec<P<Node>> {
    let mut related = Vec::new();
    for &node in nodes {
        if !tsrs_ast::is_class_like(node) {
            continue;
        }
        let Some(clauses) = node
            .class_like_data()
            .and_then(|class| class.heritage_clauses())
        else {
            continue;
        };
        related.push(node);
        let mut names = Vec::new();
        for clause in clauses.nodes() {
            crate::check::collect_nodes(*clause, &mut names);
        }
        for name in names.iter().filter(|name| name.kind() == Kind::Identifier) {
            if let Some(symbol) = checker.get_symbol_at_location_exported(*name) {
                related.extend(symbol.declarations().iter().copied());
            }
        }
        related.extend(base_class(checker, node));
    }
    related
}

/// Whether `class` names `base` above itself in any heritage clause, directly or through others.
pub(super) fn names_above(checker: &mut Checker, class: P<Node>, base: P<Node>) -> bool {
    let mut pending = vec![class];
    let mut seen = HashSet::new();
    while let Some(class) = pending.pop() {
        let mut parents = heritage_declarations(checker, class);
        parents.extend(base_class(checker, class));
        for parent in parents {
            if parent == base {
                return true;
            }
            if seen.insert(parent) {
                pending.push(parent);
            }
        }
    }
    false
}
