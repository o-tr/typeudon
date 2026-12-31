//! The declarations a class or interface names in its heritage clauses.
use super::check::canonical;
use tsrs_ast::{Kind, Node};
use tsrs_core::P;
use typeudon_frontend_registration::wrappers;

/// Whether a base that is a type alias is read through.
#[derive(Clone, Copy, PartialEq)]
pub enum Aliases {
    /// An alias of an intersection (or a chain of aliases) whose every part is an interface
    /// stands for those interfaces. Why only these: the members of such an alias are exactly the
    /// members of the interface declarations, so a layout built from declarations alone stays
    /// valid; any other alias is kept as the declaration the base names, so the caller still
    /// sees that it is not an interface.
    Interfaces,
    /// The declarations of the aliased type stand for the base.
    Follow,
}

/// The interface declarations a type alias without parameters stands for, when its body is only
/// interfaces joined by `&`, parentheses and further such aliases. `seen` ends a cycle and `done` keeps the
/// result of an alias reached again, so shared aliases are not walked once per path.
fn interface_parts(
    checker: &mut tsrs_checker::Checker,
    alias: P<Node>,
    seen: &mut Vec<P<Node>>,
    done: &mut Vec<(P<Node>, Vec<P<Node>>)>,
) -> Option<Vec<P<Node>>> {
    if let Some((_, parts)) = done.iter().find(|(known, _)| *known == alias) {
        return Some(parts.clone());
    }
    if !alias.type_parameters().is_empty() || seen.contains(&alias) {
        return None;
    }
    seen.push(alias);
    let mut found: Vec<P<Node>> = vec![];
    let mut parts: Vec<P<Node>> = alias
        .as_type_alias_declaration()
        .type_()
        .into_iter()
        .collect();
    while let Some(ty) = parts.pop() {
        match ty.kind() {
            Kind::ParenthesizedType => parts.push(ty.as_parenthesized_type_node().type_()),
            Kind::IntersectionType => parts.extend(ty.as_intersection_type_node().types().nodes()),
            Kind::TypeReference
                if ty.as_type_reference_node().type_arguments().is_none()
                    && ty.as_type_reference_node().type_name().kind() == Kind::Identifier =>
            {
                let symbol = checker
                    .get_symbol_at_location_exported(ty.as_type_reference_node().type_name())?;
                let [declaration] = canonical(checker, symbol).declarations() else {
                    return None;
                };
                match declaration.kind() {
                    // A generic interface may be named without arguments when it defaults them, yet
                    // no layout is exported for one, so it is no part.
                    Kind::InterfaceDeclaration if declaration.type_parameters().is_empty() => {
                        if !found.contains(declaration) {
                            found.push(*declaration);
                        }
                    }
                    Kind::TypeAliasDeclaration => {
                        for part in interface_parts(checker, *declaration, seen, done)? {
                            if !found.contains(&part) {
                                found.push(part);
                            }
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    seen.pop();
    done.push((alias, found.clone()));
    Some(found)
}

/// The classes, interfaces and object type literals that `owner` extends or implements, those of
/// the clauses introduced by `token` only when one is given.
///
/// With `Aliases::Follow` the members of an alias for an object type are declared in its type
/// literal, and an alias of an alias reaches them through the chain. A parenthesized type is its
/// inner type and an intersection is each of its members. A part that names no declaration to
/// follow stands for the alias that holds it, so a caller that needs every base to be an interface
/// sees that it is not.
pub fn declarations(
    checker: &mut tsrs_checker::Checker,
    owner: P<Node>,
    token: Option<Kind>,
    aliases: Aliases,
) -> Vec<P<Node>> {
    let clauses = match owner.kind() {
        Kind::ClassDeclaration => owner.as_class_declaration().heritage_clauses(),
        _ => owner.as_interface_declaration().heritage_clauses(),
    };
    let mut found = vec![];
    for clause in clauses
        .into_iter()
        .flat_map(|clauses| clauses.nodes().to_vec())
        .filter(|clause| token.is_none_or(|token| clause.as_heritage_clause().token() == token))
    {
        for base in clause.as_heritage_clause().types().nodes() {
            let expression = wrappers::skip_outer_expressions(
                match base.kind() {
                    Kind::TypeReference => base.as_type_reference_node().type_name(),
                    _ => base.as_expression_with_type_arguments().expression(),
                },
                wrappers::ANY,
            );
            if expression.kind() != Kind::Identifier {
                continue;
            }
            let mut pending = vec![expression];
            let mut seen: Vec<P<Node>> = vec![];
            while let Some(name) = pending.pop() {
                let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
                    continue;
                };
                for &declaration in canonical(checker, symbol).declarations() {
                    if declaration.kind() == Kind::TypeAliasDeclaration
                        && aliases == Aliases::Interfaces
                    {
                        match interface_parts(checker, declaration, &mut vec![], &mut vec![]) {
                            Some(parts) => found.extend(parts),
                            None => found.push(declaration),
                        }
                        continue;
                    }
                    if declaration.kind() != Kind::TypeAliasDeclaration
                        || aliases != Aliases::Follow
                    {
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
