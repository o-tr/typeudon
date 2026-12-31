//! Project a closed checked type, not the erased value the authored query names.
use super::super::load::File;
use super::written_type::LinkedTypes;
use super::{SymbolAt, canonical};
use crate::check::SourceOffset;
use tsrs_ast::{Kind, Node, Symbol, SymbolFlags};
use tsrs_checker::Checker;
use tsrs_core::P;
use typeudon_frontend_registration::files::GlobalPosition as _;
use typeudon_hir::{HashMap, HashSet};

pub(super) fn project_erased_aliases(
    checker: &mut Checker,
    types: &LinkedTypes<'_>,
    file: &File,
    inventory: &[P<Node>],
    erased: &HashSet<P<Symbol>>,
    kept: &HashSet<P<Symbol>>,
    project_roots: &HashSet<P<Node>>,
) -> HashMap<SourceOffset, String> {
    let mut out = HashMap::default();
    if erased.is_empty() {
        return out;
    }
    for &node in inventory {
        if node.kind() != Kind::TypeAliasDeclaration
            || !node
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        {
            continue;
        }
        let alias = node.as_type_alias_declaration();
        if alias.type_parameters().is_some() {
            continue;
        }
        let Some(rhs) = alias.type_() else { continue };
        let mut queries = (false, false);
        erased_queries(checker, rhs, erased, kept, project_roots, &mut queries);
        // Do not strip the meaning of an unresolved/compound query. This projection handles only
        // whole aliases for which every query operand can be authenticated.
        if queries != (true, false) {
            continue;
        }
        let ty = checker.get_type_from_type_node_exported(rhs);
        // Why nothing that names a declaration: which of them stay was decided without this alias.
        let Some(text) = types
            .write(checker, ty, node)
            .filter(|written| written.reaches.is_empty())
            .map(|written| written.text)
        else {
            continue;
        };
        if let Some(pos) = alias.name().global_pos() {
            out.insert(
                SourceOffset(tsrs_scanner::skip_trivia(&file.source, pos)),
                text,
            );
        }
    }
    out
}

fn erased_queries(
    checker: &mut Checker,
    node: P<Node>,
    erased: &HashSet<P<Symbol>>,
    kept: &HashSet<P<Symbol>>,
    project_roots: &HashSet<P<Node>>,
    result: &mut (bool, bool),
) {
    if result.1 {
        return;
    }
    if node.kind() == Kind::TypeQuery {
        let query = node.as_type_query_node();
        let name = query.expr_name();
        let has_erased_value = name.kind() == Kind::Identifier
            && query.type_arguments().is_none()
            && checker.symbol_at(name).is_some_and(|symbol| {
                let target = canonical(checker, symbol);
                erased.contains(&target) && !kept.contains(&target)
            });
        if has_erased_value {
            result.0 = true;
        } else {
            result.1 = true;
        }
        return;
    }
    if node.kind() == Kind::TypeReference {
        let name = node.as_type_reference_node().type_name();
        let exact_global = name.kind() == Kind::Identifier
            && checker.symbol_at(name).is_some_and(|symbol| {
                let target = canonical(checker, symbol);
                checker
                    .resolve_name_exported(target.name(), None, SymbolFlags::Type, false)
                    .is_some_and(|global| global == target)
                    && !target.declarations().is_empty()
                    && target.declarations().iter().all(|node| {
                        let mut root = *node;
                        while let Some(parent) = root.parent() {
                            root = parent;
                        }
                        !project_roots.contains(&root)
                    })
            });
        if !exact_global {
            result.1 = true;
            return;
        }
    }
    node.for_each_child(&mut |child| {
        erased_queries(checker, child, erased, kept, project_roots, result);
        false
    });
}
