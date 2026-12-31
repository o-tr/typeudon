//! The compile-time `nameof` intrinsic of the host declarations. Its argument is syntax, not a
//! value, and is never evaluated.
use super::*;
use crate::check::registration::SymbolAt as _;

/// Whether `declaration` is the intrinsic. Why the name: it is that of a declaration of the
/// host file, which is what authenticates it; a function of the project never is.
pub(super) fn is_intrinsic(declaration: P<Node>) -> bool {
    declaration.kind() == Kind::FunctionDeclaration
        && declaration
            .name()
            .is_some_and(|name| name.text() == "nameof")
        && tsrs_ast::get_source_file_of_node(declaration).is_some_and(|file| {
            ["udon.d.ts", "__typeudon_host.d.ts"]
                .iter()
                .any(|name| is_host_file(file.file_name(), name))
        })
}

/// Whether the identifier itself resolves to the host intrinsic, including through an import.
fn intrinsic_read(checker: &mut Checker, node: P<Node>) -> bool {
    let Some(mut symbol) = checker.symbol_at(node) else {
        return false;
    };
    if symbol.flags().intersects(SymbolFlags::Alias) {
        symbol = checker.get_aliased_symbol(symbol);
    }
    matches!(symbol.declarations(), [declaration] if is_intrinsic(*declaration))
}

/// The syntax the intrinsic reads. A name is not the value of its argument.
fn syntax_name(argument: P<Node>) -> Result<String> {
    let name = match argument.kind() {
        Kind::Identifier => argument.text(),
        Kind::PropertyAccessExpression => {
            let member = argument.as_property_access_expression().name();
            if member.kind() != Kind::Identifier {
                typeudon_hir::bail_unsupported!("nameof requires a public property name");
            }
            member.text()
        }
        _ => typeudon_hir::bail_unsupported!("nameof requires an identifier or property access"),
    };
    Ok(name.to_owned())
}

/// The original call and its written name when the linker is about to rename its identifier
/// argument. The check of the original project precedes linking. Only an authenticated direct
/// intrinsic call of this identifier can be replaced: a reference to the intrinsic itself still
/// has no value, and all other arguments and uses are checked in the ordinary collection below.
pub fn written_identifier_nameof(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
) -> Result<Option<(crate::site::Site<crate::site::CallExpr>, String)>> {
    if node.kind() != Kind::Identifier {
        return Ok(None);
    }
    let mut argument = node;
    while let Some(parent) = argument
        .parent()
        .filter(|p| p.kind() == Kind::ParenthesizedExpression)
    {
        argument = parent;
    }
    let Some(call) = argument
        .parent()
        .filter(|parent| parent.kind() == Kind::CallExpression && parent.arguments() == [argument])
    else {
        return Ok(None);
    };
    let callee = call.as_call_expression().expression();
    if callee.kind() != Kind::Identifier
        || !intrinsic_read(checker, callee)
        || intrinsic_read(checker, node)
    {
        return Ok(None);
    }
    let site = crate::site::Site::of_tsrs_call(source, call)
        .context("a written nameof call has no source site")?;
    Ok(Some((site, syntax_name(node)?)))
}

pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    written_names: &std::collections::HashMap<String, String>,
    checked: &mut CheckedSource,
) -> Result<()> {
    for node in nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::Identifier)
    {
        if !intrinsic_read(checker, node) {
            continue;
        }
        let Some(parent) = node.parent() else {
            continue;
        };
        if parent.kind() == Kind::ImportSpecifier {
            continue;
        }
        // Why every other use is refused: no function exists at run time to be held or passed.
        typeudon_hir::ensure_supported!(
            parent.kind() == Kind::CallExpression
                && parent.as_call_expression().expression() == node,
            "nameof is only called by its imported name, as `nameof(value)`: it has no value at run time"
        );
        // The type check has already refused any other number of arguments (TS2554).
        let [argument] = parent.arguments() else {
            continue;
        };
        let name = syntax_name(*argument)?;
        // A name namespace flattening generated stands for the one written.
        let name = if argument.kind() == Kind::Identifier {
            written_names.get(&name).cloned().unwrap_or(name)
        } else {
            name
        };
        if let Some(site) = crate::site::Site::of_tsrs_call(source, parent) {
            checked.erased.nameof_calls.insert(site, name);
        }
    }
    Ok(())
}
