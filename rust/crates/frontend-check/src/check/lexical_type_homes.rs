//! Source identity for an authored type-only declaration. A value/namespace merged
//! into this symbol prevents a type-only move. Both checker readers and home
//! transport must ask the same source membership and declaration proof.
use super::registration::SymbolAt;
use super::*;
use crate::files::GlobalPosition as _;

pub fn source_type_only(
    symbol: P<tsrs_ast::Symbol>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<P<Node>> {
    let declarations = symbol.declarations();
    let kind = type_home_kind(symbol, declarations.len() == 1)?;
    declarations
        .iter()
        .all(|declaration| declaration.kind() == kind && contains(*declaration))
        .then(|| declarations.first().copied())
        .flatten()
}

/// An inferred scalar declaration may retain an authored type through an
/// actual identifier initializer of the same checked type. The source is one
/// local written constant or unrebound parameter, not a mutable/rebound or
/// foreign declaration, member, call or inferred type-name spelling.
pub fn initialized_scalar_annotation(
    checker: &mut Checker,
    declaration: P<Node>,
    ty: P<Type>,
    assigned: &HashSet<P<Node>>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<P<Node>> {
    if let Some(annotation) = declaration.type_node() {
        return Some(annotation);
    }
    if !tsrs_ast::is_variable_declaration(declaration) {
        return None;
    }
    let initializer = declaration.initializer()?;
    if initializer.kind() != Kind::Identifier
        || !contains(initializer)
        || checker.type_at(initializer) != ty
    {
        return None;
    }
    let symbol = super::registration::use_symbol(checker, initializer)?;
    let source = sole_value_declaration(symbol)?;
    if symbol.value_declaration() != Some(source)
        || !contains(source)
        || !(source_required_parameter(source, assigned)
            || source_immutable_local(source, assigned) && source.initializer().is_some())
    {
        return None;
    }
    let annotation = source.type_node()?;
    (source_checked_type_node(checker, annotation)? == ty).then_some(annotation)
}

/// Resolve a checked enum-member type to the actual source enum declaration and
/// member identifier that own it. Only an ordinary declaration at the module
/// root can retain the unqualified member spelling at a generated root helper.
pub(super) fn source_root_enum_member(
    checker: &mut Checker,
    ty: P<Type>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<(P<Node>, P<Node>, crate::hir::ScalarKind)> {
    let flags = ty.flags();
    let kind = if flags == (TypeFlags::EnumLiteral | TypeFlags::NumberLiteral) {
        crate::hir::ScalarKind::Number
    } else if flags == (TypeFlags::EnumLiteral | TypeFlags::StringLiteral) {
        crate::hir::ScalarKind::String
    } else {
        return None;
    };
    let member = ty.symbol()?;
    if !member.flags().intersects(SymbolFlags::EnumMember) {
        return None;
    }
    let [member_decl] = member.declarations() else {
        return None;
    };
    if member_decl.kind() != Kind::EnumMember || !contains(*member_decl) {
        return None;
    }
    let member_name = member_decl.name()?;
    if member_name.kind() != Kind::Identifier
        || super::registration::SymbolAt::symbol_at(checker, member_name) != Some(member)
    {
        return None;
    }
    let declaration = checker.get_parent_of_symbol_exported(member)?;
    if !declaration.flags().intersects(SymbolFlags::RegularEnum) {
        return None;
    }
    let [enum_decl] = declaration.declarations() else {
        return None;
    };
    if enum_decl.kind() != Kind::EnumDeclaration
        || enum_decl.parent()?.kind() != Kind::SourceFile
        || enum_decl
            .modifier_flags()
            .intersects(ModifierFlags::Ambient)
        || !contains(*enum_decl)
    {
        return None;
    }
    let enum_name = enum_decl.name()?;
    if enum_name.kind() != Kind::Identifier
        || super::registration::SymbolAt::symbol_at(checker, enum_name) != Some(declaration)
    {
        return None;
    }
    Some((enum_name, member_name, kind))
}

/// Resolve an exact checked, non-generic named source type to an actual root
/// binding. A local simple alias may follow its own exact authored type edge;
/// no synthetic spelling or structural carrier chooses a different home.
pub(super) fn source_root_type_reference(
    checker: &mut Checker,
    mut annotation: P<Node>,
    ty: P<Type>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<(P<Node>, bool)> {
    let mut seen = HashSet::default();
    for _ in 0..32 {
        if annotation.kind() != Kind::TypeReference
            || !annotation.type_arguments().is_empty()
            || source_checked_type_node(checker, annotation)? != ty
        {
            return None;
        }
        let name = annotation.as_type_reference_node().type_name();
        if name.kind() != Kind::Identifier {
            return None;
        }
        let symbol = checker.get_symbol_at_location_exported(name)?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        let declaration = *declaration;
        if !contains(declaration) || !seen.insert(declaration) {
            return None;
        }
        let imported = declaration.kind() == Kind::ImportSpecifier;
        if imported {
            let import = std::iter::successors(declaration.parent(), |node| node.parent())
                .find(|node| node.kind() == Kind::ImportDeclaration)?;
            if import.parent()?.kind() != Kind::SourceFile
                || !symbol.flags().contains(SymbolFlags::Alias)
                || {
                    let target = checker.get_aliased_symbol(symbol);
                    checker.get_declared_type_of_symbol_exported(target) != ty
                }
            {
                return None;
            }
        } else {
            if source_type_only(symbol, &mut contains) != Some(declaration)
                || declaration.kind() != Kind::TypeAliasDeclaration
                || !declaration.type_parameters().is_empty()
                || checker.get_declared_type_of_symbol_exported(symbol) != ty
            {
                return None;
            }
            if declaration.parent()?.kind() != Kind::SourceFile {
                annotation = declaration.type_node()?;
                continue;
            }
        }
        let binding = declaration.name()?;
        return (binding.kind() == Kind::Identifier
            && checker.get_symbol_at_location_exported(binding) == Some(symbol))
        .then_some((binding, imported));
    }
    None
}

/// Resolve a concrete source-owned root class instance by declaration identity.
/// A generic instance, merged symbol, local class or ambient declaration has
/// no unqualified root type home.
pub(super) fn source_root_class(
    checker: &mut Checker,
    ty: P<Type>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<P<Node>> {
    if ty.flags() != TypeFlags::Object {
        return None;
    }
    let symbol = ty.symbol()?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    let declaration = *declaration;
    let name = declaration.name()?;
    (declaration.kind() == Kind::ClassDeclaration
        && declaration.parent()?.kind() == Kind::SourceFile
        && declaration.type_parameters().is_empty()
        && !declaration
            .modifier_flags()
            .intersects(ModifierFlags::Ambient)
        && contains(declaration)
        && name.kind() == Kind::Identifier
        && checker.symbol_at(name) == Some(symbol)
        && checker.get_declared_type_of_symbol_exported(symbol) == ty)
        .then_some(declaration)
}

pub mod scalar_dependencies;
pub use scalar_dependencies::scalar_annotation_aliases;
pub use scalar_dependencies::{RetainedScalarAlias, ScalarDependencyKind};

/// The exact checked type of an authored type node. The retained generic
/// dependencies and ordinary scalar source graph ask the same checker answer.
pub fn source_checked_type_node(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    let declared = checker.get_type_from_type_node_exported(node);
    let observed = super::element_types::type_at(checker, node);
    if !checker.is_type_identical_to(declared, observed)
        || (observed.flags().intersects(TypeFlags::Any)
            && (node.kind() != Kind::AnyKeyword || observed != checker.get_any_type()))
    {
        return None;
    }
    Some(observed)
}

/// The shared checker type-space classification, independent of the
/// permission to move all declarations of a symbol.
fn type_home_kind(symbol: P<tsrs_ast::Symbol>, single_alias: bool) -> Option<Kind> {
    let flags = symbol.flags();
    if flags.contains(SymbolFlags::TypeAlias) && single_alias {
        Some(Kind::TypeAliasDeclaration)
    } else if flags.contains(SymbolFlags::Interface) {
        Some(Kind::InterfaceDeclaration)
    } else {
        None
    }
}

/// A stable type-space reference is not a transportable type-only symbol.
/// The actual source may own exactly one type and one purely value-space
/// declaration. Do not include class/enum/namespace/import or overload sets.
pub fn source_type_value_pair(
    symbol: P<tsrs_ast::Symbol>,
    mut contains: impl FnMut(P<Node>) -> bool,
) -> Option<(P<Node>, P<Node>)> {
    let declarations = symbol.declarations();
    if declarations.len() != 2 {
        return None;
    }
    let value = sole_value_declaration(symbol)?;
    let ty = declarations
        .iter()
        .copied()
        .find(|declaration| *declaration != value)?;
    let value_flags = symbol.flags() & SymbolFlags::Value;
    let ordinary_value = SymbolFlags::Variable | SymbolFlags::Function;
    (ty.kind() == type_home_kind(symbol, true)?
        && !value_flags.is_empty()
        && ordinary_value.contains(value_flags)
        && contains(ty)
        && contains(value))
    .then_some((ty, value))
}

/// The actual leftmost value occurrence of a complete authored type query.
pub fn enclosing_query(mut node: P<Node>) -> Option<P<Node>> {
    while let Some(parent) = node.parent()
        && parent.kind() == Kind::QualifiedName
        && parent.as_qualified_name().left() == node
    {
        node = parent;
    }
    let query = node.parent()?;
    (query.kind() == Kind::TypeQuery && query.as_type_query_node().expr_name == node)
        .then_some(query)
}

/// Whether `declaration` gives its name a type and no value. Why no namespace, though one can hold
/// types alone: that depends on its members.
pub fn declares_only_a_type(declaration: P<Node>) -> bool {
    matches!(
        declaration.kind(),
        Kind::TypeAliasDeclaration | Kind::InterfaceDeclaration
    )
}

/// The one declaration of `symbol` that is not a type alias or an interface, when there is exactly
/// one: a `const` shares its symbol with a type of the same name, and that type adds no value.
pub fn sole_value_declaration(symbol: P<tsrs_ast::Symbol>) -> Option<P<Node>> {
    let mut values = symbol
        .declarations()
        .iter()
        .copied()
        .filter(|declaration| !declares_only_a_type(*declaration));
    let value = values.next()?;
    values.next().is_none().then_some(value)
}

/// The actual authored query and its sole source value declaration, independent
/// of whether a consumer can print the query's checked type.
pub fn source_query(
    operand: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
    contains: impl FnOnce(P<Node>) -> bool,
) -> Option<(P<Node>, P<Node>)> {
    let query = enclosing_query(operand)?;
    let declaration = sole_value_declaration(symbol)?;
    contains(declaration).then_some((query, declaration))
}

/// The exact authored ordinary parameter can supply an immutable source
/// annotation only when it has no omitted/default/rest case or write.
pub fn source_required_parameter(node: P<Node>, assigned: &HashSet<P<Node>>) -> bool {
    tsrs_ast::is_parameter_declaration(node)
        && node.question_token().is_none()
        && node.initializer().is_none()
        && node
            .as_parameter_declaration()
            .dot_dot_dot_token()
            .is_none()
        && !assigned.contains(&node)
}

/// The same source const declaration proof used by scalar capture entry and
/// value-type query dependencies. The caller authenticates the actual binding.
pub fn source_immutable_local(node: P<Node>, assigned: &HashSet<P<Node>>) -> bool {
    tsrs_ast::is_variable_declaration(node)
        && tsrs_ast::is_var_const_like(node)
        && !assigned.contains(&node)
}

fn identity_parameter_write(
    checker: &mut Checker,
    write: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
) -> bool {
    if write.kind() != Kind::BinaryExpression {
        return false;
    }
    let binary = write.as_binary_expression();
    if binary.operator_token().kind() != Kind::EqualsToken {
        return false;
    }
    let left = binary.left();
    let right = binary.right();
    left.kind() == Kind::Identifier
        && right.kind() == Kind::Identifier
        && checker.get_symbol_at_location_exported(left) == Some(symbol)
        && checker.get_symbol_at_location_exported(right) == Some(symbol)
}

/// A parameter may supply a type query only when every assignment before the
/// query is an exact identity write and leaves the checked declared type.
pub(super) fn source_change_aware_parameter(
    checker: &mut Checker,
    parameter: P<Node>,
    query: P<Node>,
    assigned: &HashSet<P<Node>>,
) -> bool {
    if !tsrs_ast::is_parameter_declaration(parameter)
        || parameter.type_node().is_none()
        || parameter.question_token().is_some()
        || parameter.initializer().is_some()
        || parameter
            .as_parameter_declaration()
            .dot_dot_dot_token()
            .is_some()
        || !assigned.contains(&parameter)
    {
        return false;
    }
    let Some(name) = parameter.name() else {
        return false;
    };
    let Some(symbol) = checker.symbol_at(name) else {
        return false;
    };
    let Some(function) = super::value_flow::enclosing_function(parameter) else {
        return false;
    };
    let query_pos = query.global_pos().unwrap_or(u32::MAX);
    let value_declaration = symbol.value_declaration();
    let mut nodes = Vec::new();
    super::collect_nodes(function, &mut nodes);
    let mut saw_write = false;
    for node in nodes {
        if node.kind() != Kind::Identifier
            || checker.get_symbol_at_location_exported(node) != Some(symbol)
            || value_declaration.is_some_and(|declaration| declaration.name() == Some(node))
        {
            continue;
        }
        if !super::is_written(node) {
            continue;
        }
        let Some(write) = super::value_flow::write_of(node) else {
            return false;
        };
        let Some(pos) = write.node.global_pos() else {
            return false;
        };
        if pos >= query_pos {
            return false;
        }
        if !identity_parameter_write(checker, write.node, symbol) {
            return false;
        }
        saw_write = true;
    }
    saw_write
}

/// The complete retained type around a source type occurrence; parentheses
/// preserve the type, unlike an indexed access, conditional or type argument.
pub fn outer_type(mut ty: P<Node>) -> P<Node> {
    while let Some(parent) = ty.parent()
        && parent.kind() == Kind::ParenthesizedType
        && parent.type_node() == Some(ty)
    {
        ty = parent;
    }
    ty
}
