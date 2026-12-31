//! Checked owner and receiver of private members, before private names are normalized.
use super::*;

/// The declaration owner of a static member. A spelling or a receiver's flags alone
/// do not identify a static cell.
pub fn static_member_owner_of(member: P<Symbol>) -> Option<P<Node>> {
    let declarations = member.declarations();
    let owner = inheritance::member_declaring_owner(*declarations.first()?)?;
    declarations
        .iter()
        .all(|declaration| {
            declaration.modifier_flags().contains(ModifierFlags::Static)
                && inheritance::member_declaring_owner(*declaration) == Some(owner)
        })
        .then_some(owner)
}

fn static_member_owner(checker: &mut Checker, name: P<Node>) -> Option<P<Node>> {
    static_member_owner_of(checker.get_symbol_at_location_exported(name)?)
}

/// The instance field selected by a lexical private name, before any renaming.
/// A receiver type carrying the field alone says nothing about its installation.
pub(super) fn instance_field(checker: &mut Checker, name: P<Node>, owner: P<Node>) -> bool {
    let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
        return false;
    };
    let [field] = symbol.declarations() else {
        return false;
    };
    field.kind() == Kind::PropertyDeclaration
        && !tsrs_ast::has_static_modifier(*field)
        && inheritance::member_declaring_owner(*field) == Some(owner)
}

/// The checked private field, used as a read rather than as a write target.
pub(super) fn instance_field_read(checker: &mut Checker, name: P<Node>, owner: P<Node>) -> bool {
    instance_field(checker, name, owner)
        && name
            .parent()
            .is_some_and(|access| value_flow::write_of(access).is_none())
}

/// A brand test on the field's own class needs no class value. Its result still
/// depends on the point at which the field is installed.
pub(super) fn static_brand_field(checker: &mut Checker, receiver: P<Node>) -> Option<P<Node>> {
    let test = receiver
        .parent()
        .filter(|test| test.kind() == Kind::BinaryExpression)?;
    let binary = test.as_binary_expression();
    if binary.operator_token().kind() != Kind::InKeyword
        || binary.right() != receiver
        || binary.left().kind() != Kind::PrivateIdentifier
        || receiver.kind() != Kind::Identifier
    {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(binary.left())?;
    let [field] = symbol.declarations() else {
        return None;
    };
    let owner = static_member_owner_of(symbol)?;
    (field.kind() == Kind::PropertyDeclaration
        && checker
            .get_symbol_at_location_exported(receiver)?
            .declarations()
            == [owner])
    .then_some(*field)
}

/// A private static access whose receiver is the class that owns the declaration.
/// A class's initializer has its own `this`; a static method need not.
pub fn static_private_access(checker: &mut Checker, name: P<Node>, owner: P<Node>) -> bool {
    if name.kind() != Kind::PrivateIdentifier || static_member_owner(checker, name) != Some(owner) {
        return false;
    }
    let Some(parent) = name.parent() else {
        return false;
    };
    if parent.kind() != Kind::PropertyAccessExpression {
        return false;
    }
    let access = parent.as_property_access_expression();
    access.name() == name
        && (access.expression().kind() == Kind::Identifier
            && checker
                .get_symbol_at_location_exported(access.expression())
                .is_some_and(|symbol| symbol.declarations() == [owner])
            || access.expression().kind() == Kind::ThisKeyword
                && this_binding::in_static_initializer(name)
                && matches!(this_binding::this_at(name),
                    this_binding::This::Class { member } if inheritance::member_declaring_owner(member) == Some(owner)))
}

/// A behaviour-chain class's private static fields and every read/write of them
/// must have their checked declaration and receiver owner. This deliberately does
/// not grant instance private members, brand tests, methods or accessors a layout.
pub fn static_private_fields_fit(checker: &mut Checker, class: P<Node>) -> bool {
    let private_fields = class
        .members()
        .iter()
        .copied()
        .filter(|member| {
            member
                .name()
                .is_some_and(|name| name.kind() == Kind::PrivateIdentifier)
        })
        .collect::<Vec<_>>();
    if private_fields.is_empty() {
        return true;
    }
    if !private_fields.iter().all(|member| {
        member.kind() == Kind::PropertyDeclaration
            && member.modifier_flags().contains(ModifierFlags::Static)
            && member
                .name()
                .is_some_and(|name| static_member_owner(checker, name) == Some(class))
    }) {
        return false;
    }
    let mut nodes = Vec::new();
    collect_nodes(class, &mut nodes);
    nodes
        .into_iter()
        .filter(|node| node.kind() == Kind::PrivateIdentifier)
        .all(|name| {
            name.parent().is_some_and(|member| {
                private_fields.contains(&member)
                    && member.name() == Some(name)
                    && static_member_owner(checker, name) == Some(class)
            }) || static_private_access(checker, name, class)
        })
}

/// Only the declaration installed by module evaluation carries this private brand.
/// A static method's lexical class alone cannot establish its receiver.
pub(super) fn installed_method_receiver(
    checker: &mut Checker,
    name: P<Node>,
    owner: P<Node>,
    installed: &HashSet<P<Node>>,
) -> Option<P<Node>> {
    let this = name.parent()?.expression()?;
    let this_binding::This::Class { member } = this_binding::this_at(this) else {
        return None;
    };
    let symbol = checker.get_symbol_at_location_exported(name)?;
    let [field] = symbol.declarations() else {
        return None;
    };
    (this.kind() == Kind::ThisKeyword
        && member.kind() == Kind::MethodDeclaration
        && inheritance::member_declaring_owner(member) == Some(owner)
        && static_member_owner_of(symbol) == Some(owner)
        && installed.contains(field))
    .then_some(member)
}

/// A call inherited by a subclass and a call through `super` may run the
/// same body with a different receiver. Index all uses once by declaration.
/// Class objects themselves remain subject to the class-value gate.
pub(super) fn methods_called_on_owner(
    checker: &mut Checker,
    nodes: &[P<Node>],
) -> HashSet<P<Node>> {
    let mut bodies = CalledBodies::default();
    let mut direct = HashSet::default();
    let mut uncertain = HashSet::default();
    for &node in nodes {
        let Some(access) = registration::MemberAccess::checked(node, checker) else {
            if node.kind() == Kind::ElementAccessExpression
                && let Some(receiver) = node.expression()
                && let Some(symbol) = checker.get_type_at_location(receiver).symbol()
                && let Some(class) = inheritance::declared_class(symbol)
            {
                for base in inheritance::chain(checker, class) {
                    uncertain.extend(base.members().iter().copied());
                }
            }
            continue;
        };
        let Some(symbol) = access.symbol(checker) else {
            continue;
        };
        for &method in symbol.declarations() {
            if method.kind() != Kind::MethodDeclaration || !tsrs_ast::has_static_modifier(method) {
                continue;
            }
            if symbol.declarations() == [method]
                && let Some((_, class)) =
                    source::authored_class_identifier(checker, access.expression())
                && inheritance::member_declaring_owner(method) == Some(class)
                && let Some(call) = value_flow::called_by(node)
                && bodies.of(checker, nodes, call) == Some(method)
            {
                direct.insert(method);
            } else {
                uncertain.insert(method);
            }
        }
    }
    direct.retain(|method| !uncertain.contains(method));
    direct
}
