//! The one checked proof that a private instance field holds one stable, initialized value and
//! cannot be changed through another name or receiver. The checker's pattern type result and the
//! compiler's pattern consumer both ask this owner; neither keeps a syntax-shaped field scan.
use super::inheritance::{Extends, extends};
use super::member_writes::{MemberWrite, member_write};
use super::this_binding::{self, This};
use super::value_flow::{
    Accessed, Sink, accessed_names, constant_reads, key_may_reach, sink, write_of,
};
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;
use std::cell::RefCell;

thread_local! {
    static PROVING: RefCell<Vec<P<Node>>> = const { RefCell::new(Vec::new()) };
}

/// The stable field proofs of this thread that are still running. A proof makes type queries
/// through the checker below; a nested query for a declaration whose type the checker is also
/// proving must not start the same proof again.
pub(super) fn proof_in_progress() -> bool {
    PROVING.with(|proving| !proving.borrow().is_empty())
}

struct ProofGuard;

impl Drop for ProofGuard {
    fn drop(&mut self) {
        PROVING.with(|proving| {
            proving.borrow_mut().pop();
        });
    }
}

/// Whether `declaration` is an actual private instance field whose initializer value is stable,
/// initialized before every use in its class's construction order, and unexposed to a receiver,
/// computed key or unknown writer.
pub(crate) fn stable_field_for_pattern(checker: &mut Checker, declaration: P<Node>) -> bool {
    if PROVING.with(|proving| proving.borrow().contains(&declaration)) {
        return false;
    }
    PROVING.with(|proving| proving.borrow_mut().push(declaration));
    let _guard = ProofGuard;
    stable_field_for_pattern_worker(checker, declaration)
}

fn stable_field_for_pattern_worker(checker: &mut Checker, declaration: P<Node>) -> bool {
    if !tsrs_ast::is_property_declaration(declaration) {
        return false;
    }
    let Some(class) = declaration
        .parent()
        .filter(|class| tsrs_ast::is_class_like(*class))
    else {
        return false;
    };
    let Some(name) = declaration.name() else {
        return false;
    };
    if !tsrs_ast::is_identifier(name) && !tsrs_ast::is_private_identifier(name) {
        return false;
    }
    let flags = declaration.modifier_flags();
    let private =
        name.kind() == Kind::PrivateIdentifier || flags.contains(tsrs_ast::ModifierFlags::Private);
    if !private
        || flags.intersects(
            tsrs_ast::ModifierFlags::Static
                | tsrs_ast::ModifierFlags::Accessor
                | tsrs_ast::ModifierFlags::Ambient,
        )
        || declaration.question_token().is_some()
        || !declaration.decorators().is_empty()
        || declaration.initializer().is_none()
    {
        return false;
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
        return false;
    };
    if checker.skip_alias(symbol).declarations() != [declaration] {
        return false;
    }
    let Some(file) = tsrs_ast::get_source_file_of_node(declaration) else {
        return false;
    };
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let field_name = name.text();
    let Some(reads) = constant_reads(checker, &nodes, declaration) else {
        return false;
    };
    if reads.is_empty() {
        return false;
    }
    for &read in &reads {
        if !tsrs_ast::is_property_access_expression(read) {
            return false;
        }
        let access = read.as_property_access_expression();
        if access.question_dot_token().is_some() {
            return false;
        }
        let receiver = access.expression();
        if receiver.kind() != Kind::ThisKeyword {
            return false;
        }
        if !matches!(
            this_binding::this_at(receiver),
            This::Instance { class: owner, .. } if owner == class
        ) {
            return false;
        }
        if write_of(read).is_some() || read_before_initialized(class, declaration, read) {
            return false;
        }
    }
    // The receiver must not escape to code that can write the field through a string key.
    if nodes.iter().any(|&node| {
        node.kind() == Kind::ThisKeyword
            && tsrs_ast::is_expression_node(node)
            && matches!(
                this_binding::this_at(node),
                This::Instance { class: owner, .. } if owner == class
            )
            && !matches!(sink(node), Sink::Member(_))
    }) {
        return false;
    }
    for &node in &nodes {
        if node.kind() == Kind::ElementAccessExpression
            && computed_access_may_reach(checker, node, field_name, declaration, class)
        {
            return false;
        }
        if tsrs_ast::is_property_access_expression(node) {
            if let Some(MemberWrite::Name(written)) = member_write(checker, node)
                && written == field_name
                && property_write_may_reach(checker, node, declaration, class, field_name)
            {
                return false;
            }
        } else if tsrs_ast::is_call_expression(node) {
            let Some(callee) = node
                .expression()
                .filter(|callee| tsrs_ast::is_property_access_expression(*callee))
            else {
                continue;
            };
            if !super::variants::is_object_assign(checker, callee) {
                continue;
            }
            match member_write(checker, node) {
                Some(MemberWrite::Assign { target, properties }) => {
                    if properties.iter().any(|(key, _)| key == field_name)
                        && receiver_may_be_field(checker, target, declaration, class, field_name)
                    {
                        return false;
                    }
                }
                Some(MemberWrite::Unnamed)
                    if node.arguments().first().copied().is_some_and(|target| {
                        receiver_may_be_field(checker, target, declaration, class, field_name)
                    }) =>
                {
                    return false;
                }
                Some(MemberWrite::Unnamed)
                | Some(MemberWrite::Keyed(_))
                | None
                | Some(MemberWrite::Name(_)) => {}
            }
        }
    }
    initialization_order_matches(checker, class, declaration)
}

/// Whether an access through a computed key could name or write the field.
fn computed_access_may_reach(
    checker: &mut Checker,
    node: P<Node>,
    name: &str,
    declaration: P<Node>,
    class: P<Node>,
) -> bool {
    if key_may_reach(checker, node, name, declaration) {
        return true;
    }
    match accessed_names(checker, node) {
        Accessed::Members(names) => names.iter().any(|written| written == name),
        Accessed::Element(_) => false,
        Accessed::Any => receiver_may_be_field(
            checker,
            node.as_element_access_expression().expression(),
            declaration,
            class,
            name,
        ),
    }
}

/// Whether `receiver` can stand for an instance whose property `name` is `declaration`.
fn receiver_may_be_field(
    checker: &mut Checker,
    receiver: P<Node>,
    declaration: P<Node>,
    class: P<Node>,
    name: &str,
) -> bool {
    let inner = wrappers::skip_outer_expressions(receiver, wrappers::ANY);
    if inner.kind() == Kind::ThisKeyword {
        return matches!(
            this_binding::this_at(inner),
            This::Instance { class: owner, .. } if owner == class
        );
    }
    if inner.kind() == Kind::SuperKeyword {
        return false;
    }
    let ty = super::element_types::type_at(checker, inner);
    type_may_hold_field(checker, ty, declaration, name)
}

fn type_may_hold_field(
    checker: &mut Checker,
    ty: P<Type>,
    declaration: P<Node>,
    name: &str,
) -> bool {
    if ty.flags().intersects(
        TypeFlags::AnyOrUnknown
            | TypeFlags::TypeParameter
            | TypeFlags::IndexedAccess
            | TypeFlags::NonPrimitive,
    ) {
        return true;
    }
    if ty.flags().intersects(TypeFlags::Union) {
        return ty
            .types()
            .iter()
            .any(|&member| type_may_hold_field(checker, member, declaration, name));
    }
    if let Some(property) = checker.get_property_of_type_exported(ty, name) {
        return property.declarations().contains(&declaration);
    }
    !checker.get_index_infos_of_type_exported(ty).is_empty()
}

/// Whether a named write of `node` can reach the field declaration.
fn property_write_may_reach(
    checker: &mut Checker,
    node: P<Node>,
    declaration: P<Node>,
    class: P<Node>,
    name: &str,
) -> bool {
    receiver_may_be_field(
        checker,
        node.as_property_access_expression().expression(),
        declaration,
        class,
        name,
    )
}

/// Whether a read of `declaration` at `read` can run before the field's initializer.
fn read_before_initialized(class: P<Node>, declaration: P<Node>, read: P<Node>) -> bool {
    let member = this_binding::container(read);
    if member.parent() != Some(class) {
        return true;
    }
    if tsrs_ast::is_property_declaration(member) {
        return member == declaration
            || member
                .global_pos()
                .zip(declaration.global_pos())
                .is_none_or(|(read_at, field_at)| read_at <= field_at);
    }
    if tsrs_ast::is_constructor_declaration(member) {
        let derived = inheritance::extends_clause(class).is_some();
        let in_parameters = member
            .parameters()
            .iter()
            .any(|parameter| is_inside(read, *parameter));
        if in_parameters {
            return derived;
        }
        if !derived {
            return false;
        }
        let Some(body) = member.body() else {
            return true;
        };
        let Some(super_statement) = body
            .statements()
            .iter()
            .copied()
            .find(|statement| is_super_call_statement(*statement))
        else {
            return true;
        };
        return read
            .global_pos()
            .zip(super_statement.global_end())
            .is_none_or(|(read_at, super_end)| read_at < super_end);
    }
    !tsrs_ast::is_method_or_accessor(member)
}

fn is_inside(node: P<Node>, ancestor: P<Node>) -> bool {
    std::iter::successors(Some(node), |node| node.parent()).any(|node| node == ancestor)
}

fn is_super_call_statement(statement: P<Node>) -> bool {
    tsrs_ast::is_expression_statement(statement)
        && statement.expression().is_some_and(|call| {
            tsrs_ast::is_call_expression(call)
                && call.as_call_expression().expression().kind() == Kind::SuperKeyword
        })
}

fn mentions_this_or_super(node: P<Node>) -> bool {
    node.kind() == Kind::ThisKeyword
        || node.kind() == Kind::SuperKeyword
        || node.for_each_child(&mut |child| mentions_this_or_super(child))
}

/// Whether the field initializer and every earlier/base construction step run before the field is
/// observed, and no base constructor can call an override that observes it first.
fn initialization_order_matches(
    checker: &mut Checker,
    class: P<Node>,
    declaration: P<Node>,
) -> bool {
    if declaration
        .initializer()
        .is_some_and(mentions_this_or_super)
    {
        return false;
    }
    for &member in class.members().iter() {
        if member == declaration {
            break;
        }
        if tsrs_ast::is_property_declaration(member)
            && !member
                .modifier_flags()
                .contains(tsrs_ast::ModifierFlags::Static)
            && member.initializer().is_some_and(mentions_this_or_super)
        {
            return false;
        }
    }
    if inheritance::extends_clause(class).is_some() {
        for &member in class.members().iter() {
            if tsrs_ast::is_constructor_declaration(member)
                && !derived_constructor_is_ordered(member)
            {
                return false;
            }
        }
    }
    let mut current = class;
    let mut seen = HashSet::default();
    while seen.insert(current) {
        match extends(checker, current) {
            Extends::Nothing => return true,
            Extends::Class(base) => {
                if !base_class_constructor_is_inert(base) {
                    return false;
                }
                current = base;
            }
            Extends::Other(_) => return false,
        }
    }
    false
}

/// A derived constructor's parameters and statements before its single `super(...)` cannot touch
/// the not-yet-initialized instance; after `super(...)` its fields are initialized.
fn derived_constructor_is_ordered(constructor: P<Node>) -> bool {
    if constructor
        .parameters()
        .iter()
        .any(|parameter| parameter.initializer().is_some_and(mentions_this_or_super))
    {
        return false;
    }
    let Some(body) = constructor.body() else {
        return true;
    };
    let statements = body.statements();
    let Some(position) = statements
        .iter()
        .position(|statement| is_super_call_statement(*statement))
    else {
        return false;
    };
    statements
        .iter()
        .take(position)
        .all(|&statement| !mentions_this_or_super(statement) && !contains_own_return(statement))
        && statements[position].expression().is_some_and(|call| {
            !call
                .arguments()
                .iter()
                .any(|argument| mentions_this_or_super(*argument))
        })
        && statements
            .iter()
            .filter(|statement| is_super_call_statement(**statement))
            .count()
            == 1
}

/// Whether the base class's field initializers and constructor cannot observe the derived `this`
/// before the derived field initializer runs.
fn base_class_constructor_is_inert(class: P<Node>) -> bool {
    for &member in class.members().iter() {
        if tsrs_ast::is_property_declaration(member) {
            if !member
                .modifier_flags()
                .contains(tsrs_ast::ModifierFlags::Static)
                && member.initializer().is_some_and(mentions_this_or_super)
            {
                return false;
            }
        } else if tsrs_ast::is_constructor_declaration(member) {
            if member
                .parameters()
                .iter()
                .any(|parameter| parameter.initializer().is_some_and(mentions_this_or_super))
            {
                return false;
            }
            let Some(body) = member.body() else {
                continue;
            };
            if body.statements().iter().any(|&statement| {
                if is_super_call_statement(statement) {
                    return statement.expression().is_some_and(|call| {
                        call.arguments()
                            .iter()
                            .any(|argument| mentions_this_or_super(*argument))
                    });
                }
                mentions_this_or_super(statement) || contains_own_return(statement)
            }) {
                return false;
            }
        }
    }
    true
}

/// Whether a statement returns from the constructor itself rather than a nested function.
fn contains_own_return(statement: P<Node>) -> bool {
    fn walk(node: P<Node>, in_function: bool) -> bool {
        if node.kind() == Kind::ReturnStatement && !in_function {
            return true;
        }
        let nested = in_function || tsrs_ast::is_function_like_declaration(node);
        node.for_each_child(&mut |child| walk(child, nested))
    }
    walk(statement, false)
}
