//! Declaration identity does not prove which instance supplies an initializer
//! or executes a body. These questions deliberately have different answers.
use super::super::{
    element_types, held_literal, inheritance, nominal_behaviours,
    registration::{MemberAccess, use_symbol},
    unity_storage::UseSites,
};
use crate::wrappers;
use std::{cell::RefCell, rc::Rc};
use tsrs_ast::{Kind, Node, Symbol, SymbolFlags};
use tsrs_checker::{Checker, Type, TypeFlags};
use tsrs_core::P;
use typeudon_hir::HashSet;

/// Checked declaration shape, including a handle's visible members. Nothing
/// about the receiver's storage, initialization or execution follows from it.
pub fn declared_symbol(checker: &mut Checker, access: P<Node>) -> Option<P<Symbol>> {
    MemberAccess::checked(access, checker)?.symbol(checker)
}

/// A may-set must not drop a source declaration merely because a particular
/// receiver does not execute its body: another reachable receiver may.
pub fn possible_symbol(checker: &mut Checker, access: P<Node>) -> Option<P<Symbol>> {
    declared_symbol(checker, access)
}

pub type SharedSites = Rc<RefCell<UseSites>>;

pub struct Active {
    checker: u32,
    sites: SharedSites,
    handles: Rc<HashSet<String>>,
}

thread_local! {
    /// The complete source inventory for the current checker. The scope is
    /// restored across nested registrations; raw checker pointers never escape it.
    static ACTIVE: RefCell<Option<Rc<Active>>> = const { RefCell::new(None) };
}

pub struct Scope {
    previous: Option<Rc<Active>>,
    sites: SharedSites,
}
impl Scope {
    pub(in crate::check) fn enter(
        checker: &Checker,
        nodes: Rc<[P<Node>]>,
        handles: &HashSet<String>,
    ) -> Self {
        let sites = Rc::new(RefCell::new(UseSites::from_shared(nodes)));
        let active = Rc::new(Active {
            checker: checker.id,
            sites: sites.clone(),
            handles: Rc::new(handles.clone()),
        });
        let previous = ACTIVE.with(|current| current.replace(Some(active)));
        Self { previous, sites }
    }
    pub(in crate::check) fn uses(&self) -> std::cell::RefMut<'_, UseSites> {
        self.sites.borrow_mut()
    }
}
impl Drop for Scope {
    fn drop(&mut self) {
        ACTIVE.with(|active| *active.borrow_mut() = self.previous.take());
    }
}

fn active(checker: &Checker) -> Option<Rc<Active>> {
    ACTIVE.with(|active| {
        active
            .borrow()
            .as_ref()
            .filter(|active| active.checker == checker.id)
            .cloned()
    })
}

/// An immutable alias after its actual initialization preserves its lexical
/// receiver. Otherwise a field needs the complete existing owner-storage proof.
pub(in crate::check) fn current_class(
    checker: &mut Checker,
    mut receiver: P<Node>,
    fallback: impl FnOnce(&mut Checker, P<Node>) -> Option<P<Node>>,
) -> Option<P<Node>> {
    let mut seen = typeudon_hir::HashSet::default();
    loop {
        receiver = tsrs_ast::skip_parentheses(receiver);
        if let Some(class) = nominal_behaviours::lexical_instance(receiver) {
            return Some(class);
        }
        if receiver.kind() != Kind::Identifier {
            break;
        }
        let Some((declaration, initializer)) = held_literal::constant_at(checker, receiver) else {
            break;
        };
        if !seen.insert(declaration) {
            return None;
        }
        receiver = initializer;
    }
    if let Some(active) = active(checker)
        && let Ok(mut sites) = active.sites.try_borrow_mut()
    {
        return sites.running_behaviour(checker, receiver);
    }
    fallback(checker, receiver)
}

#[derive(Clone, Copy)]
enum DeclOrigin {
    Local,
    Handle,
    Behavior(P<Node>),
}

fn is_handle_declaration(checker: &Checker, declaration: P<Node>) -> bool {
    active(checker)
        .is_some_and(|active| super::super::is_handle_declaration(declaration, &active.handles))
}

/// Whether a value of `ty` is a reference to another behaviour, of which this program has no body.
pub(in crate::check) fn is_handle_type(checker: &Checker, ty: P<Type>) -> bool {
    ty.symbol().is_some_and(|symbol| {
        let declarations = symbol.declarations();
        !declarations.is_empty()
            && declarations
                .iter()
                .all(|&declaration| is_handle_declaration(checker, declaration))
    })
}

fn declaration_is_handle(checker: &mut Checker, declaration: P<Node>) -> bool {
    if is_handle_declaration(checker, declaration) {
        return true;
    }
    if declaration.kind() == Kind::ClassDeclaration
        && nominal_behaviours::body_class(checker, declaration)
    {
        return true;
    }
    if declaration.kind() != Kind::InterfaceDeclaration {
        return false;
    }
    inheritance::declarations_above(checker, declaration)
        .into_iter()
        .any(|above| {
            is_handle_declaration(checker, above)
                || (above.kind() == Kind::ClassDeclaration
                    && nominal_behaviours::body_class(checker, above))
        })
}

fn type_is_remote_handle(checker: &mut Checker, ty: P<Type>) -> bool {
    if ty
        .flags()
        .intersects(TypeFlags::Union | TypeFlags::Intersection)
    {
        return ty
            .types()
            .iter()
            .copied()
            .any(|member| type_is_remote_handle(checker, member));
    }
    if ty.flags().intersects(TypeFlags::TypeParameter)
        && let Some(constraint) = checker.get_base_constraint_of_type_exported(ty)
        && constraint != ty
        && type_is_remote_handle(checker, constraint)
    {
        return true;
    }
    let Some(symbol) = ty.symbol() else {
        return false;
    };
    let symbol = element_types::canonical_symbol(checker, symbol);
    symbol
        .declarations()
        .iter()
        .copied()
        .any(|declaration| declaration_is_handle(checker, declaration))
}

fn node_declared_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if tsrs_ast::is_identifier(node) {
        let symbol = use_symbol(checker, node)?;
        let symbol = element_types::canonical_symbol(checker, symbol);
        return Some(element_types::symbol_type(checker, symbol));
    }
    if (tsrs_ast::is_property_access_expression(node)
        || tsrs_ast::is_element_access_expression(node))
        && let Some(symbol) = declared_symbol(checker, node)
    {
        return Some(element_types::symbol_type(checker, symbol));
    }
    Some(element_types::type_at(checker, node))
}

fn node_type_is_handle(checker: &mut Checker, node: P<Node>) -> bool {
    node_declared_type(checker, node).is_some_and(|ty| type_is_remote_handle(checker, ty))
}

fn alias_initializer(symbol: P<Symbol>, use_: P<Node>) -> Option<P<Node>> {
    let declaration = symbol.value_declaration()?;
    if !tsrs_ast::is_variable_declaration(declaration) {
        return None;
    }
    let initializer = declaration.initializer()?;
    super::super::initialized::initialized_before(declaration, use_).then_some(initializer)
}

type CurrentFallback<'a> = dyn FnMut(&mut Checker, P<Node>) -> Option<P<Node>> + 'a;

fn current_local_class(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
) -> Option<P<Node>> {
    current_class(checker, node, |checker, node| fallback(checker, node))
}

fn remote_expression(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
    seen: &mut HashSet<P<Node>>,
) -> bool {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    if !seen.insert(node) {
        return false;
    }
    let answer = remote_expression_inner(checker, node, fallback, seen);
    seen.remove(&node);
    answer
}

fn property_value_is_remote(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
    seen: &mut HashSet<P<Node>>,
) -> bool {
    let Some(symbol) = declared_symbol(checker, node) else {
        return false;
    };
    let [declaration] = symbol.declarations() else {
        return false;
    };
    let declaration = *declaration;
    if declaration.kind() == Kind::PropertyAssignment
        || declaration.kind() == Kind::PropertyDeclaration
    {
        return declaration
            .initializer()
            .is_some_and(|value| remote_expression(checker, value, fallback, seen));
    }
    if declaration.kind() == Kind::ShorthandPropertyAssignment {
        if let Some(value) = declaration
            .as_shorthand_property_assignment()
            .object_assignment_initializer()
        {
            return remote_expression(checker, value, fallback, seen);
        }
        let Some(value) = checker.get_shorthand_assignment_value_symbol(Some(declaration)) else {
            return false;
        };
        if let Some(initializer) = alias_initializer(value, declaration) {
            return remote_expression(checker, initializer, fallback, seen);
        }
        let canonical = element_types::canonical_symbol(checker, value);
        if canonical.flags().intersects(SymbolFlags::Class) {
            return false;
        }
        let ty = element_types::symbol_type(checker, canonical);
        return type_is_remote_handle(checker, ty);
    }
    false
}

fn remote_expression_inner(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
    seen: &mut HashSet<P<Node>>,
) -> bool {
    if node.kind() == Kind::ThisKeyword || node.kind() == Kind::SuperKeyword {
        return false;
    }
    if tsrs_ast::is_new_expression(node)
        || tsrs_ast::is_object_literal_expression(node)
        || tsrs_ast::is_array_literal_expression(node)
        || tsrs_ast::is_arrow_function(node)
        || tsrs_ast::is_function_expression(node)
        || tsrs_ast::is_class_expression(node)
    {
        return false;
    }
    let handle = node_type_is_handle(checker, node);
    if handle && current_local_class(checker, node, fallback).is_some() {
        return false;
    }
    if tsrs_ast::is_identifier(node) {
        let Some(symbol) = use_symbol(checker, node) else {
            return false;
        };
        let canonical = element_types::canonical_symbol(checker, symbol);
        if canonical.flags().intersects(SymbolFlags::Class) {
            return false;
        }
        if let Some(initializer) = alias_initializer(symbol, node) {
            return remote_expression(checker, initializer, fallback, seen);
        }
        return handle;
    }
    if tsrs_ast::is_property_access_expression(node) || tsrs_ast::is_element_access_expression(node)
    {
        if property_value_is_remote(checker, node, fallback, seen) {
            return true;
        }
        let base = if tsrs_ast::is_property_access_expression(node) {
            node.as_property_access_expression().expression()
        } else {
            node.as_element_access_expression().expression()
        };
        if remote_expression(checker, base, fallback, seen) {
            return true;
        }
        return handle;
    }
    if tsrs_ast::is_call_expression(node) {
        if let Some(callee) = node.expression()
            && remote_expression(checker, callee, fallback, seen)
        {
            return true;
        }
        return handle;
    }
    if tsrs_ast::is_conditional_expression(node) {
        let conditional = node.as_conditional_expression();
        return remote_expression(checker, conditional.when_true(), fallback, seen)
            || remote_expression(checker, conditional.when_false(), fallback, seen);
    }
    if tsrs_ast::is_binary_expression(node) {
        let binary = node.as_binary_expression();
        let operator = binary.operator_token().kind();
        if operator == Kind::BarBarToken
            || operator == Kind::QuestionQuestionToken
            || operator == Kind::AmpersandAmpersandToken
            || operator == Kind::CommaToken
            || tsrs_ast::is_assignment_operator(operator)
        {
            return remote_expression(checker, binary.left(), fallback, seen)
                || remote_expression(checker, binary.right(), fallback, seen);
        }
        return handle;
    }
    if tsrs_ast::is_await_expression(node) {
        return node
            .expression()
            .is_some_and(|inner| remote_expression(checker, inner, fallback, seen));
    }
    handle
}

fn enclosing_body_class(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let mut current = node.parent();
    while let Some(parent) = current {
        if tsrs_ast::is_class_like(parent) {
            return nominal_behaviours::body_class(checker, parent).then_some(parent);
        }
        current = parent.parent();
    }
    None
}

fn local_owner_class(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
    seen: &mut HashSet<P<Node>>,
) -> Option<P<Node>> {
    let node = wrappers::skip_outer_expressions(node, wrappers::ANY);
    if !seen.insert(node) {
        return None;
    }
    let answer = local_owner_class_inner(checker, node, fallback, seen);
    seen.remove(&node);
    answer
}

fn local_owner_class_inner(
    checker: &mut Checker,
    node: P<Node>,
    fallback: &mut CurrentFallback<'_>,
    seen: &mut HashSet<P<Node>>,
) -> Option<P<Node>> {
    if let Some(class) = current_local_class(checker, node, fallback) {
        return Some(class);
    }
    if tsrs_ast::is_identifier(node) {
        if let Some((_, initializer)) = held_literal::constant_at(checker, node) {
            return local_owner_class(checker, initializer, fallback, seen);
        }
        let symbol = use_symbol(checker, node)?;
        let declarations = symbol.declarations();
        if let [declaration] = declarations
            && tsrs_ast::is_function_like_declaration(*declaration)
        {
            return enclosing_body_class(checker, *declaration);
        }
        return None;
    }
    if tsrs_ast::is_property_access_expression(node) || tsrs_ast::is_element_access_expression(node)
    {
        let base = if tsrs_ast::is_property_access_expression(node) {
            node.as_property_access_expression().expression()
        } else {
            node.as_element_access_expression().expression()
        };
        return local_owner_class(checker, base, fallback, seen);
    }
    if tsrs_ast::is_call_expression(node) {
        let callee = node.expression()?;
        return local_owner_class(checker, callee, fallback, seen);
    }
    if tsrs_ast::is_object_literal_expression(node)
        || tsrs_ast::is_array_literal_expression(node)
        || tsrs_ast::is_arrow_function(node)
        || tsrs_ast::is_function_expression(node)
        || tsrs_ast::is_class_expression(node)
        || tsrs_ast::is_new_expression(node)
    {
        return enclosing_body_class(checker, node);
    }
    None
}

fn declaration_origin(checker: &mut Checker, declaration: P<Node>) -> DeclOrigin {
    let mut current = Some(declaration);
    while let Some(node) = current {
        if tsrs_ast::is_static(node) {
            return DeclOrigin::Local;
        }
        if is_handle_declaration(checker, node) {
            return DeclOrigin::Handle;
        }
        if tsrs_ast::is_class_like(node) {
            return if nominal_behaviours::body_class(checker, node) {
                DeclOrigin::Behavior(node)
            } else {
                DeclOrigin::Local
            };
        }
        if node.kind() == Kind::InterfaceDeclaration {
            return DeclOrigin::Local;
        }
        current = node.parent();
    }
    DeclOrigin::Local
}

fn local_declarations(
    checker: &mut Checker,
    receiver: P<Node>,
    declarations: &[P<Node>],
    fallback: &mut CurrentFallback<'_>,
) -> bool {
    let mut current: Option<Option<P<Node>>> = None;
    for &declaration in declarations {
        match declaration_origin(checker, declaration) {
            DeclOrigin::Handle => return false,
            DeclOrigin::Behavior(owner) => {
                let class = match current {
                    Some(class) => class,
                    None => {
                        let class = current_local_class(checker, receiver, fallback);
                        current = Some(class);
                        class
                    }
                };
                let class = match class {
                    Some(class) => Some(class),
                    None => {
                        let mut seen = HashSet::default();
                        if remote_expression(checker, receiver, fallback, &mut seen) {
                            return false;
                        }
                        let mut seen = HashSet::default();
                        local_owner_class(checker, receiver, fallback, &mut seen)
                    }
                };
                let Some(class) = class else {
                    return false;
                };
                if !inheritance::is_or_extends(checker, class, owner) {
                    return false;
                }
            }
            DeclOrigin::Local => {
                if !matches!(current, Some(Some(_))) {
                    let mut seen = HashSet::default();
                    if remote_expression(checker, receiver, fallback, &mut seen) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

pub(super) fn local_members(checker: &mut Checker, receiver: P<Node>, symbol: P<Symbol>) -> bool {
    local_declarations(checker, receiver, symbol.declarations(), &mut |_, _| None)
}

/// Early whole-source calls run before a registration scope exists; reuse one
/// lazy use-site census per CalledBodies, never a full scan per access.
pub(super) fn local_with_sites(
    checker: &mut Checker,
    receiver: P<Node>,
    declarations: &[P<Node>],
    sites: &mut Option<UseSites>,
    nodes: &[P<Node>],
) -> bool {
    let mut fallback = |checker: &mut Checker, receiver: P<Node>| {
        sites
            .get_or_insert_with(|| UseSites::new(nodes))
            .running_behaviour(checker, receiver)
    };
    local_declarations(checker, receiver, declarations, &mut fallback)
}

/// Value flow reads a declared field only when its initializer or subsequent
/// writes may belong to the current program. An independent behaviour storage
/// reference must answer unknown, not the field declaration's value.
pub fn local_value_symbol(checker: &mut Checker, access: P<Node>) -> Option<P<Symbol>> {
    let access = MemberAccess::checked(access, checker)?;
    let symbol = access.symbol(checker)?;
    local_members(checker, access.expression(), symbol).then_some(symbol)
}

pub(super) fn interface_only(checker: &mut Checker, receiver: P<Node>) -> bool {
    let ty = element_types::type_at(checker, receiver);
    let ty = checker.get_non_nullable_type(ty);
    ty.symbol().is_some_and(|symbol| {
        let declarations = symbol.declarations();
        !declarations.is_empty()
            && declarations.iter().all(|d| {
                d.kind() == Kind::InterfaceDeclaration || is_handle_declaration(checker, *d)
            })
    })
}
