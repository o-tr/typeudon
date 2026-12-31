//! A method held or passed as a value. ECMAScript gives the function without its receiver, so a
//! method that reads no `this` or `super` is one function for each class that declares it.

use super::held_as::read_holder;
use super::inheritance::Extends;
use super::registration::SymbolAt;
use super::value_flow::is_held;
use super::*;
use crate::wrappers;

/// Whether `node` is the argument of the `nameof` intrinsic: it is read as syntax, and no value
/// of it is held.
pub fn is_nameof_argument(checker: &mut Checker, node: P<Node>) -> bool {
    let mut node = node;
    while let Some(parent) = node.parent() {
        if parent.kind() != Kind::ParenthesizedExpression {
            return parent.kind() == Kind::CallExpression
                && checker
                    .get_resolved_signature_exported(parent)
                    .declaration()
                    .is_some_and(super::nameof::is_intrinsic);
        }
        node = parent;
    }
    false
}

/// The member symbol of a method of a class or interface of the program that `node` reads as a
/// value. Of a behaviour, whose base is `behaviour`, only one read from `this`: that is the one
/// object of it that the program is.
pub fn method_read(
    checker: &mut Checker,
    node: P<Node>,
    in_program: impl Fn(P<Node>) -> bool,
    behaviour: Option<P<Node>>,
) -> Option<P<tsrs_ast::Symbol>> {
    if node.kind() != Kind::PropertyAccessExpression
        || node
            .as_property_access_expression()
            .question_dot_token()
            .is_some()
        || !is_held(node)
        || is_nameof_argument(checker, node)
    {
        return None;
    }
    let access = node.as_property_access_expression();
    let by_this = access.expression().kind() == Kind::ThisKeyword;
    let symbol = checker.symbol_at(access.name())?;
    let declarations = symbol.declarations();
    let method = !declarations.is_empty()
        && declarations.iter().all(|declaration| {
            matches!(
                declaration.kind(),
                Kind::MethodDeclaration | Kind::MethodSignature
            ) && !super::method_fields::is_slot(*declaration)
                && in_program(*declaration)
                && declaration
                    .parent()
                    .is_some_and(|owner| match owner.kind() {
                        Kind::InterfaceDeclaration => true,
                        Kind::ClassDeclaration => {
                            is_plain_class(checker, owner, &in_program)
                                || by_this
                                    && behaviour.is_some_and(|base| {
                                        super::inheritance::is_or_extends(checker, owner, base)
                                    })
                        }
                        _ => false,
                    })
        });
    method.then_some(symbol)
}

/// The host class every behaviour of the program extends.
pub fn behaviour_base(trusted: &[(P<Node>, super::HostSymbol)]) -> Option<P<Node>> {
    trusted
        .iter()
        .find(|(_, symbol)| *symbol == super::HostSymbol::TypeUdonBehaviour)
        .map(|(declaration, _)| *declaration)
}

/// Whether `class` and the classes above it are classes of the program with no decorator, as no
/// behaviour and no subclass of a library class is: only a method of those is held as a value.
pub fn is_plain_class(
    checker: &mut Checker,
    class: P<Node>,
    in_program: &impl Fn(P<Node>) -> bool,
) -> bool {
    let chain = super::inheritance::chain(checker, class);
    let ends = chain
        .last()
        .is_some_and(|&last| super::inheritance::extends(checker, last) == Extends::Nothing);
    ends && chain
        .iter()
        .all(|&next| next.decorators().is_empty() && (next == class || in_program(next)))
}

/// Whether the body of `method` reads the `this` or `super` of the call.
pub fn reads_receiver(method: P<Node>) -> bool {
    fn walk(node: P<Node>) -> bool {
        match node.kind() {
            Kind::ThisKeyword | Kind::SuperKeyword => true,
            Kind::FunctionDeclaration
            | Kind::FunctionExpression
            | Kind::ClassDeclaration
            | Kind::ClassExpression => false,
            _ => node.for_each_child(&mut walk),
        }
    }
    method.for_each_child(&mut walk)
}

/// Whether a value of `ty` is kept only as some object: `unknown`, `object`, `{}`.
pub fn names_no_function(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.flags()
        .intersects(TypeFlags::Unknown | TypeFlags::NonPrimitive)
        || (ty.flags().intersects(TypeFlags::Object)
            && checker.get_properties_of_type_exported(ty).is_empty()
            && checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .is_empty())
}

/// Whether a module function must supply its own signature for this read.
/// A context with the very same type provides no separate signature to register.
pub(super) fn own_signature_read(
    checker: &mut Checker,
    node: P<Node>,
    in_program: impl Fn(P<Node>) -> bool,
) -> bool {
    node.kind() == Kind::Identifier
        && is_held(node)
        && declared_function(checker, node).is_some_and(|declaration| {
            declaration.name() != Some(node)
                && declaration.type_parameters().is_empty()
                && in_program(declaration)
        })
        && read_context(checker, node).is_none_or(|context| {
            context == checker.type_at(node) || names_no_function(checker, context)
        })
}

/// The type expected of the value `node` reads: in `{ name }`, that of the property.
pub fn read_context(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    match shorthand_context(checker, node) {
        Some(property) => property,
        None => read_holder(checker, node),
    }
}

/// For the name of `{ name }`, the type TypeScript expects of the property; `None` for any
/// other node.
pub(super) fn shorthand_context(checker: &mut Checker, node: P<Node>) -> Option<Option<P<Type>>> {
    let object = node
        .parent()
        .filter(|parent| {
            parent.kind() == Kind::ShorthandPropertyAssignment && parent.name() == Some(node)
        })
        .and_then(|parent| parent.parent())?;
    let context = checker
        .get_contextual_type_exported(object, tsrs_checker::ContextFlags::None)
        .and_then(|context| checker.get_property_of_type_exported(context, node.text()));
    Some(context.map(|property| checker.get_type_of_symbol_exported(property)))
}

/// The symbol whose value `node` reads: of the name in `{ name }`, not the property's.
pub fn read_symbol(checker: &mut Checker, node: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
    super::registration::use_symbol(checker, node)
}

/// The module function `node` names.
fn declared_function(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    let declaration = read_symbol(checker, node)?.value_declaration()?;
    (declaration.kind() == Kind::FunctionDeclaration
        && declaration
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::SourceFile)
        && declaration.body().is_some())
    .then_some(declaration)
}

/// Whether `callee` names a method, a module function or a function of the host, so that the
/// call is one of the declaration and no call through a value, whatever signatures values of its
/// type are held as.
pub fn is_declared_callee(
    checker: &mut Checker,
    callee: P<Node>,
    in_program: impl Fn(P<Node>) -> bool,
) -> bool {
    let mut callee = callee;
    callee = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
    match callee.kind() {
        Kind::Identifier => {
            declared_function(checker, callee).is_some() || of_host(checker, callee, &in_program)
        }
        Kind::PropertyAccessExpression => {
            let name = callee.as_property_access_expression().name();
            of_host(checker, name, &in_program)
                || super::called_body::declared_symbol(checker, callee).is_some_and(|symbol| {
                    !symbol.declarations().is_empty()
                        && symbol.declarations().iter().all(|declaration| {
                            !super::method_fields::is_slot(*declaration)
                                && matches!(
                                    declaration.kind(),
                                    Kind::MethodDeclaration | Kind::MethodSignature
                                )
                                && declaration.parent().is_some_and(|owner| {
                                    matches!(
                                        owner.kind(),
                                        Kind::ClassDeclaration | Kind::InterfaceDeclaration
                                    )
                                })
                        })
                })
        }
        _ => false,
    }
}

/// Whether `name` is a function or method that the host alone declares. The program stores no
/// value in one, however it spells the object around it (`declare const console: { log(..) }`).
fn of_host(checker: &mut Checker, name: P<Node>, in_program: &impl Fn(P<Node>) -> bool) -> bool {
    checker.symbol_at(name).is_some_and(|symbol| {
        symbol
            .flags()
            .intersects(SymbolFlags::Function | SymbolFlags::Method)
            && !symbol.declarations().is_empty()
            && !symbol.declarations().iter().copied().any(in_program)
    })
}
