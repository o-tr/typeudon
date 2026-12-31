//! The constructors of the Error subclasses. An Error is a cell with a class tag, so a constructor
//! body is a function of the allocated cell: `new C(a)` calls it on a fresh cell, `super(..)` calls
//! the constructor above on the same cell, and the library's `super(message)` writes the message.
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::{ERROR_MESSAGE_FIELD, ERROR_NAME_FIELD};

/// The offset of the `constructor` keyword, which is the identity of the function the
/// constructor becomes.
pub fn identity(source: &str, constructor: P<Node>) -> Option<u32> {
    let start = constructor.modifiers().and_then(|modifiers| {
        modifiers
            .nodes()
            .last()
            .and_then(|modifier| modifier.global_end())
    });
    let start = match start {
        Some(start) => start,
        None => constructor.global_pos()?,
    };
    Some(tsrs_scanner::skip_trivia(source, start))
}

/// The nodes of `root`, each with whether an arrow function lies between it and `root`. What a
/// function expression or a class holds has a `this` of its own and is left out.
fn own_nodes(root: P<Node>) -> Vec<(P<Node>, bool)> {
    let mut nodes = Vec::new();
    let mut pending = vec![(root, false)];
    while let Some((node, arrow)) = pending.pop() {
        nodes.push((node, arrow));
        node.for_each_child(&mut |child| {
            if !matches!(
                child.kind(),
                Kind::FunctionExpression
                    | Kind::FunctionDeclaration
                    | Kind::ClassExpression
                    | Kind::ClassDeclaration
            ) {
                pending.push((child, arrow || child.kind() == Kind::ArrowFunction));
            }
            false
        });
    }
    nodes
}

/// Whether the body of `constructor` can be a function of the cell.
pub(super) fn is_function_of_cell(constructor: P<Node>) -> bool {
    if constructor.body().is_none()
        || !(constructor.modifier_flags() & !ModifierFlags::Public).is_empty()
        || !constructor.type_parameters().is_empty()
        || constructor.parameters().iter().any(|parameter| {
            parameter
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier)
                || parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_some()
                || !parameter.decorators().is_empty()
        })
    {
        return false;
    }
    own_nodes(constructor)
        .into_iter()
        .all(|(node, arrow)| match node.kind() {
            // Only the statement `super(..);`: what the call evaluates to has no form here.
            Kind::SuperKeyword => node.parent().is_some_and(|call| {
                !arrow
                    && call.kind() == Kind::CallExpression
                    && call.expression() == Some(node)
                    && call
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
                    && call
                        .arguments()
                        .iter()
                        .all(|argument| argument.kind() != Kind::SpreadElement)
            }),
            // A constructor that returns a value replaces the object `new` builds.
            Kind::ReturnStatement => arrow || node.expression().is_none(),
            Kind::ThisType | Kind::MetaProperty => false,
            _ => true,
        })
}

/// Whether nothing in `node` can hand the object to other code: every `this` in it only names a
/// property that holds data.
pub(super) fn keeps_this(checker: &mut Checker, node: P<Node>) -> bool {
    own_nodes(node)
        .into_iter()
        .filter(|(node, _)| node.kind() == Kind::ThisKeyword)
        .all(|(this, _)| {
            this.parent().is_some_and(|access| {
                access.kind() == Kind::PropertyAccessExpression
                    && access.expression() == Some(this)
                    && crate::check::called_body::declared_symbol(checker, access).is_some_and(
                        |symbol| {
                            symbol.declarations().iter().all(|declaration| {
                                matches!(
                                    declaration.kind(),
                                    Kind::PropertyDeclaration
                                        | Kind::Parameter
                                        | Kind::PropertySignature
                                )
                            })
                        },
                    )
            })
        })
}

/// Whether every `super(..)` is a statement of the body itself, so that the parameter properties
/// can be assigned after it.
pub(super) fn calls_super_in_its_body(constructor: P<Node>) -> bool {
    let body = constructor.body();
    own_nodes(constructor)
        .into_iter()
        .filter(|(node, _)| node.kind() == Kind::SuperKeyword)
        .all(|(keyword, _)| {
            keyword
                .parent()
                .and_then(|call| call.parent())
                .and_then(|statement| statement.parent())
                == body
        })
}

/// Records what the normalization needs to write each constructor as a function: the functions,
/// the calls `super(..)` makes and the properties the constructors write.
pub(super) fn record(
    checker: &mut Checker,
    source: &str,
    error_members: &[(P<Node>, BuiltinMember)],
    subclasses: &[Subclass],
    checked: &mut CheckedSource,
) {
    for class in subclasses {
        let Some(constructor) = class.constructor else {
            continue;
        };
        let owner = identity(source, constructor).map(InstancePosition::authored);
        if let Some(owner) = owner {
            checked.project_calls.error_members.insert(owner);
            // Inherited fields belong to the base constructor's proof. Parameter
            // properties have their own generated store on return from super.
            let pending = class
                .fields
                .iter()
                .filter(|field| {
                    field.initial.is_none() && field.declaration.parent() == constructor.parent()
                })
                .map(|field| field.slot)
                .collect();
            checked
                .project_calls
                .error_constructor_members
                .insert(owner, pending);
        }
        // The nearest constructor above, which `super(..)` runs.
        let above = class
            .parent
            .and_then(|tag| constructor_of(subclasses, tag))
            .and_then(|constructor| identity(source, constructor))
            .map(InstancePosition::authored);
        // A parameter property is assigned as soon as `super` returns.
        for field in &class.fields {
            if field.declaration.kind() == Kind::Parameter
                && field.declaration.parent() == Some(constructor)
                && let Some(name) = field.declaration.name()
                && let Some(start) = name.global_pos()
            {
                checked.project_calls.error_parameter_properties.insert(
                    InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)),
                    BuiltinMember::ErrorField(field.slot, field.kind),
                );
            }
        }
        for (node, _) in own_nodes(constructor) {
            match node.kind() {
                Kind::CallExpression
                    if node
                        .expression()
                        .is_some_and(|callee| callee.kind() == Kind::SuperKeyword) =>
                {
                    record_super(checker, source, node, owner, above, checked);
                }
                Kind::BinaryExpression => {
                    record_write(checker, source, node, error_members, checked)
                }
                _ => {}
            }
        }
    }
}

fn record_super(
    checker: &mut Checker,
    source: &str,
    call: P<Node>,
    owner: Option<InstancePosition>,
    above: Option<InstancePosition>,
    checked: &mut CheckedSource,
) {
    let Some(site) = crate::site::Site::of_tsrs_expr(source, call) else {
        return;
    };
    if let Some(function) = above {
        checked
            .project_calls
            .error_init_calls
            .insert(site, function);
        if let Some(owner) = owner {
            checked.project_calls.error_super_owners.insert(site, owner);
        }
        return;
    }
    let message = match *call.arguments() {
        [] => None,
        [argument] => {
            let ty = crate::check::element_types::type_at(checker, argument);
            Some(checker.get_non_nullable_type(ty) != ty)
        }
        // The options of the library's constructor have no cell; the call stays as written and
        // the lowering refuses it.
        _ => return,
    };
    checked
        .project_calls
        .error_super_messages
        .insert(site, message);
    if let Some(owner) = owner {
        checked.project_calls.error_super_owners.insert(site, owner);
    }
}

/// `this.name = ..` and `this.message = ..` write the cells a subclass field would.
fn record_write(
    checker: &mut Checker,
    source: &str,
    node: P<Node>,
    error_members: &[(P<Node>, BuiltinMember)],
    checked: &mut CheckedSource,
) {
    let binary = node.as_binary_expression();
    let target = binary.left();
    if !tsrs_ast::is_assignment_operator(binary.operator_token().kind())
        || target.kind() != Kind::PropertyAccessExpression
        || target
            .expression()
            .is_none_or(|object| object.kind() != Kind::ThisKeyword)
    {
        return;
    }
    let name = target.as_property_access_expression().name();
    let Some(symbol) = crate::check::called_body::declared_symbol(checker, target) else {
        return;
    };
    let cell = error_members
        .iter()
        .find(|(declaration, _)| symbol.declarations() == [*declaration])
        .map(|(_, member)| match member {
            BuiltinMember::ErrorName => ERROR_NAME_FIELD,
            _ => ERROR_MESSAGE_FIELD,
        });
    if let Some(cell) = cell
        && let Some(site) = crate::site::Site::of_tsrs(source, name)
    {
        checked
            .host_calls
            .builtin_members
            .insert(site, BuiltinMember::ErrorField(cell, ScalarKind::String));
    }
}
