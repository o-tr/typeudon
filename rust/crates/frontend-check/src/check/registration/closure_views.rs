//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::super::this_binding::{self, This};
use super::*;
use crate::check::module_evaluation::module_owned_declaration;
use crate::check::value_flow::enclosing_function;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// Whether `declaration` is a constant that a literal initializes and whose declared type is the
/// literal's own primitive (the primitive, a literal type of it or a union of them), so that a
/// read of it can be written as the literal. Why not any type the literal is assignable to: the
/// read has to have the type of the literal it is replaced by (`number | undefined` would be held
/// with a presence the literal has not), so the constant keeps being a capture otherwise. An enum
/// type is not the primitive.
pub fn literal_constant(checker: &mut Checker, declaration: P<Node>) -> bool {
    let Some(initializer) = crate::check::held_literal::constant_initializer(declaration) else {
        return false;
    };
    let primitive = match initializer.kind() {
        Kind::NumericLiteral => TypeFlags::Number | TypeFlags::NumberLiteral,
        Kind::StringLiteral => TypeFlags::String | TypeFlags::StringLiteral,
        Kind::TrueKeyword | Kind::FalseKeyword => TypeFlags::Boolean | TypeFlags::BooleanLiteral,
        _ => return false,
    };
    let Some(symbol) = declaration
        .name()
        .filter(|name| name.kind() == Kind::Identifier)
        .and_then(|name| checker.get_symbol_at_location_exported(name))
    else {
        return false;
    };
    let ty = crate::check::element_types::symbol_type(checker, symbol);
    let arms: Vec<P<Type>> = if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    arms.iter().all(|arm| {
        arm.flags().intersects(primitive) && !arm.flags().intersects(TypeFlags::EnumLike)
    })
}

/// Which object a `this` inside an arrow function is.
pub enum ThisOwner {
    /// A function written inside the arrow binds it.
    Inside,
    /// A static member (or static initializer) holds the arrow: its `this` is the receiver class
    /// identity the static lowering resolves, not a run-time owner object.
    Static,
    /// An instance member of this top-level class declaration holds the arrow.
    Outside(P<Node>),
    /// Anything else: an unsupported member, a class expression or a class declared in a function.
    Unsupported,
}

/// The binding of `this` at `node`, which is inside the arrow function `arrow`.
pub fn this_owner(node: P<Node>, arrow: P<Node>) -> ThisOwner {
    let container = this_binding::container(node);
    // A slot is a method, so it binds its own `this`; anything else found below `arrow` is a
    // function written inside it.
    let mut above = container.parent();
    while let Some(current) = above {
        if current == arrow {
            return ThisOwner::Inside;
        }
        above = current.parent();
    }
    match this_binding::this_at(node) {
        This::Class { .. } => ThisOwner::Static,
        This::Instance { class, .. }
            if class.kind() == Kind::ClassDeclaration
                && class
                    .parent()
                    .is_some_and(|root| root.kind() == Kind::SourceFile) =>
        {
            ThisOwner::Outside(class)
        }
        This::Instance { .. } | This::Neither => ThisOwner::Unsupported,
    }
}

fn owner_function(function: P<Node>) -> bool {
    function.kind() == Kind::ArrowFunction || crate::check::method_fields::is_slot(function)
}

/// The lexical receiver is actually read by a held function, not merely a
/// method call or a direct non-value arrow. Reuse the capture binding rule.
pub(in crate::check) fn captured_owner_at(checker: &mut Checker, node: P<Node>) -> bool {
    let container = this_binding::container(node);
    let mut parent = node.parent();
    while let Some(function) = parent {
        if function == container {
            break;
        }
        if owner_function(function)
            && materialized_owner_function(checker, function)
            && matches!(this_owner(node, function), ThisOwner::Outside(_))
        {
            return true;
        }
        parent = function.parent();
    }
    false
}

/// Merely supplying an inline callback to a host declaration is not evidence
/// that it is represented as a first-class closure. Preserve the established
/// direct callback/member checks; an authored selected body can hold a value.
fn materialized_owner_function(checker: &mut Checker, mut function: P<Node>) -> bool {
    loop {
        match value_flow::sink(function) {
            value_flow::Sink::Through(parent) => function = parent,
            value_flow::Sink::Argument(call) => {
                return checker
                    .get_resolved_signature_exported(call)
                    .declaration()
                    .is_some_and(|declaration| declaration.body().is_some());
            }
            _ => return value_flow::is_held(function),
        }
    }
}

/// A local that reads its class instance cannot be lifted to a free
/// function, even when every use calls it directly.
pub fn captures_owner(function: P<Node>) -> bool {
    if !owner_function(function) {
        return false;
    }
    let mut nodes = Vec::new();
    crate::check::collect_nodes(function, &mut nodes);
    nodes.into_iter().any(|node| {
        node.kind() == Kind::ThisKeyword
            && matches!(this_owner(node, function), ThisOwner::Outside(_))
    })
}

/// Whether the values of a function expression cannot be tags: it reads a variable of an enclosing
/// lexical scope other than the module (apart from a constant a literal initializes before it), the `this`
/// of the class that holds it or `super`; `arguments` is no binding of the text, and a function
/// that reads it stays a function value in `Registration::captures`. The checks of `Registration::captures`
/// that need the types of the reads decide only whether such a capture is kept; none of them
/// makes a function that reads an enclosing lexical variable free of captures.
pub(in crate::check) fn holds_state(
    checker: &mut Checker,
    function: P<Node>,
    source: &str,
) -> bool {
    holds_state_at(checker, function, source, None)
}

/// A hoisted reference can run before a literal constant that precedes the
/// function's written declaration. Its initialization must also cover that use.
pub(in crate::check) fn holds_state_at(
    checker: &mut Checker,
    function: P<Node>,
    source: &str,
    early_use: Option<P<Node>>,
) -> bool {
    let (Some(start), Some(end)) = (function.global_pos(), function.global_end()) else {
        return true;
    };
    let start = tsrs_scanner::skip_trivia(source, start);
    let mut subtree = Vec::new();
    function.for_each_child(&mut |child| {
        crate::check::collect_nodes(child, &mut subtree);
        false
    });
    for node in subtree {
        if node.global_pos().is_none() || node.global_end().is_none() {
            continue;
        }
        match node.kind() {
            Kind::SuperKeyword => return true,
            Kind::ThisKeyword => {
                if function.kind() != Kind::ArrowFunction
                    || !matches!(
                        this_owner(node, function),
                        ThisOwner::Inside | ThisOwner::Static
                    )
                {
                    return true;
                }
            }
            Kind::Identifier => {
                // A type query observes the declared type, not a runtime read.
                // Both moved function representations authenticate its lexical home.
                if tsrs_ast::is_part_of_type_query(node) {
                    continue;
                }
                if node.parent().is_some_and(|parent| {
                    parent.kind() == Kind::PropertyAccessExpression
                        && parent.as_property_access_expression().name() == node
                }) {
                    continue;
                }
                let Some(declaration) =
                    super::use_symbol(checker, node).and_then(|symbol| symbol.value_declaration())
                else {
                    continue;
                };
                if !matches!(
                    declaration.kind(),
                    Kind::VariableDeclaration
                        | Kind::Parameter
                        | Kind::BindingElement
                        | Kind::FunctionDeclaration
                ) {
                    continue;
                }
                let Some(declared) = declaration.global_pos() else {
                    continue;
                };
                let declared = tsrs_scanner::skip_trivia(source, declared);
                if declared >= start && declared < end {
                    continue;
                }
                if module_owned_declaration(declaration) {
                    continue;
                }
                if literal_constant(checker, declaration)
                    && declaration
                        .global_end()
                        .is_some_and(|declared_end| declared_end <= start)
                    && early_use.is_none_or(|read| {
                        super::super::initialized::initialized_before(declaration, read)
                    })
                {
                    continue;
                }
                return true;
            }
            _ => {}
        }
    }
    false
}
pub fn direct_declaration(declaration: P<Node>, locals: &HashSet<P<Node>>) -> bool {
    tsrs_ast::is_function_declaration(declaration)
        && enclosing_function(declaration).is_some()
        && !locals.contains(&declaration)
}

/// The executor whose resolving parameter `declaration` is, and whether it is the rejecting one.
pub fn resolver_parameter(
    checker: &mut Checker,
    declaration: P<Node>,
    promise: Option<P<tsrs_ast::Symbol>>,
) -> Option<(P<Node>, bool)> {
    let mut executor = declaration
        .parent()
        .filter(|_| declaration.kind() == Kind::Parameter)
        .filter(|function| {
            matches!(
                function.kind(),
                Kind::ArrowFunction | Kind::FunctionExpression
            )
        })?;
    let function = executor;
    let index = function
        .parameters()
        .iter()
        .position(|parameter| *parameter == declaration)?;
    executor = wrappers::outer(executor, wrappers::PARENTHESES);
    let new = executor.parent()?;
    (promise.is_some()
        && index < 2
        && new.kind() == Kind::NewExpression
        && new
            .expression()
            .is_some_and(|callee| checker.symbol_at(callee) == promise))
    .then_some((function, index == 1))
}

/// Whether this reference to a resolving parameter uses the function itself: it is not the
/// callee of a call, not discarded by `void` and not written.
pub fn reads_as_value(node: P<Node>) -> bool {
    !crate::check::is_written(node)
        && node.parent().is_some_and(|parent| {
            !(parent.kind() == Kind::VoidExpression
                || parent.kind() == Kind::CallExpression
                    && parent.as_call_expression().expression() == node
                || parent.kind() == Kind::Parameter && parent.name() == Some(node))
        })
}
