//! Whether a binding has its value wherever a use of it runs.

use tsrs_ast::{Kind, Node};
use tsrs_checker::Checker;
use tsrs_core::P;

/// A runtime parameter has an actual function-like declaration as its owner.
/// Other symbol value declarations (including variables whose initializer is
/// not a held literal) have no parameter readiness fact.
fn parameter_function(declaration: P<Node>) -> Option<P<Node>> {
    (declaration.kind() == Kind::Parameter)
        .then(|| declaration.parent())
        .flatten()
        .filter(|function| tsrs_ast::is_function_like_declaration(*function))
}

fn within_function_body(function: P<Node>, use_: P<Node>) -> bool {
    function.body().is_some_and(|body| {
        std::iter::successors(Some(use_), |node| node.parent()).any(|node| node == body)
    })
}

/// A use in a function body (including its nested closures) can run only after
/// the parameter list has bound every parameter. Another parameter's initializer
/// can instead run before this one is bound, including via an immediate call.
pub(super) fn parameter_initialized_in_body(declaration: P<Node>, use_: P<Node>) -> bool {
    parameter_function(declaration).is_some_and(|function| within_function_body(function, use_))
}

/// The ordinary parameter has been bound either before the body runs or before
/// a later parameter's initializer runs. An earlier default (even an immediate
/// nested call) has no such proof; a same-parameter initializer is not bound yet.
pub(super) fn parameter_initialized_before(declaration: P<Node>, use_: P<Node>) -> bool {
    let Some(function) = parameter_function(declaration) else {
        return false;
    };
    if within_function_body(function, use_) {
        return true;
    }
    let parameters = function.parameters();
    let Some(position) = parameters
        .iter()
        .position(|&parameter| parameter == declaration)
    else {
        return false;
    };
    let Some(later) = std::iter::successors(Some(use_), |node| node.parent())
        .find(|node| node.parent() == Some(function))
    else {
        return false;
    };
    parameters
        .iter()
        .skip(position + 1)
        .any(|&parameter| parameter == later)
        && later.initializer().is_some_and(|initializer| {
            std::iter::successors(Some(use_), |node| node.parent()).any(|node| node == initializer)
        })
}

/// Whether `use_` can only run after `declaration` (of a variable or an enum) has given its
/// binding a value. A declaration of the module is not asked about the position: the module
/// evaluation refuses a program that reads it early, calls included (`module_evaluation`).
pub fn initialized_before(declaration: P<Node>, use_: P<Node>) -> bool {
    let statement = match declaration.kind() {
        Kind::VariableDeclaration => super::value_flow::order::declaration_statement(declaration),
        Kind::EnumDeclaration => Some(declaration),
        _ => None,
    };
    let Some(scope) = statement.and_then(|statement| statement.parent()) else {
        return false;
    };
    if scope.kind() == Kind::SourceFile {
        return true;
    }
    // Why only a block: a `case` can be entered below the declaration.
    if scope.kind() != Kind::Block {
        return false;
    }
    let mut current = use_;
    while current != scope {
        // A function declaration is hoisted, so a statement above the declaration can call it.
        let Some(parent) = current
            .parent()
            .filter(|_| current.kind() != Kind::FunctionDeclaration)
        else {
            return false;
        };
        current = parent;
    }
    // A later declarator of the same statement runs after this one.
    use_.pos() >= declaration.end()
}

/// Whether nothing can call `closure` before the local `const` `declaration` is initialized: its
/// initializer only stores the function, in the binding or in an object or array it creates, which
/// nothing else names yet. A function written inside such a function runs when that one does.
pub fn owns_delayed_capture(checker: &mut Checker, declaration: P<Node>, closure: P<Node>) -> bool {
    if !tsrs_ast::is_var_const(declaration)
        || !declaration
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        || super::module_evaluation::module_owned_declaration(declaration)
    {
        return false;
    }
    let Some(list) = declaration
        .parent()
        .filter(|parent| parent.kind() == Kind::VariableDeclarationList)
    else {
        return false;
    };
    if list.as_variable_declaration_list().declarations().nodes() != [declaration]
        || !list.parent().is_some_and(|statement| {
            statement.kind() == Kind::VariableStatement
                && statement
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::Block)
        })
    {
        return false;
    }
    let mut stored = closure;
    let mut current = closure;
    while let Some(parent) = current.parent() {
        if parent == declaration {
            break;
        }
        if tsrs_ast::is_function_like(parent) {
            stored = parent;
        }
        current = parent;
    }
    if !crate::check::value_methods::is_function_expression(checker, stored)
        || !super::registration::function_tags::plain_function(stored)
    {
        return false;
    }
    let mut node = stored;
    while let Some(parent) = node.parent() {
        match parent.kind() {
            Kind::VariableDeclaration => {
                return parent == declaration && parent.initializer() == Some(node);
            }
            Kind::ParenthesizedExpression
            | Kind::SatisfiesExpression
            | Kind::ArrayLiteralExpression
            | Kind::ObjectLiteralExpression => {}
            Kind::PropertyAssignment if parent.initializer() == Some(node) => {}
            Kind::ConditionalExpression
                if parent.as_conditional_expression().condition() != node => {}
            _ => return false,
        }
        node = parent;
    }
    false
}
