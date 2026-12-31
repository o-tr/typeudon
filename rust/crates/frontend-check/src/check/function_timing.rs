//! When a function runs compared with the code around it: where it is written, only while its
//! caller waits for it, or possibly after that code has gone on. A function not proven to be
//! one of the first two is `Later`.

use super::*;
use crate::check::registration::SymbolAt;
use crate::check::shared_writes::flow::library::Method;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// How the function around the read `node` runs, with the function that declares the variable it
/// reads through, where that is another one which is not run as it is written.
pub(super) fn capture(
    checker: &mut Checker,
    node: P<Node>,
    checked: &mut CheckedSource,
) -> Option<(Runs, Option<P<Node>>)> {
    let mut base = node;
    if let Some(parent) = node.parent()
        && parent.kind() == Kind::PropertyAccessExpression
        && parent.as_property_access_expression().name() == node
    {
        base = parent;
    }
    while matches!(
        base.kind(),
        Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::ParenthesizedExpression
    ) {
        base = base.expression()?;
    }
    if base.kind() != Kind::Identifier {
        return None;
    }
    let symbol = value_symbol(checker, base);
    let declaration = symbol.and_then(|symbol| symbol.declarations().first().copied())?;
    if !matches!(
        declaration.kind(),
        Kind::VariableDeclaration | Kind::BindingElement | Kind::Parameter
    ) || holds_this(declaration)
    {
        return None;
    }
    let home = value_flow::enclosing_function(declaration);
    let mut function = value_flow::enclosing_function(base);
    let mut only_called = false;
    while let Some(current) = function {
        if Some(current) == home {
            break;
        }
        match runs(checker, current, checked) {
            Runs::Later => return Some((Runs::Later, home)),
            Runs::Called => only_called = true,
            Runs::Written => {}
        }
        function = value_flow::enclosing_function(current);
    }
    only_called.then_some((Runs::Called, home))
}

/// The variable or function that the identifier `node` reads. A shorthand property's name is
/// the property's own symbol, not the value's.
fn value_symbol(checker: &mut Checker, node: P<Node>) -> Option<P<Symbol>> {
    super::registration::use_symbol(checker, node)
}

/// Whether `declaration` is `const self = this`, the running behaviour.
fn holds_this(declaration: P<Node>) -> bool {
    declaration.kind() == Kind::VariableDeclaration
        && declaration.type_node().is_none()
        && declaration
            .initializer()
            .is_some_and(|value| value.kind() == Kind::ThisKeyword)
        && declaration
            .parent()
            .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const))
}

/// Whether the body of `function` waits or stops partway: it is `async` or a generator.
pub(super) fn suspends(function: P<Node>) -> bool {
    function.modifier_flags().contains(ModifierFlags::Async)
        || match function.kind() {
            Kind::FunctionExpression => {
                function.as_function_expression().asterisk_token().is_some()
            }
            Kind::FunctionDeclaration => function
                .as_function_declaration()
                .asterisk_token()
                .is_some(),
            Kind::MethodDeclaration => function.as_method_declaration().asterisk_token().is_some(),
            _ => false,
        }
}

/// When a function runs.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Runs {
    /// Where it is written: it is called there, or it is given to a method of a library
    /// collection that calls it before returning.
    Written,
    /// Where it is called: a constant or local function that only code which never waits calls.
    Called,
    /// Possibly after the code around it has gone on.
    Later,
}

fn runs(checker: &mut Checker, function: P<Node>, checked: &mut CheckedSource) -> Runs {
    let Some(key) = function.global_pos() else {
        return Runs::Later;
    };
    if let Some(&known) = checked.functions_run.get(&key) {
        return known;
    }
    let answer = if suspends(function) {
        Runs::Later
    } else if is_run_where_written(checker, function) {
        Runs::Written
    } else if is_only_called(checker, function) {
        Runs::Called
    } else {
        Runs::Later
    };
    checked.functions_run.insert(key, answer);
    answer
}

fn is_run_where_written(checker: &mut Checker, function: P<Node>) -> bool {
    let value = wrappers::outer(function, wrappers::TYPED);
    let Some(call) = value
        .parent()
        .filter(|parent| parent.kind() == Kind::CallExpression)
    else {
        return false;
    };
    let callee = call.as_call_expression().expression();
    if callee == value {
        return true;
    }
    if callee.kind() != Kind::PropertyAccessExpression || call.arguments().first() != Some(&value) {
        return false;
    }
    let name = callee.as_property_access_expression().name();
    array_calls::is_library_collection_method(checker, name)
        && Method::of(name.text()).is_some_and(Method::calls_first_argument)
}

/// The declaration that names `function` for good: a local function, or the constant it
/// initializes.
fn named(function: P<Node>) -> Option<P<Node>> {
    if function.kind() == Kind::FunctionDeclaration {
        return (!function.modifier_flags().contains(ModifierFlags::Export)).then_some(function);
    }
    wrappers::outer(function, wrappers::TYPED)
        .parent()
        .filter(|parent| {
            parent.kind() == Kind::VariableDeclaration
                && parent
                    .parent()
                    .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const))
        })
}

/// Whether `function` is only ever called, by code that runs before the function declaring it
/// goes on: that function itself, one run where written, or another function only ever called
/// so, `function` included.
fn is_only_called(checker: &mut Checker, function: P<Node>) -> bool {
    let Some(home) = value_flow::enclosing_function(function) else {
        return false;
    };
    if suspends(home) {
        return false;
    }
    let mut nodes = Vec::new();
    collect_nodes(home, &mut nodes);
    let mut functions = vec![function];
    let mut next = 0;
    while let Some(&current) = functions.get(next) {
        next += 1;
        let Some(name) = named(current).and_then(|node| node.name()) else {
            return false;
        };
        let Some(symbol) = checker.symbol_at(name) else {
            return false;
        };
        for &node in &nodes {
            if node.kind() != Kind::Identifier
                || node == name
                || node.text() != name.text()
                || value_symbol(checker, node) != Some(symbol)
            {
                continue;
            }
            if value_flow::called_by(node).is_none() {
                return false;
            }
            let mut caller = value_flow::enclosing_function(node);
            while let Some(within) = caller.filter(|&within| within != home) {
                if suspends(within) {
                    return false;
                }
                if !is_run_where_written(checker, within) {
                    if !functions.contains(&within) {
                        functions.push(within);
                    }
                    break;
                }
                caller = value_flow::enclosing_function(within);
            }
        }
    }
    true
}
