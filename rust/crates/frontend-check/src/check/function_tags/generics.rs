//! Whether a function value can reach generic code. A generic body compares, tests and stores its
//! values without naming their type, and each instance reads them under another, so where one
//! can hold a function no use of it can be traced to a tag.
use super::*;
use crate::check::registration::SymbolAt;

/// Whether code of a generic declaration of the project has a function value or spells a function
/// type, or a use of one gives it a type that may hold a function.
pub(super) fn functions_reach_generics(checker: &mut Checker, source_nodes: &[P<Node>]) -> bool {
    let generic: HashSet<P<Node>> = source_nodes
        .iter()
        .filter(|node| node.kind() == Kind::TypeParameter)
        .filter_map(|node| node.parent())
        .collect();
    if generic.is_empty() {
        return false;
    }
    source_nodes.iter().copied().any(|node| {
        if std::iter::successors(node.parent(), |parent| parent.parent())
            .any(|ancestor| generic.contains(&ancestor))
            && (matches!(node.kind(), Kind::FunctionType | Kind::MethodSignature)
                || has_function_value(checker, node))
        {
            return true;
        }
        match node.kind() {
            Kind::CallExpression | Kind::NewExpression => gives_function(checker, node, &generic),
            Kind::TypeReference | Kind::ExpressionWithTypeArguments => {
                let name = if node.kind() == Kind::TypeReference {
                    node.as_type_reference_node().type_name()
                } else {
                    node.as_expression_with_type_arguments().expression()
                };
                names_generic(checker, name, &generic)
                    && node.type_arguments().to_vec().into_iter().any(|argument| {
                        let ty = checker.get_type_from_type_node_exported(argument);
                        holds_function(checker, ty)
                    })
            }
            _ => false,
        }
    })
}

fn names_generic(checker: &mut Checker, name: P<Node>, generic: &HashSet<P<Node>>) -> bool {
    let Some(mut symbol) = checker.symbol_at(name) else {
        return false;
    };
    if symbol.flags().contains(SymbolFlags::Alias) {
        symbol = checker.get_aliased_symbol(symbol);
    }
    symbol
        .declarations()
        .iter()
        .any(|declaration| generic.contains(declaration))
}

/// Whether a call or a construction of a generic declaration passes or gets back a type that may
/// hold a function.
fn gives_function(checker: &mut Checker, node: P<Node>, generic: &HashSet<P<Node>>) -> bool {
    let signature = checker.get_resolved_signature_exported(node);
    let declared = signature.declaration().is_some_and(|declaration| {
        generic.contains(&declaration)
            || declaration
                .parent()
                .is_some_and(|owner| generic.contains(&owner))
    });
    // Why the callee too: a class that writes no constructor has no declaration to name it.
    let constructed = node.kind() == Kind::NewExpression
        && node
            .expression()
            .is_some_and(|callee| names_generic(checker, callee, generic));
    if !declared && !constructed {
        return false;
    }
    let mut types: Vec<P<Type>> = (0..crate::check::signature_positions::count(checker, signature))
        .map(|position| checker.get_type_at_position_exported(signature, position))
        .collect();
    types.push(checker.get_return_type_of_signature_exported(signature));
    if constructed {
        types.push(checker.type_at(node));
    }
    for argument in node.type_arguments().to_vec() {
        types.push(checker.get_type_from_type_node_exported(argument));
    }
    types.into_iter().any(|ty| holds_function(checker, ty))
}

/// Whether `node` is an expression whose value is or holds a function. Why not the callee of a
/// call that names a declared function, method or class: no value of it is made there.
fn has_function_value(checker: &mut Checker, node: P<Node>) -> bool {
    if !tsrs_ast::is_expression_node(node) {
        return false;
    }
    let called = crate::check::value_flow::called_by(node).is_some();
    let symbol = match node.kind() {
        Kind::Identifier => checker.symbol_at(node),
        Kind::PropertyAccessExpression => crate::check::called_body::declared_symbol(checker, node),
        _ => None,
    };
    let declared = symbol.is_some_and(|symbol| {
        symbol.flags().intersects(SymbolFlags::Class)
            || called
                && symbol
                    .flags()
                    .intersects(SymbolFlags::Function | SymbolFlags::Method)
    });
    if declared {
        return false;
    }
    let ty = checker.type_at(node);
    holds_function(checker, ty)
}

fn holds_function(checker: &mut Checker, ty: P<Type>) -> bool {
    // Why no host declarations: a handle taken for a plain object only holds more as a view.
    crate::check::registration::holds_function(
        checker,
        &Default::default(),
        // Why the members of instances too: a generic body reads them under its constraint.
        true,
        ty,
        &mut HashSet::default(),
    )
}
