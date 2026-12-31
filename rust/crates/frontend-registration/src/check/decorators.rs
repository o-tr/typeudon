//! Legacy decorator applications whose declaration identity is preserved.
use super::*;

fn plain_function(function: P<Node>) -> bool {
    function.kind() == Kind::FunctionDeclaration
        && function.modifier_flags().is_empty()
        && function.type_parameters().is_empty()
        && function
            .as_function_declaration()
            .asterisk_token()
            .is_none()
        && function.parameters().iter().all(|p| {
            p.initializer().is_none()
                && p.question_token().is_none()
                && p.as_parameter_declaration().dot_dot_dot_token().is_none()
                && p.modifier_flags().is_empty()
                && p.name().is_some_and(|name| name.kind() == Kind::Identifier)
        })
}

// A legacy field receives an undefined descriptor. An empty function with plain
// parameters leaves it undefined, so even a stack of these applications performs
// no property definition. A factory or an indirect reference can itself run code.
fn field_application(checker: &mut Checker, decorator: P<Node>) -> Option<P<tsrs_ast::Symbol>> {
    let owner = decorator.parent()?;
    if owner.kind() != Kind::PropertyDeclaration
        || !owner.modifier_flags().contains(ModifierFlags::Static)
    {
        return None;
    }
    let callee = decorator
        .expression()
        .filter(|e| e.kind() == Kind::Identifier)?;
    let symbol = checker.get_symbol_at_location_exported(callee)?;
    let &[function] = symbol.declarations() else {
        return None;
    };
    if !plain_function(function)
        || function.parent()?.kind() != Kind::SourceFile
        || !function.body()?.statements().is_empty()
    {
        return None;
    }
    let [target, key] = function.parameters() else {
        return None;
    };
    let mut flags =
        |node: P<Node>| Some(element_types::type_at(checker, node.type_node()?).flags());
    (flags(*target)? == TypeFlags::Unknown
        && flags(*key)? == TypeFlags::String
        && flags(function)? == TypeFlags::Void)
        .then_some(symbol)
}

/// The class table can keep static storage only when every application is inert.
pub fn identity_static_field(checker: &mut Checker, member: P<Node>) -> bool {
    member
        .decorators()
        .iter()
        .all(|&d| field_application(checker, d).is_some())
}

pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    functions: &[P<Node>],
    descriptor: Option<P<Type>>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let mut applications = HashMap::default();
    for &node in nodes {
        if node.kind() == Kind::Decorator
            && let Some(symbol) = field_application(checker, node)
            && let Some(site) = crate::site::Site::of_tsrs_node(source, node)
        {
            checked.erased.identity_decorators.insert(site);
            applications.insert(node, symbol);
        }
    }
    if !applications.is_empty() {
        // Ordinary uses still need the function even if an application disappears.
        let references = source::reference_inventory(checker, nodes, |_| {});
        for symbol in applications.values().copied().collect::<HashSet<_>>() {
            if let Some(name) = symbol.declarations()[0].name()
                && references.get(&symbol).is_some_and(|refs| {
                    refs.iter().all(|&r| {
                        r == name
                            || r.parent()
                                .is_some_and(|d| applications.get(&d) == Some(&symbol))
                    })
                })
                && let Some(site) = crate::site::Site::of_tsrs_node(source, name)
            {
                checked.erased.identity_decorator_functions.insert(site);
            }
        }
    }
    let Some(descriptor) = descriptor else {
        return;
    };
    for function in functions {
        if !plain_function(*function) {
            continue;
        }
        let [target, key, value] = function.parameters() else {
            continue;
        };
        if !target.type_node().is_some_and(|ty| {
            crate::check::element_types::type_at(checker, ty).flags() == TypeFlags::NonPrimitive
        }) || !key.type_node().is_some_and(|ty| {
            crate::check::element_types::type_at(checker, ty).flags() == TypeFlags::String
        }) || !value
            .type_node()
            .is_some_and(|ty| crate::check::element_types::type_at(checker, ty) == descriptor)
            || !function
                .type_node()
                .is_some_and(|ty| crate::check::element_types::type_at(checker, ty) == descriptor)
        {
            continue;
        }
        let Some(body) = function.body() else {
            continue;
        };
        let [statement] = body.statements() else {
            continue;
        };
        if statement.kind() != Kind::ReturnStatement {
            continue;
        }
        let Some(returned) = statement
            .expression()
            .map(tsrs_ast::skip_parentheses)
            .filter(|e| e.kind() == Kind::Identifier)
        else {
            continue;
        };
        let value_symbol = checker.get_symbol_at_location_exported(value.name().unwrap());
        if value_symbol.is_none()
            || checker.get_symbol_at_location_exported(returned) != value_symbol
        {
            continue;
        }
        let Some(name) = function.name() else {
            continue;
        };
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        if symbol.declarations() != [*function] {
            continue;
        }
        let decorators: Vec<_> = nodes
            .iter()
            .filter(|node| {
                node.kind() == Kind::Decorator
                    && node
                        .parent()
                        .is_some_and(|owner| owner.kind() == Kind::MethodDeclaration)
                    && node.expression().is_some_and(|callee| {
                        callee.kind() == Kind::Identifier
                            && checker.get_symbol_at_location_exported(callee) == Some(symbol)
                    })
            })
            .filter_map(|node| crate::site::Site::of_tsrs_node(source, *node))
            .collect();
        if decorators.is_empty() {
            continue;
        }
        checked.erased.identity_decorators.extend(decorators);
        if let Some(site) = crate::site::Site::of_tsrs_node(source, name) {
            checked.erased.identity_decorator_functions.insert(site);
        }
    }
}

/// A legacy class application keeps the constructor when its function falls
/// through. Preserve the call (and any exception), but only substitute for the
/// constructor when neither the parameter nor the arguments object is read.
pub fn normalize_classes(source: &str) -> Option<String> {
    use oxc_ast::ast::Expression;
    crate::shared_parse::with(source, |syntax| {
        syntax?.program.body.iter().find_map(|statement| {
            let class = crate::top_level::declared_class(statement)?;
            class.heritage.as_ref()?;
            class
                .decorators
                .iter()
                .any(|d| matches!(d.expression, Expression::Identifier(_)))
                .then_some(())
        })
    })?;
    let program = input_program(source);
    let file = program.get_source_file(&crate::check::input_path())?;
    let mut checker = program.get_type_checker_for_file(&program.context, file);
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let references = source::reference_inventory(&mut checker, &nodes, |_| {});
    let mut proven = HashSet::default();
    for (&symbol, uses) in &references {
        let &[function] = symbol.declarations() else {
            continue;
        };
        if !plain_function(function)
            || function.parent() != Some(file.as_node())
            || uses.iter().any(|&r| {
                Some(r) != function.name() && r.parent().is_none_or(|p| p.kind() != Kind::Decorator)
            })
        {
            continue;
        }
        let [parameter] = function.parameters() else {
            continue;
        };
        let name = parameter.name()?;
        let Some(target) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        if references
            .get(&target)
            .is_none_or(|refs| refs.as_slice() != [name])
            || parameter.type_node().is_none_or(|ty| {
                element_types::type_at(&mut checker, ty).flags() != TypeFlags::Unknown
            })
            || value_methods::reads_arguments(&mut checker, function)
        {
            continue;
        }
        let Some(body) = function.body() else {
            continue;
        };
        let mut statements = Vec::new();
        collect_nodes(body, &mut statements);
        // A void contextual type alone does not rule out a replacement.
        if !statements.iter().any(|n| n.kind() == Kind::ReturnStatement) {
            proven.insert(symbol);
        }
    }
    let mut stacks = Vec::new();
    for &class in &nodes {
        if class.kind() != Kind::ClassDeclaration
            || class.parent() != Some(file.as_node())
            || class.decorators().is_empty()
        {
            continue;
        }
        let Some(applications) = class
            .decorators()
            .iter()
            .map(|&decorator| {
                let callee = decorator
                    .expression()
                    .filter(|e| e.kind() == Kind::Identifier)?;
                if !proven.contains(&checker.get_symbol_at_location_exported(callee)?) {
                    return None;
                }
                let start = offset_of(decorator, source)? as usize;
                let end = decorator.global_end()? as usize;
                let name = source
                    .get(offset_of(callee, source)? as usize..callee.global_end()? as usize)?;
                Some((start..end, name))
            })
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        stacks.push((class, applications));
    }
    if stacks.is_empty() {
        return None;
    }
    let libraries: Vec<_> = program
        .get_source_files()
        .iter()
        .filter(|lib| program.is_source_file_default_library(lib.path()))
        .map(|lib| lib.as_node())
        .collect();
    let candidates = stacks.iter().map(|(class, _)| *class).collect();
    let accepted =
        builtins::decorated_errors(&mut checker, &libraries, &nodes, source, &candidates)?;
    let mut edits = crate::syntax_edits::Edits::default();
    for (class, applications) in stacks {
        if !accepted.contains(&SourceOffset(offset_of(class.name()?, source)?)) {
            continue;
        }
        // Reading these unmodified module bindings has no effects. Legacy
        // application itself proceeds from the innermost decorator outwards.
        let at = class.global_end()? as usize;
        let mut calls = String::new();
        for (range, name) in applications.into_iter().rev() {
            edits.rewrite(range, " ".into());
            calls.push_str(&format!("\n{name}(void 0);"));
        }
        edits.rewrite(at..at, calls);
    }
    edits.apply(source)
}
