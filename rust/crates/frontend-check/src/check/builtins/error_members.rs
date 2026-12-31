//! The methods and getters of the Error subclasses: an Error is a cell with a class tag and has no
//! method table, so each member is a function of the receiver, selected by the actual class tag.
use super::*;
use crate::files::GlobalPosition as _;

/// Whether a method or getter can be a module function of its receiver.
pub(super) fn is_function_of_receiver(
    checker: &mut Checker,
    error: P<Type>,
    member: P<Node>,
) -> bool {
    let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier) else {
        return false;
    };
    if !(member.modifier_flags()
        & !(ModifierFlags::Public
            | ModifierFlags::Private
            | ModifierFlags::Protected
            | ModifierFlags::Override))
        .is_empty()
        || !member.decorators().is_empty()
        || member.body().is_none()
        || !member.type_parameters().is_empty()
        || (member.kind() == Kind::MethodDeclaration
            && member.as_method_declaration().asterisk_token().is_some())
    {
        return false;
    }
    // A setter of the same name would make the getter half of an accessor pair.
    if member.kind() == Kind::GetAccessor
        && checker
            .get_symbol_at_location_exported(name)
            .is_none_or(|symbol| symbol.declarations() != [member])
    {
        return false;
    }
    // The language calls the members every Error inherits, a `toJSON` and a `then` without a
    // call expression that could be pointed at the function.
    if checker
        .get_property_of_type_exported(error, name.text())
        .is_some()
        || crate::check::called_body::is_to_json_name(name.text())
        || name.text() == "then"
    {
        return false;
    }
    // `super` and `this` as a type mean something only inside the class.
    let mut inside = Vec::new();
    crate::check::collect_nodes(member, &mut inside);
    !inside
        .iter()
        .any(|node| matches!(node.kind(), Kind::SuperKeyword | Kind::ThisType))
}

/// The offset of the name of `member`, which is the identity of the function it becomes.
fn identity(source: &str, member: P<Node>) -> Option<u32> {
    let start = member.name()?.global_pos()?;
    Some(tsrs_scanner::skip_trivia(source, start))
}

/// The symbol lookup walks the actual base chain. Only declarations installed
/// by the cell layout or lifted from an authenticated class count as members.
fn installed(
    checker: &mut Checker,
    class: &Subclass,
    methods: &[P<Node>],
    key: &str,
) -> Option<Option<P<Node>>> {
    let Some(symbol) = checker.get_property_of_type_exported(class.instance, key) else {
        return Some(None);
    };
    let [declaration] = *symbol.declarations() else {
        return None;
    };
    (methods.contains(&declaration)
        || class
            .fields
            .iter()
            .any(|field| field.declaration == declaration))
    .then_some(Some(declaration))
}

fn presence(
    checker: &mut Checker,
    node: P<Node>,
    error: &Class,
    subclasses: &[Subclass],
    methods: &[P<Node>],
) -> Option<Vec<i32>> {
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::InKeyword {
        return None;
    }
    let receiver = crate::check::element_types::type_at(checker, binary.right());
    let receiver = super::super::types::without_polymorphic_this(checker, receiver);
    if !subclasses.iter().any(|class| class.instance == receiver) {
        return None;
    }
    let key = super::super::literal_keys::constant_key(checker, binary.left())?;
    let inherited = super::super::in_operator::OBJECT_PROTOTYPE.contains(&key.as_str())
        || checker
            .get_property_of_type_exported(error.instance, &key)
            .is_some_and(|symbol| {
                error
                    .members
                    .iter()
                    .any(|(decl, _)| symbol.declarations() == [*decl])
            });
    // Even an empty subclass can hold a library Error (tag zero).
    let mut tags = Vec::new();
    if inherited {
        tags.push(0);
    }
    for class in subclasses {
        if inherited || installed(checker, class, methods, &key)?.is_some() {
            tags.push(class.tag);
        }
    }
    Some(tags)
}

/// Records the member functions, and the calls and reads that run one of them. A use that is not
/// recorded stays a member of an Error value, which the lowering refuses.
pub(super) fn record(
    checker: &mut Checker,
    source_nodes: &[P<Node>],
    source: &str,
    error: &Class,
    subclasses: &[Subclass],
    checked: &mut CheckedSource,
) {
    let methods: Vec<P<Node>> = subclasses
        .iter()
        .flat_map(|class| class.methods.iter().copied())
        .collect();
    if subclasses.is_empty() {
        return;
    }
    for &method in &methods {
        if let Some(identity) = identity(source, method) {
            checked
                .project_calls
                .error_members
                .insert(InstancePosition::authored(identity));
        }
    }
    for &node in source_nodes {
        if node.kind() == Kind::BinaryExpression
            && let Some(tags) = presence(checker, node, error, subclasses, &methods)
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
        {
            checked.references.error_presence.insert(site, tags);
        }
        if node.kind() != Kind::PropertyAccessExpression {
            continue;
        }
        let access = node.as_property_access_expression();
        let Some(symbol) = checker.get_symbol_at_location_exported(access.name()) else {
            continue;
        };
        let [declaration] = *symbol.declarations() else {
            continue;
        };
        if !methods.contains(&declaration) {
            continue;
        }
        let receiver = crate::check::element_types::type_at(checker, access.expression());
        let receiver = super::super::types::without_polymorphic_this(checker, receiver);
        let Some(receiver) = subclasses.iter().find(|class| class.instance == receiver) else {
            continue;
        };
        if node.flags().contains(tsrs_ast::NodeFlags::OptionalChain) {
            continue;
        }
        let mut routes = Vec::new();
        let complete = subclasses.iter().all(|class| {
            if !checker.is_type_assignable_to_exported(class.instance, receiver.instance) {
                return true;
            }
            let Some(Some(actual)) = installed(checker, class, &methods, access.name().text())
            else {
                return false;
            };
            if actual.kind() != declaration.kind() {
                return false;
            }
            let Some(position) = identity(source, actual) else {
                return false;
            };
            routes.push((class.tag, InstancePosition::authored(position)));
            true
        });
        if !complete || routes.is_empty() {
            continue;
        }
        let Some(function) = identity(source, declaration).map(InstancePosition::authored) else {
            continue;
        };
        let dynamic = routes.iter().any(|(_, target)| *target != function);
        let call = node
            .parent()
            .filter(|parent| parent.kind() == Kind::CallExpression)
            .filter(|call| call.expression() == Some(node));
        if declaration.kind() == Kind::GetAccessor {
            // A call of what a getter returns has the object as its receiver.
            if call.is_none()
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            {
                if dynamic {
                    checked.project_calls.error_dispatch.insert(site, routes);
                    continue;
                }
                checked
                    .project_calls
                    .error_getter_reads
                    .insert(site, function);
            }
        } else if let Some(call) = call
            && !call.flags().contains(tsrs_ast::NodeFlags::OptionalChain)
            && call
                .arguments()
                .iter()
                .all(|argument| argument.kind() != Kind::SpreadElement)
            && let Some(site) = crate::site::Site::of_tsrs_call(source, call)
        {
            if dynamic {
                if let Some(site) = crate::site::Site::of_tsrs_expr(source, call) {
                    checked.project_calls.error_dispatch.insert(site, routes);
                }
                continue;
            }
            checked
                .project_calls
                .error_method_calls
                .insert(site, function);
            checked.project_calls.function_calls.insert(
                site,
                ProjectFunctionCall::Other(crate::hir::FunctionId(function.oxc_offset())),
            );
        }
    }
}
