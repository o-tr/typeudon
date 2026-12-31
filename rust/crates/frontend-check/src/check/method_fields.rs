//! The class fields that stand for methods: an arrow written as a field, never read as a value
//! and never written, so that nothing can tell it from a method of the prototype. And the
//! converse, the methods that are fields (`assigned`): a method the program assigns to holds its
//! function in a slot of the class table.
//!
//! `private op = (x: number): number => x * 2;` is how TypeScript binds `this`. The lowering has
//! no value for a function that holds its own behaviour, and an event handler is a method, so such
//! a field is a method everywhere after the type check (`tsnormalize::method_fields`).
//!
//! "Only called" is by the checker's symbols: every reference that resolves to the field's symbol
//! is the callee of a call, and none is a write. The symbols are not enough alone: a read through a
//! base class, a union or `any` resolves to another declaration or none, and a method may not
//! replace a property of a base class. So a field is given up where such a read, or another property
//! of its name, may reach it, and the fields one access may reach are decided together (an override
//! and the field it overrides stay alike). A string key that is not tied to one of these
//! fields may still give up its whole name.
use super::called_body::CalledBodies;
use super::instance_flow::InstanceFlow;
use super::value_flow::{Sink, sink};
use super::*;
use crate::files::GlobalPosition as _;
use crate::syntax_effects::is_constant_node;

/// Whether a value of type `$ty` may be (or hold) something the project declares: `any`, or a
/// type with a property a project declaration gives, in any member of a union. Why also `object`,
/// an empty object type and a type parameter: they may hold an instance of any class. Why also a
/// type the instance of a class that declares a field arrow is assignable to: a lib class or
/// interface the class extends (`Error`), or an index signature of `any` values, lists none of the
/// field's name and still holds the instance.
macro_rules! reaches_project {
    ($checker:expr, $ty:expr, $owned:expr, $classes:expr) => {{
        let mut all = Vec::new();
        expand(&mut $checker, $ty, &mut all);
        all.into_iter().any(|member| {
            member.flags().intersects(
                TypeFlags::Any
                    | TypeFlags::Unknown
                    | TypeFlags::NonPrimitive
                    | TypeFlags::TypeParameter,
            ) || member.flags().intersects(TypeFlags::Object)
                && $checker.get_properties_of_type_exported(member).is_empty()
                && $checker.get_index_infos_of_type_exported(member).is_empty()
                || $classes
                    .iter()
                    .any(|class| $checker.is_type_assignable_to_exported(*class, member))
                || $checker
                    .get_properties_of_type_exported(member)
                    .iter()
                    .any(|property| {
                        property
                            .declarations()
                            .iter()
                            .any(|declaration| $owned.contains(declaration))
                    })
        })
    }};
}

thread_local! {
    /// The method fields of the program being registered.
    static MARKED: std::cell::RefCell<Classes> = Default::default();
}

#[derive(Default)]
pub struct Classes {
    fields: std::collections::HashSet<P<Node>>,
    /// The methods that are assigned, each a field that holds a function value.
    slots: std::collections::HashSet<P<Node>>,
    /// The result type nodes a method field declares, on its arrow and on its written type.
    results: std::collections::HashSet<P<Node>>,
    /// The one of them that is the method's.
    result_of: std::collections::HashMap<P<Node>, P<Node>>,
}

/// Keeps `member_kind` answering for one registration.
pub struct Marked(Classes);

impl Drop for Marked {
    fn drop(&mut self) {
        MARKED.with(|marked| *marked.borrow_mut() = std::mem::take(&mut self.0));
    }
}

/// Decides which fields stand for methods and which methods are fields, records both for the
/// lowering, and lists the storage accordingly.
pub fn register(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    file: P<Node>,
    input: &mut super::source::SourceInventory<'_>,
    checked: &mut CheckedSource,
    (helpers, host): (&HashSet<String>, &super::host_registry::HostRegistry),
) -> Marked {
    let source = input.text;
    let method_fields = find(program, checker, file, &input.source_nodes, (helpers, host));
    let slots = assigned(program, checker, &input.source_nodes, host);
    let marked = mark(program, checker, &method_fields, &slots);
    let name_start = |member: &P<Node>| {
        let at = member.name()?.global_pos()?;
        Some(tsrs_scanner::skip_trivia(source, at))
    };
    let calls = &mut checked.project_calls;
    calls.method_slots = slots
        .iter()
        .filter_map(name_start)
        .map(InstancePosition::authored)
        .collect();
    calls.method_fields = method_fields
        .iter()
        .filter_map(name_start)
        .map(InstancePosition::authored)
        .collect();
    for fields in [&mut input.fields, &mut input.all_fields] {
        // An assigned method is storage.
        fields.extend(
            slots
                .iter()
                .filter_map(|method| Some((*method, name_start(method)?))),
        );
        fields.sort_by_key(|(_, start)| *start);
        // A method field is no storage.
        fields.retain(|(field, _)| !is_field(source, &calls.method_fields, *field));
    }
    marked
}

/// Why not a parameter of each consumer: the class layout and admission rules are pure functions
/// of the class node, and each of them has to see the same member as a method.
pub(super) fn mark(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    fields: &std::collections::HashSet<P<Node>>,
    slots: &std::collections::HashSet<P<Node>>,
) -> Marked {
    let mut results = std::collections::HashSet::new();
    let mut result_of = std::collections::HashMap::new();
    for field in fields {
        let written = field
            .type_node()
            .and_then(|written| written_function(checker, written))
            .and_then(|written| written.type_node());
        let own = field.initializer().and_then(|arrow| arrow.type_node());
        results.extend(written);
        results.extend(own);
        // A call gives what the written type says, so that is the method's result, not a
        // narrower one the arrow annotates, where a value of the arrow's can be one of it.
        let kept = own.is_some()
            && written.is_some_and(|written| {
                let ty = checker.get_type_from_type_node_exported(written);
                !holds_narrower(program, checker, ty)
            });
        let result = if kept { own } else { written.or(own) };
        result_of.extend(result.map(|result| (*field, result)));
    }
    let classes = Classes {
        fields: fields.clone(),
        slots: slots.clone(),
        results,
        result_of,
    };
    Marked(MARKED.with(|marked| marked.replace(classes)))
}

/// Whether a result of type `ty` can be given as a narrower value: a primitive, `this`, or a
/// class or interface of the project, or a union of them. Not an array, which keeps the element
/// type it was made with, nor `void`, `object`, `unknown` or a library interface, which have no
/// representation of their own.
fn holds_narrower(program: &tsrs_compiler::Program, checker: &mut Checker, ty: P<Type>) -> bool {
    // Why asked first: `get_non_nullable_type` drops a `void` member too.
    if ty.flags() == TypeFlags::Union
        && ty
            .types()
            .iter()
            .any(|member| member.flags() == TypeFlags::Void)
    {
        return false;
    }
    let present = checker.get_non_nullable_type(ty);
    let members = if present.flags() == TypeFlags::Union {
        present.types().to_vec()
    } else {
        vec![present]
    };
    let library = |declarations: &[P<Node>]| {
        super::library_identity::only_default_library_declarations(program, declarations)
    };
    members.into_iter().all(|member| {
        if member.flags().intersects(
            TypeFlags::StringLike
                | TypeFlags::NumberLike
                | TypeFlags::BooleanLike
                | TypeFlags::BigIntLike
                | TypeFlags::TypeParameter,
        ) {
            return true;
        }
        let Some(symbol) = member.symbol() else {
            return false;
        };
        if symbol.flags().intersects(SymbolFlags::Class) {
            return !library(symbol.declarations());
        }
        // An interface without members is any object, and one with the library's is that
        // library type, neither of which a class of the project is held as.
        let properties = checker.get_properties_of_type_exported(member).to_vec();
        symbol.flags().intersects(SymbolFlags::Interface)
            && !properties.is_empty()
            && !properties
                .iter()
                .any(|property| library(property.declarations()))
    })
}

/// Whether `node` is a result type a method field declares, the method's once it is one.
pub(super) fn is_declared_result(node: P<Node>) -> bool {
    MARKED.with(|marked| marked.borrow().results.contains(&node))
}

/// The declared result type of a class member: of a method field, the method's (see `mark`).
pub fn result_type(member: P<Node>) -> Option<P<Node>> {
    if member.kind() != Kind::PropertyDeclaration || !is_marked(member) {
        return member.type_node();
    }
    MARKED.with(|marked| marked.borrow().result_of.get(&member).copied())
}

/// The class member that `signature` is the signature node of: itself, or the method field whose
/// arrow or written function type it is.
pub(super) fn declaring_member(signature: P<Node>) -> P<Node> {
    signature
        .parent()
        .filter(|field| is_marked(*field))
        .unwrap_or(signature)
}

/// The result a method field declares for its arrow. Why not the arrow's signature: that infers
/// a narrower one than the method's where the arrow leaves it out.
pub(super) fn declared_result(checker: &mut Checker, arrow: P<Node>) -> Option<P<Type>> {
    let field = arrow
        .parent()
        .filter(|field| callable(*field) == arrow && is_marked(*field))?;
    Some(checker.get_type_from_type_node_exported(result_type(field)?))
}

/// The kind a class member has for the class layout: a method field is a method.
pub(super) fn member_kind(member: P<Node>) -> Kind {
    if member.kind() == Kind::PropertyDeclaration && is_marked(member) {
        Kind::MethodDeclaration
    } else {
        member.kind()
    }
}

/// Whether `node` is a method that is assigned, and so holds its function in a field.
pub fn is_slot(node: P<Node>) -> bool {
    node.kind() == Kind::MethodDeclaration
        && MARKED.with(|marked| marked.borrow().slots.contains(&node))
}

/// The checked assigned slots, shared by the member-access use census.
pub(super) fn assigned_slots() -> Vec<P<Node>> {
    MARKED.with(|marked| marked.borrow().slots.iter().copied().collect())
}

/// The methods of the classes of `nodes` that the program assigns to and that can hold their
/// function in a field instead. A name reached through a subclass resolves to the declaration it
/// replaces. A method left out stays one, and its assignment is refused like any other.
pub(super) fn assigned(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    nodes: &[P<Node>],
    host: &super::host_registry::HostRegistry,
) -> std::collections::HashSet<P<Node>> {
    let mut statics = std::collections::HashMap::new();
    let mut instances = std::collections::HashMap::new();
    for node in nodes {
        let target = *node;
        if target.kind() != Kind::PropertyAccessExpression || !is_replaced(target) {
            continue;
        }
        if let Some(symbol) = super::called_body::possible_symbol(checker, target)
            && let [method] = symbol.declarations()[..]
            && slot_shaped(method)
        {
            if method.modifier_flags().contains(ModifierFlags::Static) {
                if !super::method_values::reads_receiver(method)
                    && !super::value_methods::reads_arguments(checker, method)
                    && !runs_before(method)
                {
                    statics.insert(method, true);
                }
            // Why a class without a base: a behaviour extends one, and its methods are the
            // entry points its events and other programs run, which a field is not.
            } else if method
                .parent()
                .is_none_or(|class| super::inheritance::extends_clause(class).is_none())
            {
                instances.insert(method, true);
            }
        }
    }
    // Why a redeclared static is left out: `this` in a static method may be a class below, and a
    // slot is read by the class that declares it.
    block_related_members(checker, nodes, &mut statics);
    let mut slots: std::collections::HashSet<P<Node>> = statics
        .into_iter()
        .filter_map(|(method, kept)| kept.then_some(method))
        .collect();
    // Why a class nothing extends: a class below takes the method over, and a slot is no method
    // to take.
    instances.retain(|method, _| {
        method.parent().is_some_and(|base| {
            !nodes.iter().any(|node| {
                node.kind() == Kind::ClassDeclaration
                    && *node != base
                    && super::inheritance::takes_members_of(checker, *node, base)
            })
        })
    });
    if !instances.is_empty() {
        slots.extend(unobserved(program, checker, nodes, instances, host));
    }
    slots
}

/// Whether a function value can say all that the method does.
fn slot_shaped(method: P<Node>) -> bool {
    method.kind() == Kind::MethodDeclaration
        && method
            .parent()
            .is_some_and(|class| class.kind() == Kind::ClassDeclaration)
        && method
            .name()
            .is_some_and(|name| name.kind() == Kind::Identifier)
        && method.body().is_some()
        && !method
            .modifier_flags()
            .intersects(ModifierFlags::Async | ModifierFlags::Decorator)
        && method.as_method_declaration().asterisk_token().is_none()
        && method.type_parameters().is_empty()
        && method.parameters().iter().all(|parameter| {
            parameter
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
                && !tsrs_ast::is_this_parameter(*parameter)
                && parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_none()
        })
}

/// Whether code of the class runs before the field that stands for `method` exists: a method is
/// there before any initializer, a field from its own place on. A literal and a function that is
/// only made run nothing; for an instance, an initializer that reads no `this` cannot reach it.
fn runs_before(method: P<Node>) -> bool {
    let is_static = method.modifier_flags().contains(ModifierFlags::Static);
    let mut earlier = Vec::new();
    if let Some(class) = method.parent() {
        class.for_each_child(&mut |member| {
            earlier.push(member);
            false
        });
    }
    earlier
        .into_iter()
        .take_while(|member| *member != method)
        .any(|member| {
            if is_static && member.kind() == Kind::ClassStaticBlockDeclaration {
                return true;
            }
            if member.kind() != Kind::PropertyDeclaration
                || member.modifier_flags().contains(ModifierFlags::Static) != is_static
            {
                return false;
            }
            member.initializer().is_some_and(|value| {
                let value = tsrs_ast::skip_parentheses(value);
                !is_constant_node(value)
                    && !matches!(value.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
                    && (is_static || mentions_this(value))
            })
        })
}

fn mentions_this(node: P<Node>) -> bool {
    let mut nodes = Vec::new();
    crate::check::collect_nodes(node, &mut nodes);
    nodes
        .into_iter()
        .any(|node| node.kind() == Kind::ThisKeyword)
}

/// The instance methods of `methods` that nothing can tell from a field holding their function,
/// the converse of what `find` asks of an arrow field.
fn unobserved(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    nodes: &[P<Node>],
    mut methods: std::collections::HashMap<P<Node>, bool>,
    host: &super::host_registry::HostRegistry,
) -> std::collections::HashSet<P<Node>> {
    methods.retain(|method, _| {
        !runs_before(*method) && !super::value_methods::reads_super_or_arguments(checker, *method)
    });
    let mut blocked = std::collections::HashSet::new();
    block_related_members(checker, nodes, &mut methods);
    let mut flow = InstanceFlow::new(checker, nodes);
    mark_destructured(checker, &mut flow, nodes, &mut methods);
    mark_name_uses(checker, &mut flow, nodes, &mut methods, &mut blocked, true);
    observe_values(program, checker, nodes, &methods, &mut blocked, host);
    keep_unobserved(checker, &mut flow, nodes, methods, blocked)
}

fn is_marked(field: P<Node>) -> bool {
    MARKED.with(|marked| marked.borrow().fields.contains(&field))
}

/// The node that has the parameters and body of a class member: the arrow of a method field.
pub(super) fn callable(member: P<Node>) -> P<Node> {
    if member.kind() == Kind::PropertyDeclaration && is_marked(member) {
        member.initializer().unwrap_or(member)
    } else {
        member
    }
}

/// The implementation that owns an ordinary method's parameters. A written
/// function type can supply the signature but never the implementation.
pub(super) fn method_body(member: P<Node>) -> Option<P<Node>> {
    if member_kind(member) != Kind::MethodDeclaration || is_slot(member) {
        return None;
    }
    let function = callable(member);
    function.body()?;
    Some(function)
}

/// The function type an annotation writes, itself or as a type alias without type parameters.
/// Why no instantiated alias: the parameters of its declaration are not the types of the field.
pub fn written_function(checker: &mut Checker, annotation: P<Node>) -> Option<P<Node>> {
    let function = match annotation.kind() {
        Kind::FunctionType => annotation,
        Kind::TypeReference => {
            let reference = annotation.as_type_reference_node();
            if reference.type_arguments().is_some() {
                return None;
            }
            let symbol = checker.get_symbol_at_location_exported(reference.type_name())?;
            let [alias] = symbol.declarations()[..] else {
                return None;
            };
            if alias.kind() != Kind::TypeAliasDeclaration {
                return None;
            }
            alias
                .type_node()
                .filter(|_| alias.type_parameters().is_empty())?
        }
        _ => return None,
    };
    (function.kind() == Kind::FunctionType && function.type_parameters().is_empty())
        .then_some(function)
}

/// The fields of `nodes` that stand for methods. The declarations of the linked helper sources,
/// which `file` declares at the top level under a name of `helpers`, are not read: they hold none
/// of the author's values, and their keys and strings would give up names the author chose.
pub(super) fn find(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    file: P<Node>,
    nodes: &[P<Node>],
    (helpers, host): (&HashSet<String>, &super::host_registry::HostRegistry),
) -> std::collections::HashSet<P<Node>> {
    let authored: Vec<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|node| !in_helper(*node, file, helpers))
        .collect();
    let nodes = &authored[..];
    let mut fields = declared_arrow_fields(nodes);
    // Why the same count: a call passes the arguments of the field's type, and the method would
    // take only those the arrow names. Asked of the type, which an alias may name.
    let miscounted: Vec<P<Node>> = fields
        .keys()
        .copied()
        .filter(|field| {
            let (Some(written), Some(arrow)) = (field.type_node(), field.initializer()) else {
                return false;
            };
            written_function(checker, written)
                .is_none_or(|function| function.parameters().len() != arrow.parameters().len())
        })
        .collect();
    for field in miscounted {
        fields.remove(&field);
    }
    if fields.is_empty() {
        return Default::default();
    }
    // A field is given up when a use as a value reaches it through a declaration the pass does not
    // own (a base class, an interface), through a union of declarations, or through a receiver
    // with no symbol (`any`): a subclass field, a base member and the field that overrides it must
    // all be methods or none of them, which `keep_unobserved` sees to.
    let mut blocked = std::collections::HashSet::new();
    let mut flow = InstanceFlow::new(checker, nodes);
    block_other_properties(checker, &mut flow, nodes, &mut fields);
    mark_destructured(checker, &mut flow, nodes, &mut fields);
    mark_name_uses(checker, &mut flow, nodes, &mut fields, &mut blocked, false);
    observe_values(program, checker, nodes, &fields, &mut blocked, host);
    keep_unobserved(checker, &mut flow, nodes, fields, blocked)
}

/// Gives up the names of `members` that a value may carry to a place that observes own properties.
fn observe_values(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    nodes: &[P<Node>],
    members: &std::collections::HashMap<P<Node>, bool>,
    blocked: &mut std::collections::HashSet<String>,
    host: &super::host_registry::HostRegistry,
) {
    // Why an allow-list: the rewrite turns an own property of each instance into a method of the
    // prototype. Anything that observes the difference (own-property queries, enumeration,
    // spreads, copies handed to host functions) must therefore not see an instance, and the way
    // to know that is to name every use of a value that may be an instance and accept only the
    // ones that cannot observe it. A use that is not listed keeps every field.
    let owned: std::collections::HashSet<P<Node>> = nodes.iter().copied().collect();
    let arrow_owners: std::collections::HashSet<P<Node>> =
        members.keys().filter_map(|field| field.parent()).collect();
    // A derived instance also owns the fields initialized by its base constructor. Its
    // structural supertypes need not be supertypes of the class declaring the field.
    let classes = instance_classes(checker, nodes, &arrow_owners);
    // The declarations `Object.prototype` gives every instance, by the checker's own `Object`.
    let global_object = checker.global_object_type;
    let object_members: std::collections::HashMap<&'static str, Vec<P<Node>>> = checker
        .get_properties_of_type_exported(global_object)
        .iter()
        .map(|member| (member.name(), member.declarations().to_vec()))
        .collect();
    let value_container_owners = default_value_container_owners(program, checker);
    let stringify = stringify_declarations(program, checker);
    let mut calls = CalledBodies::default();
    for node in nodes {
        ValueUses {
            host,
            members,
            nodes,
            calls: &mut calls,
            program,
            stringify: &stringify,
            value_container_owners: &value_container_owners,
            checker: &mut *checker,
            owned: &owned,
            classes: &classes,
            object_members: &object_members,
            blocked: &mut *blocked,
        }
        .visit(*node);
    }
}

/// The members of `members` that are only called and whose name no use has given up.
fn keep_unobserved(
    checker: &mut Checker,
    flow: &mut InstanceFlow,
    nodes: &[P<Node>],
    members: std::collections::HashMap<P<Node>, bool>,
    blocked: std::collections::HashSet<String>,
) -> std::collections::HashSet<P<Node>> {
    // Members that one access can reach are decided together: an override and what it overrides,
    // and the implementations of one interface member.
    let mut kept: std::collections::HashSet<P<Node>> = members
        .iter()
        .filter(|(declaration, only_called)| {
            !**only_called
                || declaration
                    .name()
                    .is_none_or(|name| blocked.contains(name.text()) || blocked.contains("*"))
        })
        .map(|(declaration, _)| *declaration)
        .collect();
    let mut pending: Vec<P<Node>> = kept.iter().copied().collect();
    let receivers = if pending.is_empty() {
        HashMap::default()
    } else {
        receivers(checker, nodes)
    };
    while let Some(given_up) = pending.pop() {
        for &member in members.keys() {
            let (Some(one), Some(other)) = (given_up.parent(), member.parent()) else {
                continue;
            };
            if !kept.contains(&member)
                && member.name().map(|name| name.text()) == given_up.name().map(|name| name.text())
                && flow.may_share(
                    checker,
                    one,
                    other,
                    member
                        .name()
                        .and_then(|name| receivers.get(name.text()))
                        .map_or(&[][..], Vec::as_slice),
                )
            {
                kept.insert(member);
                pending.push(member);
            }
        }
    }
    members
        .into_keys()
        .filter(|member| !kept.contains(member))
        .collect()
}

/// The types each name is read through, by an access or an object pattern.
fn receivers(checker: &mut Checker, nodes: &[P<Node>]) -> HashMap<String, Vec<P<Type>>> {
    let mut receivers: HashMap<String, Vec<P<Type>>> = HashMap::default();
    for &node in nodes {
        let (name, object) = match node.kind() {
            Kind::PropertyAccessExpression => {
                let access = node.as_property_access_expression();
                (Some(access.name()), Some(access.expression()))
            }
            Kind::BindingElement => (
                node.property_name_or_name(),
                node.parent()
                    .filter(|pattern| pattern.kind() == Kind::ObjectBindingPattern),
            ),
            _ => continue,
        };
        let Some((name, object)) = name
            .filter(|name| name.kind() == Kind::Identifier)
            .zip(object)
        else {
            continue;
        };
        let ty = crate::check::element_types::type_at(checker, object);
        let types = receivers.entry(name.text().to_string()).or_default();
        if !types.contains(&ty) {
            types.push(ty);
        }
    }
    receivers
}

/// Marks the members an object pattern reads out of a value that may be an instance of their
/// class. The local the pattern binds is not the property it reads, so the property is asked of
/// the type of the pattern.
fn mark_destructured(
    checker: &mut Checker,
    flow: &mut InstanceFlow,
    nodes: &[P<Node>],
    members: &mut std::collections::HashMap<P<Node>, bool>,
) {
    for node in nodes {
        if node.kind() != Kind::BindingElement {
            continue;
        }
        let Some(key) = node
            .property_name_or_name()
            .filter(|key| key.kind() == Kind::Identifier)
        else {
            continue;
        };
        let Some(pattern) = node
            .parent()
            .filter(|pattern| pattern.kind() == Kind::ObjectBindingPattern)
        else {
            continue;
        };
        let ty = crate::check::element_types::type_at(checker, pattern);
        mark_held(checker, flow, ty, key.text(), members);
    }
}

/// Marks as read the members called `name` whose class has instances a value of type `receiver`
/// may be.
fn mark_held(
    checker: &mut Checker,
    flow: &mut InstanceFlow,
    receiver: P<Type>,
    name: &str,
    members: &mut std::collections::HashMap<P<Node>, bool>,
) {
    for (member, only_called) in members.iter_mut() {
        if *only_called
            && member.name().is_some_and(|own| own.text() == name)
            && member
                .parent()
                .is_some_and(|class| flow.may_hold(checker, receiver, class, false))
        {
            *only_called = false;
        }
    }
}

/// Whether `node` is part of a top-level declaration of one of the `helpers` names.
fn in_helper(node: P<Node>, file: P<Node>, helpers: &HashSet<String>) -> bool {
    let mut declaration = node;
    while let Some(parent) = declaration.parent() {
        if parent == file {
            break;
        }
        declaration = parent;
    }
    let declaration = match declaration.kind() {
        Kind::VariableStatement => declaration
            .as_variable_statement()
            .declaration_list()
            .as_variable_declaration_list()
            .declarations()
            .nodes()
            .first()
            .copied(),
        _ => Some(declaration),
    };
    declaration
        .and_then(|declaration| declaration.name())
        .is_some_and(|name| name.kind() == Kind::Identifier && helpers.contains(name.text()))
}

/// Whether `field` is one of the method fields `starts` names (`ProjectCalls::method_fields`).
pub(super) fn is_field(source: &str, starts: &HashSet<InstancePosition>, field: P<Node>) -> bool {
    field.kind() == Kind::PropertyDeclaration
        && field
            .name()
            .and_then(|name| name.global_pos())
            .is_some_and(|at| {
                starts.contains(&InstancePosition::authored(tsrs_scanner::skip_trivia(
                    source, at,
                )))
            })
}

/// Whether `node` is the arrow of a method field: the body of a method, not a function value.
pub fn is_arrow(source: &str, starts: &HashSet<InstancePosition>, node: P<Node>) -> bool {
    node.kind() == Kind::ArrowFunction
        && node
            .parent()
            .is_some_and(|field| is_field(source, starts, field))
}

/// Whether `callee` names a method field, whose call is a method call and not one of the function
/// value its written type describes.
pub fn is_callee(
    source: &str,
    starts: &HashSet<InstancePosition>,
    checker: &mut Checker,
    callee: P<Node>,
) -> bool {
    let callee = tsrs_ast::skip_parentheses(callee);
    callee.kind() == Kind::PropertyAccessExpression
        && super::called_body::declared_symbol(checker, callee)
            .is_some_and(|symbol| {
                matches!(symbol.declarations()[..], [field] if is_field(source, starts, field))
            })
}

/// The method a call of `symbol`'s member with `signature` runs: the method field the member
/// names, whose resolved signature is its written type's, or else the method declaration the
/// checker resolved the signature to.
pub fn called_method(
    symbol: Option<P<tsrs_ast::Symbol>>,
    signature: P<tsrs_checker::Signature>,
) -> Option<P<Node>> {
    if let Some(symbol) = symbol
        && let [field] = symbol.declarations()[..]
        && is_marked(field)
    {
        return Some(field);
    }
    signature.declaration().filter(|declaration| {
        declaration.kind() == Kind::MethodDeclaration && !is_slot(*declaration)
    })
}

/// The class properties that initialize an identifier with an arrow a method can stand for.
fn declared_arrow_fields(nodes: &[P<Node>]) -> std::collections::HashMap<P<Node>, bool> {
    let mut fields = std::collections::HashMap::new();
    for node in nodes {
        if node.kind() != Kind::PropertyDeclaration {
            continue;
        }
        let (Some(name), Some(initializer)) = (node.name(), node.initializer()) else {
            continue;
        };
        if initializer.kind() != Kind::ArrowFunction || name.kind() != Kind::Identifier {
            continue;
        }
        if method_shaped(*node, initializer) {
            fields.insert(*node, true);
        }
    }
    fields
}

/// Whether the field and its arrow can be written as an instance method: nothing of the field is
/// more than a method can say, and the arrow takes what a method takes.
fn method_shaped(field: P<Node>, arrow: P<Node>) -> bool {
    let flags = field.modifier_flags();
    let declaration = field.as_property_declaration();
    let parameters = arrow.parameters();
    !flags.intersects(ModifierFlags::Static | ModifierFlags::Ambient | ModifierFlags::Decorator)
        && declaration.postfix_token().is_none()
        && !arrow.modifier_flags().contains(ModifierFlags::Async)
        && arrow.type_parameters().is_empty()
        && parameters.iter().all(|parameter| {
            parameter
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
                && parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_none()
        })
}

/// Gives up the names that a class property or parameter property other than a field arrow takes
/// where the two can meet: the classes extend one another, or the property holds a function, so a
/// call through a common interface could run either.
fn block_other_properties(
    checker: &mut Checker,
    flow: &mut InstanceFlow,
    nodes: &[P<Node>],
    fields: &mut std::collections::HashMap<P<Node>, bool>,
) {
    // Why a field beside a property of its name given up: a method may not take the place of the
    // property a base class declares (TS2425; an interface takes either), and one access may
    // reach both.
    let receivers = receivers(checker, nodes);
    for &node in nodes {
        // A class property or a constructor parameter property; an interface or a type literal
        // takes a method in place of its property, so those do not block. A property written with
        // a string key is the same member.
        let declared = node.kind() == Kind::PropertyDeclaration
            || node.kind() == Kind::Parameter && !node.modifier_flags().is_empty();
        if !declared || fields.contains_key(&node) {
            continue;
        }
        let Some(name) = node
            .name()
            .filter(|name| matches!(name.kind(), Kind::Identifier | Kind::StringLiteral))
        else {
            continue;
        };
        let class = match node.kind() {
            Kind::Parameter => node.parent().and_then(|constructor| constructor.parent()),
            _ => node.parent(),
        };
        let ty = crate::check::element_types::type_at(checker, node);
        let callable = !checker
            .get_signatures_of_type(ty, tsrs_checker::SignatureKind::Call)
            .is_empty()
            || ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown);
        let read = receivers.get(name.text()).map_or(&[][..], Vec::as_slice);
        for (field, only_called) in fields.iter_mut() {
            if !field.name().is_some_and(|own| own.text() == name.text()) {
                continue;
            }
            let (Some(class), Some(owner)) = (class, field.parent()) else {
                *only_called = false;
                continue;
            };
            if super::inheritance::names_above(checker, class, owner)
                || super::inheritance::names_above(checker, owner, class)
                || callable && flow.may_share(checker, class, owner, read)
            {
                *only_called = false;
            }
        }
    }
}

/// Whether `node` is a string literal that is only asked to be some string.
fn is_plain_string(checker: &mut Checker, node: P<Node>) -> bool {
    node.kind() == Kind::StringLiteral
        && checker
            .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
            .is_some_and(|ty| {
                ty.flags() == TypeFlags::String
                    || ty
                        .flags()
                        .intersects(TypeFlags::Any | TypeFlags::Unknown | TypeFlags::NonPrimitive)
            })
}

/// Gives up the `methods` whose name another class of an inheritance declares: the field of one
/// would shadow, or be shadowed by, the member the other adds to the same object.
fn block_related_members(
    checker: &mut Checker,
    nodes: &[P<Node>],
    methods: &mut std::collections::HashMap<P<Node>, bool>,
) {
    let classes: Vec<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|node| matches!(node.kind(), Kind::ClassDeclaration | Kind::ClassExpression))
        .collect();
    for (method, kept) in methods.iter_mut() {
        let (Some(owner), Some(name)) = (method.parent(), method.name()) else {
            continue;
        };
        for class in &classes {
            if *class == owner {
                continue;
            }
            let mut members = Vec::new();
            class.for_each_child(&mut |member| {
                members.push(member);
                false
            });
            let is_static = method.modifier_flags().contains(ModifierFlags::Static);
            let declares = members.into_iter().any(|member| {
                member.modifier_flags().contains(ModifierFlags::Static) == is_static
                    && member.name().is_some_and(|other| {
                        other.kind() == Kind::Identifier && other.text() == name.text()
                    })
            });
            if declares
                && (super::inheritance::names_above(checker, *class, owner)
                    || super::inheritance::names_above(checker, owner, *class))
            {
                *kept = false;
            }
        }
    }
}

/// Marks the fields that a name reaches other than as a callee, and gives up the names that reach
/// a declaration this pass does not own.
fn mark_name_uses(
    checker: &mut Checker,
    flow: &mut InstanceFlow,
    nodes: &[P<Node>],
    fields: &mut std::collections::HashMap<P<Node>, bool>,
    blocked: &mut std::collections::HashSet<String>,
    writable: bool,
) {
    for node in nodes {
        // Every spelling of a name that may reach a field: an identifier, and a string key.
        if !matches!(
            node.kind(),
            Kind::Identifier | Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral
        ) {
            continue;
        }
        // The name a member is declared by is not a use.
        if node.parent().is_some_and(|parent| {
            matches!(
                parent.kind(),
                Kind::PropertyDeclaration
                    | Kind::PropertySignature
                    | Kind::MethodDeclaration
                    | Kind::MethodSignature
                    | Kind::GetAccessor
                    | Kind::SetAccessor
            ) && parent.name() == Some(*node)
        }) {
            continue;
        }
        let access = node
            .parent()
            .filter(|access| access.kind() == Kind::PropertyAccessExpression)
            .filter(|access| access.as_property_access_expression().name() == *node);
        let called = access.is_some_and(|access| super::value_flow::called_by(access).is_some());
        // A plain string is no key of a class, so it reaches no slot.
        if writable && is_plain_string(checker, *node) {
            continue;
        }
        // A slot is assigned: a write through its own declaration reads nothing.
        let written = writable && access.is_some_and(is_replaced);
        let declarations: Vec<P<Node>> = match checker.get_symbol_at_location_exported(*node) {
            Some(symbol) => symbol.declarations().to_vec(),
            // A name without a symbol is a use only where it is a property or a key.
            None if access.is_some() || node.kind() != Kind::Identifier => {
                if !called {
                    match access {
                        Some(access) => {
                            let object = access.as_property_access_expression().expression();
                            let receiver = crate::check::element_types::type_at(checker, object);
                            mark_held(checker, flow, receiver, node.text(), fields);
                        }
                        None => {
                            blocked.insert(node.text().to_owned());
                        }
                    }
                }
                continue;
            }
            None => continue,
        };
        for declaration in &declarations {
            if let Some(only_called) = fields.get_mut(declaration)
                && !called
                && !written
            {
                *only_called = false;
            }
        }
        let foreign = declarations.iter().any(|declaration| {
            !fields.contains_key(declaration)
                // A parameter that declares no property is a local, which only shares the name.
                && !(writable
                    && declaration.kind() == Kind::Parameter
                    && declaration.modifier_flags().is_empty())
                && matches!(
                    declaration.kind(),
                    Kind::PropertyDeclaration
                        | Kind::PropertySignature
                        | Kind::MethodDeclaration
                        | Kind::MethodSignature
                        | Kind::GetAccessor
                        | Kind::SetAccessor
                        | Kind::Parameter
                )
        });
        if (foreign || declarations.len() > 1) && !called {
            // A read through a receiver reaches only what the receiver may hold.
            match access {
                Some(access) => {
                    let object = access.as_property_access_expression().expression();
                    let receiver = crate::check::element_types::type_at(checker, object);
                    mark_held(checker, flow, receiver, node.text(), fields);
                }
                None => {
                    blocked.insert(node.text().to_owned());
                }
            }
        }
    }
}

/// The class types whose instances own a field arrow, with the instantiations of the generic ones
/// that occur in the source.
fn instance_classes(
    checker: &mut Checker,
    nodes: &[P<Node>],
    arrow_owners: &std::collections::HashSet<P<Node>>,
) -> Vec<P<Type>> {
    let mut generic_classes = std::collections::HashSet::new();
    let mut classes: Vec<P<Type>> = nodes
        .iter()
        .copied()
        .filter(|node| matches!(node.kind(), Kind::ClassDeclaration | Kind::ClassExpression))
        .filter_map(|class| {
            let ty = crate::check::element_types::type_at(checker, class);
            let ty = ty
                .symbol()
                .map(|symbol| checker.get_declared_type_of_symbol_exported(symbol))
                .unwrap_or(ty);
            if !arrow_owners.contains(&class) && !inherits_arrow(checker, ty, arrow_owners) {
                return None;
            }
            if !class.type_parameters().is_empty()
                && let Some(symbol) = ty.symbol()
            {
                generic_classes.insert(symbol);
            }
            Some(ty)
        })
        .collect();
    // A generic declaration need not fit a concrete structural supertype even when an
    // instance does. Keep the instantiated class types that occur in the source as well.
    if !generic_classes.is_empty() {
        let mut seen: std::collections::HashSet<_> = classes.iter().copied().collect();
        for node in nodes.iter().copied().filter(|node| {
            (tsrs_ast::is_expression(*node) && !tsrs_ast::is_part_of_type_node(*node))
                || node.kind() == Kind::TypeReference
        }) {
            let ty = crate::check::element_types::type_at(checker, node);
            if ty.flags().intersects(TypeFlags::Object)
                && ty.object_flags().intersects(ObjectFlags::Reference)
                && ty
                    .symbol()
                    .is_some_and(|symbol| generic_classes.contains(&symbol))
                && seen.insert(ty)
            {
                classes.push(ty);
            }
        }
    }
    classes
}

/// What the allow-list sees of the project's values: a use that may let an instance be observed
/// gives up the fields it can reach.
struct ValueUses<'a> {
    host: &'a super::host_registry::HostRegistry,
    members: &'a std::collections::HashMap<P<Node>, bool>,
    program: &'a tsrs_compiler::Program,
    stringify: &'a [P<Node>],
    checker: &'a mut Checker,
    owned: &'a std::collections::HashSet<P<Node>>,
    classes: &'a [P<Type>],
    object_members: &'a std::collections::HashMap<&'static str, Vec<P<Node>>>,
    value_container_owners: &'a HashSet<P<Node>>,
    nodes: &'a [P<Node>],
    calls: &'a mut CalledBodies,
    blocked: &'a mut std::collections::HashSet<String>,
}

impl ValueUses<'_> {
    fn visit(self, node: P<Node>) {
        let ValueUses {
            host,
            members,
            program,
            stringify,
            mut checker,
            owned,
            classes,
            object_members,
            value_container_owners,
            nodes,
            calls,
            blocked,
        } = self;
        if node.kind() == Kind::BindingElement
            && node.as_binding_element().dot_dot_dot_token().is_some()
        {
            // `const { a, ...rest } = value` copies the own properties of the value.
            if let Some(pattern) = node.parent() {
                let ty = crate::check::element_types::type_at(checker, pattern);
                if reaches_project!(checker, ty, owned, classes) {
                    blocked.insert("*".to_owned());
                }
            }
            return;
        }
        if !tsrs_ast::is_expression_node(node) || tsrs_ast::is_part_of_type_node(node) {
            return;
        }
        let Some(mut parent) = node.parent() else {
            return;
        };
        // The name of a member or a declaration is not a use of a value.
        if parent.kind() == Kind::PropertyAccessExpression
            && parent.as_property_access_expression().name() == node
            || matches!(
                parent.kind(),
                Kind::PropertyDeclaration
                    | Kind::PropertySignature
                    | Kind::MethodDeclaration
                    | Kind::MethodSignature
                    | Kind::GetAccessor
                    | Kind::SetAccessor
                    | Kind::FunctionDeclaration
                    | Kind::ClassDeclaration
                    | Kind::ClassExpression
                    | Kind::PropertyAssignment
                    | Kind::Parameter
                    | Kind::VariableDeclaration
                    | Kind::BindingElement
            ) && parent.name() == Some(node)
        {
            return;
        }
        let into = sink(node);
        // A spread hands on what it holds: to a call, or to the array it is written in.
        if let Sink::Spread(element) = into {
            let Some(outer) = element.parent() else {
                return;
            };
            parent = outer;
        }
        let operand = matches!(into, Sink::Member(_) | Sink::Element(_) | Sink::Callee(_))
            || parent.kind() == Kind::TaggedTemplateExpression
                && parent.as_tagged_template_expression().tag() == node;
        // A function value of unknown provenance is later called with values this pass never
        // sees (`xs.map(Object.keys)`, `const { keys } = Object`).
        if matches!(
            node.kind(),
            Kind::Identifier | Kind::PropertyAccessExpression
        ) && !(operand && is_call_like(parent))
            && !(operand
                && matches!(
                    parent.kind(),
                    Kind::PropertyAccessExpression | Kind::ElementAccessExpression
                ))
            && !(parent.kind() == Kind::PropertyAccessExpression
                && parent.as_property_access_expression().name() == node)
        {
            let symbol = if node.kind() == Kind::Identifier {
                checker.get_symbol_at_location_exported(node)
            } else {
                super::called_body::possible_symbol(checker, node)
            };
            let declarations: Vec<P<Node>> = symbol
                .map(|symbol| symbol.declarations().to_vec())
                .unwrap_or_default();
            if !declarations.is_empty()
                && !calls.holds_source_code(checker, nodes, node)
                && !declarations.iter().all(|declaration| {
                    matches!(
                        declaration.kind(),
                        Kind::PropertyDeclaration
                            | Kind::PropertySignature
                            | Kind::GetAccessor
                            | Kind::SetAccessor
                    ) && owned.contains(declaration)
                })
            {
                // Why only a parameter that may hold an instance: a function that takes numbers
                // or nothing cannot be handed one.
                let ty = crate::check::element_types::type_at(checker, node);
                let mut takes_instances = false;
                for kind in [SignatureKind::Call, SignatureKind::Construct] {
                    for signature in checker.get_signatures_of_type_exported(ty, kind) {
                        for position in
                            0..crate::check::signature_positions::count(checker, *signature)
                        {
                            let parameter =
                                checker.get_type_at_position_exported(*signature, position);
                            takes_instances |= reaches_project!(checker, parameter, owned, classes);
                        }
                    }
                }
                if takes_instances {
                    blocked.insert("*".to_owned());
                }
            }
        }
        // Why `into` and not the parent's kind: a use that `value_flow` does not follow keeps
        // the value.
        let hazard = match into {
            // The value passes on to a place whose own uses are checked where they stand. An
            // assertion that erases the tracked type breaks the premise that they can be found by
            // their type.
            Sink::Through(outer) => {
                let ty = crate::check::element_types::type_at(checker, outer);
                !reaches_project!(checker, ty, owned, classes)
            }
            Sink::Unused
            | Sink::Compared
            | Sink::Thrown
            | Sink::Declares(_)
            | Sink::Initializes(_)
            | Sink::Default(_)
            | Sink::Returned(_)
            | Sink::ArrayElement(_)
            | Sink::Property { .. }
            | Sink::Iterated(_)
            | Sink::Awaited(_)
            | Sink::Yielded { .. } => false,
            // An assignment pattern consumes properties rather than just forwarding the value.
            Sink::Assigned { target, .. } => matches!(
                target.kind(),
                Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression
            ),
            Sink::Member(access) => {
                let name = access.as_property_access_expression().name();
                match super::called_body::possible_symbol(checker, access) {
                    Some(symbol) if !symbol.declarations().is_empty() => {
                        symbol.declarations().iter().any(|declaration| {
                            object_members
                                .get(symbol.name())
                                .is_some_and(|own| own.contains(declaration))
                        })
                    }
                    _ => object_members.contains_key(name.text()),
                }
            }
            Sink::Element(access) => {
                let key = access.as_element_access_expression().argument_expression();
                if matches!(
                    key.kind(),
                    Kind::StringLiteral | Kind::NoSubstitutionTemplateLiteral
                ) {
                    object_members.contains_key(key.text())
                } else {
                    let receiver = crate::check::element_types::type_at(checker, node);
                    let any_receiver = receiver
                        .flags()
                        .intersects(TypeFlags::Any | TypeFlags::Unknown);
                    // Why `any` first: it is assignable to every type, array-like ones included.
                    if reaches_project!(checker, receiver, owned, classes)
                        && (any_receiver || !checker.is_array_like_type_exported(receiver))
                    {
                        let key_type = crate::check::element_types::type_at(checker, key);
                        if let Some(names) = literal_keys::finite_string_keys(key_type) {
                            for name in names {
                                blocked.insert(name.to_owned());
                                if object_members.contains_key(name) {
                                    blocked.insert("*".to_owned());
                                }
                            }
                        } else if !numeric_key_cannot_name_field(key_type) {
                            blocked.insert("*".to_owned());
                        }
                    }
                    false
                }
            }
            Sink::Callee(_) => false,
            Sink::Argument(call)
                if super::conversion_members::observes_only_conversion(
                    checker, host, call, node, owned, members,
                ) =>
            {
                false
            }
            Sink::Argument(call) if serializes(checker, stringify, call, node) => {
                // Why not this one: the writer calls a `toJSON` that a property holds as such.
                blocked.insert(called_body::TO_JSON.to_owned());
                false
            }
            Sink::Spread(_) if parent.kind() == Kind::ArrayLiteralExpression => false,
            // An argument is safe where the call runs only code that is followed.
            Sink::Argument(_) | Sink::Spread(_) => match parent.kind() {
                Kind::CallExpression | Kind::NewExpression => !calls.runs_followed_code(
                    program,
                    checker,
                    nodes,
                    value_container_owners,
                    parent,
                ),
                _ => true,
            },
            Sink::ObjectSpread(_) | Sink::Tag(_) | Sink::Unknown(_) => true,
        };
        if hazard {
            let ty = crate::check::element_types::type_at(checker, node);
            if reaches_project!(checker, ty, owned, classes) {
                blocked.insert("*".to_owned());
            }
        }
    }
}

/// The default library's `JSON.stringify`.
fn stringify_declarations(program: &tsrs_compiler::Program, checker: &mut Checker) -> Vec<P<Node>> {
    let Some(json) = checker.get_global_symbol_exported("JSON", tsrs_ast::SymbolFlags::Value, None)
    else {
        return Vec::new();
    };
    let ty = checker.get_type_of_symbol_exported(json);
    checker
        .get_property_of_type_exported(ty, "stringify")
        .map(|member| member.declarations().to_vec())
        .unwrap_or_default()
        .into_iter()
        .filter(|&declaration| {
            library_identity::is_default_library_declaration(program, declaration)
        })
        .collect()
}

/// Whether `value` is what `call` of `JSON.stringify` writes, with no replacer function. The text
/// leaves a function out whether the object or its prototype holds it, and calls a `toJSON` of
/// either; a replacer function would be handed the own ones.
pub(super) fn serializes(
    checker: &mut Checker,
    stringify: &[P<Node>],
    call: P<Node>,
    value: P<Node>,
) -> bool {
    let arguments = call.arguments();
    arguments.first() == Some(&value)
        && checker
            .get_resolved_signature_exported(call)
            .declaration()
            .is_some_and(|declaration| stringify.contains(&declaration))
        && arguments.get(1).is_none_or(|&replacer| {
            let ty = crate::check::element_types::type_at(checker, replacer);
            nullability::is_nullish(ty) || checker.is_array_like_type_exported(ty)
        })
}

/// The former numeric key exemption did not cover negative literals or named unions.
/// This is local to the field-arrow rule: it is not a proof of record membership.
fn numeric_key_cannot_name_field(ty: P<Type>) -> bool {
    let members = if ty.flags() == TypeFlags::Union {
        if ty.alias().is_some() {
            return false;
        }
        ty.types()
    } else {
        std::slice::from_ref(&ty)
    };
    !members.is_empty()
        && members.iter().all(|member| match member.flags() {
            TypeFlags::Number => true,
            TypeFlags::NumberLiteral => matches!(
                member.as_literal_type().value(),
                Some(LiteralValue::Number(value)) if value.0.is_finite() && value.0 >= 0.0
            ),
            _ => false,
        })
}

/// Bases are matched by symbol rather than by generic instantiation or class name.
fn inherits_arrow(
    checker: &mut Checker,
    ty: P<Type>,
    owners: &std::collections::HashSet<P<Node>>,
) -> bool {
    let owned = |ty: P<Type>| {
        ty.symbol().is_some_and(|symbol| {
            symbol
                .declarations()
                .iter()
                .any(|node| owners.contains(node))
        })
    };
    let Some(symbol) = ty.symbol() else {
        return false;
    };
    let declared = checker.get_declared_type_of_symbol_exported(symbol);
    owned(ty)
        || crate::check::inheritance::with_bases(checker, declared)
            .into_iter()
            .any(owned)
}

/// The members of a union or intersection, and of the type arguments of an object type (an array,
/// a tuple, a `Set`, a `Map`): a container of instances hands them to whatever consumes it.
fn expand(checker: &mut Checker, ty: P<Type>, out: &mut Vec<P<Type>>) {
    if ty.is_union() || ty.is_intersection() {
        for member in ty.types() {
            expand(checker, *member, out);
        }
    } else {
        out.push(ty);
        if ty.flags().intersects(TypeFlags::Object)
            && ty.object_flags().intersects(ObjectFlags::Reference)
        {
            for argument in crate::type_arguments(checker, ty) {
                expand(checker, *argument, out);
            }
        }
    }
}

/// Whether a node is a call-like expression whose callee position `node` may hold.
fn is_call_like(node: P<Node>) -> bool {
    matches!(
        node.kind(),
        Kind::CallExpression | Kind::NewExpression | Kind::TaggedTemplateExpression
    )
}

/// Find the checked default-library owner declarations once per analysis. These
/// names only query the program's global type symbols; no member owner is
/// classified by spelling.
fn default_value_container_owners(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
) -> HashSet<P<Node>> {
    [
        "Array",
        "ReadonlyArray",
        "Map",
        "ReadonlyMap",
        "Set",
        "ReadonlySet",
        "WeakMap",
        "WeakSet",
    ]
    .into_iter()
    .filter_map(|name| checker.get_global_symbol_exported(name, tsrs_ast::SymbolFlags::Type, None))
    .flat_map(|symbol| symbol.declarations().to_vec())
    .filter(|&owner| {
        matches!(
            owner.kind(),
            Kind::InterfaceDeclaration | Kind::ClassDeclaration
        ) && library_identity::is_default_library_declaration(program, owner)
    })
    .collect()
}

/// Whether a write gives `access` a value without reading it.
fn is_replaced(access: P<Node>) -> bool {
    super::value_flow::write_of(access).is_some_and(|write| !write.deletes && !write.reads)
}
