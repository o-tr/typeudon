//! Authenticate fixed byte-array semantics from default-library declaration
//! identity. A structural lookalike or the empty project stub grants no capability.
use super::*;
use crate::hir::TypedArrayKind;

const KINDS: [(TypedArrayKind, &str); 8] = [
    (TypedArrayKind::Uint8, "Uint8Array"),
    (TypedArrayKind::Int32, "Int32Array"),
    (TypedArrayKind::Uint16, "Uint16Array"),
    (TypedArrayKind::Uint32, "Uint32Array"),
    (TypedArrayKind::Int8, "Int8Array"),
    (TypedArrayKind::Uint8Clamped, "Uint8ClampedArray"),
    (TypedArrayKind::Float32, "Float32Array"),
    (TypedArrayKind::Float64, "Float64Array"),
];

/// The authenticated library types a member call is matched against.
#[derive(Clone, Copy)]
struct Authentic {
    typed: Targets,
    arrays: arrays::Targets,
}

#[derive(Clone, Copy, Default)]
pub struct Targets {
    types: [Option<P<Type>>; 8],
}
impl Targets {
    pub(super) fn kind(self, ty: P<Type>) -> Option<TypedArrayKind> {
        if ty.flags() != TypeFlags::Object {
            return None;
        }
        KINDS
            .iter()
            .zip(self.types)
            .find_map(|((kind, _), target)| {
                target
                    .filter(|target| ty == *target || ty.target() == Some(*target))
                    .map(|_| *kind)
            })
    }
    pub fn value_type(self, ty: P<Type>) -> Option<ValueType> {
        super::types::family_type(ty, &mut |ty| self.kind(ty).map(ValueType::typed_array))
    }
}

/// The library declarations of one typed-array class, authenticated by declaration identity.
pub struct Authenticated {
    kind: TypedArrayKind,
    variable: P<tsrs_ast::Symbol>,
    instance: P<Type>,
    declarations: Vec<P<Node>>,
}

fn authenticate_kind(
    checker: &mut Checker,
    all: &[P<Node>],
    kind: TypedArrayKind,
    name: &str,
) -> Option<Authenticated> {
    let constructor = format!("{name}Constructor");
    let declarations: Vec<_> = all
        .iter()
        .copied()
        .filter(|node| {
            matches!(
                node.kind(),
                Kind::InterfaceDeclaration | Kind::VariableDeclaration
            ) && node.name().is_some_and(|n| {
                n.kind() == Kind::Identifier && (n.text() == name || n.text() == constructor)
            })
        })
        .collect();
    // This includes every library extension, and rejects source/global merges.
    if declarations.iter().any(|node| {
        node.name()
            .and_then(|n| checker.get_symbol_at_location_exported(n))
            .is_none_or(|symbol| {
                symbol
                    .declarations()
                    .iter()
                    .any(|d| !declarations.contains(d))
            })
    }) {
        return None;
    }
    let variable = declarations.iter().copied().find(|node| {
        node.kind() == Kind::VariableDeclaration
            && node
                .name()
                .is_some_and(|n| n.kind() == Kind::Identifier && n.text() == name)
    })?;
    let symbol = variable
        .name()
        .and_then(|n| checker.get_symbol_at_location_exported(n))?;
    if symbol.value_declaration() != Some(variable) {
        return None;
    }
    let instance = declarations.iter().find(|node| {
        node.kind() == Kind::InterfaceDeclaration
            && node
                .name()
                .is_some_and(|n| n.kind() == Kind::Identifier && n.text() == name)
    })?;
    let instance_symbol = instance
        .name()
        .and_then(|n| checker.get_symbol_at_location_exported(n))?;
    Some(Authenticated {
        kind,
        variable: symbol,
        instance: checker.get_declared_type_of_symbol_exported(instance_symbol),
        declarations,
    })
}

#[derive(Default)]
pub struct Members {
    constructors: Vec<P<Node>>,
    lengths: Vec<P<Node>>,
    byte_lengths: Vec<P<Node>>,
    slices: Vec<P<Node>>,
    sets: Vec<P<Node>>,
    subarrays: Vec<P<Node>>,
    fills: Vec<P<Node>>,
    copy_withins: Vec<P<Node>>,
    maps: Vec<P<Node>>,
    joins: Vec<P<Node>>,
    /// Every construct signature of the constructor interface, whatever its parameter.
    all_constructors: Vec<P<Node>>,
    ofs: Vec<P<Node>>,
}

fn collect_members(authenticated: &Authenticated) -> Members {
    let mut result = Members::default();
    for declaration in &authenticated.declarations {
        if declaration.kind() != Kind::InterfaceDeclaration {
            continue;
        }
        let is_instance = declaration.name().is_some_and(|n| {
            n.kind() == Kind::Identifier
                && KINDS
                    .iter()
                    .any(|(kind, name)| *kind == authenticated.kind && n.text() == *name)
        });
        for member in declaration.as_interface_declaration().members().nodes() {
            if is_instance && member.kind() == Kind::MethodSignature {
                match member.name().filter(|n| n.kind() == Kind::Identifier) {
                    Some(n) if n.text() == "slice" => result.slices.push(*member),
                    Some(n) if n.text() == "set" => result.sets.push(*member),
                    Some(n) if n.text() == "subarray" => result.subarrays.push(*member),
                    Some(n) if n.text() == "fill" => result.fills.push(*member),
                    Some(n) if n.text() == "map" => result.maps.push(*member),
                    Some(n) if matches!(n.text(), "join" | "toString") => {
                        result.joins.push(*member);
                    }
                    Some(n) if n.text() == "copyWithin" => result.copy_withins.push(*member),
                    _ => {}
                }
            }
            if !is_instance && member.kind() == Kind::ConstructSignature {
                result.all_constructors.push(*member);
            }
            if !is_instance
                && member.kind() == Kind::MethodSignature
                && member
                    .name()
                    .is_some_and(|n| n.kind() == Kind::Identifier && n.text() == "of")
            {
                result.ofs.push(*member);
            }
            if !is_instance
                && member.kind() == Kind::ConstructSignature
                && let [parameter] = member.parameters()
                && parameter
                    .type_node()
                    .is_some_and(|ty| ty.kind() == Kind::NumberKeyword)
            {
                result.constructors.push(*member);
            }
            if is_instance
                && member.kind() == Kind::PropertySignature
                && member
                    .name()
                    .is_some_and(|n| n.kind() == Kind::Identifier && n.text() == "length")
            {
                result.lengths.push(*member);
            }
            if is_instance
                && member.kind() == Kind::PropertySignature
                && member
                    .name()
                    .is_some_and(|n| n.kind() == Kind::Identifier && n.text() == "byteLength")
            {
                result.byte_lengths.push(*member);
            }
        }
    }
    result
}

/// The authenticated classes and their instance types, before any node is registered: the
/// `ArrayLike` proof asks which class an argument type is, and the registration below then
/// registers the members of the classes that were authenticated.
pub fn authenticate_targets(
    checker: &mut Checker,
    libraries: &[P<Node>],
) -> (Targets, Vec<(Authenticated, Members)>) {
    let mut all = Vec::new();
    for library in libraries {
        all.extend_from_slice(&library_declarations(*library));
    }
    let mut targets = Targets::default();
    let mut classes = Vec::new();
    for (position, (kind, name)) in KINDS.iter().enumerate() {
        if let Some(class) = authenticate_kind(checker, &all, *kind, name) {
            targets.types[position] = Some(class.instance);
            let members = collect_members(&class);
            classes.push((class, members));
        }
    }
    (targets, classes)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn register(
    checker: &mut Checker,
    targets: Targets,
    classes: &[(Authenticated, Members)],
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
    array_targets: arrays::Targets,
    view: &array_like::View,
) -> Targets {
    // Why stop here: without an authenticated class no node can be registered, and the loop
    // below asks the checker for a type before it looks at the classes.
    if classes.is_empty() {
        return targets;
    }
    for node in nodes {
        let receiver = match node.kind() {
            Kind::CallExpression => node
                .expression()
                .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                .map(|callee| callee.as_property_access_expression().expression()),
            Kind::PropertyAccessExpression => {
                Some(node.as_property_access_expression().expression())
            }
            Kind::NewExpression => None,
            _ => continue,
        };
        // Why once per node and not per class: a receiver has one type, so at most one class's
        // members can match, and the checker answers a type query anew each time. A receiver
        // the `ArrayLike` view proves is a typed array of its class although its written type
        // is the interface's: the members it offers are the interface's, and the registrations
        // below tell them apart by their declarations.
        let receiver = receiver.and_then(|receiver| {
            targets
                .kind(crate::check::element_types::type_at(checker, receiver))
                .or_else(|| view.expression_kind(checker, receiver))
        });
        for (class, members) in classes {
            if receiver == Some(class.kind) {
                register_member(
                    checker,
                    Authentic {
                        typed: targets,
                        arrays: array_targets,
                    },
                    class.kind,
                    members,
                    *node,
                    source,
                    checked,
                    view,
                );
            }
            register_construction(checker, targets, class, members, *node, source, checked);
        }
    }
    targets
}

/// The registrations of `node` as a construction of a typed array of `class`.
fn register_construction(
    checker: &mut Checker,
    targets: Targets,
    class: &Authenticated,
    members: &Members,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
) {
    let kind = class.kind;
    let of_class = |ty: P<Type>| targets.kind(ty) == Some(kind);
    if node.kind() == Kind::NewExpression
        && let Some(callee) = node.expression()
        && callee.kind() == Kind::Identifier
        && checker.get_symbol_at_location_exported(callee) == Some(class.variable)
        && checker
            .get_resolved_signature_exported(node)
            .declaration()
            .is_some_and(|decl| members.constructors.contains(&decl))
        && of_class(crate::check::element_types::type_at(checker, node))
        && let Some(site) = crate::site::Site::of_tsrs_node(source, node)
    {
        checked.arrays.typed_array_constructors.insert(site, kind);
    }
    if typed_array_literal(checker, class, members, node, &of_class).is_some()
        && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
    {
        checked.arrays.typed_array_literals.insert(site, kind);
    }
}

/// The registrations of `node`, a call of a member or a read of a property, whose receiver is a
/// typed array of `kind`.
#[allow(clippy::too_many_arguments)]
fn register_member(
    checker: &mut Checker,
    Authentic {
        typed: targets,
        arrays: array_targets,
    }: Authentic,
    kind: TypedArrayKind,
    members: &Members,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    view: &array_like::View,
) {
    if node.kind() == Kind::PropertyAccessExpression {
        let member = node.as_property_access_expression();
        if let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
            && let [declaration] = symbol.declarations()
            && (members.lengths.contains(declaration)
                || (view.is_length_declaration(*declaration)
                    && view.expression_kind(checker, member.expression()) == Some(kind)))
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.arrays.array_lengths.insert(site);
        }
        if let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
            && let [declaration] = symbol.declarations()
            && members.byte_lengths.contains(declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            // `byteLength` is the element count times the element size, so it reads the length.
            checked.arrays.array_lengths.insert(site);
            checked.arrays.typed_array_byte_lengths.insert(
                site,
                match kind {
                    TypedArrayKind::Uint8 | TypedArrayKind::Int8 | TypedArrayKind::Uint8Clamped => {
                        1.0
                    }
                    TypedArrayKind::Uint16 | TypedArrayKind::Uint16Wide => 2.0,
                    TypedArrayKind::Int32 | TypedArrayKind::Uint32 | TypedArrayKind::Float32 => 4.0,
                    TypedArrayKind::Float64 => 8.0,
                },
            );
        }
        return;
    }
    // Why the callee is a property access: the caller read the receiver of a call from one.
    let Some(callee) = node.expression() else {
        return;
    };
    let member = callee.as_property_access_expression();
    // Why not the joins check below: a proven `ArrayLike` receiver writes `toString` against
    // `Object.prototype`, whose declaration is not one of the class's, but the instance that
    // arrives answers it as the class's text, which the lowering writes as its `join`.
    if (0..=1).contains(&node.arguments().len())
        && !node
            .arguments()
            .iter()
            .any(|argument| argument.kind() == Kind::SpreadElement)
        && checker
            .get_symbol_at_location_exported(member.name())
            .is_some_and(|symbol| {
                !symbol.declarations().is_empty()
                    && symbol
                        .declarations()
                        .iter()
                        .all(|declaration| view.is_text_declaration(*declaration))
            })
        && view.expression_kind(checker, member.expression()) == Some(kind)
        && let Some(offset) = member_name_site(node, source)
    {
        checked.host_calls.array_callback_calls.insert(
            offset,
            ArrayCallback {
                method: ArrayCallbackMethod::Join,
                array: ValueType::typed_array(kind),
                element: ValueType::plain(ScalarKind::Number),
                result: None,
                require_dense: false,
                excludes_undefined: false,
                result_excludes_undefined: false,
                result_admits_undefined: false,
            },
        );
    }
    if let Some(declaration) = checker.get_resolved_signature_exported(node).declaration()
        && members.slices.contains(&declaration)
        && let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
        && !symbol.declarations().is_empty()
        && symbol
            .declarations()
            .iter()
            .all(|member| members.slices.contains(member))
        && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
    {
        checked.host_calls.array_slice_calls.insert(site);
    }
    if typed_array_member_call(checker, &members.fills, node, 1..=3)
        && let Some(offset) = member_name_site(node, source)
    {
        checked.host_calls.array_fill_calls.insert(offset);
    }
    if typed_array_member_call(checker, &members.copy_withins, node, 2..=3)
        && let Some(offset) = member_name_site(node, source)
    {
        checked.host_calls.array_copy_within_calls.insert(offset);
    }
    if typed_array_member_call(checker, &members.maps, node, 1..=2)
        && let Some(offset) = member_name_site(node, source)
    {
        // The result is a typed array of the receiver's class, whatever the callback returns.
        checked.host_calls.array_callback_calls.insert(
            offset,
            ArrayCallback {
                method: ArrayCallbackMethod::Map,
                array: ValueType::typed_array(kind),
                element: ValueType::plain(ScalarKind::Number),
                result: Some(ValueType::typed_array(kind)),
                require_dense: false,
                excludes_undefined: false,
                result_excludes_undefined: false,
                result_admits_undefined: false,
            },
        );
    }
    if typed_array_member_call(checker, &members.joins, node, 0..=1)
        && let Some(offset) = member_name_site(node, source)
    {
        // The text of a typed array is its `join`, which the lowering writes as a loop.
        checked.host_calls.array_callback_calls.insert(
            offset,
            ArrayCallback {
                method: ArrayCallbackMethod::Join,
                array: ValueType::typed_array(kind),
                element: ValueType::plain(ScalarKind::Number),
                result: None,
                require_dense: false,
                excludes_undefined: false,
                result_excludes_undefined: false,
                result_admits_undefined: false,
            },
        );
    }
    if typed_array_set_source(checker, kind, targets, &members.sets, node)
        && let Some(offset) = member_name_site(node, source)
    {
        checked.host_calls.typed_array_set_calls.insert(offset);
    }
    if typed_array_member_call(checker, &members.sets, node, 1..=2)
        && let Some(offset) = member_name_site(node, source)
        && let source_type = crate::check::element_types::type_at(checker, node.arguments()[0])
        && let Ok((leaf, 0)) = arrays::element_leaf(checker, source_type, array_targets)
        && leaf.flags() == TypeFlags::Number
    {
        checked.host_calls.typed_array_set_array_calls.insert(
            offset,
            (
                ValueType::typed_array(kind),
                ArrayElementKind::Scalar(ScalarKind::Number),
            ),
        );
    }
    if typed_array_member_call(checker, &members.subarrays, node, 0..=2)
        && let Some(offset) = member_name_site(node, source)
    {
        checked.host_calls.typed_array_subarray_calls.insert(offset);
    }
}

/// The member name of a call such as `receiver.name(...)` as a typed site.
fn member_name_site(
    call: P<Node>,
    source: &str,
) -> Option<crate::site::Site<crate::site::MemberName>> {
    crate::site::Site::of_tsrs(
        source,
        call.expression()?.as_property_access_expression().name(),
    )
}

/// A call `receiver.member(...)` with no spread, of a receiver the caller found to be a typed
/// array, whose resolved declaration is one of the library signatures in `members`.
fn typed_array_member_call(
    checker: &mut Checker,
    members: &[P<Node>],
    call: P<Node>,
    arguments: std::ops::RangeInclusive<usize>,
) -> bool {
    if call.kind() != Kind::CallExpression
        || !arguments.contains(&call.arguments().len())
        || call
            .arguments()
            .iter()
            .any(|argument| argument.kind() == Kind::SpreadElement)
    {
        return false;
    }
    let Some(callee) = call.expression() else {
        return false;
    };
    if callee.kind() != Kind::PropertyAccessExpression {
        return false;
    }
    let member = callee.as_property_access_expression();
    checker
        .get_resolved_signature_exported(call)
        .declaration()
        .is_some_and(|declaration| members.contains(&declaration))
        && checker
            .get_symbol_at_location_exported(member.name())
            .is_some_and(|symbol| {
                !symbol.declarations().is_empty()
                    && symbol.declarations().iter().all(|d| members.contains(d))
            })
}

/// Whether `call` is `bytes.set(source, offset?)` with a source of the receiver's own class.
fn typed_array_set_source(
    checker: &mut Checker,
    kind: TypedArrayKind,
    targets: Targets,
    sets: &[P<Node>],
    call: P<Node>,
) -> bool {
    typed_array_member_call(checker, sets, call, 1..=2)
        && targets.kind(crate::check::element_types::type_at(
            checker,
            call.arguments()[0],
        )) == Some(kind)
}

/// Whether `node` is `new Class([a, b, ...])` or `Class.of(a, b, ...)` of an authenticated class,
/// with plain elements only: a spread, a hole or a non-array argument stays unsupported.
fn typed_array_literal(
    checker: &mut Checker,
    class: &Authenticated,
    members: &Members,
    node: P<Node>,
    of_class: &impl Fn(P<Type>) -> bool,
) -> Option<()> {
    let plain = |arguments: &[P<Node>]| {
        arguments
            .iter()
            .all(|a| !matches!(a.kind(), Kind::SpreadElement | Kind::OmittedExpression))
    };
    match node.kind() {
        Kind::NewExpression => {
            let callee = node.expression()?;
            let [argument] = node.arguments() else {
                return None;
            };
            (callee.kind() == Kind::Identifier
                && argument.kind() == Kind::ArrayLiteralExpression
                && plain(argument.as_array_literal_expression().elements().nodes())
                && checker.get_symbol_at_location_exported(callee) == Some(class.variable)
                && checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    .is_some_and(|decl| members.all_constructors.contains(&decl))
                && of_class(crate::check::element_types::type_at(checker, node)))
            .then_some(())
        }
        Kind::CallExpression => {
            let callee = node.expression()?;
            if callee.kind() != Kind::PropertyAccessExpression || !plain(node.arguments()) {
                return None;
            }
            let member = callee.as_property_access_expression();
            let receiver = member.expression();
            (receiver.kind() == Kind::Identifier
                && checker.get_symbol_at_location_exported(receiver) == Some(class.variable)
                && checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    .is_some_and(|decl| members.ofs.contains(&decl))
                && of_class(crate::check::element_types::type_at(checker, node)))
            .then_some(())
        }
        _ => None,
    }
}
