//! Nominal fixed native arrays are never inferred from JavaScript array structure.
use super::*;
use crate::hir::{ListOp, NativeArrayKind};
use crate::wrappers;

#[derive(Clone, Copy, Default)]
pub struct Targets {
    class: Option<P<Type>>,
    int32: Option<P<Type>>,
    int64: Option<P<Type>>,
    byte: Option<P<Type>>,
    float: Option<P<Type>>,
    /// `UdonList<E>`.
    list: Option<P<Type>>,
}
impl Targets {
    pub fn is_list(self, ty: P<Type>) -> bool {
        self.list.is_some()
            && ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && ty.target() == self.list
    }
    /// Whether a read outside `ty` faults, as in .NET, and so never yields `undefined`.
    pub fn faults_outside(self, ty: P<Type>) -> bool {
        self.is_list(ty)
            || self.class.is_some()
                && ty.flags() == TypeFlags::Object
                && ty.object_flags().intersects(ObjectFlags::Reference)
                && ty.target() == self.class
    }
    /// The element of `UdonArray<E>` when `ty` is that class, present and without a length bound.
    pub fn element_of(self, checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
        if self.class.is_none()
            || ty.flags() != TypeFlags::Object
            || !ty.object_flags().intersects(ObjectFlags::Reference)
            || ty.target() != self.class
        {
            return None;
        }
        let [element, length] = crate::type_arguments(checker, ty) else {
            return None;
        };
        (length.flags() == TypeFlags::Number).then_some(*element)
    }
    pub fn value_type(self, checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
        super::types::family_type(ty, &mut |ty| self.member_type(checker, ty))
    }
    fn member_type(self, checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
        if let Some(kind) = self.list_kind(checker, ty) {
            return Some(ValueType::list(kind));
        }
        if self.class.is_none()
            || ty.flags() != TypeFlags::Object
            || !ty.object_flags().intersects(ObjectFlags::Reference)
            || ty.target() != self.class
        {
            return None;
        }
        let [element, _length] = crate::type_arguments(checker, ty) else {
            return None;
        };
        let kind = if element.flags() == TypeFlags::String {
            NativeArrayKind::String
        } else {
            self.element_kind(*element)?
        };
        Some(ValueType::native_array(kind))
    }
    fn element_kind(self, element: P<Type>) -> Option<NativeArrayKind> {
        if element.flags() == TypeFlags::Number {
            Some(NativeArrayKind::Number)
        } else if element.flags().intersects(TypeFlags::Boolean) {
            Some(NativeArrayKind::Boolean)
        } else if is_udon_int(element, self.int32) {
            Some(NativeArrayKind::Int32)
        } else if is_udon_int(element, self.byte) {
            Some(NativeArrayKind::Byte)
        } else if is_udon_int(element, self.int64) {
            Some(NativeArrayKind::Int64)
        } else if is_udon_int(element, self.float) {
            Some(NativeArrayKind::Single)
        } else {
            None
        }
    }
    /// The plain scalar a `reduce` accumulates: a string, a number, a boolean or an Udon numeric brand.
    fn scalar_type(self, ty: P<Type>) -> Option<ValueType> {
        if ty.flags() == TypeFlags::String {
            return Some(ValueType::plain(ScalarKind::String));
        }
        Some(ValueType::plain(self.element_kind(ty)?.element()))
    }
    /// The element kind of `UdonList<E>` when `ty` is that class and its descriptor stores `E`
    /// in a native array: a number, a boolean or an Udon numeric brand.
    pub fn list_kind(self, checker: &mut Checker, ty: P<Type>) -> Option<NativeArrayKind> {
        if !self.is_list(ty) {
            return None;
        }
        let [element] = crate::type_arguments(checker, ty) else {
            return None;
        };
        // A string element has no `default(T)` that the type admits (it is `null`, which the
        // element type excludes), so a list of strings never grows by default-filling; the
        // sizing members refuse it by type. A native `UdonArray<string>` is not a list element.
        if element.flags() == TypeFlags::String {
            return Some(NativeArrayKind::String);
        }
        self.element_kind(*element)
    }
}

/// How a static method of the host's `UdonArray` builds or reads a native array.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NativeMethod {
    /// `createNumber(length)`: a fresh array of that length.
    Factory,
    /// `copyNumbers(array)`: a native array holding the elements of an array.
    CopyIn,
    /// `toNumbers(native)`: an array holding the elements of a native array.
    CopyOut,
}

/// The factory and copy methods of `UdonArray` with their kind and shape, and its `length` properties.
type ArraySeeds = (Vec<(P<Node>, NativeArrayKind, NativeMethod)>, Vec<P<Node>>);

/// The static factory and copy methods and the `length` property of the host's `UdonArray`, keyed
/// by declaration. The spelled names are read here once; the call sites compare declarations.
fn seed_array_methods(class: P<Node>) -> ArraySeeds {
    let mut methods = Vec::new();
    let mut lengths = Vec::new();
    class.for_each_child(&mut |member| {
        if let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier) {
            if member.kind() == Kind::MethodDeclaration
                && member.modifier_flags().contains(ModifierFlags::Static)
            {
                let kind = match name.text() {
                    "createNumber" => Some((NativeArrayKind::Number, NativeMethod::Factory)),
                    "copyNumbers" => Some((NativeArrayKind::Number, NativeMethod::CopyIn)),
                    "toNumbers" => Some((NativeArrayKind::Number, NativeMethod::CopyOut)),
                    "createBoolean" => Some((NativeArrayKind::Boolean, NativeMethod::Factory)),
                    "copyBooleans" => Some((NativeArrayKind::Boolean, NativeMethod::CopyIn)),
                    "toBooleans" => Some((NativeArrayKind::Boolean, NativeMethod::CopyOut)),
                    "createInt32" => Some((NativeArrayKind::Int32, NativeMethod::Factory)),
                    _ => None,
                };
                if let Some((kind, shape)) = kind {
                    methods.push((member, kind, shape));
                }
            } else if member.kind() == Kind::PropertyDeclaration && name.text() == "length" {
                lengths.push(member);
            }
        }
        false
    });
    (methods, lengths)
}

pub(super) fn authenticate(
    checker: &mut Checker,
    trusted: &[(P<Node>, HostSymbol)],
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
    core: &host_registry::CoreDeclarations,
) -> Targets {
    let list = trusted
        .iter()
        .find(|(_, kind)| *kind == HostSymbol::UdonList)
        .and_then(|(class, _)| {
            let symbol = class
                .name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))?;
            (symbol.declarations() == [*class])
                .then(|| checker.get_declared_type_of_symbol_exported(symbol))
        });
    let list_targets = Targets {
        int32: core.udon_int,
        int64: core.udon_long,
        byte: core.udon_byte,
        float: core.udon_float,
        list,
        ..Targets::default()
    };
    if let Some((class, _)) = trusted
        .iter()
        .find(|(_, kind)| *kind == HostSymbol::UdonList)
    {
        authenticate_list(checker, *class, list_targets, nodes, source, checked);
    }
    let Some((class, _)) = trusted
        .iter()
        .find(|(_, kind)| *kind == HostSymbol::UdonArray)
    else {
        return list_targets;
    };
    let Some(symbol) = class
        .name()
        .and_then(|name| checker.get_symbol_at_location_exported(name))
    else {
        return Targets::default();
    };
    if symbol.declarations() != [*class] {
        return Targets::default();
    }
    let targets = Targets {
        class: Some(checker.get_declared_type_of_symbol_exported(symbol)),
        ..list_targets
    };
    let (methods, lengths) = seed_array_methods(*class);
    for node in nodes {
        if node.kind() == Kind::CallExpression
            && let Some(callee) = node
                .expression()
                .filter(|node| node.kind() == Kind::PropertyAccessExpression)
        {
            let member = callee.as_property_access_expression();
            let receiver = checker
                .get_symbol_at_location_exported(member.expression())
                .map(|receiver| {
                    if receiver.flags().contains(SymbolFlags::Alias) {
                        checker.get_aliased_symbol(receiver)
                    } else {
                        receiver
                    }
                });
            if member.expression().kind() == Kind::Identifier
                && receiver == Some(symbol)
                && let Some(declaration) =
                    checker.get_resolved_signature_exported(*node).declaration()
                && let Some((_, kind, shape)) =
                    methods.iter().find(|(method, _, _)| *method == declaration)
                && let Some(member_symbol) = checker.get_symbol_at_location_exported(member.name())
                && member_symbol.declarations() == [declaration]
                && let [length] = node.arguments()
                && (*shape != NativeMethod::Factory
                    || checker
                        .get_type_at_location(*length)
                        .flags()
                        .intersects(TypeFlags::NumberLike))
                && {
                    let ty = crate::check::element_types::type_at(checker, *node);
                    if *shape == NativeMethod::CopyOut {
                        let argument_ty = crate::check::element_types::type_at(checker, *length);
                        targets.value_type(checker, argument_ty)
                            == Some(ValueType::native_array(*kind))
                    } else {
                        targets.value_type(checker, ty) == Some(ValueType::native_array(*kind))
                    }
                }
                && let Some(site) = crate::site::Site::of_tsrs_call(source, *node)
            {
                if *shape == NativeMethod::CopyOut {
                    checked.arrays.native_array_copies.insert(site, *kind);
                } else {
                    checked.arrays.native_array_factories.insert(site, *kind);
                }
            }
        }
        if node.kind() == Kind::PropertyAccessExpression {
            let member = node.as_property_access_expression();
            let ty = crate::check::element_types::type_at(checker, member.expression());
            if (targets
                .value_type(checker, ty)
                .is_some_and(|ty| !ty.nullable())
                || targets.element_of(checker, ty).is_some())
                && let Some(member_symbol) = checker.get_symbol_at_location_exported(member.name())
                && let [declaration] = member_symbol.declarations()
                && lengths.contains(declaration)
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                checked.arrays.array_lengths.insert(site);
            }
        }
    }
    targets
}

/// The declarations of the host's `UdonList` that the call sites compare, found by their names
/// once, here.
#[derive(Default)]
struct ListSeeds {
    constructors: Vec<P<Node>>,
    methods: Vec<(P<Node>, ListOp)>,
    callbacks: Vec<(P<Node>, crate::check::ArrayCallbackMethod)>,
    lengths: Vec<P<Node>>,
    /// `toArray`, one of the two names that lower to `ToNative`.
    to_arrays: Vec<P<Node>>,
    with_length: Option<P<Node>>,
    of: Option<P<Node>>,
    from: Option<P<Node>>,
    from_native: Option<P<Node>>,
}

fn seed_list_members(class: P<Node>) -> ListSeeds {
    let mut constructors = Vec::new();
    let mut methods = Vec::new();
    let mut callbacks = Vec::new();
    let mut lengths = Vec::new();
    let mut to_arrays = Vec::new();
    let mut with_length = None;
    let mut of = None;
    let mut from = None;
    let mut from_native = None;
    class.for_each_child(&mut |member| {
        if member.kind() == Kind::MethodDeclaration
            && member.modifier_flags().contains(ModifierFlags::Static)
            && member
                .name()
                .is_some_and(|name| name.text() == "withLength")
        {
            with_length = Some(member);
        }
        if member.kind() == Kind::MethodDeclaration
            && member.modifier_flags().contains(ModifierFlags::Static)
            && member.name().is_some_and(|name| name.text() == "of")
        {
            of = Some(member);
        }
        if member.kind() == Kind::MethodDeclaration
            && member.modifier_flags().contains(ModifierFlags::Static)
        {
            match member.name().map(|name| name.text()) {
                Some("from") => from = Some(member),
                Some("fromNative") => from_native = Some(member),
                _ => {}
            }
        }
        if member.kind() == Kind::Constructor {
            constructors.push(member);
        } else if let Some(name) = member.name().filter(|name| name.kind() == Kind::Identifier)
            && !member.modifier_flags().contains(ModifierFlags::Static)
        {
            if member.kind() == Kind::MethodDeclaration {
                let operation = match name.text() {
                    "get" => Some(ListOp::Get),
                    "set" => Some(ListOp::Set),
                    "push" => Some(ListOp::Push),
                    "pop" => Some(ListOp::Pop),
                    "clear" => Some(ListOp::Clear),
                    "insert" => Some(ListOp::Insert),
                    "indexOf" => Some(ListOp::IndexOf),
                    "includes" => Some(ListOp::Includes),
                    "fill" => Some(ListOp::Fill),
                    "slice" => Some(ListOp::Slice),
                    "concat" => Some(ListOp::Concat),
                    "toNative" => Some(ListOp::ToNative),
                    "toArray" => {
                        to_arrays.push(member);
                        Some(ListOp::ToNative)
                    }
                    "removeAt" => Some(ListOp::RemoveAt),
                    "reverse" => Some(ListOp::Reverse),
                    "sort" => Some(ListOp::Sort),
                    "truncate" => Some(ListOp::Truncate),
                    "resize" => Some(ListOp::Resize),
                    "reserve" => Some(ListOp::Reserve),
                    _ => None,
                };
                if let Some(operation) = operation {
                    methods.push((member, operation));
                }
                let callback = match name.text() {
                    "forEach" => Some(crate::check::ArrayCallbackMethod::ForEach),
                    "some" => Some(crate::check::ArrayCallbackMethod::Some),
                    "every" => Some(crate::check::ArrayCallbackMethod::Every),
                    "map" => Some(crate::check::ArrayCallbackMethod::Map),
                    "filter" => Some(crate::check::ArrayCallbackMethod::Filter),
                    "reduce" => Some(crate::check::ArrayCallbackMethod::Reduce),
                    _ => None,
                };
                if let Some(method) = callback {
                    callbacks.push((member, method));
                }
            } else if member.kind() == Kind::PropertyDeclaration && name.text() == "length" {
                lengths.push(member);
            }
        }
        false
    });
    ListSeeds {
        constructors,
        methods,
        callbacks,
        lengths,
        to_arrays,
        with_length,
        of,
        from,
        from_native,
    }
}

/// The members of `UdonList` that lower to the descriptor primitives: `new UdonList<E>()`, `get`,
/// `set`, `push` and `length`. Recognised by the identity of their declarations in the published
/// class, never by name alone; the rest of the surface stays refused until the frontend lowers it.
fn authenticate_list(
    checker: &mut Checker,
    class: P<Node>,
    targets: Targets,
    nodes: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
) {
    let ListSeeds {
        constructors,
        methods,
        callbacks,
        lengths,
        to_arrays,
        with_length,
        of,
        from,
        from_native,
    } = seed_list_members(class);
    for node in nodes {
        match node.kind() {
            Kind::NewExpression => {
                let ty = crate::check::element_types::type_at(checker, *node);
                if let Some(kind) = targets.list_kind(checker, ty)
                    && node.arguments().is_empty()
                    && checker
                        .get_resolved_signature_exported(*node)
                        .declaration()
                        .is_some_and(|declaration| constructors.contains(&declaration))
                    && let Some(site) = crate::site::Site::of_tsrs_node(source, *node)
                {
                    checked.arrays.list_constructors.insert(site, kind);
                }
            }
            Kind::CallExpression => {
                let Some(callee) = node
                    .expression()
                    .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                else {
                    continue;
                };
                let member = callee.as_property_access_expression();
                // `UdonList.withLength<E>(n, default)`: the native array is filled with the
                // default of its element kind, so only that default is admitted as the argument.
                if let Some(declaration) = with_length
                    && checker.get_resolved_signature_exported(*node).declaration()
                        == Some(declaration)
                {
                    let ty = crate::check::element_types::type_at(checker, *node);
                    if let Some(kind) = targets.list_kind(checker, ty)
                        && let [_, default] = node.arguments()
                        && is_default_value(checker, *default, kind)
                        && let Some(site) = crate::site::Site::of_tsrs_call(source, *node)
                    {
                        checked.arrays.list_with_lengths.insert(site, kind);
                    }
                    continue;
                }
                if let Some(declaration) = of
                    && checker.get_resolved_signature_exported(*node).declaration()
                        == Some(declaration)
                {
                    let ty = crate::check::element_types::type_at(checker, *node);
                    if let Some(kind) = targets.list_kind(checker, ty)
                        && node
                            .arguments()
                            .iter()
                            .all(|argument| argument.kind() != Kind::SpreadElement)
                        && let Some(site) = crate::site::Site::of_tsrs_call(source, *node)
                    {
                        checked.arrays.list_ofs.insert(site, kind);
                    }
                    continue;
                }
                // `UdonList.from(array)` and `UdonList.fromNative(native)`, each with an optional
                // default that is only admitted as the default of the element kind.
                let declaration = checker.get_resolved_signature_exported(*node).declaration();
                if declaration.is_some() && (declaration == from || declaration == from_native) {
                    let native = declaration == from_native;
                    let ty = crate::check::element_types::type_at(checker, *node);
                    let arguments = node.arguments();
                    if let Some(kind) = targets.list_kind(checker, ty)
                        && let [argument, rest @ ..] = arguments
                        && argument.kind() != Kind::SpreadElement
                        && rest.len() <= 1
                        && rest
                            .iter()
                            .all(|default| is_default_value(checker, *default, kind))
                        && let Some(site) = crate::site::Site::of_tsrs_call(source, *node)
                    {
                        checked
                            .arrays
                            .list_froms
                            .insert(site, (kind, native, !rest.is_empty()));
                    }
                    continue;
                }
                let receiver = crate::check::element_types::type_at(checker, member.expression());
                // The callback methods take the array-callback path, keyed by the offset of the
                // member name as an array's are.
                if let Some(kind) = targets.list_kind(checker, receiver)
                    && let Some(declaration) =
                        checker.get_resolved_signature_exported(*node).declaration()
                    && let Some(&(_, method)) =
                        callbacks.iter().find(|(known, _)| *known == declaration)
                    && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
                {
                    // Why the signature's return type and not the type at the call: a call that is
                    // itself an argument is typed by its context, which may name a type parameter.
                    let signature = checker.get_resolved_signature_exported(*node);
                    let call_type = checker.get_return_type_of_signature_exported(signature);
                    let arguments = node.arguments().len();
                    // Why not a `map` with a default argument: the stub takes it as the element
                    // default of the result, which this lowering does not carry.
                    let result = match method {
                        crate::check::ArrayCallbackMethod::Map if arguments == 1 => targets
                            .list_kind(checker, call_type)
                            .map(|kind| Some(ValueType::list(kind))),
                        crate::check::ArrayCallbackMethod::Filter => {
                            Some(Some(ValueType::list(kind)))
                        }
                        crate::check::ArrayCallbackMethod::Reduce => {
                            targets.scalar_type(call_type).map(Some)
                        }
                        crate::check::ArrayCallbackMethod::Map => None,
                        _ => Some(None),
                    };
                    if let Some(result) = result {
                        checked.host_calls.array_callback_calls.insert(
                            site,
                            crate::check::ArrayCallback {
                                method,
                                array: ValueType::list(kind),
                                element: ValueType::plain(kind.element()),
                                result,
                                require_dense: false,
                                excludes_undefined: false,
                                result_excludes_undefined: false,
                                result_admits_undefined: false,
                            },
                        );
                    }
                    continue;
                }
                if targets.list_kind(checker, receiver).is_some()
                    && let Some(declaration) = checker
                        .get_resolved_signature_exported(*node)
                        .declaration()
                    && let Some((_, operation)) =
                        methods.iter().find(|(method, _)| *method == declaration)
                    // `sort` orders the kinds with a relational order only; the others fall through
                    // to the unsupported-call refusal instead of failing in the backend.
                    && (*operation != ListOp::Sort
                        || targets.list_kind(checker, receiver).is_some_and(|kind| {
                            matches!(
                                kind,
                                NativeArrayKind::Number
                                    | NativeArrayKind::Int32
                                    | NativeArrayKind::String
                            )
                        }))
                    && let Some(site) = crate::site::Site::of_tsrs_call(source, *node)
                {
                    checked.arrays.list_calls.insert(site, *operation);
                    if to_arrays.contains(&declaration)
                        && let Some(kind) = targets.list_kind(checker, receiver)
                    {
                        checked.arrays.list_to_arrays.insert(site, kind);
                    }
                }
            }
            Kind::ElementAccessExpression => {
                let access = node.as_element_access_expression();
                let receiver = crate::check::element_types::type_at(checker, access.expression());
                if let Some(kind) = targets.list_kind(checker, receiver)
                    && node.question_dot_token().is_none()
                    && let Some(at) = crate::site::Site::of_tsrs_expr(source, *node)
                {
                    checked.arrays.list_indexes.insert(at, kind);
                    // `list[i] = value;` as a statement is `set`, whose answer nothing reads.
                    if let Some(parent) = node.parent()
                        && parent.kind() == Kind::BinaryExpression
                        && parent.as_binary_expression().operator_token().kind()
                            == Kind::EqualsToken
                        && parent.as_binary_expression().left() == *node
                        && parent
                            .parent()
                            .is_some_and(|statement| statement.kind() == Kind::ExpressionStatement)
                        && let Some(whole) = crate::site::Site::of_tsrs_expr(source, parent)
                    {
                        checked.arrays.list_stores.insert(whole);
                    }
                }
            }
            Kind::PropertyAccessExpression => {
                let member = node.as_property_access_expression();
                let receiver = crate::check::element_types::type_at(checker, member.expression());
                if targets.list_kind(checker, receiver).is_some()
                    && let Some(symbol) = checker.get_symbol_at_location_exported(member.name())
                    && let [declaration] = symbol.declarations()
                    && lengths.contains(declaration)
                    && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
                {
                    checked.arrays.list_lengths.insert(site);
                }
            }
            _ => {}
        }
    }
}

/// Whether this argument is the element kind's native default and can be omitted by lowering.
fn is_default_value(checker: &mut Checker, node: P<Node>, kind: NativeArrayKind) -> bool {
    match kind {
        // The native default is null, which a plain string element excludes.
        NativeArrayKind::String => false,
        NativeArrayKind::Boolean => {
            wrappers::skip_outer_expressions(node, wrappers::ANY).kind() == Kind::FalseKeyword
        }
        _ => integer_literals::positive_zero(checker, node).is_some(),
    }
}
