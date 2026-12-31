mod presence;
use super::constructions::Constructions;
use super::inheritance;
use super::registration::SymbolAt;
use super::source::SourceInventory;
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::{
    FieldId, FunctionId, ShapeId, View, ViewId, ViewMember, ViewMemberId, ViewTarget,
};
use crate::wrappers;
use anyhow::ensure;

impl ViewFacts {
    /// Project one required method onto a closed receiver set. A separate
    /// member keeps ordinary demand and its signature on the original entry.
    pub fn selected_method(
        &mut self,
        view: ViewId,
        source: ViewMemberId,
        shapes: &HashSet<ShapeId>,
    ) -> Option<FunctionId> {
        let metadata = self.class_views.get_mut(&view)?;
        let layout = self.views.get_mut(&view)?;
        let mut contract = layout.members.get(&source)?.clone();
        let ViewMember::Method {
            function,
            present: None,
            function_value: false,
            ..
        } = &mut contract
        else {
            return None;
        };
        if shapes.is_empty()
            || !shapes.iter().all(|shape| {
                matches!(
                    layout
                        .implementations
                        .get(shape)
                        .and_then(|targets| targets.get(&source)),
                    Some(ViewTarget::Method(_))
                )
            })
        {
            return None;
        }
        if shapes.len() == layout.implementations.len() {
            return Some(*function);
        }
        for (&member, &original) in &metadata.selected_methods {
            if original == source
                && layout.implementations.iter().all(|(shape, targets)| {
                    targets.get(&member)
                        == Some(if shapes.contains(shape) {
                            &targets[&source]
                        } else {
                            &ViewTarget::Absent
                        })
                })
                && let ViewMember::Method { function, .. } = layout.members[&member]
            {
                return Some(function);
            }
        }
        let member = ViewMemberId(self.next_synthetic);
        if layout.members.contains_key(&member) {
            return None;
        }
        let helper = FunctionId(self.next_synthetic);
        self.next_synthetic = self.next_synthetic.checked_add(1)?;
        *function = helper;
        layout.members.insert(member, contract);
        metadata.selected_methods.insert(member, source);
        for (shape, targets) in &mut layout.implementations {
            let target = if shapes.contains(shape) {
                targets[&source]
            } else {
                ViewTarget::Absent
            };
            targets.insert(member, target);
        }
        Some(helper)
    }
}

pub struct Views {
    /// The declarations of the default library's `JSON.stringify`.
    stringify: Vec<P<Node>>,
    members: HashMap<P<Node>, (ViewId, ViewMemberId)>,
    /// The member of each view with a name, so that the members of several views with one name
    /// can be combined into a union view.
    pub by_name: HashMap<(ViewId, String), ViewMemberId>,
    /// The views that are unions of two or more views, whose members a call resolves by name.
    unions: HashSet<ViewId>,
    /// The declarations of the fields of the classes, with the identity of each field.
    fields: Vec<(P<Node>, u32)>,
}
pub fn offset(node: P<Node>, source: &str) -> Result<u32> {
    Ok(tsrs_scanner::skip_trivia(
        source,
        node.global_pos()
            .ok_or_else(|| anyhow::anyhow!("view declaration lacks source identity"))?,
    ))
}
pub(super) struct ViewInputs<'a> {
    pub input: &'a SourceInventory<'a>,
    /// The nodes this registration asks about (`layout_decisions::ReadNodes`).
    pub nodes: &'a [P<Node>],
    pub decisions: &'a mut layout_decisions::LayoutDecisions,
    pub classes: &'a [(P<Node>, P<Type>, ShapeId)],
    pub udon_int: Option<P<Type>>,
    pub array_targets: arrays::Targets,
    pub classified: Classified,
    /// The views of the signatures of closures that capture, with the written function type of each.
    pub function_views: &'a [(ViewId, FunctionViewSource)],
    pub held: &'a [held_iterators::Registered],
    /// The declarations of the default library's `JSON.stringify`.
    pub stringify: &'a [P<Node>],
}
struct SignatureTypes<'a> {
    udon_int: Option<P<Type>>,
    arrays: arrays::Targets,
    classes: &'a [(P<Node>, P<Type>, ShapeId)],
    records: &'a records::Records,
}
/// The signature of a concrete function value type in the form views store.
fn callable_signature_of_type(
    checker: &mut Checker,
    ty: P<Type>,
    types: &SignatureTypes<'_>,
) -> Result<(MethodSignature, bool)> {
    function_type_signature(
        checker,
        ty,
        types.udon_int,
        types.arrays,
        types.classes,
        types.records,
    )
}

/// A method of an interface that a field of the class implements: the value it holds is called
/// with the member's own signature.
#[allow(clippy::too_many_arguments)]
fn check_field_method(
    checker: &mut Checker,
    declaration: P<Node>,
    actual: P<tsrs_ast::Symbol>,
    types: &SignatureTypes<'_>,
    source: &str,
    (parameters, rest, result): (&[ValueType], bool, &crate::hir::ReturnKind),
    (view_shapes, shape): (&HashSet<ShapeId>, ShapeId),
    name: &str,
) -> Result<()> {
    let held = crate::check::element_types::symbol_type(checker, actual);
    let calls = checker.get_signatures_of_type_exported(held, SignatureKind::Call);
    typeudon_hir::ensure_supported!(
        calls.len() == 1
            && calls[0].type_parameters().is_empty()
            && checker.get_properties_of_type_exported(held).is_empty(),
        "an interface method implemented by a field requires a field with one non-generic call signature"
    );
    let (args, implementation_rest, returns) =
        signature_of(checker, declaration, calls[0], types, source)?;
    typeudon_hir::ensure_supported!(
        args == parameters
            && implementation_rest == rest
            && result_accepts(result, &returns, view_shapes, shape, None),
        "interface method ABI differs for the field `{name}`"
    );
    Ok(())
}

impl SignatureTypes<'_> {
    /// The carrier of a member that holds a value: a parameter of a method or a property. A
    /// function-typed one holds a closure object, which the view of its signature carries.
    fn value(&self, checker: &mut Checker, ty: P<Type>) -> Result<ValueType> {
        let value = self.carrier(checker, ty)?;
        typeudon_hir::ensure_supported!(
            matches!(
                value.payload,
                None | Some(
                    PayloadKind::Scalar(_)
                        | PayloadKind::Object(_)
                        | PayloadKind::View(_)
                        | PayloadKind::Array(_)
                        | PayloadKind::Map(_)
                )
            ),
            "interface properties and method parameters require scalar, object, view, array or Map carriers"
        );
        Ok(value)
    }
    /// The array of a rest parameter. Why a separate check: a rest parameter must be an array,
    /// which an ordinary parameter need not be.
    fn rest(&self, checker: &mut Checker, ty: P<Type>) -> Result<ValueType> {
        let value = self.carrier(checker, ty)?;
        typeudon_hir::ensure_supported!(
            matches!(value.payload, Some(PayloadKind::Array(_))),
            "a rest parameter of an interface method takes an array"
        );
        Ok(value)
    }
    /// The result of a method may also be a mixed value.
    fn result(&self, checker: &mut Checker, ty: P<Type>) -> Result<ValueType> {
        let value = self.carrier(checker, ty)?;
        typeudon_hir::ensure_supported!(
            matches!(
                value.payload,
                None | Some(
                    PayloadKind::Scalar(_)
                        | PayloadKind::Object(_)
                        | PayloadKind::View(_)
                        | PayloadKind::Array(_)
                        | PayloadKind::Map(_)
                        | PayloadKind::Mixed(_)
                )
            ),
            "interface method results require scalar, object, view, array or Map carriers"
        );
        Ok(value)
    }
    fn carrier(&self, checker: &mut Checker, ty: P<Type>) -> Result<ValueType> {
        stored_type(
            checker,
            ty,
            Position::Signature,
            self.udon_int,
            self.arrays,
            self.classes,
            self.records,
        )
    }
}
/// Whether a method's result may stand in for the member's. Why not equality: a method may return a
/// subtype of what the interface promises, as `string` for `string | null`, and the dispatch hands
/// the value on as the member's carrier. A method of a view of a class may also return another view
/// the class lists or a concrete class object the view lists: the helper upcasts it to the
/// member's view. A method written `m(): this` returns its own class, which the per-class copy for
/// `shape` makes `shape`. `returns_this` is `None` for a field function, whose call does not have
/// the helper's view-result upcast.
fn result_accepts(
    member: &crate::hir::ReturnKind,
    method: &crate::hir::ReturnKind,
    view_shapes: &HashSet<ShapeId>,
    shape: ShapeId,
    returns_this: Option<bool>,
) -> bool {
    match (member, method) {
        (crate::hir::ReturnKind::Value(member), crate::hir::ReturnKind::Value(method)) => {
            member.accepts(*method)
                || returns_this.is_some_and(|returns_this| match (member.payload, method.payload) {
                    (Some(PayloadKind::View(_)), Some(PayloadKind::View(_))) => {
                        (!method.null || member.null) && (!method.undefined || member.undefined)
                    }
                    (Some(PayloadKind::View(_)), Some(PayloadKind::Object(result))) => {
                        view_shapes.contains(&if returns_this { shape } else { result })
                            && (!method.null || member.null)
                            && (!method.undefined || member.undefined)
                    }
                    _ => false,
                })
        }
        _ => member == method,
    }
}
/// The parameters of a method, whether the last one is a rest parameter, and the result. A rest
/// parameter is the array of its trailing arguments, so it is the array carrier of its type.
fn signature(
    checker: &mut Checker,
    declaration: P<Node>,
    types: &SignatureTypes<'_>,
    source: &str,
) -> Result<(Vec<ValueType>, bool, crate::hir::ReturnKind)> {
    let sig = checker.get_signature_from_declaration_exported(declaration);
    signature_of(checker, declaration, sig, types, source)
}
/// `signature` for a given checker signature; `declaration` names the member in diagnostics.
fn signature_of(
    checker: &mut Checker,
    declaration: P<Node>,
    sig: P<tsrs_checker::Signature>,
    types: &SignatureTypes<'_>,
    source: &str,
) -> Result<(Vec<ValueType>, bool, crate::hir::ReturnKind)> {
    let mut parameters = Vec::new();
    let mut rest = false;
    // Why the bound symbol: a literal or computed key has no identifier text of its own.
    let method = declaration
        .name()
        .and_then(|name| checker.symbol_at(name))
        .map_or_else(
            || "<anonymous>".to_string(),
            |symbol| symbol.name().to_string(),
        );
    for (index, parameter) in sig.parameters().iter().enumerate() {
        let is_rest = parameter.declarations().iter().any(|node| {
            node.as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
        });
        let ty = if is_rest {
            crate::check::element_types::symbol_type(checker, *parameter)
        } else if let Some(ty) = crate::check::element_types::symbol_override(*parameter) {
            ty
        } else {
            checker.get_type_at_position_exported(sig, index)
        };
        let value = if is_rest {
            types.rest(checker, ty)
        } else {
            types.value(checker, ty)
        };
        // Why name it here: the carrier error alone says nothing about which method or
        // parameter of the interface it came from.
        let mut value = value.map_err(|error| {
            let at = parameter.value_declaration().unwrap_or(declaration);
            let end = at.global_end().unwrap_or(0);
            // Why skip trivia: checker positions include the whitespace before the token.
            let start = at
                .global_pos()
                .map_or(end, |start| tsrs_scanner::skip_trivia(source, start));
            error.context(crate::hir::Unsupported {
                shapes: Vec::new(),
                ask: None,
                reason: format!(
                    "parameter {} `{}` of member `{method}` has unsupported type `{}`",
                    index + 1,
                    parameter.name(),
                    checker.type_to_string_exported(ty)
                ),
                origin: crate::hir::Origin { start, end },
            })
        })?;
        // A caller through the view may omit the argument, so the method receives `undefined`
        // and the implementation that runs fills in its own default. Why the same for the
        // interface's `?` and the class's initializer: both stand for the same carrier.
        value.undefined |= parameter
            .declarations()
            .iter()
            .any(|node| node.question_token().is_some() || node.initializer().is_some());
        parameters.push(value);
        rest = is_rest;
    }
    let ty = crate::check::element_types::return_type(declaration)
        .or_else(|| super::method_fields::declared_result(checker, declaration))
        .unwrap_or_else(|| checker.get_return_type_of_signature_exported(sig));
    let result = if super::types::returns_void(ty) {
        crate::hir::ReturnKind::Void
    } else {
        crate::hir::ReturnKind::Value(types.result(checker, ty).map_err(|error| {
            let end = declaration.global_end().unwrap_or(0);
            let start = declaration
                .global_pos()
                .map_or(end, |start| tsrs_scanner::skip_trivia(source, start));
            error.context(crate::hir::Unsupported {
                shapes: Vec::new(),
                ask: None,
                reason: format!(
                    "result of member `{method}` has unsupported type `{}`",
                    checker.type_to_string_exported(ty)
                ),
                origin: crate::hir::Origin { start, end },
            })
        })?)
    };
    Ok((parameters, rest, result))
}
/// What the declarations of the program say about interface views, read before records are laid
/// out. Why not together with the members: a record with a view-typed field is laid out with that
/// view, so the view has to be named first.
type InterfaceDeclaration = (
    P<Node>,
    P<Type>,
    ViewId,
    Vec<(P<Node>, P<Type>, ShapeId)>,
    // The interface and every interface it extends: where its members are declared.
    Vec<P<Node>>,
    // The class shape whose view the class table derives, for a viewed base class.
    Option<ShapeId>,
);
pub(super) struct Classified {
    declarations: Vec<InterfaceDeclaration>,
    /// Declarations that no class implements; they keep their record layout.
    plain: Vec<P<Type>>,
    pub interface_views: HashMap<P<Type>, ViewId>,
    /// Concrete interface types and their extended interface types.
    type_bases: HashMap<P<Type>, Vec<P<Type>>>,
    /// Env interface instance base declarations and view identities.
    view_bases: HashMap<ViewId, Vec<(P<Node>, ViewId)>>,
}
/// Whether a type reference writes the type of a value the program keeps: a parameter, a field, a
/// variable or a result, alone or inside a union, an array, a tuple or the arguments of a generic
/// type. Why a list of positions and not of exclusions: a reference under `keyof`, `typeof`, an
/// alias, an `implements` clause or a conditional type is erased with its declaration, and an
/// interface that only such references name emits nothing, so validating its members would refuse
/// a program that carries no value of it.
fn named_by_a_type(checker: &mut Checker, nodes: &[P<Node>], ty: P<Type>) -> bool {
    named_by_a_type_through(checker, nodes, ty, &mut Vec::new())
}
/// `visiting` holds every interface this search has already followed and never shrinks. Why not
/// only the current path: a type reached again either is on the path or was searched to the end
/// without success (a success returns at once), so searching it again repeats the same work, and
/// interfaces that all name each other would take time exponential in their number.
fn named_by_a_type_through(
    checker: &mut Checker,
    nodes: &[P<Node>],
    ty: P<Type>,
    visiting: &mut Vec<P<Type>>,
) -> bool {
    if visiting.contains(&ty) {
        return false;
    }
    visiting.push(ty);
    let references: Vec<_> = nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::TypeReference)
        .collect();
    references.into_iter().any(|node| {
        checker.type_at(node) == ty && annotates_a_value(checker, nodes, node, visiting)
    })
}
/// Whether the signature a type reference sits in belongs to an interface that is itself kept.
/// Why not any method signature: the signatures of an interface that nothing keeps are erased with
/// it, and the views they name emit nothing.
fn signature_of_a_kept_interface(
    checker: &mut Checker,
    nodes: &[P<Node>],
    signature: P<Node>,
    visiting: &mut Vec<P<Type>>,
) -> bool {
    let Some(owner) = signature.parent() else {
        return false;
    };
    let declaration = match owner.kind() {
        Kind::InterfaceDeclaration => owner,
        Kind::TypeLiteral => match owner.parent() {
            Some(alias) if alias.kind() == Kind::TypeAliasDeclaration => alias,
            _ => return false,
        },
        _ => return false,
    };
    let Some(symbol) = declaration.name().and_then(|name| checker.symbol_at(name)) else {
        return false;
    };
    let ty = checker.get_declared_type_of_symbol_exported(symbol);
    named_by_a_type_through(checker, nodes, ty, visiting)
}
fn annotates_a_value(
    checker: &mut Checker,
    nodes: &[P<Node>],
    reference: P<Node>,
    visiting: &mut Vec<P<Type>>,
) -> bool {
    let mut current = reference;
    while let Some(parent) = current.parent() {
        match parent.kind() {
            Kind::UnionType
            | Kind::ArrayType
            | Kind::ParenthesizedType
            | Kind::TupleType
            | Kind::NamedTupleMember
            | Kind::TypeReference => current = parent,
            // Why only `readonly`: `keyof` and `unique` erase the reference.
            Kind::TypeOperator
                if parent.as_type_operator_node().operator() == Kind::ReadonlyKeyword =>
            {
                current = parent;
            }
            Kind::Parameter => {
                // A parameter of a function type or a signature belongs to a type that is erased
                // when its alias or interface is.
                if parent.type_node() != Some(current) {
                    return false;
                }
                // Why not: a `this` parameter is erased from the runtime signature, so no value
                // of its type is carried.
                if parent
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier && name.text() == "this")
                {
                    return false;
                }
                let Some(owner) = parent.parent() else {
                    return false;
                };
                return match owner.kind() {
                    Kind::Constructor
                    | Kind::MethodDeclaration
                    | Kind::FunctionDeclaration
                    | Kind::FunctionExpression
                    | Kind::ArrowFunction
                    | Kind::SetAccessor => true,
                    Kind::MethodSignature => {
                        signature_of_a_kept_interface(checker, nodes, owner, visiting)
                    }
                    _ => false,
                };
            }
            Kind::MethodSignature => {
                return parent.type_node() == Some(current)
                    && signature_of_a_kept_interface(checker, nodes, parent, visiting);
            }
            Kind::PropertyDeclaration
            | Kind::VariableDeclaration
            | Kind::MethodDeclaration
            | Kind::FunctionDeclaration
            | Kind::FunctionExpression
            | Kind::ArrowFunction
            | Kind::GetAccessor => return parent.type_node() == Some(current),
            _ => return false,
        }
    }
    false
}
/// The interfaces each interface extends, all the way up, for the interfaces whose every base is a
/// plain interface of the program: one declaration, no type parameters or arguments.
type DirectInterfaceBases = HashMap<P<Type>, Vec<(P<Node>, P<Type>)>>;
type InterfaceEntries = Vec<(P<Node>, P<Type>, ViewId)>;
type InstanceTypesByView = HashMap<ViewId, Vec<P<Type>>>;

pub struct InterfaceBases {
    pub by_declaration: HashMap<P<Node>, Vec<P<Node>>>,
    by_type: HashMap<P<Type>, Vec<P<Type>>>,
}
pub(super) fn same_interface_instance(checker: &mut Checker, a: P<Type>, b: P<Type>) -> bool {
    a == b
        || (a.symbol().is_some()
            && a.symbol() == b.symbol()
            && super::full_type_text(checker, a) == super::full_type_text(checker, b))
}

pub fn interface_bases(
    checker: &mut Checker,
    entries: &[(P<Node>, P<Type>, ViewId)],
) -> InterfaceBases {
    let mut direct: DirectInterfaceBases = HashMap::default();
    for &(declaration, current_ty, _) in entries {
        if declaration.kind() != Kind::InterfaceDeclaration {
            continue;
        }
        let mut bases = Vec::new();
        let mut plain = true;
        for &base_ty in inheritance::base_types(checker, current_ty) {
            let resolved = base_ty
                .symbol()
                .and_then(|symbol| match symbol.declarations() {
                    [base] => Some(*base),
                    _ => None,
                });
            // Why not a declaration of the host or a library: it has no members of the program.
            match resolved.filter(|base| !base.flags().intersects(tsrs_ast::NodeFlags::Ambient)) {
                Some(base) if base.kind() == Kind::InterfaceDeclaration => {
                    let known = entries
                        .iter()
                        .find(|(declaration, ty, _)| {
                            *declaration == base && same_interface_instance(checker, base_ty, *ty)
                        })
                        .map(|(_, ty, _)| *ty);
                    if let Some(known) = known {
                        bases.push((base, known));
                    } else if base.type_parameters().is_empty() {
                        bases.push((base, base_ty));
                    } else {
                        plain = false;
                    }
                }
                Some(base)
                    if base.kind() == Kind::ClassDeclaration
                        && base.type_parameters().is_empty() =>
                {
                    // An original remote class contributes no local view of
                    // the host members inherited by a handwritten interface.
                    if super::in_original_module(base)
                        && super::nominal_behaviours::body_class(checker, base)
                    {
                        plain = false;
                        continue;
                    }
                    match class_chain(checker, base) {
                        Some(chain) => {
                            for class in chain {
                                let ty = class
                                    .name()
                                    .and_then(|name| checker.symbol_at(name))
                                    .map(|symbol| {
                                        checker.get_declared_type_of_symbol_exported(symbol)
                                    })
                                    .unwrap_or(current_ty);
                                bases.push((class, ty));
                            }
                        }
                        None => plain = false,
                    }
                }
                _ => plain = false,
            }
        }
        if plain {
            direct.insert(current_ty, bases);
        }
    }
    let mut result = InterfaceBases {
        by_declaration: HashMap::default(),
        by_type: HashMap::default(),
    };
    'entries: for &(declaration, ty, _) in entries {
        if declaration.kind() != Kind::InterfaceDeclaration {
            continue;
        }
        let Some(direct_bases) = direct
            .iter()
            .find(|(known, _)| same_interface_instance(checker, **known, ty))
            .map(|(_, bases)| bases)
        else {
            continue;
        };
        let mut all_types: Vec<P<Type>> = Vec::new();
        let mut all_decls: Vec<P<Node>> = Vec::new();
        let mut pending = direct_bases.clone();
        while let Some((base, base_ty)) = pending.pop() {
            if base == declaration || all_decls.contains(&base) {
                continue;
            }
            all_decls.push(base);
            all_types.push(base_ty);
            if base.kind() == Kind::InterfaceDeclaration
                && !inheritance::clause_entries(base).is_empty()
            {
                let Some(next) = direct
                    .iter()
                    .find(|(known, _)| same_interface_instance(checker, **known, base_ty))
                    .map(|(_, bases)| bases)
                else {
                    continue 'entries;
                };
                pending.extend(next.iter().copied());
            }
        }
        result.by_type.insert(ty, all_types);
        result.by_declaration.insert(declaration, all_decls);
    }
    result
}
/// Whether a view of `member_owner` has the property whose declarations are `property`: a view of
/// a class has its methods, fields and accessors only (static members are not members of its
/// values), and an accessor only of a type the view can carry (`accessor_pair_is_served`): a pair
/// the view cannot carry keeps the hierarchy out of the class table.
fn view_serves_property(
    checker: &mut Checker,
    member_owner: P<Node>,
    property: &P<tsrs_ast::Symbol>,
) -> bool {
    member_owner.kind() != Kind::ClassDeclaration
        || super::hierarchy::accessor_pair_is_served(checker, property.declarations())
            && property.declarations().iter().all(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::MethodDeclaration
                        | Kind::PropertyDeclaration
                        | Kind::GetAccessor
                        | Kind::SetAccessor
                ) || declaration.kind() == Kind::Parameter
                    && inheritance::member_declaring_owner(*declaration) == Some(member_owner)
            })
}
/// The declaration of a view member and the setter beside it: two declarations are allowed because
/// an accessor pair is one property.
fn declaration_pair(declarations: &[P<Node>]) -> Option<(&P<Node>, Option<&P<Node>>)> {
    match declarations {
        [member] => Some((member, None)),
        [a, b] if a.kind() == Kind::GetAccessor && b.kind() == Kind::SetAccessor => {
            Some((a, Some(b)))
        }
        [a, b] if a.kind() == Kind::SetAccessor && b.kind() == Kind::GetAccessor => {
            Some((b, Some(a)))
        }
        _ => None,
    }
}
/// The field of a view that an accessor property of a class is: read by its getter and, when the
/// property has a setter, written by a setter of its own.
fn accessor_field(
    checker: &mut Checker,
    types: &SignatureTypes,
    (property, member, member_setter): (P<tsrs_ast::Symbol>, P<Node>, Option<P<Node>>),
    get: FunctionId,
    next: &mut u32,
) -> Result<ViewMember> {
    let getter = member.kind() == Kind::GetAccessor;
    let setter = member_setter.or((!getter).then_some(member));
    let writable = setter.is_some();
    let ty = crate::check::element_types::symbol_type(checker, property);
    let mut ty = types.value(checker, ty)?;
    // Why the type of the setter's parameter: a write passes it, and it may differ from the type
    // the getter returns, or there may be no getter, which reads `undefined`.
    let mut written = None;
    if let Some(setter) = setter
        && let [parameter] = setter.parameters()
    {
        let parameter_ty = crate::check::element_types::type_at(checker, *parameter);
        let carrier = types.value(checker, parameter_ty)?;
        if !getter {
            ty = ValueType {
                undefined: true,
                ..carrier
            };
        }
        if carrier != ty {
            written = Some(carrier);
        }
    }
    let set = if writable {
        let id = FunctionId(*next);
        *next = next
            .checked_add(1)
            .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
        Some(id)
    } else {
        None
    };
    Ok(ViewMember::Field {
        ty,
        get,
        set,
        defined_writes: false,
        written,
        selected_writes: Vec::new(),
    })
}
// The setter declaration may still name the template parameter, and its
// argument need not have the getter's type. Both checks need the same write.
fn property_write_type(checker: &mut Checker, property: P<tsrs_ast::Symbol>) -> Result<P<Type>> {
    let Some(write) = checker.get_write_type_of_symbol(property) else {
        typeudon_hir::bail_unsupported!("view property has no checked write type")
    };
    Ok(write)
}

/// Whether `setter` takes what a write through a member of type `ty` passes (`written` when the
/// setter's type differs from the read type), and whether it takes a defined value where the member
/// also reads `undefined`: an abstract base's setter alone does, so every write passes one.
fn setter_serves_member(
    checker: &mut Checker,
    property: P<tsrs_ast::Symbol>,
    types: &SignatureTypes<'_>,
    ty: ValueType,
    written: Option<ValueType>,
) -> Result<bool> {
    let write = property_write_type(checker, property)?;
    let parameter = types.value(checker, write)?;
    let wanted = written.unwrap_or(ty);
    let defined = ValueType {
        undefined: false,
        ..wanted
    };
    typeudon_hir::ensure_supported!(
        parameter == wanted || wanted.undefined && parameter == defined,
        "interface setter carrier differs"
    );
    Ok(written.is_none() && parameter == defined && ty.undefined)
}
/// The class and the classes it extends, for a chain of plain classes: no type parameters or
/// arguments, and none ambient.
pub(super) fn class_chain(checker: &mut Checker, class: P<Node>) -> Option<Vec<P<Node>>> {
    if !class.type_parameters().is_empty() {
        return None;
    }
    implementation_chain(checker, class)
}

/// The construction catalog supplies the receiver instance. Every ancestor
/// must still have a single ordinary layout.
fn implementation_chain(checker: &mut Checker, class: P<Node>) -> Option<Vec<P<Node>>> {
    let chain = inheritance::chain(checker, class);
    // Why not an ambient class: a declaration of the host or a library has no members of the
    // program to dispatch to.
    let plain = chain.iter().all(|&owner| {
        (owner == class || owner.type_parameters().is_empty())
            && !owner.modifier_flags().contains(ModifierFlags::Ambient)
            && inheritance::extends_clause(owner)
                .is_none_or(|entry| entry.type_arguments().is_empty())
    });
    let complete = chain
        .last()
        .is_some_and(|&last| inheritance::extends(checker, last) == inheritance::Extends::Nothing);
    (plain && complete).then_some(chain)
}
/// Whether `declaration` is a member of one of `classes`.
fn in_classes(classes: &[P<Node>], declaration: &P<Node>) -> bool {
    declaration
        .parent()
        .is_some_and(|owner| classes.contains(&owner))
}
fn declares_method(owner: P<Node>) -> bool {
    let mut method = false;
    owner.for_each_child(&mut |child| {
        method |= child.kind() == Kind::MethodSignature;
        false
    });
    method
}
fn collect_interface_entries(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    instance_interfaces: &[(P<Node>, P<Type>, ViewId)],
    decisions: &mut layout_decisions::LayoutDecisions,
) -> Result<(InterfaceEntries, InstanceTypesByView)> {
    let mut interface_entries: Vec<(P<Node>, P<Type>, ViewId)> = Vec::new();
    let mut seen_interfaces: HashSet<(P<Node>, ViewId)> = HashSet::default();
    for declaration in nodes
        .iter()
        .copied()
        .filter(|node| super::lexical_type_homes::declares_only_a_type(*node))
    {
        if declaration.kind() == Kind::InterfaceDeclaration
            && !declaration.type_parameters().is_empty()
        {
            continue;
        }
        let Some(name) = declaration.name() else {
            continue;
        };
        let Some(symbol) = checker.symbol_at(name) else {
            continue;
        };
        if symbol.declarations() != [declaration] {
            continue;
        }
        let ty = checker.get_declared_type_of_symbol_exported(symbol);
        let view = ViewId(crate::site::checker_offset(offset(name, source)?));
        if seen_interfaces.insert((declaration, view)) {
            interface_entries.push((declaration, ty, view));
            decisions.keep(declaration);
        }
    }
    let mut instance_types_by_view: InstanceTypesByView = HashMap::default();
    for &(declaration, ty, view) in instance_interfaces {
        instance_types_by_view.entry(view).or_default().push(ty);
        if seen_interfaces.insert((declaration, view)) {
            interface_entries.push((declaration, ty, view));
        }
    }
    Ok((interface_entries, instance_types_by_view))
}

const UNNAMED_CONSTRUCTION: &str = "a view needs every class it may dispatch to built by a `new` that names it, and the program also builds classes that its `new` or `extends` expressions do not name (`new this()`, `new` of a variable)";

// Why every instance classifies the interfaces again: the result is keyed by the types of the
// instance's own checker, which the lookups of every later stage use, and an argument or a
// construction in its body can add a class to a view. What it does not read itself, `carried` says.
#[allow(clippy::too_many_arguments)]
pub(super) fn classify(
    checker: &mut Checker,
    nodes: &[P<Node>],
    program: &[P<Node>],
    classes: &[(P<Node>, P<Type>, ShapeId)],
    viewed_bases: &[P<Node>],
    source: &str,
    checked: &mut CheckedSource,
    instance_interfaces: &[(P<Node>, P<Type>, ViewId)],
    implemented: &super::project_types::ImplementedTypes,
    view_bases: &HashMap<ViewId, Vec<(P<Node>, ViewId)>>,
    env_type_bases: &HashMap<P<Type>, Vec<P<Type>>>,
    decisions: &mut layout_decisions::LayoutDecisions,
    carried: Option<&layout_decisions::LayoutDecisions>,
) -> Result<Classified> {
    let constructions = Constructions::collect(checker, nodes);
    decisions.unnamed_construction = !constructions.complete;
    let complete = constructions.complete && !carried.is_some_and(|own| own.unnamed_construction);
    for (class, _, _) in classes {
        decisions.first_of_each(constructions.sites(*class), |site| {
            vec![checker.type_at(site[0])]
        });
    }
    // Each checked construction names a concrete shape. Other instantiations of its
    // declaration may occur only in annotations and have no runtime constructor.
    let constructed: HashSet<_> = classes
        .iter()
        .filter(|(class, ty, _)| {
            constructions
                .sites(*class)
                .iter()
                .any(|site| checker.type_at(*site) == *ty)
        })
        .map(|(_, _, shape)| *shape)
        .collect();
    let (interface_entries, instance_types_by_view) =
        collect_interface_entries(checker, nodes, source, instance_interfaces, decisions)?;
    let mut bases = interface_bases(checker, &interface_entries);
    for (&outer, inner) in env_type_bases {
        bases
            .by_type
            .entry(outer)
            .or_default()
            .extend(inner.iter().copied());
    }
    let mut declarations = Vec::new();
    let mut plain = Vec::new();
    let mut interface_views = HashMap::default();
    // What each class is held as, and what the object literals are. Why not only what an
    // `implements` clause names: an object reaches a type wherever its members satisfy it, and the
    // clause is one way of many.
    let (held, literals): (Vec<Vec<P<Type>>>, Vec<P<Type>>) = if interface_entries.is_empty() {
        Default::default()
    } else {
        let mut flow =
            super::instance_flow::InstanceFlow::within(checker, nodes, program, |node| {
                decisions.keep(node);
            });
        for &(class, concrete, shape) in classes {
            let instantiated = implemented.get(&shape).map_or(&[][..], Vec::as_slice);
            flow.construct(checker, class, concrete, instantiated);
        }
        let written: Vec<_> = nodes
            .iter()
            .filter(|node| node.kind() == Kind::ObjectLiteralExpression)
            .copied()
            .collect();
        let written =
            decisions.first_of_each(&written, |literal| vec![checker.type_at(literal[0])]);
        let literals = flow.holders_of(checker, written);
        // An object of an interface is one of what it extends: a member read on a union of two
        // interfaces goes through the view of the base that declares it. Why not for the literals: a
        // record has no view, and only one given to the base itself makes the base a record.
        for (&outer, inner) in &bases.by_type {
            for &base in inner {
                flow.add(outer, base);
            }
        }
        (
            classes
                .iter()
                .map(|(_, concrete, _)| flow.holders_of(checker, vec![*concrete]))
                .collect(),
            literals,
        )
    };
    let this_targets: std::collections::HashSet<P<Type>> = if interface_entries.is_empty() {
        Default::default()
    } else {
        super::behaviour_views::this_targets(
            checker,
            nodes,
            source,
            &checked.object_facts.written_behaviours,
        )
    };
    for &(declaration, ty, view) in &interface_entries {
        let member_owner = if declaration.kind() == Kind::TypeAliasDeclaration {
            let Some(body) = declaration.type_node() else {
                continue;
            };
            if body.kind() != Kind::TypeLiteral || !declaration.type_parameters().is_empty() {
                continue;
            }
            body
        } else {
            declaration
        };
        if !super::lexical_type_homes::declares_only_a_type(declaration) {
            continue;
        }
        let handle =
            crate::check::is_handle_declaration(declaration, &checked.generated.behaviour_handles);
        let lists = |checker: &mut Checker, types: &[P<Type>]| {
            types
                .iter()
                .any(|holder| same_interface_instance(checker, *holder, ty))
        };
        // Why a type of data alone that a literal is held as has no class: the literal is a record,
        // and one type has one representation. A class given to it is refused there.
        let record = lists(checker, &literals)
            && !std::iter::once(member_owner)
                .chain(
                    bases
                        .by_declaration
                        .get(&declaration)
                        .into_iter()
                        .flatten()
                        .copied(),
                )
                .any(declares_method);
        let implementers: Vec<_> = classes
            .iter()
            .zip(&held)
            .filter(|((_, concrete, _), held)| {
                !record
                    && lists(checker, held)
                    && checker.is_type_assignable_to_exported(*concrete, ty)
            })
            .map(|(class, _)| *class)
            .collect();
        // Implements alone cannot turn the behaviour into an object helper.
        // Existing object admission must have an actual construction origin.
        let candidates: Vec<_> = implementers
            .iter()
            .copied()
            .filter(|(_, _, shape)| constructed.contains(shape))
            .collect();
        // One interface type has one representation, so a helper class cannot implement a handle
        // interface as well.
        let env_view = view.0 >> crate::site::INSTANCE_SHIFT != 0;
        let plain_shape = (declaration.type_parameters().is_empty() || env_view)
            && (declaration.kind() != Kind::InterfaceDeclaration
                || inheritance::clause_entries(declaration).is_empty()
                || bases.by_declaration.contains_key(&declaration)
                || env_view);
        // Data-only structural interfaces without concrete implementations keep
        // their existing record layout. A view must have a closed class catalog.
        // An interface with a method that no constructed helper class implements is a view of no
        // class: a record of methods has no layout, and the type still appears in the signatures
        // of a helper that nothing constructs, or whose only implementer is a behaviour of another
        // file, which the linker projects to an interface without its `implements` clause (`this`
        // is not a constructed value, so a call through the view is refused where it is made). Why
        // not for a handle interface: a serialized field holds behaviour handles of it, and one
        // interface type has one representation. Why not for a closure's generated interface: its
        // members are function values, which the closure pass lowers by itself.
        // A type alias whose body is an object type literal with method signatures is a record
        // of callable fields when no class implements it; its members are function values
        // lowered by the checked record layout. An interface, or a type alias a class implements,
        // stays a view: its methods dispatch to the implemented classes, and a type-only view
        // with no constructed class is refused as before.
        // Why a target of a behaviour's `this` needs no method of its own: a forwarding class
        // is written for it, so it has a class, whatever it declares.
        let unconstructed_view = !handle
            && plain_shape
            && (carried.is_some_and(|all| all.unconstructed.contains(&view))
                || this_targets.contains(&ty)
                || (declaration.kind() == Kind::InterfaceDeclaration || !implementers.is_empty())
                    && declares_method(member_owner)
                    && named_by_a_type(checker, nodes, ty));
        if unconstructed_view {
            decisions.unconstructed.insert(view);
        }
        if candidates.is_empty() && !unconstructed_view {
            plain.push(ty);
            continue;
        }
        typeudon_hir::ensure_supported!(
            complete || candidates.len() == implementers.len(),
            "{UNNAMED_CONSTRUCTION}"
        );
        typeudon_hir::ensure_supported!(
            !handle,
            "an interface that holds the type of a serialized field has behaviour handles for values, and a helper class cannot implement it as well: one interface type has one representation"
        );
        typeudon_hir::ensure_supported!(
            plain_shape,
            "interface views do not support type parameters or an extended type that is not a plain interface"
        );
        decisions.view(declaration);
        // Register nominal identities before reading any method signatures:
        // self/mutual view results reference IDs, not recursive object layouts.
        interface_views.insert(ty, view);
        if let Some(types) = instance_types_by_view.get(&view) {
            for ty in types {
                interface_views.insert(*ty, view);
            }
        }
        let owners = std::iter::once(member_owner)
            .chain(
                bases
                    .by_declaration
                    .get(&declaration)
                    .into_iter()
                    .flatten()
                    .copied(),
            )
            .chain(
                view_bases
                    .get(&view)
                    .into_iter()
                    .flatten()
                    .map(|(base, _)| *base),
            )
            .collect();
        declarations.push((member_owner, ty, view, candidates, owners, None));
    }
    // A base class that values are typed as: the view of its methods, implemented by the
    // constructed classes below it. Each answers a method by the declaration it has in the chain
    // above it; `inherit_members` sends it to the class's own copy.
    for base in viewed_bases {
        let Some((_, ty, base_shape)) = classes.iter().find(|(class, _, _)| class == base) else {
            continue;
        };
        let Some(name) = base.name() else {
            continue;
        };
        let mut candidates = Vec::new();
        for entry in classes {
            if !implementation_chain(checker, entry.0).is_some_and(|chain| chain.contains(base)) {
                continue;
            }
            if constructed.contains(&entry.2) {
                candidates.push(*entry);
            } else {
                typeudon_hir::ensure_supported!(complete, "{UNNAMED_CONSTRUCTION}");
            }
        }
        let owners = class_chain(checker, *base).unwrap_or_default();
        let view = ViewId(crate::site::checker_offset(offset(name, source)?));
        interface_views.insert(*ty, view);
        declarations.push((*base, *ty, view, candidates, owners, Some(*base_shape)));
    }
    Ok(Classified {
        declarations,
        plain,
        interface_views,
        type_bases: bases.by_type,
        view_bases: view_bases.clone(),
    })
}
/// The properties of an interface that a value of it names.
pub(super) fn interface_properties(
    checker: &mut Checker,
    member_owner: P<Node>,
    ty: P<Type>,
) -> Vec<P<tsrs_ast::Symbol>> {
    // A view dispatches only members its users can name. An ECMAScript
    // private identifier does not set TypeScript's private modifier.
    checker
        .get_properties_of_type_exported(ty)
        .iter()
        .copied()
        .filter(|property| {
            !property.declarations().iter().any(|declaration| {
                declaration
                    .modifier_flags()
                    .intersects(ModifierFlags::Private | ModifierFlags::Protected)
                    || tsrs_ast::is_private_identifier_class_element_declaration(*declaration)
            })
        })
        .filter(|property| view_serves_property(checker, member_owner, property))
        .collect()
}

/// The signature an interface property has on its instantiated type. Why from the property type:
/// an inherited member of a generic interface may be declared in a base template whose type
/// parameter is not the current instance's parameter.
fn interface_member_signature(
    checker: &mut Checker,
    property: P<tsrs_ast::Symbol>,
    declaration: P<Node>,
    types: &SignatureTypes<'_>,
    source: &str,
) -> Result<(Vec<ValueType>, bool, crate::hir::ReturnKind)> {
    let member_ty = crate::check::element_types::symbol_type(checker, property);
    let signatures = checker
        .get_signatures_of_type_exported(member_ty, SignatureKind::Call)
        .to_vec();
    let sig = if signatures.len() == 1 {
        signatures[0]
    } else {
        checker.get_signature_from_declaration_exported(declaration)
    };
    signature_of(checker, declaration, sig, types, source)
}

/// The state that the members and the implementations of the views of the interfaces share.
struct ViewBuild<'a> {
    checker: &'a mut Checker,
    result: &'a mut Views,
    checked: &'a mut CheckedSource,
    types: &'a SignatureTypes<'a>,
    fields: &'a [(P<Node>, u32)],
    source: &'a str,
    next: u32,
    interface_views: &'a HashMap<P<Type>, ViewId>,
    type_bases: &'a HashMap<P<Type>, Vec<P<Type>>>,
    view_bases: &'a HashMap<ViewId, Vec<(P<Node>, ViewId)>>,
}

impl ViewBuild<'_> {
    /// The members of the view of an interface, each with the helper that reads or writes it.
    fn members(
        &mut self,
        member_owner: P<Node>,
        ty: P<Type>,
        view: ViewId,
        owners: &[P<Node>],
        properties: &[P<tsrs_ast::Symbol>],
    ) -> Result<HashMap<ViewMemberId, ViewMember>> {
        let mut next = self.next;
        let ViewBuild {
            checker,
            result,
            types,
            source,
            interface_views,
            type_bases,
            view_bases,
            ..
        } = &mut *self;
        let mut members = HashMap::default();
        for property in properties {
            let Some((member, member_setter)) = declaration_pair(property.declarations()) else {
                typeudon_hir::bail_unsupported!("interface member requires one source declaration")
            };
            let Some(owner) = inheritance::member_declaring_owner(*member) else {
                typeudon_hir::bail_unsupported!("interface member lacks a declaring owner")
            };
            typeudon_hir::ensure_supported!(
                owners.contains(&owner)
                    && member_setter.is_none_or(|setter| {
                        inheritance::member_declaring_owner(*setter)
                            .is_some_and(|owner| owners.contains(&owner))
                    }),
                "interface members must be direct declarations"
            );
            let raw_member = offset(
                member
                    .name()
                    .ok_or_else(|| anyhow::anyhow!("unnamed interface member"))?,
                source,
            )?;
            let member_instance = if owner == member_owner {
                view.0 >> crate::site::INSTANCE_SHIFT
            } else {
                let mut chain = vec![ty];
                chain.extend(type_bases.get(&ty).cloned().unwrap_or_default());
                chain
                    .into_iter()
                    .find_map(|candidate| {
                        let owner_has = checker
                            .get_property_of_type_exported(candidate, property.name())
                            .is_some_and(|found| {
                                found.declarations().iter().any(|declaration| {
                                    inheritance::member_declaring_owner(*declaration) == Some(owner)
                                })
                            });
                        (owner_has && interface_views.contains_key(&candidate))
                            .then(|| interface_views[&candidate].0 >> crate::site::INSTANCE_SHIFT)
                    })
                    .or_else(|| {
                        view_bases.get(&view).and_then(|bases| {
                            bases.iter().find_map(|(base, base_view)| {
                                (*base == owner)
                                    .then_some(base_view.0 >> crate::site::INSTANCE_SHIFT)
                            })
                        })
                    })
                    .unwrap_or(view.0 >> crate::site::INSTANCE_SHIFT)
            };
            let id = ViewMemberId(crate::site::member_identity(raw_member, member_instance));
            let function = FunctionId(next);
            next = next
                .checked_add(1)
                .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
            let contract = match super::method_fields::member_kind(*member) {
                Kind::PropertySignature | Kind::PropertyDeclaration | Kind::Parameter => {
                    let member_ty = crate::check::element_types::symbol_type(checker, *property);
                    // Why not the carrier message: a function-valued property is neither a
                    // scalar field nor, as written, a method of the classes, which dispatch by
                    // name. It is the method of the same signature: a class implements it by a
                    // method or a function-valued field, and `o.f?.(x)` skips the call when it is
                    // absent. Why only `f?: F` and `f: F`: `f: F | undefined` is present with
                    // an `undefined` value, which a method cannot be.
                    let present = checker.get_non_nullable_type(member_ty);
                    let calls =
                        checker.get_signatures_of_type_exported(present, SignatureKind::Call);
                    if !calls.is_empty() && member_owner.kind() != Kind::ClassDeclaration {
                        let optional = member.question_token().is_some();
                        typeudon_hir::ensure_supported!(
                            calls.len() == 1
                                && checker
                                    .get_signatures_of_type_exported(
                                        present,
                                        SignatureKind::Construct
                                    )
                                    .is_empty()
                                && checker.get_properties_of_type_exported(present).is_empty()
                                && (optional || present == member_ty)
                                && calls[0].type_parameters().is_empty(),
                            "an interface property whose type is a function (`f?: F`, `f: F`) is unsupported unless it has one non-generic signature and no other members"
                        );
                        let (parameters, rest, result) =
                            signature_of(checker, *member, calls[0], types, source)?;
                        let present = if optional {
                            let id = FunctionId(next);
                            next = next
                                .checked_add(1)
                                .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
                            Some(id)
                        } else {
                            None
                        };
                        ViewMember::Method {
                            parameters,
                            rest,
                            result,
                            function,
                            present,
                            function_value: false,
                        }
                    } else {
                        let member_ty = types.value(checker, member_ty)?;
                        let set = if member.modifier_flags().contains(ModifierFlags::Readonly) {
                            None
                        } else {
                            let id = FunctionId(next);
                            next = next
                                .checked_add(1)
                                .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
                            Some(id)
                        };
                        ViewMember::Field {
                            ty: member_ty,
                            get: function,
                            set,
                            defined_writes: false,
                            written: None,
                            selected_writes: Vec::new(),
                        }
                    }
                }
                // An accessor pair of a class is a field of the view: the class dispatches it.
                Kind::GetAccessor | Kind::SetAccessor if owner.kind() == Kind::ClassDeclaration => {
                    typeudon_hir::ensure_supported!(
                        member_setter
                            .is_none_or(|setter| inheritance::member_declaring_owner(*setter)
                                .is_some_and(|owner| owner.kind() == Kind::ClassDeclaration))
                            && super::hierarchy::accessor_pair_is_served(
                                checker,
                                property.declarations()
                            ),
                        "class accessor property has no supported view carrier"
                    );
                    let pair = (*property, *member, member_setter.copied());
                    accessor_field(checker, types, pair, function, &mut next)?
                }
                Kind::MethodSignature | Kind::MethodDeclaration => {
                    typeudon_hir::ensure_supported!(
                        super::method_fields::callable(*member)
                            .type_parameters()
                            .is_empty(),
                        "generic interface methods unsupported"
                    );
                    let (parameters, rest, result) = interface_member_signature(
                        checker,
                        *property,
                        super::method_fields::callable(*member),
                        types,
                        source,
                    )?;
                    let present = if member.question_token().is_some() {
                        let id = FunctionId(next);
                        next = next
                            .checked_add(1)
                            .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
                        Some(id)
                    } else {
                        None
                    };
                    ViewMember::Method {
                        parameters,
                        rest,
                        result,
                        function,
                        present,
                        function_value: false,
                    }
                }
                _ => typeudon_hir::bail_unsupported!(
                    "an interface member that is not a property or a method (such as an accessor) is unsupported: declare a property instead"
                ),
            };
            members.insert(id, contract);
            // A member inherited by this view is reached through the view that declares it;
            // a receiver of this view finds it by name (`member_on`).
            // A member of a class the interface extends is read on a value of the interface too;
            // a value of the class itself is not a view, which `member_on` checks.
            if owner == member_owner || owner.kind() == Kind::ClassDeclaration {
                result.members.insert(*member, (view, id));
                if let Some(setter) = member_setter {
                    result.members.insert(*setter, (view, id));
                }
            }
            result
                .by_name
                .insert((view, property.name().to_string()), id);
        }
        self.next = next;
        Ok(members)
    }

    /// What each class that implements the interface does for each member of its view.
    fn implementations(
        &mut self,
        member_owner: P<Node>,
        view: ViewId,
        candidates: Vec<(P<Node>, P<Type>, ShapeId)>,
        properties: &[P<tsrs_ast::Symbol>],
        members: &mut HashMap<ViewMemberId, ViewMember>,
    ) -> Result<HashMap<ShapeId, HashMap<ViewMemberId, ViewTarget>>> {
        let ViewBuild {
            checker,
            result,
            checked,
            types,
            fields,
            source,
            ..
        } = &mut *self;
        let mut implementations = HashMap::default();
        let view_shapes: HashSet<ShapeId> = candidates.iter().map(|(_, _, shape)| *shape).collect();
        // The properties that some class implements with the setter an abstract base's setter
        // alone is written out to: a write must then pass a value that is not `undefined`, which
        // every other class's setter accepts as well.
        let mut synthesized: HashMap<ViewMemberId, usize> = HashMap::default();
        for (class, concrete, shape) in candidates {
            let chain = implementation_chain(checker, class).unwrap_or_default();
            let in_chain = |declaration: &P<Node>| in_classes(&chain, declaration);
            let mut targets = HashMap::default();
            for property in properties {
                let id = result.by_name[&(view, property.name().to_string())];
                let optional = property
                    .declarations()
                    .iter()
                    .all(|member| member.question_token().is_some());
                let Some(actual) = checker.get_property_of_type_exported(concrete, property.name())
                else {
                    // A class without an optional property reads it as `undefined`.
                    ensure!(optional, "missing concrete interface member");
                    targets.insert(id, ViewTarget::Absent);
                    continue;
                };
                // Why two declarations are allowed: an accessor pair is one property, and a
                // second declaration of any other kind would be an overload this cannot dispatch.
                let Some((decl, setter_decl)) = declaration_pair(actual.declarations()) else {
                    typeudon_hir::bail_unsupported!(
                        "concrete interface member requires one declaration"
                    )
                };
                typeudon_hir::ensure_supported!(
                    !decl.modifier_flags().contains(ModifierFlags::Static),
                    "static interface implementations unsupported"
                );
                let identity =
                    |member, offset| inheritance::member_identity(class, shape, member, offset);
                let target = match &members[&id] {
                    ViewMember::Field {
                        ty, set, written, ..
                    } => {
                        if set.is_some() {
                            let written = &mut checked.view_facts.view_written;
                            let stored = (actual, *decl, class, shape);
                            // Why only an interface: a view of a base class holds objects under the
                            // class rules, which take a narrower redeclared field.
                            let member = (member_owner.kind() != Kind::ClassDeclaration)
                                .then_some(*property);
                            admit_store(checker, member, stored, source, written)?;
                        }
                        if decl.kind() == Kind::SetAccessor {
                            typeudon_hir::ensure_supported!(
                                decl.parent() == Some(class) || in_chain(decl),
                                "interface setters require certified declarations"
                            );
                            let synthesizes =
                                setter_serves_member(checker, actual, types, *ty, *written)?;
                            let setter = identity(*decl, offset(decl.name().unwrap(), source)?);
                            let target = ViewTarget::Setter(FunctionId(setter));
                            *synthesized.entry(id).or_default() += usize::from(synthesizes);
                            targets.insert(id, target);
                            continue;
                        }
                        if decl.kind() == Kind::GetAccessor {
                            // Why the table and not the chain: the chain is the written
                            // `extends`, which a class outside the class table has as well.
                            let bases = &checked.object_facts.class_extends;
                            let kept_class = bases.contains_key(&shape);
                            // Why a base counts too: a read of its getter on a class below is a call
                            // the table answers, whichever of the two the view was made for.
                            let in_table = kept_class || bases.values().any(|base| *base == shape);
                            typeudon_hir::ensure_supported!(
                                decl.parent() == Some(class) || in_chain(decl),
                                "interface getters require certified declarations"
                            );
                            // Why a setter is looked at only for a writable member: a read-only member
                            // never writes, so the accessor pair serves it as the getter alone. Why a
                            // writable member may lack one: TypeScript allows it, and only a write
                            // of the member is refused (`view_helper`).
                            let setter_decl = setter_decl.filter(|_| set.is_some());
                            if let Some(setter) = setter_decl {
                                typeudon_hir::ensure_supported!(
                                    setter.parent() == Some(class) && decl.parent() == Some(class)
                                        || in_chain(setter) && in_chain(decl),
                                    "interface setters require the class's own accessor pair"
                                );
                                *synthesized.entry(id).or_default() += usize::from(
                                    setter_serves_member(checker, actual, types, *ty, *written)?,
                                );
                            }
                            let read = crate::check::element_types::symbol_type(checker, actual);
                            let result = types.result(checker, read)?;
                            // Why a getter without `undefined` serves a member with it: the read then
                            // never yields `undefined`, which the member's type allows.
                            let defined = ValueType {
                                undefined: false,
                                ..*ty
                            };
                            typeudon_hir::ensure_supported!(
                                result == *ty || ty.undefined && result == defined,
                                "interface getter carrier differs"
                            );
                            let getter = identity(*decl, offset(decl.name().unwrap(), source)?);
                            // Why not for a view of a class: every read of the getter would then be
                            // a direct call of the base's own, while the class below answers its own.
                            // Why not for a getter of a class of the table: its reads are calls of the
                            // method, which `inherit_members` answers by the class below.
                            if member_owner.kind() != Kind::ClassDeclaration && !in_table {
                                checked.view_facts.view_getters.insert(SourceOffset(getter));
                            }
                            // Why a getter above the class in an admitted hierarchy names its own function:
                            // `inherit_members` makes the class's copy, as it does for a method.
                            let function = if decl.parent() == Some(class)
                                || (member_owner.kind() == Kind::ClassDeclaration || kept_class)
                                    && in_chain(decl)
                            {
                                getter
                            } else {
                                typeudon_hir::bail_unsupported!(
                                    "a getter that a class inherits outside a hierarchy the class table carries is unsupported"
                                )
                            };
                            let target = match setter_decl {
                                Some(setter) => ViewTarget::Accessors {
                                    getter: FunctionId(function),
                                    setter: FunctionId(identity(
                                        *setter,
                                        offset(setter.name().unwrap(), source)?,
                                    )),
                                },
                                None => ViewTarget::Getter(FunctionId(function)),
                            };
                            targets.insert(id, target);
                            continue;
                        }
                        // Why the chain of a kept class, whatever the view is of: the layout of each leaf begins with
                        // the fields of its bases, which name the base's field.
                        let declared_owner = inheritance::member_declaring_owner(*decl);
                        let declared_in_chain =
                            declared_owner.is_some_and(|owner| chain.contains(&owner));
                        typeudon_hir::ensure_supported!(
                            declared_in_chain || !inherited_from_class(*decl, class),
                            "an interface member implemented by a field that the class inherits from a base class is unsupported: declare the field in the class that implements the interface"
                        );
                        typeudon_hir::ensure_supported!(
                            matches!(decl.kind(), Kind::PropertyDeclaration | Kind::Parameter)
                                && (declared_owner == Some(class) || declared_in_chain),
                            "interface properties require direct data fields, not getters"
                        );
                        let actual_ty = crate::check::element_types::symbol_type(checker, actual);
                        // An optional member admits a class field that is never `undefined`; a
                        // write through the view must then pass a defined value.
                        let actual_carrier = types.value(checker, actual_ty)?;
                        let narrowed = ValueType {
                            undefined: false,
                            ..*ty
                        };
                        typeudon_hir::ensure_supported!(
                            actual_carrier == *ty || ty.undefined && actual_carrier == narrowed,
                            "interface field carrier differs"
                        );
                        if actual_carrier != *ty && set.is_some() {
                            *synthesized.entry(id).or_insert(0usize) += 1;
                        }
                        let (_, field) = fields
                            .iter()
                            .find(|(node, _)| node == decl)
                            .ok_or_else(|| anyhow::anyhow!("concrete field lacks identity"))?;
                        ViewTarget::Field(FieldId(identity(*decl, *field)))
                    }
                    ViewMember::Method {
                        parameters,
                        rest,
                        result,
                        present,
                        ..
                    } => {
                        // Why the chain of a kept class, whatever the view is of: its leaves inherit methods, and the
                        // pass that gives each its own copy answers by the declaring class.
                        let declared_in_chain = in_chain(decl);
                        typeudon_hir::ensure_supported!(
                            declared_in_chain || !inherited_from_class(*decl, class),
                            "an interface member implemented by a method that the class inherits from a base class is unsupported: declare the method in the class that implements the interface"
                        );
                        // A method field is the class's method of the member; its arrow is the body.
                        let method_field = super::method_fields::is_field(
                            source,
                            &checked.project_calls.method_fields,
                            *decl,
                        );
                        // Why a field is answered by a call of what it holds: a closure differs
                        // per object, and the member is called after the read.
                        if !method_field
                            && decl.kind() == Kind::PropertyDeclaration
                            && (decl.parent() == Some(class) || declared_in_chain)
                            && decl.question_token().is_none()
                            && present.is_none()
                        {
                            check_field_method(
                                checker,
                                *decl,
                                actual,
                                types,
                                source,
                                (parameters, *rest, result),
                                (&view_shapes, shape),
                                property.name(),
                            )?;
                            let (_, field) = fields
                                .iter()
                                .find(|(node, _)| node == decl)
                                .ok_or_else(|| anyhow::anyhow!("concrete field lacks identity"))?;
                            targets.insert(
                                id,
                                ViewTarget::FieldCall(FieldId(identity(*decl, *field))),
                            );
                            continue;
                        }
                        let callable = method_field
                            .then(|| decl.initializer())
                            .flatten()
                            .unwrap_or(*decl);
                        typeudon_hir::ensure_supported!(
                            (decl.kind() == Kind::MethodDeclaration || method_field)
                                && (decl.parent() == Some(class) || declared_in_chain)
                                && callable.type_parameters().is_empty(),
                            "interface methods require direct non-generic class methods"
                        );
                        let (args, implementation_rest, returns) = if class
                            .type_parameters()
                            .is_empty()
                        {
                            signature(checker, callable, types, source)?
                        } else {
                            interface_member_signature(checker, actual, callable, types, source)?
                        };
                        // Why a shorter list is accepted: a method that declares fewer parameters is
                        // assignable to the member, and the dispatch drops the extra arguments (see
                        // `lower_views`). Why not with a rest parameter: it would swallow them.
                        let leading_match = args.len() <= parameters.len()
                            && args[..] == parameters[..args.len()]
                            && (!*rest && !implementation_rest || args.len() == parameters.len());
                        let returns_this = super::method_fields::result_type(*decl)
                            .is_some_and(|result| result.kind() == Kind::ThisType);
                        typeudon_hir::ensure_supported!(
                            leading_match
                                && implementation_rest == *rest
                                && result_accepts(
                                    result,
                                    &returns,
                                    &view_shapes,
                                    shape,
                                    Some(returns_this)
                                ),
                            "interface method ABI differs for `{}`: interface has {:?}{} -> {:?}, `{}` has {:?}{} -> {:?}",
                            property.name(),
                            parameters,
                            if *rest { " (rest)" } else { "" },
                            result,
                            class.name().map_or("<anonymous>", |name| name.text()),
                            args,
                            if implementation_rest { " (rest)" } else { "" },
                            returns
                        );
                        let member = offset(decl.name().unwrap(), source)?;
                        ViewTarget::Method(FunctionId(identity(*decl, member)))
                    }
                };
                targets.insert(id, target);
            }
            implementations.insert(shape, targets);
        }
        for (id, count) in synthesized {
            if count > 0
                && let Some(ViewMember::Field { defined_writes, .. }) = members.get_mut(&id)
            {
                *defined_writes = true;
            }
        }
        Ok(implementations)
    }
}

impl Views {
    pub(in crate::check) fn collect(
        checker: &mut Checker,
        inputs: ViewInputs<'_>,
        records: &mut records::Records,
        checked: &mut CheckedSource,
    ) -> Result<Self> {
        let ViewInputs {
            input,
            nodes,
            decisions,
            classes,
            udon_int,
            array_targets,
            classified,
            function_views,
            held,
            stringify,
        } = inputs;
        let source = input.text;
        let mut result = Self {
            members: HashMap::default(),
            by_name: HashMap::default(),
            unions: HashSet::default(),
            fields: input.fields.clone(),
            stringify: stringify.to_vec(),
        };
        let Classified {
            declarations,
            plain,
            interface_views,
            type_bases,
            view_bases,
        } = classified;
        let first_free = crate::site::synthetic_identity(
            u32::try_from(source.len())?
                .checked_add(1)
                .ok_or_else(|| anyhow::anyhow!("interface helper identity overflow"))?,
        );
        // A concrete type a generic instantiation gave an expression has a synthetic view past
        // the source text; the helper identities start after those view identities too.
        let after_views = function_views
            .iter()
            .map(|(view, _)| view.0)
            .filter(|id| *id >= first_free)
            .max()
            .and_then(|id| id.checked_add(1))
            .unwrap_or(first_free);
        let mut next = after_views.max(records.identity_end);
        // A union's view is named before any member signature is read, since a signature may return
        // the union; its members are filled in once every member view exists.
        let (unions, objects, call_results) =
            register_union_views(checker, nodes, records, &mut next, decisions)?;
        register_refused_record_fields(checker, records, plain, &interface_views, array_targets);
        let types = SignatureTypes {
            udon_int,
            arrays: array_targets,
            classes,
            records,
        };
        let mut build = ViewBuild {
            checker: &mut *checker,
            result: &mut result,
            checked: &mut *checked,
            types: &types,
            // Implementations span all constructed instances, including
            // declarations outside the active checker's node set.
            fields: &input.all_fields,
            source,
            next,
            interface_views: &interface_views,
            type_bases: &type_bases,
            view_bases: &view_bases,
        };
        for (member_owner, ty, view, candidates, owners, class_view_base) in declarations {
            let properties = interface_properties(build.checker, member_owner, ty);
            let mut members = build.members(member_owner, ty, view, &owners, &properties)?;
            let class_view = class_view_base.map(|base| {
                let members = properties
                    .iter()
                    .filter_map(|property| {
                        let id = *build
                            .result
                            .by_name
                            .get(&(view, property.name().to_string()))?;
                        Some(crate::check::ClassViewMember {
                            id,
                            original: match build
                                .checked
                                .object_facts
                                .owner_reference_views
                                .get(&view)
                            {
                                Some(contract) => contract.members.get(property.name()).cloned(),
                                None => super::owner_references::selected_member_origin(
                                    build.checker,
                                    *property,
                                    source,
                                    &build.checked.nominal_behaviours,
                                ),
                            },
                            name: property.name().to_string(),
                            optional: property
                                .declarations()
                                .iter()
                                .all(|member| member.question_token().is_some()),
                        })
                    })
                    .collect();
                crate::check::ClassView {
                    base,
                    members,
                    primitive_members: HashSet::default(),
                    selected_methods: HashMap::default(),
                }
            });
            let implementations =
                build.implementations(member_owner, view, candidates, &properties, &mut members)?;
            build.checked.view_facts.views.insert(
                view,
                View {
                    members,
                    implementations,
                },
            );
            if let Some(class_view) = class_view {
                build
                    .checked
                    .view_facts
                    .class_views
                    .insert(view, class_view);
            }
        }
        let mut next = build.next;
        for (view, written) in function_views {
            let (parameters, rest, returned, member) = match written {
                FunctionViewSource::Node(written) => {
                    let call = checker.get_signature_from_declaration_exported(*written);
                    let (parameters, rest, returned) =
                        signature_of(checker, *written, call, &types, source)?;
                    let member =
                        ViewMemberId(crate::site::checker_offset(offset(*written, source)?));
                    (parameters, rest, returned, member)
                }
                FunctionViewSource::Type(ty) => {
                    let (signature, rest) = callable_signature_of_type(checker, *ty, &types)?;
                    let parameters = signature
                        .parameters
                        .into_iter()
                        .map(|parameter| parameter.ty)
                        .collect();
                    let returned = match signature.return_kind {
                        crate::check::ReturnKind::Void => crate::hir::ReturnKind::Void,
                        crate::check::ReturnKind::Value(value) => {
                            crate::hir::ReturnKind::Value(value)
                        }
                        crate::check::ReturnKind::Async(_) => {
                            typeudon_hir::bail_unsupported!(
                                "an async function type has no closure view"
                            )
                        }
                    };
                    (parameters, rest, returned, ViewMemberId(view.0))
                }
            };
            let function = FunctionId(next);
            next = next
                .checked_add(1)
                .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
            checked.view_facts.views.insert(
                *view,
                View {
                    members: HashMap::from_iter([(
                        member,
                        ViewMember::Method {
                            parameters,
                            rest,
                            result: returned,
                            function,
                            function_value: true,
                            present: None,
                        },
                    )]),
                    implementations: HashMap::default(),
                },
            );
            checked.view_facts.function_members.insert(*view, member);
            result.by_name.insert((*view, "__Fn".to_owned()), member);
        }
        for iterator in held {
            if checked.view_facts.views.contains_key(&iterator.view) {
                continue;
            }
            let answers = types.result(checker, iterator.result)?;
            let returned = types.result(checker, iterator.returned)?;
            let sent = iterator.sent.map(|sent| types.result(checker, sent));
            let error = ValueType::builtin(crate::hir::BuiltinKind::Error);
            let methods = [
                (
                    "next",
                    Some(iterator.next),
                    Vec::from_iter(sent.transpose()?),
                ),
                ("return", iterator.close, vec![returned]),
                ("throw", iterator.throw, vec![error]),
            ];
            let mut members = HashMap::default();
            for (name, declaration, parameters) in methods {
                let Some(declaration) = declaration else {
                    continue;
                };
                let function = FunctionId(next);
                next = next
                    .checked_add(1)
                    .ok_or_else(|| anyhow::anyhow!("helper identity overflow"))?;
                let member = ViewMemberId(function.0);
                let named = (iterator.view, name.to_owned());
                result.by_name.insert(named, member);
                result.members.insert(declaration, (iterator.view, member));
                members.insert(
                    member,
                    ViewMember::Method {
                        parameters,
                        rest: false,
                        result: crate::hir::ReturnKind::Value(answers),
                        function,
                        function_value: false,
                        present: None,
                    },
                );
            }
            let view = View {
                members,
                implementations: HashMap::default(),
            };
            checked.view_facts.views.insert(iterator.view, view);
        }
        let known = &mut records.union_identities.members;
        fill_union_views(
            unions,
            &call_results,
            checked,
            &mut result,
            known,
            &mut next,
        )?;
        record_union_calls(checker, nodes, records, &result, checked, source)?;
        fill_object_views(checker, objects, records, checked);
        checked.view_facts.next_synthetic = next.max(records.first_free());
        Ok(result)
    }
    /// The member a call through a union of views is made to: the union's own member of that name,
    /// since the checker resolves the call to one member view's declaration, whose helper takes the
    /// receiver of that view only.
    fn union_call_target(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        checked: &CheckedSource,
    ) -> Option<(ViewId, ViewMemberId, usize)> {
        let (object, binding, name) = call_receiver(checker, node)?;
        let narrowed = records.view_types.get(&checker.type_at(object)).copied();
        // Why the arity must match unless the omitted parameters are optional: the union's helper takes the most parameters of its members, so
        // a narrowed call that omits one a sibling requires would be refused at the call.
        let mut declared = || {
            let symbol = checker.symbol_at(binding)?;
            records
                .view_types
                .get(&crate::check::element_types::symbol_type(checker, symbol))
                .copied()
        };
        // The parameters the call's own member declares, where it is a narrowed member of the
        // union's helper: those past it are the call site's to supply.
        let mut arity = None;
        let receiver = match narrowed {
            Some(view) if self.unions.contains(&view) => view,
            _ if binding.kind() == Kind::Identifier => {
                let view = declared().filter(|view| self.unions.contains(view))?;
                let id = self.by_name.get(&(view, name.clone())).copied()?;
                let Some(ViewMember::Method { parameters, .. }) = checked
                    .view_facts
                    .views
                    .get(&view)
                    .and_then(|facts| facts.members.get(&id))
                else {
                    return None;
                };
                let given = node.as_call_expression().arguments().nodes().len();
                if given != parameters.len() {
                    // Why optionality is read from the narrowed member: the checker resolved the
                    // call to it, and an omitted argument is then the `undefined` its optional
                    // parameter takes in every member the union shares the method with.
                    let signature = checker.get_resolved_signature_exported(node);
                    // The signature's parameters leave out a declared `this`, as `parameters` does.
                    let own = signature.parameters();
                    if own.len() > parameters.len() || given > own.len() {
                        return None;
                    }
                    arity = Some(own.len());
                    // Why a literal is needed: the helper takes an argument for a parameter the
                    // narrowed member lacks, and the call site supplies one that nothing reads.
                    if parameters[own.len()..]
                        .iter()
                        .any(|ty| !ty.undefined && ty.unreachable_literal().is_none())
                    {
                        return None;
                    }
                    for parameter in &own[given..] {
                        if !parameter.declarations().iter().any(|node| {
                            node.question_token().is_some() || node.initializer().is_some()
                        }) {
                            return None;
                        }
                    }
                }
                view
            }
            _ => return None,
        };
        let id = self.by_name.get(&(receiver, name)).copied()?;
        Some((receiver, id, arity.unwrap_or(usize::MAX)))
    }
    /// Why the receiver is read as the member's view: the access resolved to a member that only
    /// that member has, whose helper takes the member's own receiver, while the variable is
    /// stored as the union's. The flow analysis certifies the projection.
    /// `const { a, b: c } = view`: the value is bound to a root that holds the view, and each key is
    /// read from it as `view.a` is, so the key stands for the view's member of the field.
    fn register_pattern(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        if node.kind() != Kind::VariableDeclaration {
            return;
        }
        let Some(pattern) = node
            .name()
            .filter(|name| name.kind() == Kind::ObjectBindingPattern)
        else {
            return;
        };
        // A pattern in the head of a `for...of` has no initializer: it reads the element.
        let init = node.initializer();
        let ty = checker.type_at(init.unwrap_or(pattern));
        let ty = checker.get_non_nullable_type(ty);
        let Some(&root) = records.view_types.get(&ty) else {
            return;
        };
        let mut keys = Vec::new();
        for element in pattern.as_binding_pattern().elements().nodes() {
            let Some(key) = element
                .property_name_or_name()
                .filter(|key| key.kind() == Kind::Identifier)
            else {
                return;
            };
            let Some(symbol) = checker.get_property_of_type_exported(ty, key.text()) else {
                return;
            };
            // A key that is no member of an interface is read as a property of the union is
            // (`value.key`), where the tag and shared field facts admit it.
            let member = init.and_then(|init| {
                let declaration = symbol.declarations().first()?;
                self.member_on(checker, declaration, init, key.text(), records)
            });
            let Some(member) = member else {
                if ty.flags() == TypeFlags::Union {
                    continue;
                }
                return;
            };
            let Some(site) = crate::site::Site::of_tsrs_ident(source, key) else {
                return;
            };
            keys.push((site, member));
        }
        let Some(site) = crate::site::Site::of_tsrs_node(source, pattern) else {
            return;
        };
        checked.view_facts.view_roots.insert(site, root);
        checked.view_facts.view_binding_fields.extend(keys);
    }
    fn project_receiver(
        &self,
        checker: &mut Checker,
        object: P<Node>,
        target: Option<ViewId>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        let binding = wrappers::skip_outer_expressions(object, wrappers::TYPED);
        // A property access only requests the projection; the owned flow analysis must prove
        // that the receiver's field still holds a member of the requested view.
        let symbol = if binding.kind() == Kind::PropertyAccessExpression {
            super::called_body::declared_symbol(checker, binding)
        } else if binding.kind() == Kind::Identifier {
            checker.symbol_at(binding)
        } else {
            None
        };
        if let Some(symbol) = symbol
            && let declared = crate::check::element_types::symbol_type(checker, symbol)
            && let Some(&stored) = records.view_types.get(&declared)
            && self.unions.contains(&stored)
            && let Some(&narrowed) = records.view_types.get(&checker.type_at(object))
            && target.is_none_or(|target| target == narrowed)
            && let target = narrowed
            && !self.unions.contains(&target)
            && target != stored
            && let Ok(start) = offset(object, source)
            && let Some(end) = object.global_end()
        {
            checked
                .view_facts
                .view_projections
                .insert(SourceSpan { start, end }, target);
        }
    }
    /// The shapes `node`, `view instanceof Class`, tests for, and whether the view may be absent.
    fn instanceof_shapes(
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        checked: &CheckedSource,
    ) -> Option<(Vec<ShapeId>, bool)> {
        if node.kind() != Kind::BinaryExpression
            || node.as_binary_expression().operator_token().kind() != Kind::InstanceOfKeyword
        {
            return None;
        }
        let binary = node.as_binary_expression();
        let class = checker.symbol_at(binary.right())?;
        let instance = checker.get_declared_type_of_symbol_exported(class);
        let known = records.class_shape(instance);
        // A class the view does not list is never made, or is no class of the view: the test
        // is then about the classes of the view that extend it.
        if known.is_none()
            && !matches!(class.declarations(), [declaration] if declaration.kind() == Kind::ClassDeclaration)
        {
            return None;
        }
        // Why the declared type: a view of the narrowed one lists only the classes a test or an
        // assignment left, and the value may have changed since.
        let left = declared_types::declared_value(checker, binary.left())?;
        // Whether the value is absent is for the presence analysis, which the read reaches.
        let read = checker.type_at(binary.left());
        let Some(ValueType {
            payload: Some(PayloadKind::View(view)),
            ..
        }) = records.view_type(checker.get_non_nullable_type(left))
        else {
            return None;
        };
        if !checked.view_facts.views.contains_key(&view) {
            return None;
        }
        let among = |other: ShapeId| {
            checked.view_facts.views[&view]
                .implementations
                .contains_key(&other)
        };
        // An instance of a subclass is an instance of the class too, and the subclass is
        // another shape.
        let mut shapes = match known.filter(|shape| among(*shape)) {
            Some(shape) => {
                let mut shapes = vec![shape];
                shapes.extend(records.subclass_shapes(checker, shape, among));
                shapes
            }
            None => {
                let declared = class
                    .declarations()
                    .iter()
                    .copied()
                    .find(|declaration| declaration.kind() == Kind::ClassDeclaration)?;
                records.shapes_below(checker, declared, among)
            }
        };
        shapes.sort_by_key(|shape| checked.object_facts.declaration_order.get(shape));
        Some((
            shapes,
            read.flags() == TypeFlags::Union && nullability::may_be_absent(read),
        ))
    }
    /// The read of a property of `node`, a variable narrowed to the class of `shape`, with the
    /// field of the class and of each class below it.
    #[allow(clippy::too_many_arguments)]
    fn dispatched_read(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        checked: &CheckedSource,
        node: P<Node>,
        view: ViewId,
        shape: ShapeId,
        source: &str,
    ) -> Option<(u32, Vec<(ShapeId, u32)>)> {
        let parent = node.parent()?;
        if parent.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let member = parent.as_property_access_expression();
        if member.expression() != node || !variants::is_plain_read(parent, node, true) {
            return None;
        }
        let mut shapes = vec![shape];
        shapes.extend(records.subclass_shapes(checker, shape, |other| {
            checked.view_facts.views[&view]
                .implementations
                .contains_key(&other)
        }));
        let arms =
            self.shared_shapes_field(checker, records, &shapes, None, member.name().text())?;
        Some((offset(member.name(), source).ok()?, arms))
    }
    /// A plain read of a field that every arm of a grouped view lists with one type.
    #[allow(clippy::too_many_arguments)]
    fn grouped_shared_read(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        checked: &CheckedSource,
        node: P<Node>,
        view: ViewId,
        union: P<Type>,
        source: &str,
    ) -> Option<(u32, Vec<(ShapeId, u32)>)> {
        let parent = node.parent()?;
        if parent.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let member = parent.as_property_access_expression();
        if member.expression() != node || !variants::is_plain_read(parent, node, true) {
            return None;
        }
        let arms =
            self.shared_object_field(checker, records, checked, view, union, member.name().text())?;
        Some((offset(member.name(), source).ok()?, arms))
    }
    /// The field of each layout a union of objects may hold, when every one lists `name` with one
    /// declared type.
    fn shared_object_field(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        checked: &CheckedSource,
        view: ViewId,
        union: P<Type>,
        name: &str,
    ) -> Option<Vec<(ShapeId, u32)>> {
        let shapes = Self::object_view_shapes(checked, view)?;
        self.shared_shapes_field(checker, records, &shapes, Some(union), name)
    }

    fn object_view_shapes(checked: &CheckedSource, view: ViewId) -> Option<Vec<ShapeId>> {
        let mut shapes: Vec<_> = checked
            .view_facts
            .views
            .get(&view)?
            .implementations
            .keys()
            .copied()
            .collect();
        shapes.sort_unstable();
        Some(shapes)
    }

    /// A plain read can observe the real stored string even if checker literal domains differ.
    /// Closed view membership must cover every layout, and every layout must have a required
    /// stored string field. This proves a read only, not a write or a header-based tag test.
    fn stored_literal_string_read(
        checker: &mut Checker,
        records: &records::Records,
        checked: &CheckedSource,
        view: ViewId,
        node: P<Node>,
        name: &str,
    ) -> Option<Vec<(ShapeId, u32)>> {
        let observed = checker.type_at(node);
        // Excluding the exclusive values may leave one string but both layouts.
        // The checked slot still owns the real field on each of them.
        if observed.flags().contains(TypeFlags::StringLiteral)
            && let Some(plan) = records
                .local_stored_views
                .iter()
                .find(|plan| plan.id == view && plan.kind == ScalarKind::String && plan.tag == name)
        {
            return plan
                .present
                .types()
                .iter()
                .map(|&ty| {
                    let arm = plan.arms.get(ty)?;
                    Some((arm.shape, arm.field))
                })
                .collect();
        }
        if observed.flags() != TypeFlags::Union
            || !observed
                .types()
                .iter()
                .all(|member| member.flags().contains(TypeFlags::StringLiteral))
        {
            return None;
        }
        let shapes = Self::object_view_shapes(checked, view)?;
        variants::shared_shape_field(
            shapes.into_iter(),
            records,
            name,
            Some(ValueType::plain(ScalarKind::String)),
        )
    }
    /// The field of each of `shapes`, when every one lists `name` with one declared type. `union`
    /// names the types of the layouts a record may share with another record.
    fn shared_shapes_field(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        shapes: &[ShapeId],
        union: Option<P<Type>>,
        name: &str,
    ) -> Option<Vec<(ShapeId, u32)>> {
        let mut declared = None;
        let mut arms = Vec::new();
        for &shape in shapes {
            // Why the member the union names before the class of the shape: a record type that
            // shares its layout with others is told apart only by the type the reader wrote.
            let member = union
                .and_then(|union| {
                    union
                        .types()
                        .iter()
                        .copied()
                        .find(|member| records.known_shape(*member) == Some(shape))
                })
                .or_else(|| records.class_type(shape))?;
            let symbol = checker.get_property_of_type_exported(member, name)?;
            let ty = crate::check::element_types::symbol_type(checker, symbol);
            let ty = checker.get_non_nullable_type(ty);
            if *declared.get_or_insert(ty) != ty {
                return None;
            }
            let identity = match records.shapes.get(&shape) {
                Some(record) => {
                    record
                        .fields
                        .iter()
                        .find(|field| field.name == name)?
                        .identity
                }
                None => {
                    let [declaration] = symbol.declarations() else {
                        return None;
                    };
                    self.fields
                        .iter()
                        .find_map(|(seed, id)| (seed == declaration).then_some(*id))?
                }
            };
            arms.push((shape, identity));
        }
        (arms.len() >= 2).then_some(arms)
    }
    /// A variable of a view type that `instanceof` or an assertion gave a class type to.
    fn check_narrowed_identifier(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        if node.kind() == Kind::Identifier
            && let Some(symbol) = checker.symbol_at(node)
            && symbol.declarations().iter().any(|declaration| {
                declaration.kind() == Kind::VariableDeclaration
                    || declaration.kind() == Kind::Parameter
            })
            && let declared = crate::check::element_types::symbol_type(checker, symbol)
            // Why before the type at the node: both facts below start from a declared view, and
            // that query is the dearer one.
            && records
                .view_type(checker.get_non_nullable_type(declared))
                .is_some_and(|value| matches!(value.payload, Some(PayloadKind::View(_))))
        {
            let own = checker.type_at(node);
            // A variable of one interface's view that a test of a class with a subclass
            // narrowed to the view of that class: the shapes it may hold are some of its own.
            if own != declared
                && let Some(PayloadKind::View(stored)) = records
                    .view_type(checker.get_non_nullable_type(declared))
                    .and_then(|value| value.payload)
                && let Some(PayloadKind::View(narrowed)) = records
                    .view_type(checker.get_non_nullable_type(own))
                    .and_then(|value| value.payload)
                && narrowed != stored
                && !self.unions.contains(&stored)
                && !self.unions.contains(&narrowed)
                && let Ok(start) = offset(node, source)
                && let Some(end) = node.global_end()
            {
                checked
                    .view_facts
                    .view_projections
                    .insert(SourceSpan { start, end }, narrowed);
            }
            // Why not an interface: its own view is the projection above, and an interface of
            // properties alone has a record layout that is no layout the value has.
            if own != declared
                && records
                    .interface_view(checker.get_non_nullable_type(own))
                    .is_none()
                && let Some(ValueType {
                    payload: Some(PayloadKind::View(view)),
                    ..
                }) = records.view_type(checker.get_non_nullable_type(declared))
                && let Some(shape) = records
                    .class_shape(checker.get_non_nullable_type(own))
                    .or_else(|| {
                        // Why only a union of objects: the arms of a discriminated union have
                        // their own projection from the view.
                        records
                            .object_union(declared)
                            .then(|| records.known_shape(checker.get_non_nullable_type(own)))
                            .flatten()
                    })
                && let Some(site) = crate::site::Site::of_tsrs_ident(source, node)
                && let Some(listed) = checked
                    .view_facts
                    .views
                    .get(&view)
                    .map(|view| view.implementations.contains_key(&shape))
            {
                // Why a class the view does not list is refused like one with a subclass: it is
                // never made, so nothing dispatches a call on this variable to it, and an
                // instance of a class below it would need that dispatch.
                let inherited = !listed
                    || !records
                        .subclass_shapes(checker, shape, |other| {
                            checked.view_facts.views[&view]
                                .implementations
                                .contains_key(&other)
                        })
                        .is_empty();
                // Why a read of a property is dispatched and the value is not projected: the
                // value may be an instance of a subclass, whose layout is not the class's, so each
                // layout the test holds for reads the property from its own field, as a union's
                // layouts do.
                let dispatched = if inherited && listed {
                    self.dispatched_read(checker, records, checked, node, view, shape, source)
                } else if listed
                    && records
                        .local_stored_views
                        .iter()
                        .any(|plan| plan.id == view)
                {
                    // Why every layout of a grouped view and not a projection: the narrowing may
                    // come from a condition the flow analysis does not follow (a boolean computed
                    // earlier), and a field all the arms have needs no arm.
                    let present = checker.get_non_nullable_type(declared);
                    self.grouped_shared_read(checker, records, checked, node, view, present, source)
                } else {
                    None
                };
                if let Some((name_start, arms)) = dispatched {
                    checked.view_facts.variant_reads.insert(
                        SourceOffset(name_start),
                        (variants::Read::Shared { arms }, false),
                    );
                } else if inherited {
                    checked.view_facts.view_downcasts_to_inherited.insert(site);
                } else {
                    checked.view_facts.view_downcasts.insert(site, shape);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn check_node(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        listings: &super::class_keys::KeyListings,
        checked: &mut CheckedSource,
        error: &mut Option<anyhow::Error>,
    ) {
        if node.kind() == Kind::Identifier {
            // Why the read and not each use: a use that takes the member's value is not the only one.
            // Why only where the context is one member's view: a read that accepts the union is
            // an ordinary union read, which needs no certificate.
            let wanted = checker
                .get_contextual_type_exported(node, ContextFlags::None)
                .map(|context| checker.get_non_nullable_type(context))
                .and_then(|context| records.view_types.get(&context).copied())
                .filter(|view| !self.unions.contains(view));
            if let Some(view) = wanted {
                self.project_receiver(checker, node, Some(view), records, source, checked);
            }
        }
        if let Some(member) = MemberSite::of(checker, node)
            && let Some(symbol) = member.symbol(checker)
            && let Some(decl) = symbol.declarations().first()
            && let Some((view, id)) =
                self.member_on(checker, decl, member.object, &member.name, records)
            && let Ok(start) = offset(member.name_node, source)
        {
            if !super::hierarchy::accessor_use_is_served(checker, symbol.declarations(), node) {
                error.get_or_insert_with(|| typeudon_hir::Unsupported::reject(
                    "view accessor operation is unsupported: differing getter/setter types require a read or a direct write".to_owned()
                ));
                return;
            }
            checked
                .view_facts
                .view_fields
                .insert(SourceOffset(start), (view, id));
            if let Some(ViewMember::Method { present, .. }) = checked
                .view_facts
                .views
                .get(&view)
                .and_then(|facts| facts.members.get(&id))
                && (presence::is_typeof_operand(node)
                    || present.is_some()
                        && crate::check::tested::only_presence_is_read(checker, node))
            {
                checked
                    .view_facts
                    .presence_reads
                    .insert(SourceOffset(start));
            }
            // A method is projected from its call, which also knows the arguments.
            if matches!(
                checked
                    .view_facts
                    .views
                    .get(&view)
                    .and_then(|facts| facts.members.get(&id)),
                Some(ViewMember::Field { .. })
            ) {
                self.project_receiver(checker, member.object, Some(view), records, source, checked);
                if let Some(site) = crate::site::Site::of_tsrs_expr(source, member.object) {
                    checked.view_facts.view_receivers.insert(site, view);
                }
            }
        }
        self.register_pattern(checker, node, records, source, checked);
        view_tests::check_node(checker, node, records, source, listings, checked);
        // `view instanceof Class`: whether the object the view was made from is of that class.
        if node.kind() == Kind::BinaryExpression
            && let Some((shapes, nullable)) =
                Self::instanceof_shapes(checker, node, records, checked)
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
        {
            let binary = node.as_binary_expression();
            if binary.left().kind() == Kind::PropertyAccessExpression
                && let Some(symbol) = super::called_body::declared_symbol(checker, binary.left())
                && let Some(declaration) = symbol.declarations().first().copied()
            {
                checked
                    .view_facts
                    .view_instanceof_properties
                    .insert(declaration);
            }
            checked
                .view_facts
                .view_instanceof
                .insert(site, (shapes, nullable));
        }
        self.check_narrowed_identifier(checker, node, records, source, checked);
        self.check_stored_boolean(checker, node, records, source, checked);
        self.check_instanceof_property(checker, node, records, source, checked);
        self.check_instanceof_element(checker, node, records, source, checked);
        self.check_shared_read(checker, node, records, source, checked);
        self.check_shared_write(checker, node, records, source, checked);
        self.check_union_call(checker, node, records, source, checked);
        self.check_view_conversion(checker, node, records, source, checked);
    }
    // A stable read can test a layout and then inspect its stored flag.
    // The projection still has to pass the ordinary control-flow check.
    fn check_stored_boolean(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        if node.kind() != Kind::PropertyAccessExpression
            || !records
                .local_stored_views
                .iter()
                .any(|plan| plan.kind == ScalarKind::Boolean)
        {
            return;
        }
        let member = node.as_property_access_expression();
        let receiver = member.expression();
        let Some(declared) = declared_types::declared_value(checker, receiver) else {
            return;
        };
        let Some(plan) = records.local_stored_views.iter().find(|plan| {
            plan.kind == ScalarKind::Boolean
                && declared == plan.present
                && records.view_types.get(&declared) == Some(&plan.id)
        }) else {
            return;
        };
        let name = member.name().text();
        let Ok(start) = offset(member.name(), source) else {
            return;
        };
        if !variants::is_plain_read_of(node, true) || !variants::stable_chain(checker, receiver) {
            return;
        }
        let Some((broad, singleton)) =
            variants::boolean_members(checker, plan.present.types(), &plan.tag)
        else {
            return;
        };
        let Some(arm) = plan.arms.get(broad) else {
            return;
        };
        let own = checker.type_at(receiver);
        let read = if name == plan.tag {
            variants::Read::StoredBoolean {
                shape: arm.shape,
                field: arm.field,
                singleton,
            }
        } else if own == broad && receiver.kind() == Kind::PropertyAccessExpression {
            let Some(field) = records.field(arm.shape, name) else {
                return;
            };
            variants::Read::Field {
                shape: arm.shape,
                field: field.identity,
            }
        } else {
            return;
        };
        checked
            .view_facts
            .variant_reads
            .insert(SourceOffset(start), (read, false));
    }

    /// A property read of a view type that `instanceof` gave a class type to.
    fn check_instanceof_property(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        // A property of a view type that `instanceof` gave a class type to: only a variable is
        // projected to the class, so a read of a property that a test names is refused.
        if node.kind() == Kind::PropertyAccessExpression
            && let Some(symbol) =
                super::called_body::declared_symbol(checker, node)
            && let declared = crate::check::element_types::symbol_type(checker, symbol)
            && matches!(
                records.view_type(checker.get_non_nullable_type(declared)),
                Some(ValueType {
                    payload: Some(PayloadKind::View(_)),
                    ..
                })
            )
            && let own = checker.type_at(node)
            && own != declared
            && records
                .class_shape(checker.get_non_nullable_type(own))
                .is_some()
            // Why the offset of the name: a chain `a.b.c` starts where `a.b` does.
            && let Ok(start) = offset(node.as_property_access_expression().name(), source)
            && let Some(declaration) = symbol.declarations().first().copied()
        {
            checked
                .view_facts
                .view_property_narrowed
                .insert(SourceOffset(start), declaration);
            // Why only a class the view lists and that has no subclass the view holds: the same
            // reason a variable is refused for one; the property is then read as the class's own
            // layout under the path certificate of the flow analysis.
            if let Some(ValueType {
                payload: Some(PayloadKind::View(view)),
                ..
            }) = records.view_type(checker.get_non_nullable_type(declared))
                && let Some(shape) = records.class_shape(checker.get_non_nullable_type(own))
                && let Some(true) = checked
                    .view_facts
                    .views
                    .get(&view)
                    .map(|view| view.implementations.contains_key(&shape))
                && records
                    .subclass_shapes(checker, shape, |other| {
                        checked.view_facts.views[&view]
                            .implementations
                            .contains_key(&other)
                    })
                    .is_empty()
            {
                checked
                    .view_facts
                    .view_property_downcasts
                    .insert(SourceOffset(start), shape);
                if Self::reads_class_member(checker, node, declared) {
                    checked
                        .view_facts
                        .view_class_receivers
                        .insert(SourceOffset(start));
                }
            }
        }
    }
    /// Whether `node` is read for a member its `declared` type lacks, the only use that needs
    /// the class's layout. Why not every read: elsewhere the view is the same object, and a
    /// projection would ask for a certificate that the use does not need.
    fn reads_class_member(checker: &mut Checker, node: P<Node>, declared: P<Type>) -> bool {
        let mut read = node;
        read = wrappers::outer(read, wrappers::TYPED);
        let Some(parent) = read.parent() else {
            return false;
        };
        if parent.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let member = parent.as_property_access_expression();
        let declared = checker.get_non_nullable_type(declared);
        member.expression() == read
            // A member every arm has is read through the view from a variable. A getter or an
            // element has no such read, so it is projected to the class as well.
            && (node.kind() != Kind::Identifier
                || checker
                    .get_property_of_type_exported(declared, member.name().text())
                    .is_none())
    }
    /// The declared element carried by the existing array representation.
    /// Only a checked, required homogeneous tuple slot can use the same
    /// projection as a generic array element. Its narrowed read type is
    /// deliberately not a source of element authority.
    fn instanceof_element_declared_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
        let access = node.as_element_access_expression();
        let receiver = checker.type_at(access.expression());
        let receiver = checker.get_non_nullable_type(receiver);
        if checker.is_array_type(receiver) {
            let arguments = crate::type_arguments(checker, receiver);
            let [element] = arguments else {
                return None;
            };
            return Some(*element);
        }
        if !arrays::is_fixed_tuple(receiver) {
            return None;
        }
        let key = access.argument_expression();
        if key.kind() != Kind::NumericLiteral {
            return None;
        }
        let ordinal = key.text().parse::<usize>().ok()?;
        let arguments = crate::type_arguments(checker, receiver);
        let declared = *arguments.get(ordinal)?;
        arguments
            .iter()
            .all(|argument| *argument == declared)
            .then_some(declared)
    }

    /// An element read of a view type that `instanceof` gave a class type to.
    fn check_instanceof_element(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        if node.kind() == Kind::ElementAccessExpression
            && let Some(element) = Self::instanceof_element_declared_type(checker, node)
            && let element = checker.get_non_nullable_type(element)
            && let Some(ValueType {
                payload: Some(PayloadKind::View(view)),
                ..
            }) = records.view_type(element)
            && let own = checker.type_at(node)
            && let own = checker.get_non_nullable_type(own)
            && own != element
            && let Some(shape) = records.class_shape(own)
            && let Some(facts) = checked.view_facts.views.get(&view)
            && facts.implementations.contains_key(&shape)
            // Why no subclass: the value may be an instance of it, whose layout is not the
            // class's.
            && records
                .subclass_shapes(checker, shape, |other| facts.implementations.contains_key(&other))
                .is_empty()
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            && Self::reads_class_member(checker, node, element)
        {
            checked
                .view_facts
                .view_element_downcasts
                .insert(site, shape);
        }
    }
    /// A read of a property that every layout of a union lists with one type.
    fn check_shared_read(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        // A property that every layout of a union of project classes and records lists with one
        // type. Why every layout of the view and not the arms the type names: the view holds a
        // class, the classes below it and the record, and the read asks the header which of them
        // the value is, as the arms of a discriminated union are asked.
        if node.kind() == Kind::PropertyAccessExpression
            && let member = node.as_property_access_expression()
            && let ty = checker.type_at(member.expression())
            && let ty = checker.get_non_nullable_type(ty)
            && ty.flags() == TypeFlags::Union
            && let Ok(start) = offset(member.name(), source)
            && !checked
                .view_facts
                .variant_reads
                .contains_key(&SourceOffset(start))
            && let present = checker.type_at(member.expression()) == ty
            && variants::is_plain_read_of(node, present)
            && let Some((view, arms)) =
                self.shared_read_layouts(checker, records, checked, node, ty)
        {
            variants::hold_receiver(checker, member.expression(), view, source, checked);
            checked.view_facts.variant_reads.insert(
                SourceOffset(start),
                (variants::Read::Shared { arms }, false),
            );
        }
    }
    /// Shared reads of a narrowed union still use the receiver's declared storage view when
    /// no view was registered for the flow type itself. The fallback dispatches across every
    /// layout of that storage; it does not treat the checker's narrowed arms as a run-time
    /// certificate about aliases or writes.
    fn shared_read_layouts(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        checked: &CheckedSource,
        node: P<Node>,
        ty: P<Type>,
    ) -> Option<(ViewId, Vec<(ShapeId, u32)>)> {
        let member = node.as_property_access_expression();
        let name = member.name().text();
        if records.object_union(ty) {
            let view = records.view_types.get(&ty).copied().or_else(|| {
                // A control-flow join can create another union object for the same snapshot.
                // Require every checked member of the published slot.
                records
                    .local_stored_views
                    .iter()
                    .find(|plan| {
                        plan.kind == ScalarKind::String
                            && plan.slot.is_some()
                            && variants::same_arms(ty.types(), plan.present.types())
                    })
                    .map(|plan| plan.id)
            });
            if let Some(view) = view {
                let arms = self
                    .shared_object_field(checker, records, checked, view, ty, name)
                    .or_else(|| {
                        Self::stored_literal_string_read(
                            checker, records, checked, view, node, name,
                        )
                    })?;
                return Some((view, arms));
            }
        }
        if !ty
            .types()
            .iter()
            .all(|arm| records.known_shape(*arm).is_some())
        {
            return None;
        }
        let declared = declared_types::declared_value(checker, member.expression())?;
        let declared = checker.get_non_nullable_type(declared);
        let view = records.view_types.get(&declared).copied()?;
        if !records.object_union(declared)
            || !ty.types().iter().all(|arm| declared.types().contains(arm))
        {
            return None;
        }
        let actual = Self::object_view_shapes(checked, view)?;
        if let Some(arms) =
            self.required_shared_record_field(checker, records, &actual, declared, name)
        {
            return Some((view, arms));
        }
        // The selected checked arms are still held in the declared view. Every actual
        // downcast emitted for this read needs the ordinary HIR shape certificate, including
        // the last arm after the generated tests of the others. The type alone cannot prove
        // that the excluded layouts are absent.
        if !variants::is_plain_read(node, member.expression(), true) {
            return None;
        }
        let mut remaining = ty
            .types()
            .iter()
            .map(|arm| records.known_shape(*arm))
            .collect::<Option<Vec<_>>>()?;
        remaining.sort_unstable();
        remaining.dedup();
        if remaining.len() >= actual.len()
            || !remaining
                .iter()
                .all(|shape| actual.binary_search(shape).is_ok())
        {
            return None;
        }
        let arms = self.required_shared_record_field(checker, records, &remaining, ty, name)?;
        Some((view, arms))
    }

    fn required_shared_record_field(
        &self,
        checker: &mut Checker,
        records: &records::Records,
        shapes: &[ShapeId],
        union: P<Type>,
        name: &str,
    ) -> Option<Vec<(ShapeId, u32)>> {
        let arms = self.shared_shapes_field(checker, records, shapes, Some(union), name)?;
        // A missing or optional slot cannot be read on the basis of the narrowed type alone.
        // Require identical required field carriers on every selected actual record layout.
        let mut first = None;
        for (shape, identity) in &arms {
            let field = records
                .shapes
                .get(shape)?
                .fields
                .iter()
                .find(|field| field.identity == *identity)?;
            if field.may_be_absent()
                || field.ty.undefined
                || *first.get_or_insert(field.ty) != field.ty
            {
                return None;
            }
        }
        Some(arms)
    }
    /// A write of a property that every layout of a union lists with one type.
    fn check_shared_write(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        // A write of a property every layout of the union lists with one type: the receiver is
        // asked which layout it holds and that layout's field is written.
        if node.kind() == Kind::PropertyAccessExpression
            && let member = node.as_property_access_expression()
            && let ty = checker.type_at(member.expression())
            && let ty = checker.get_non_nullable_type(ty)
            && records.object_union(ty)
            && let Some(view) = records.view_types.get(&ty).copied()
            && let Ok(start) = offset(member.name(), source)
            && !checked
                .view_facts
                .variant_reads
                .contains_key(&SourceOffset(start))
            && variants::is_plain_write(
                node,
                member.expression(),
                checker.type_at(member.expression()) == ty,
            )
            && let Some(arms) =
                self.shared_object_field(checker, records, checked, view, ty, member.name().text())
        {
            checked
                .view_facts
                .shared_writes
                .insert(SourceOffset(start), arms);
        }
    }
    /// A call through the view of a union.
    fn check_union_call(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        let union_call = if node.kind() == Kind::CallExpression {
            self.union_call_target(checker, node, records, checked)
        } else {
            None
        };
        if let Some((view, id, arity)) = union_call {
            let target = (view, id);
            if let Ok(start) = offset(node, source)
                && let Some(end) = node.global_end()
            {
                let site = InstanceSpan::authored(start, end);
                checked.view_facts.view_calls.insert(site, target);
                checked.view_facts.narrowed_union_arity.insert(site, arity);
            }
        } else if node.kind() == Kind::CallExpression {
            let signature = checker.get_resolved_signature_exported(node);
            let receiver = call_receiver(checker, node);
            let member_of = |checker: &mut Checker, decl: &P<Node>| match &receiver {
                Some((object, _, name)) => self.member_on(checker, decl, *object, name, records),
                None => self.members.get(decl).copied(),
            };
            // Why the property's own declaration first: a call of `o.f(x)` where `f: F` resolves to
            // the signature of the function type, which names no member of the interface.
            let property_member = node
                .expression()
                .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                .and_then(|callee| super::called_body::declared_symbol(checker, callee))
                .and_then(|symbol| symbol.declarations().first().copied())
                .filter(|decl| match super::method_fields::member_kind(*decl) {
                    // A call of a method field resolves to its arrow, which names no member.
                    Kind::MethodDeclaration => {
                        super::method_fields::callable(*decl) != *decl
                            && member_of(checker, decl).is_some()
                    }
                    Kind::PropertySignature => member_of(checker, decl).is_some(),
                    // Why only a field that holds a view: a function stored as a tag is a number,
                    // and the call of it is a dispatch that the view does not carry.
                    Kind::PropertyDeclaration => {
                        member_of(checker, decl).is_some_and(|(view, id)| {
                            matches!(
                                checked
                                    .view_facts
                                    .views
                                    .get(&view)
                                    .and_then(|facts| facts.members.get(&id)),
                                Some(ViewMember::Field {
                                    ty: ValueType {
                                        payload: Some(PayloadKind::View(_)),
                                        ..
                                    },
                                    ..
                                })
                            )
                        })
                    }
                    _ => false,
                });
            if let Some(decl) = property_member.or_else(|| signature.declaration())
                && let Some(target) = member_of(checker, &decl)
                && let Ok(start) = offset(node, source)
                && let Some(end) = node.global_end()
            {
                // Dispatch through a value would read the member without its receiver.
                // A detached method can resolve to the same signature, so only the
                // selected member at this call owns the invocation.
                if decl.kind() == Kind::PropertySignature
                    || decl.kind() == Kind::MethodSignature
                        && node
                            .expression()
                            .and_then(|callee| MemberSite::of(checker, callee))
                            .and_then(|member| member.symbol(checker))
                            .is_some_and(|symbol| symbol.declarations().contains(&decl))
                {
                    let call = SourceSpan { start, end };
                    let call_site = InstanceSpan::authored(start, end);
                    checked.function_tags.calls.remove(&call);
                    checked.function_tags.closure_calls.remove(&call_site);
                    checked
                        .function_tags
                        .closure_optional_receivers
                        .remove(&call_site);
                }
                checked
                    .view_facts
                    .view_calls
                    .insert(InstanceSpan::authored(start, end), target);
                if let Some((object, _, _)) = call_receiver(checker, node) {
                    self.project_receiver(
                        checker,
                        object,
                        Some(target.0),
                        records,
                        source,
                        checked,
                    );
                }
            }
        }
    }
    /// The conversions of a value to a view type.
    fn check_view_conversion(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) {
        // Every fact below needs a view type, and asking the checker for the type and contextual
        // type of every expression costs more than linearly on a long operator chain.
        if !records.view_types.is_empty() && tsrs_ast::is_expression_node(node) {
            // A spread reads the fresh allocation directly. Only its copy reaches
            // the contextual view, which may have no entry for the source layout.
            if records
                .fresh_spreads
                .contains_key(&wrappers::skip_outer_expressions(node, wrappers::TYPED))
            {
                return;
            }
            // A `this` that still has the class's own layout is no view yet, whatever its type.
            let layout = super::types::this_in_layout(checker, node, false);
            let own = layout.unwrap_or_else(|| checker.type_at(node));
            let own = records.literal_arm(checker, node).unwrap_or(own);
            // An arm of a conditional that nothing gives a type is held as the conditional's own
            // type: two arms of different views are one value only as their union's view.
            // A choice that keeps the layout converts neither of its arms.
            let conditional = node
                .parent()
                .filter(|parent| {
                    parent.kind() == Kind::ConditionalExpression
                        && parent.as_conditional_expression().condition() != node
                })
                .filter(|parent| super::types::this_in_layout(checker, *parent, false).is_none())
                .map(|parent| checker.type_at(parent));
            // The text of each class is written where `JSON.stringify` is called, so what it
            // writes is read in the class's own layout.
            let leaves = layout.is_some()
                && super::types::leaves_layout(checker, node, false)
                && !matches!(super::value_flow::sink(node), super::value_flow::Sink::Argument(call)
                    if call.kind() == Kind::CallExpression
                        && super::method_fields::serializes(checker, &self.stringify, call, node));
            // A type around the node that is no view (`satisfies unknown`) does not hold it.
            // Where a function goes is one decision, which `satisfies` around it does not make.
            let expected = if super::function_tags::is_function_value_type(checker, own) {
                super::held_as::function_holder(checker, node).map(|holder| holder.ty)
            } else {
                checker.get_contextual_type_exported(node, ContextFlags::None)
            };
            let target = expected
                .filter(|context| {
                    let context = checker.get_non_nullable_type(*context);
                    matches!(
                        records.view_type(context),
                        Some(ValueType {
                            payload: Some(PayloadKind::View(_)),
                            ..
                        })
                    )
                })
                .or(conditional)
                .unwrap_or_else(|| {
                    // Where nothing types the place, `this` that goes on is held as the
                    // declaring class.
                    if leaves {
                        super::types::without_polymorphic_this(checker, own)
                    } else {
                        own
                    }
                });
            let target = checker.get_non_nullable_type(target);
            if let Some(ValueType {
                payload: Some(PayloadKind::View(view)),
                ..
            }) = records.view_type(target)
                // Why a `new` is converted whatever its type: the class type of a built base is
                // also its view type, but the object `new` makes is a shape the view lists.
                && (node.kind() == Kind::NewExpression
                    || records.view_type(checker.get_non_nullable_type(own))
                        != Some(ValueType::view(view)))
                // Why not a primitive: it is no object. It meets a view only as the context of an
                // operand whose value is not held as that view (`callback ?? 0`).
                && !checker.get_non_nullable_type(own).flags().intersects(
                    TypeFlags::NumberLike
                        | TypeFlags::StringLike
                        | TypeFlags::BooleanLike
                        | TypeFlags::BigIntLike,
                )
                // A class that does not implement the interface, though its members fit, is not
                // one of the shapes the view dispatches to.
                && {
                    let present = checker.get_non_nullable_type(own);
                    let members = if present.flags() == TypeFlags::Union {
                        present.types().to_vec()
                    } else {
                        vec![present]
                    };
                    members.iter().all(|member| {
                        // A value of a class or a record is one of the shapes the view
                        // dispatches to only if the catalog lists it.
                        // A value of another view is converted to this one by its own table.
                        records.interface_view(*member).is_some()
                            || records.known_shape(*member).is_none_or(|shape| {
                            {
                                checked
                                    .view_facts
                                    .views
                                    .get(&view)
                                    .is_some_and(|view| view.implementations.contains_key(&shape))
                            }
                        })
                    })
                }
                && let (Ok(start), Some(end)) = (offset(node, source), node.global_end())
            {
                checked
                    .view_facts
                    .view_coercions
                    .insert(SourceSpan { start, end }, view);
            }
            if matches!(
                node.kind(),
                Kind::AsExpression | Kind::TypeAssertionExpression
            ) && let Some(ValueType {
                payload: Some(PayloadKind::View(view)),
                ..
            }) = records.view_type(checker.get_non_nullable_type(own))
                && let Some(inner) = node.expression()
                && {
                    let inner_ty = checker.type_at(inner);
                    records.view_type(checker.get_non_nullable_type(inner_ty))
                        != Some(ValueType::view(view))
                }
                && let (Ok(start), Some(end)) = (offset(inner, source), inner.global_end())
            {
                checked
                    .view_facts
                    .view_coercions
                    .insert(SourceSpan { start, end }, view);
            }
        }
    }
}

/// The receiver of a call `x.m()` or `x["m"]()` (any other key is not a member name), the variable
/// inside the `!`, `satisfies` and parentheses that change its type only, and the member's name.
impl Views {
    /// The view member that `name`, declared by `declaration`, is on `receiver`. A value dispatches
    /// through the view of its own type, which has a helper for each member the type inherits,
    /// whether or not the type that declares the member has a view. Elsewhere (a union of views)
    /// the declaring view answers. Why not for a method of a class there: on a value of the class
    /// itself it is an ordinary member.
    fn member_on(
        &self,
        checker: &mut Checker,
        declaration: &P<Node>,
        receiver: P<Node>,
        name: &str,
        records: &records::Records,
    ) -> Option<(ViewId, ViewMemberId)> {
        let ty = checker.type_at(receiver);
        let ty = checker.get_non_nullable_type(ty);
        let view = records.view_types.get(&ty).copied();
        if let Some(view) = view.filter(|view| !self.unions.contains(view))
            && let Some(&id) = self.by_name.get(&(view, name.to_string()))
            && checker
                .get_property_of_type_exported(ty, name)
                .is_some_and(|member| member.declarations().contains(declaration))
        {
            return Some((view, id));
        }
        let declared = *self.members.get(declaration)?;
        let owner = inheritance::member_declaring_owner(*declaration)?;
        (owner.kind() != Kind::ClassDeclaration || view.is_some()).then_some(declared)
    }
    /// Records that the text conversion of `operand` calls `declaration` (its `toString`) through
    /// the view of the operand's type, when the type is one; whether the member is one the view
    /// has decides, as for the call `operand.toString()`.
    pub fn check_text_call(
        &self,
        checker: &mut Checker,
        declaration: &P<Node>,
        operand: P<Node>,
        records: &records::Records,
        source: &str,
        checked: &mut CheckedSource,
    ) -> bool {
        let Some(target) = self.member_on(checker, declaration, operand, "toString", records)
        else {
            return false;
        };
        let (Ok(start), Some(end)) = (offset(operand, source), operand.global_end()) else {
            return false;
        };
        checked
            .view_facts
            .text_view_calls
            .insert(InstanceSpan::authored(start, end), target);
        true
    }
}
/// A property access or an element access whose key is a compile-time constant name: the
/// receiver, the node whose span names the member in the final access, the member name and
/// whether it was written as a property access.
struct MemberSite {
    object: P<Node>,
    name_node: P<Node>,
    name: String,
    property: bool,
}

impl MemberSite {
    fn of(checker: &mut Checker, node: P<Node>) -> Option<Self> {
        match node.kind() {
            Kind::PropertyAccessExpression => {
                let member = node.as_property_access_expression();
                Some(Self {
                    object: member.expression(),
                    name_node: member.name(),
                    name: member.name().text().to_string(),
                    property: true,
                })
            }
            Kind::ElementAccessExpression => {
                let member = node.as_element_access_expression();
                let argument = member.argument_expression();
                let name = super::literal_keys::constant_member_name(checker, argument)?;
                Some(Self {
                    object: member.expression(),
                    name_node: argument,
                    name,
                    property: false,
                })
            }
            _ => None,
        }
    }

    fn symbol(&self, checker: &mut Checker) -> Option<P<tsrs_ast::Symbol>> {
        if self.property {
            checker.symbol_at(self.name_node)
        } else {
            let ty = checker.type_at(self.object);
            let ty = checker.get_non_nullable_type(ty);
            checker.get_property_of_type_exported(ty, &self.name)
        }
    }
}

fn call_receiver(checker: &mut Checker, node: P<Node>) -> Option<(P<Node>, P<Node>, String)> {
    let callee = node.expression()?;
    let (object, name) = match callee.kind() {
        Kind::PropertyAccessExpression => {
            let member = callee.as_property_access_expression();
            (member.expression(), member.name().text().to_string())
        }
        Kind::ElementAccessExpression => {
            let element = callee.as_element_access_expression();
            let name =
                super::literal_keys::constant_member_name(checker, element.argument_expression())?;
            (element.expression(), name)
        }
        _ => return None,
    };
    Some((
        object,
        wrappers::skip_outer_expressions(object, wrappers::TYPED),
        name,
    ))
}

/// Names a view for each union of two or more views that the program writes or that a conditional
/// gives (`flag ? a : b`), before any member signature is read: a signature may return the union. Its members are filled in later by
/// `fill_union_views`. A value of the union is an object of one of the views, so the union's view
/// carries the members that all of them share.
/// The views of the unions of objects with the layouts each may hold.
/// The views of unions of views with the views each lists.
type UnionViews = Vec<(ViewId, Vec<ViewId>)>;
type ObjectUnions = Vec<(ViewId, Vec<ShapeId>, Vec<ViewId>)>;

fn register_refused_record_fields(
    checker: &mut Checker,
    records: &mut records::Records,
    plain: impl IntoIterator<Item = P<Type>>,
    interface_views: &HashMap<P<Type>, ViewId>,
    array_targets: arrays::Targets,
) {
    // Records are interned before views exist, so a view-typed field would be laid out as a
    // plain record shape that no view value fits, or not at all, and fail far from the field.
    // The declaration alone is accepted: only a value of such a record needs the layout.
    for ty in plain {
        for property in checker.get_properties_of_type_exported(ty) {
            let member_ty = crate::check::element_types::symbol_type(checker, *property);
            let element = arrays::element_leaf(checker, member_ty, array_targets)
                .map_or(member_ty, |(leaf, _)| leaf);
            // A field of one interface view, nullable or not, is laid out with that view.
            let held = checker.get_non_nullable_type(member_ty);
            if interface_views.contains_key(&held)
                // A function beside a primitive is laid out as the `unknown` box that holds it.
                || (member_ty.flags() == TypeFlags::Union
                    && super::types::function_or_primitive(checker, member_ty).is_some())
            {
                continue;
            }
            // An array of a class that others extend is laid out with that class's view.
            if element != member_ty && records.holds_class(element) {
                continue;
            }
            let carries_view = [member_ty, element].into_iter().any(|ty| {
                (records.view_types.contains_key(&ty) && !records.record_union(ty))
                    || (ty.flags() == TypeFlags::Union
                        && ty
                            .types()
                            .iter()
                            .any(|t| records.view_types.contains_key(t)))
            });
            if carries_view
                && !records.holds_closed_local_view(ty, *property)
                && !records.holds_grouped_array_view(checker, ty, *property, member_ty)
            {
                records.view_carriers.insert(ty, *property);
                break;
            }
        }
    }
}

fn register_union_views(
    checker: &mut Checker,
    nodes: &[P<Node>],
    records: &mut records::Records,
    next: &mut u32,
    decisions: &mut layout_decisions::LayoutDecisions,
) -> Result<(UnionViews, ObjectUnions, HashMap<ViewId, ViewId>)> {
    let mut unions = Vec::new();
    let mut objects = Vec::new();
    let mut named_unions = HashSet::default();
    // A written union and the type of a conditional are named here. Why no other expression: asking
    // the checker for the type of every expression costs more than linearly on a long operator
    // chain, and a conditional is the expression whose arms are joined into one value.
    // A conditional that something gives a view (`const c: C = flag ? a : b`) has its arms held as
    // that view, and its own union, which may share no member, is never needed. A type around it
    // that is no view (`satisfies unknown`) holds nothing, so the conditional keeps its own.
    for node in nodes {
        let named = match node.kind() {
            Kind::UnionType => true,
            // Why a call through a union: its result is the union of the members' results, which
            // nothing in the source writes.
            Kind::CallExpression => {
                let callee = checker.type_at(node.as_call_expression().expression());
                checker.get_non_nullable_type(callee).flags() == TypeFlags::Union
            }
            Kind::ConditionalExpression => checker
                .get_contextual_type_exported(*node, ContextFlags::None)
                .is_none_or(|context| {
                    let context = checker.get_non_nullable_type(context);
                    !matches!(
                        records.view_type(context),
                        Some(ValueType {
                            payload: Some(PayloadKind::View(_)),
                            ..
                        })
                    )
                }),
            _ => false,
        };
        if !named {
            continue;
        }
        let ty = checker.type_at(*node);
        if ty.flags() != TypeFlags::Union || records.view_types.contains_key(&ty) {
            continue;
        }
        if named_unions.insert(ty) {
            decisions.keep(*node);
        }
        let mut views: Vec<ViewId> = Vec::new();
        let mut every_member_is_a_view = true;
        for member in ty.types().iter() {
            if nullability::is_nullish(*member) {
                continue;
            }
            match records.view_types.get(member).copied() {
                Some(view) if !views.contains(&view) => views.push(view),
                Some(_) => {}
                None => every_member_is_a_view = false,
            }
        }
        if !every_member_is_a_view || views.len() < 2 {
            if let Some((shapes, members)) = object_union_shapes(records, ty) {
                let present = checker.get_non_nullable_type(ty);
                let reserved = records
                    .local_stored_views
                    .iter()
                    .find(|plan| variants::same_arms(plan.present.types(), present.types()));
                if let Some(plan) = reserved {
                    typeudon_hir::ensure_supported!(
                        members.is_empty()
                            && records::StoredArms::bind(
                                records, present, &shapes, &plan.tag, plan.kind
                            )
                            .is_some_and(|arms| plan.arms.matches(&arms)),
                        "a local stored record view does not match its declared fields"
                    );
                    typeudon_hir::ensure_supported!(
                        [ty, present, plan.present].into_iter().all(|alias| {
                            records
                                .view_types
                                .get(&alias)
                                .is_none_or(|existing| *existing == plan.id)
                        }),
                        "a local stored record view belongs to another view owner"
                    );
                    for alias in [ty, present, plan.present] {
                        records.view_types.insert(alias, plan.id);
                    }
                    if !objects.iter().any(|(id, _, _)| *id == plan.id) {
                        records
                            .union_members
                            .push((plan.present.types().iter().copied().collect(), plan.id));
                        objects.push((plan.id, plan.arms.shapes().collect(), Vec::new()));
                    }
                    continue;
                }
                if let Some(existing) = records.view_types.get(&present).copied() {
                    records.view_types.insert(ty, existing);
                    continue;
                }
                let key = records::UnionKey::Objects(sorted(&shapes), sorted(&members));
                let id = union_identity(records, key, next)?;
                records.view_types.insert(ty, id);
                records
                    .union_members
                    .push((present.types().iter().copied().collect(), id));
                if present != ty && present.flags() == TypeFlags::Union {
                    records.view_types.insert(present, id);
                }
                objects.push((id, shapes, members));
            }
            continue;
        }
        // A narrowed value of `A | B | null` has the type `A | B`, which the same view answers for. When
        // that union was registered already, this type takes its view: two views for one value layout
        // would not match a narrowed value against its declared type.
        let present = checker.get_non_nullable_type(ty);
        if let Some(existing) = records.view_types.get(&present).copied() {
            records.view_types.insert(ty, existing);
            continue;
        }
        let id = union_identity(records, records::UnionKey::Views(sorted(&views)), next)?;
        records.view_types.insert(ty, id);
        records
            .union_members
            .push((present.types().iter().copied().collect(), id));
        if present != ty && present.flags() == TypeFlags::Union {
            records.view_types.insert(present, id);
        }
        unions.push((id, views));
    }
    // A provisional carrier does not become usable unless the same ordinary object-view
    // registration closes the exactly reserved identity with its authenticated layouts.
    for plan in &records.local_stored_views {
        typeudon_hir::ensure_supported!(
            records.view_types.get(&plan.present) == Some(&plan.id)
                && objects.iter().any(|(id, shapes, members)| {
                    *id == plan.id
                        && plan.arms.shapes().eq(shapes.iter().copied())
                        && members.is_empty()
                }),
            "a local stored record view was not finalized"
        );
    }
    // The view of what a call through each union of views gives, where it is one view.
    let mut call_results = HashMap::default();
    for node in nodes {
        if node.kind() != Kind::CallExpression {
            continue;
        }
        let callee = checker.type_at(node.as_call_expression().expression());
        let callee = checker.get_non_nullable_type(callee);
        if callee.flags() != TypeFlags::Union {
            continue;
        }
        let Some(union) = records.view_types.get(&callee).copied() else {
            continue;
        };
        let given = checker.type_at(*node);
        let given = checker.get_non_nullable_type(given);
        if let Some(view) = records.view_types.get(&given).copied()
            && call_results.insert(union, view).is_none()
        {
            decisions.keep(*node);
        }
    }
    Ok((unions, objects, call_results))
}

/// The layouts of a union of two or more project classes, records and interface views, with
/// nothing else but `null` and `undefined` beside them, and the interface views it names.
// Why the layouts must differ: two members of one layout are one object type to the compiler, which
// has no union to make of it. Records may be members: a record arm is held under the view as a
// handle whose header names its layout, as a class is.
pub(super) fn object_union_shapes(
    records: &records::Records,
    ty: P<Type>,
) -> Option<(Vec<ShapeId>, Vec<ViewId>)> {
    let mut shapes = Vec::new();
    let mut views = Vec::new();
    for member in ty.types().iter() {
        if nullability::is_nullish(*member) {
            continue;
        }
        // Why the view first: an interface of properties alone is laid out as a record as well,
        // and the view is what holds the classes that implement it.
        if let Some(view) = records.interface_view(*member) {
            if views.contains(&view) {
                return None;
            }
            views.push(view);
        } else {
            // Why a tuple is no arm: the arms of a conditional over tuples of different lengths are
            // given one layout by the width retry, which a view would pre-empt.
            if arrays::is_tuple(*member) {
                return None;
            }
            let shape = records.known_shape(*member)?;
            if shapes.contains(&shape) {
                return None;
            }
            shapes.push(shape);
        }
    }
    (!shapes.is_empty() && shapes.len() + views.len() >= 2).then_some((shapes, views))
}

/// Gives each union of objects its view: no members, and the layouts it may hold.
// Why the classes below a member are listed: a value of a class's type may hold an instance of a
// class that extends it, which TypeScript accepts where the union is expected.
fn fill_object_views(
    checker: &mut Checker,
    unions: ObjectUnions,
    records: &records::Records,
    checked: &mut CheckedSource,
) {
    for (id, shapes, members) in unions {
        let mut held = shapes.clone();
        for member in members {
            for shape in checked.view_facts.views[&member].implementations.keys() {
                if !held.contains(shape) {
                    held.push(*shape);
                }
            }
        }
        for shape in shapes {
            for below in records.subclass_shapes(checker, shape, |_| true) {
                if !held.contains(&below) {
                    held.push(below);
                }
            }
        }
        checked.view_facts.views.insert(
            id,
            View {
                members: HashMap::default(),
                implementations: held
                    .into_iter()
                    .map(|shape| (shape, HashMap::default()))
                    .collect(),
            },
        );
    }
}

/// Gives each registered union its members. A union with no method in common has a view without
/// members: a value that can only be held and narrowed, which is all TypeScript lets the source do
/// with it.
fn fill_union_views(
    unions: Vec<(ViewId, Vec<ViewId>)>,
    call_results: &HashMap<ViewId, ViewId>,
    checked: &mut CheckedSource,
    result: &mut Views,
    known: &mut HashMap<(ViewId, String), ViewMemberId>,
    next: &mut u32,
) -> Result<()> {
    for (id, views) in unions {
        let Some((combined, names, shared)) = combine_views(
            &views,
            call_results.get(&id).copied(),
            checked,
            result,
            |name, next| {
                let key = (id, name.to_owned());
                if crate::site::active_instance_number().is_some()
                    && let Some(&member) = known.get(&key)
                {
                    return Ok(member);
                }
                let member = ViewMemberId(take_identity(next)?);
                known.entry(key).or_insert(member);
                Ok(member)
            },
            next,
        )?
        else {
            typeudon_hir::bail_unsupported!(
                "a class implements several members of a union of views with different methods for one name"
            );
        };
        for (name, member) in names {
            result.by_name.insert((id, name), member);
        }
        result.unions.insert(id);
        checked.view_facts.views.insert(id, combined);
        checked
            .view_facts
            .union_views
            .insert(id, UnionParts { views, shared });
    }
    Ok(())
}

/// The calls of a value whose type is a union of function views, by the union's call member.
fn record_union_calls(
    checker: &mut Checker,
    nodes: &[P<Node>],
    records: &records::Records,
    result: &Views,
    checked: &mut CheckedSource,
    source: &str,
) -> Result<()> {
    if result.unions.is_empty() {
        return Ok(());
    }
    for node in nodes {
        if node.kind() != Kind::CallExpression {
            continue;
        }
        let call = node.as_call_expression();
        if call
            .arguments()
            .nodes()
            .iter()
            .any(|argument| argument.kind() == Kind::SpreadElement)
        {
            continue;
        }
        let declared = checker.type_at(call.expression());
        let callee = checker.get_non_nullable_type(declared);
        if callee.flags() != TypeFlags::Union {
            // A union that TypeScript narrowed to one function type is stored as the union.
            if let Some(narrowed) = records.view_types.get(&callee).copied()
                && checked.view_facts.function_members.contains_key(&narrowed)
            {
                result.project_receiver(
                    checker,
                    call.expression(),
                    Some(narrowed),
                    records,
                    source,
                    checked,
                );
            }
            continue;
        }
        let Some(view) = records.view_types.get(&callee).copied().or_else(|| {
            // A flow type that narrows the declared union to some of its members is a union
            // type of its own, which no annotation wrote. The declared union's view answers
            // the call: its shared method takes the longest member's arguments and every
            // member's objects implement it.
            let present: Vec<P<Type>> = callee
                .types()
                .iter()
                .copied()
                .filter(|member| !nullability::is_nullish(*member))
                .collect();
            if present.len() < 2
                || present
                    .iter()
                    .any(|member| !records.view_types.contains_key(member))
            {
                return None;
            }
            let wanted: Vec<ViewId> = present
                .iter()
                .map(|member| *records.view_types.get(member).expect("checked above"))
                .collect();
            // The tightest declared union that has every member: the fewest views beyond
            // them, then the lowest id, so the choice does not depend on the map's order.
            checked
                .view_facts
                .union_views
                .iter()
                .filter(|(_, parts)| wanted.iter().all(|view| parts.views.contains(view)))
                .min_by_key(|(union, parts)| (parts.views.len(), *union))
                .map(|(union, _)| *union)
        }) else {
            continue;
        };
        let Some(member) = result.by_name.get(&(view, "__Fn".to_owned())).copied() else {
            continue;
        };
        if !result.unions.contains(&view) {
            continue;
        }
        let Some(ViewMember::Method { parameters, .. }) = checked
            .view_facts
            .views
            .get(&view)
            .and_then(|facts| facts.members.get(&member))
        else {
            continue;
        };
        if call.arguments().nodes().len() > parameters.len() {
            continue;
        }
        if let Ok(start) = offset(*node, source)
            && let Some(end) = node.global_end()
        {
            checked.view_facts.union_calls.insert(
                SourceSpan { start, end },
                UnionCall {
                    view,
                    member,
                    optional_receiver: node.question_dot_token().is_some().then(|| {
                        crate::hir::ValueType {
                            undefined: nullability::may_be_undefined(declared),
                            null: nullability::may_be_null(declared),
                            ..crate::hir::ValueType::view(view)
                        }
                    }),
                },
            );
        }
    }
    Ok(())
}

/// The identity of the view of the union `key`: in a copy, the one the registration of the whole
/// text gave it, so that the copy and the text it is called from name one view.
fn union_identity(
    records: &mut records::Records,
    key: records::UnionKey,
    next: &mut u32,
) -> Result<ViewId> {
    // Why only a copy takes a known one: within the whole text the types tell the views apart
    // (`view_types`), and one key may stand under two of them.
    if crate::site::active_instance_number().is_some()
        && let Some(&id) = records.union_identities.views.get(&key)
    {
        return Ok(id);
    }
    let id = ViewId(take_identity(next)?);
    records.union_identities.views.entry(key).or_insert(id);
    Ok(id)
}

fn sorted<T: Copy + Ord>(values: &[T]) -> Vec<T> {
    let mut values = values.to_vec();
    values.sort_unstable();
    values
}

fn take_identity(next: &mut u32) -> Result<u32> {
    let id = *next;
    *next = next
        .checked_add(1)
        .ok_or_else(|| anyhow::anyhow!("view helper identity overflow"))?;
    Ok(id)
}

/// The common part of two parameter types: the narrower where they share a carrier and one
/// accepts the other, which is what a call through a union of function types takes there.
/// `None` where they are unrelated, so the method is left out of the union's view.
fn meet_parameter(
    left: crate::hir::ValueType,
    right: crate::hir::ValueType,
) -> Option<crate::hir::ValueType> {
    use crate::hir::PayloadKind;
    if left == right {
        return Some(left);
    }
    if left.payload == Some(PayloadKind::Unknown) {
        return Some(right);
    }
    if right.payload == Some(PayloadKind::Unknown) {
        return Some(left);
    }
    if left.payload == right.payload && left.payload.is_some() {
        // One carrier, differing only in the absences each admits: the narrower by presence.
        if right.accepts(left) {
            return Some(left);
        }
        if left.accepts(right) {
            return Some(right);
        }
        return None;
    }
    match (left.payload, right.payload) {
        (Some(PayloadKind::Mixed(left_kinds)), Some(PayloadKind::Mixed(right_kinds))) => {
            if left_kinds.is_subset_of(right_kinds) {
                Some(left)
            } else if right_kinds.is_subset_of(left_kinds) {
                Some(right)
            } else {
                None
            }
        }
        _ if left.widens_from(right) => Some(right),
        _ if right.widens_from(left) => Some(left),
        _ => None,
    }
}

/// The parameter types and the result of a method that answers for every given signature: each
/// position is the common part of the members' types, as a call through a union takes the
/// intersection there, and the result is the join of theirs. `None` when a part or a join has
/// no layout.
fn join_signature(
    signatures: &[(Vec<crate::hir::ValueType>, crate::hir::ReturnKind, bool)],
    call_result: Option<ViewId>,
) -> Option<(Vec<crate::hir::ValueType>, crate::hir::ReturnKind)> {
    let arity = signatures
        .iter()
        .map(|(parameters, _, _)| parameters.len())
        .max()
        .unwrap_or(0);
    let mut parameters = Vec::new();
    for position in 0..arity {
        let mut common: Option<crate::hir::ValueType> = None;
        for (member_parameters, _, _) in signatures {
            let Some(ty) = member_parameters.get(position).copied() else {
                continue;
            };
            common = Some(match common {
                None => ty,
                Some(so_far) => meet_parameter(so_far, ty)?,
            });
        }
        parameters.push(common?);
    }
    let mut returned: Option<crate::hir::ReturnKind> = None;
    for (_, member_result, _) in signatures {
        returned = Some(match (returned, *member_result) {
            (None, value) => value,
            (Some(crate::hir::ReturnKind::Void), crate::hir::ReturnKind::Void) => {
                crate::hir::ReturnKind::Void
            }
            (Some(crate::hir::ReturnKind::Value(so_far)), crate::hir::ReturnKind::Value(value)) => {
                crate::hir::ReturnKind::Value(match so_far.join(value) {
                    Ok(joined) => joined,
                    Err(_) => join_views(so_far, value, call_result)?,
                })
            }
            _ => return None,
        });
    }
    Some((parameters, returned?))
}

/// The type of a value that is one of two views: the view the call's result has, where the checker
/// gave the call one.
fn join_views(
    left: crate::hir::ValueType,
    right: crate::hir::ValueType,
    call_result: Option<ViewId>,
) -> Option<crate::hir::ValueType> {
    let (Some(PayloadKind::View(_)), Some(PayloadKind::View(_))) = (left.payload, right.payload)
    else {
        return None;
    };
    Some(crate::hir::ValueType {
        null: left.null || right.null,
        undefined: left.undefined || right.undefined,
        ..crate::hir::ValueType::view(call_result?)
    })
}

/// The view of a union and the names of its members, as `combine_views` returns them.
type CombinedView = (
    View,
    Vec<(String, ViewMemberId)>,
    Vec<(ViewMemberId, Vec<ViewMemberId>)>,
);

/// The view of a union of the given views, or `None` when they do not combine: a class that
/// implements more than one of the views with different targets for a shared method. A method that
/// is not a method in each view, has a rest parameter, or whose parameter or result types have no
/// join is left out of the view, not a reason to refuse it.
fn combine_views(
    views: &[ViewId],
    call_result: Option<ViewId>,
    checked: &CheckedSource,
    result: &Views,
    mut member_identity: impl FnMut(&str, &mut u32) -> Result<ViewMemberId>,
    next: &mut u32,
) -> Result<Option<CombinedView>> {
    let mut names: Vec<(String, ViewMemberId)> = result
        .by_name
        .iter()
        .filter(|((view, _), _)| *view == views[0])
        .map(|((_, name), id)| (name.clone(), *id))
        .collect();
    names.sort();
    let mut members = HashMap::default();
    let mut combined_names: Vec<(ViewMemberId, Vec<ViewMemberId>)> = Vec::new();
    let mut member_names: Vec<(String, ViewMemberId)> = Vec::new();
    for (name, first) in names {
        let mut ids = vec![first];
        let mut signatures = Vec::new();
        // A name that a member lacks, or that is not a method there, is not a member of the union.
        let mut shared = true;
        for view in views {
            let Some(id) = result.by_name.get(&(*view, name.clone())).copied() else {
                shared = false;
                break;
            };
            ids.push(id);
            let Some(facts) = checked.view_facts.views.get(view) else {
                return Ok(None);
            };
            let Some(ViewMember::Method {
                parameters,
                rest: false,
                result: returned,
                function_value,
                present: None,
                ..
            }) = facts.members.get(&id)
            else {
                shared = false;
                break;
            };
            signatures.push((parameters.clone(), *returned, *function_value));
        }
        if !shared {
            continue;
        }
        let member = member_identity(&name, next)?;
        // A method whose carriers do not join, or differ between members, is not a union member: the
        // dispatch gives each member the joined types, so a member of another type would be called with
        // a value it does not take. Only that method is dropped, the union keeps the others.
        let Some((parameters, returned)) = join_signature(&signatures, call_result) else {
            continue;
        };
        if signatures
            .iter()
            .any(|(member_parameters, member_result, _)| {
                !super::function_tags::serves(
                    parameters.iter().copied(),
                    returned.into(),
                    member_parameters.iter().copied(),
                    (*member_result).into(),
                    super::function_tags::Difference::Converted,
                )
            })
        {
            continue;
        }
        members.insert(
            member,
            ViewMember::Method {
                parameters,
                rest: false,
                result: returned,
                function: FunctionId(take_identity(next)?),
                function_value: signatures
                    .iter()
                    .all(|(_, _, function_value)| *function_value),
                present: None,
            },
        );
        combined_names.push((member, ids[1..].to_vec()));
        member_names.push((name, member));
    }
    let mut shapes: HashSet<ShapeId> = HashSet::default();
    for view in views {
        if let Some(facts) = checked.view_facts.views.get(view) {
            shapes.extend(facts.implementations.keys().copied());
        }
    }
    let mut implementations = HashMap::default();
    for shape in shapes {
        let implementers: Vec<usize> = views
            .iter()
            .enumerate()
            .filter(|(_, view)| {
                checked
                    .view_facts
                    .views
                    .get(view)
                    .is_some_and(|facts| facts.implementations.contains_key(&shape))
            })
            .map(|(index, _)| index)
            .collect();
        if implementers.is_empty() {
            continue;
        }
        // A class that implements several member views answers each retained name with one method; its
        // targets for the name must agree, or the name is ambiguous and the union is refused.
        let mut union_targets = HashMap::default();
        for (member, per_view) in &combined_names {
            let mut chosen: Option<ViewTarget> = None;
            for &index in &implementers {
                let Some(targets) = checked
                    .view_facts
                    .views
                    .get(&views[index])
                    .and_then(|facts| facts.implementations.get(&shape))
                else {
                    return Ok(None);
                };
                let Some(target) = targets.get(&per_view[index]).copied() else {
                    return Ok(None);
                };
                match chosen {
                    None => chosen = Some(target),
                    Some(so_far) if so_far == target => {}
                    Some(_) => return Ok(None),
                }
            }
            let Some(target) = chosen else {
                return Ok(None);
            };
            union_targets.insert(*member, target);
        }
        implementations.insert(shape, union_targets);
    }
    Ok(Some((
        View {
            members,
            implementations,
        },
        member_names,
        combined_names,
    )))
}

/// The member is declared by another class, the base the implementing class extends.
fn inherited_from_class(declaration: P<Node>, class: P<Node>) -> bool {
    inheritance::member_declaring_owner(declaration)
        .is_some_and(|owner| owner.kind() == Kind::ClassDeclaration && owner != class)
}

/// Admits the stores that a mutable member makes into the property that implements it, and
/// records a `readonly` field that they reach.
///
/// Why a narrower type is refused: a field declared `"a"` types every read of it as `"a"`, which
/// a store of another `string` through the member would break, `readonly` or not.
fn admit_store(
    checker: &mut Checker,
    member: Option<P<tsrs_ast::Symbol>>,
    (implementation, declaration, class, shape): (P<tsrs_ast::Symbol>, P<Node>, P<Node>, ShapeId),
    source: &str,
    written: &mut HashSet<SourceOffset>,
) -> Result<()> {
    if let Some(member) = member {
        let member = crate::check::element_types::symbol_type(checker, member);
        let member = checker.get_non_nullable_type(member);
        let implementation = property_write_type(checker, implementation)?;
        typeudon_hir::ensure_supported!(
            checker.is_type_assignable_to_exported(member, implementation),
            "a mutable interface member is implemented by a property of a narrower type: declare the property with the member's type, or the member `readonly`"
        );
    }
    if declaration
        .modifier_flags()
        .contains(ModifierFlags::Readonly)
    {
        written.insert(SourceOffset(inheritance::member_identity(
            class,
            shape,
            declaration,
            offset(declaration.name().unwrap(), source)?,
        )));
    }
    Ok(())
}
