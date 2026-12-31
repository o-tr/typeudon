use super::*;
use crate::files::GlobalPosition as _;
impl Registration<'_> {
    pub(super) fn register_fields(&mut self) {
        let fields = &self.input.fields;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        for (declaration, identity) in fields {
            if declaration
                .parent()
                .and_then(|class| class.name())
                .and_then(|name| name.global_pos())
                .is_some_and(|start| {
                    checked
                        .object_facts
                        .record_classes
                        .contains(&SourceOffset(tsrs_scanner::skip_trivia(source, start)))
                })
            {
                continue;
            }
            if let Some(constructor) = declaration.parent()
                && tsrs_ast::is_parameter_property_declaration(*declaration, constructor)
                && let Some((_, _, shape)) = source_shapes
                    .iter()
                    .find(|(class, _, _)| Some(*class) == constructor.parent())
            {
                checked.object_facts.parameter_properties.insert(
                    SourceOffset(*identity),
                    ObjectFieldTarget {
                        shape: *shape,
                        field: crate::site::checker_offset(*identity),
                    },
                );
            }
            if let Some(name) = declaration.name()
                && let Some(symbol) = checker.symbol_at(name)
            {
                let ty = super::super::element_types::symbol_type(checker, symbol);
                // Why identifiers only: a serialized field has an identifier name, and the other
                // kinds of name have no text to look up.
                if declaration.decorators().is_empty()
                    && name.kind() == Kind::Identifier
                    && !declaration.modifier_flags().contains(ModifierFlags::Static)
                    && retypes_serialized_field(checker, *declaration, name.text(), ty)
                {
                    metadata_error.get_or_insert_with(|| {
                        in_field(
                            typeudon_hir::Unsupported::reject(
                                "a redeclaration of a serialized or synced field keeps its type, because values are stored by the decorated declaration",
                            ),
                            name.text(),
                            *identity,
                        )
                    });
                    break;
                }
                if !declaration.decorators().is_empty() && is_narrowed(checker, ty) {
                    checked
                        .object_facts
                        .narrowed_fields
                        .insert(SourceOffset(*identity));
                }
                if !declaration.decorators().is_empty()
                    && declaration
                        .modifier_flags()
                        .intersects(ModifierFlags::Private | ModifierFlags::Protected)
                {
                    let members = if ty.flags() == TypeFlags::Union {
                        ty.types().to_vec()
                    } else {
                        vec![ty]
                    };
                    let choices: Option<Vec<_>> = members
                        .iter()
                        .map(|member| {
                            if member.flags() != TypeFlags::StringLiteral {
                                return None;
                            }
                            match member.as_literal_type().value() {
                                Some(tsrs_checker::LiteralValue::String(value)) => {
                                    Some(js_string_units(value.as_bytes()))
                                }
                                _ => None,
                            }
                        })
                        .collect();
                    if let Some(choices) = choices.filter(|choices| !choices.is_empty()) {
                        checked
                            .object_facts
                            .field_string_unions
                            .insert(SourceOffset(*identity), choices);
                    }
                }
                if !declaration.modifier_flags().contains(ModifierFlags::Static)
                    && symbol.declarations() == [*declaration]
                    // Why not a field built as another class, nor one of a kept base's type: its
                    // value is a base-typed view, which no nested object of the field's own layout
                    // can hold.
                    && !super::super::method_fields::is_slot(*declaration)
                    && declaration.initializer().is_none_or(|value| {
                        value.kind() != Kind::NewExpression
                            || crate::check::element_types::type_at(checker, value) == ty
                    })
                    && records.view_type(ty).is_none()
                    && let Some((_, _, shape)) = source_shapes
                        .iter()
                        .find(|(_, expected, _)| *expected == ty)
                {
                    checked
                        .object_facts
                        .object_field_shapes
                        .insert(SourceOffset(*identity), *shape);
                    continue;
                }
                let field_object_shape = source_shapes
                    .iter()
                    .find(|(_, expected, _)| *expected == checker.get_non_nullable_type(ty))
                    .map(|(_, _, shape)| *shape);
                if let Some(shape) = field_object_shape {
                    checked.object_facts.source_object_shapes.insert(shape);
                }
                // Why before the type's own chain: a parameter property written
                // `ArrayLike<number>` is a parameter first, and the view's class is the
                // carrier its callers proved for it.
                let field_type = if let Some(proven) = records.array_like_declaration(*declaration)
                {
                    Ok(proven)
                } else if declaration.modifier_flags().contains(ModifierFlags::Static)
                    || records
                        .view_type(checker.get_non_nullable_type(ty))
                        .is_some()
                    || field_object_shape.is_some()
                    || records
                        .branded_scalar(checker.get_non_nullable_type(ty))
                        .is_some()
                {
                    stored_type(
                        checker,
                        ty,
                        Position::Signature,
                        udon_int,
                        array_targets,
                        source_shapes,
                        records,
                    )
                } else if let Some(value) = (ty.flags() == TypeFlags::Union)
                    .then(|| function_or_primitive(checker, ty))
                    .flatten()
                {
                    Ok(value)
                } else if records.is_native_list(checker.get_non_nullable_type(ty)) {
                    match records.native_list_value(checker, ty) {
                        Some(value) => Ok(value),
                        None => {
                            let list = checker.get_non_nullable_type(ty);
                            Err(native_list_refusal(checker, list))
                        }
                    }
                // Why before the builtin types: a decorated `UdonArray<string>` is the Inspector's
                // string array, while an undecorated one is a native array like any other.
                } else if let Some(value) = records
                    .external_array(checker, ty)
                    .filter(|_| records.serialize_field_decorated(checker, *declaration))
                {
                    Ok(value)
                } else if let Some(value) = records.builtin_type(checker, ty) {
                    Ok(value)
                } else if let Some(kind) = records.branded_scalar(ty) {
                    Ok(ValueType::plain(kind))
                } else if let Some(kind) = records.map_type(checker, ty) {
                    Ok(ValueType::map(kind))
                } else if let Some(shape) = records.shape(checker, ty, udon_int) {
                    Ok(ValueType::object(shape))
                } else if let Some(value) = nullable_record(checker, ty, udon_int, records) {
                    Ok(value)
                } else if let Some(value) =
                    nullable_array(checker, ty, array_targets, udon_int, source_shapes, records)
                {
                    Ok(value)
                } else if let Some(value) = records
                    .external_array(checker, ty)
                    .filter(|_| records.serialize_field_decorated(checker, *declaration))
                {
                    Ok(value)
                } else if records.inspector_string_field(checker, *declaration) {
                    Ok(ValueType::external_array(
                        crate::hir::InspectorElement::String,
                        crate::hir::ExternalArrayReads::JsArray,
                    ))
                } else {
                    array_kind(checker, ty, array_targets, udon_int, source_shapes, records)
                        .map(ValueType::array)
                        .or_else(|array_error| {
                            // Why the array error wins for an array type: the scalar message
                            // would hide the refusal that names the unsupported element.
                            value_type(ty, udon_int).map_err(|scalar_error| {
                                if arrays::is_canonical(ty, array_targets) {
                                    array_error
                                } else {
                                    scalar_error
                                }
                            })
                        })
                };
                if field_type.is_err() {
                    let present = checker.get_non_nullable_type(ty);
                    if present != ty
                        && !checker
                            .get_signatures_of_type_exported(present, SignatureKind::Call)
                            .is_empty()
                    {
                        metadata_error.get_or_insert_with(|| {
                            in_field(
                                typeudon_hir::Unsupported::reject(
                                    "a function-valued field that may be `undefined` (`f?: F`, `F | undefined`) is unsupported: declare the field with its function type and a default function, or test a flag",
                                ),
                                name.text(),
                                *identity,
                            )
                        });
                        break;
                    }
                }
                let field_type = field_type.map_err(|error| {
                    let error = crate::check::variants::name_tagged_union(
                        checker, ty, records, udon_int, error,
                    );
                    in_field(error, name.text(), *identity)
                });
                match field_type {
                    Ok(kind) => {
                        checked
                            .object_facts
                            .field_types
                            .insert(SourceOffset(*identity), kind);
                        // A declared type that is exactly `number`, `string`, `boolean` or a
                        // branded scalar holds its zero, which is how a field the constructor
                        // assigns starts. Why the declared type and not `kind`: a literal type
                        // (`3`) also lowers to a number but zero is not one of its values.
                        if matches!(
                            crate::check::primitive_aliases::Primitive::of_type(ty),
                            Some(
                                crate::check::primitive_aliases::Primitive::Number
                                    | crate::check::primitive_aliases::Primitive::String
                                    | crate::check::primitive_aliases::Primitive::Boolean
                            )
                        ) || records.branded_scalar(ty).is_some()
                            || (!kind.nullable()
                                && matches!(
                                    kind.payload,
                                    Some(crate::hir::PayloadKind::Scalar(
                                        crate::hir::ScalarKind::Single
                                            | crate::hir::ScalarKind::UdonByte
                                            | crate::hir::ScalarKind::UdonInt
                                            | crate::hir::ScalarKind::UdonLong
                                            | crate::hir::ScalarKind::UdonUInt
                                            | crate::hir::ScalarKind::UdonULong
                                    ))
                                ))
                        {
                            checked
                                .object_facts
                                .zero_start_fields
                                .insert(SourceOffset(*identity));
                        }
                    }
                    Err(error) => {
                        metadata_error.get_or_insert(error);
                        break;
                    }
                }
            }
        }
    }
    pub(super) fn register_enums(&mut self) {
        let enum_declarations = &self.input.enum_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        for declaration in enum_declarations {
            if let Some(name) = declaration.name()
                && let Some(symbol) = checker.symbol_at(name)
                && let Some(first) = super::expressions::source_enum(symbol, enum_declarations)
                && let Some(site) = crate::site::Site::of_tsrs_node(source, name)
                && let Some(identity) =
                    super::expressions::source_declaration_identity(source, first)
            {
                checked.erased.enum_declarations.insert(site, identity);
            }
        }
    }
    pub(super) fn register_type_homes(&mut self) {
        let source = self.input.text;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        for declaration in self
            .input
            .body_nodes()
            .iter()
            .copied()
            .filter(|declaration| tsrs_ast::is_type_declaration(*declaration))
        {
            if let Some(name) = declaration.name()
                && let Some(symbol) = checker.symbol_at(name)
            {
                super::expressions::source_type_home_identity(
                    checked,
                    &mut self.type_home_identities,
                    source,
                    symbol,
                    |decl| self.input.source_set().contains(&decl),
                );
            }
        }
    }
    pub(super) fn register_catch_bindings(&mut self) {
        let nodes = &self.input.nodes;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        let mut bindings = HashMap::default();
        for declaration in nodes.iter().copied().filter(|node| {
            node.kind() == Kind::VariableDeclaration
                && node
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::CatchClause)
        }) {
            if let Some(name) = declaration
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                && let Some(symbol) = checker.symbol_at(name)
                && let Some(start) = name.global_pos()
            {
                let binding = tsrs_scanner::skip_trivia(source, start);
                // A copy of a generic function names its binding by the offset the copy has.
                let mut binding = binding;
                if let Some(site) = crate::site::Site::of_tsrs_ident(source, name) {
                    binding = crate::site::shift_offset(binding, site.instance());
                    checked.locals.catch_bindings.insert(site);
                }
                bindings.insert(symbol, binding);
            } else {
                metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "catch requires an omitted or identifier binding".to_string(),
                    )
                });
            }
        }
        if bindings.is_empty() {
            return;
        }
        for reference in nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::Identifier)
        {
            if let Some(symbol) = checker.symbol_at(reference)
                && let Some(&binding) = bindings.get(&symbol)
                && let Some(site) = crate::site::Site::of_tsrs_ident(source, reference)
            {
                checked
                    .locals
                    .catch_references
                    .insert(site, crate::hir::CatchId(binding));
            }
        }
    }
    pub(super) fn register_dictionary_iterations(&mut self) {
        let nodes = &self.input.nodes;
        let native_types = &self.host.native.native_types;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        for node in nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::ForOfStatement)
        {
            let iteration = node.as_for_in_or_of_statement();
            let ty = checker.type_at(iteration.expression());
            if iteration.await_modifier().is_some()
                || native_kind(checker, ty, native_types) != Some(NativeKind::Dictionary)
            {
                continue;
            }
            let mut declarations = Vec::new();
            collect_nodes(iteration.initializer(), &mut declarations);
            let names: Vec<_> = declarations
                .iter()
                .filter(|node| node.kind() == Kind::BindingElement)
                .filter_map(|node| node.name())
                .filter(|name| name.kind() == Kind::Identifier)
                .filter_map(|name| checker.symbol_at(name))
                .collect();
            let mut rhs = Vec::new();
            collect_nodes(iteration.expression(), &mut rhs);
            if rhs.iter().any(|node| {
                node.kind() == Kind::Identifier
                    && checker
                        .symbol_at(*node)
                        .is_some_and(|symbol| names.contains(&symbol))
            }) {
                continue;
            }
            if let Some(site) = crate::site::Site::of_tsrs_node(source, node) {
                checked.host_calls.dictionary_iterations.insert(site);
            }
        }
    }
}

pub use typeudon_semantics::constant::js_string_units;

/// A record that is `null` or `undefined` besides: the record layout joined with the absent
/// values, as a class instance that may be absent already is.
/// A field written `T[] | undefined` (or `| null`): the array of the present case with the absent
/// cases recorded on the value, as for a local or a parameter of that type.
fn nullable_array(
    checker: &mut Checker,
    ty: P<Type>,
    array_targets: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Option<ValueType> {
    if ty.flags() != TypeFlags::Union {
        return None;
    }
    let present = checker.get_non_nullable_type(ty);
    if present == ty || !arrays::is_canonical(present, array_targets) {
        return None;
    }
    let mut value = ValueType::array(
        array_kind(
            checker,
            present,
            array_targets,
            udon_int,
            source_shapes,
            records,
        )
        .ok()?,
    );
    value.null = nullability::may_be_null(ty);
    value.undefined = nullability::may_be_undefined(ty);
    Some(value)
}

fn nullable_record(
    checker: &mut Checker,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    records: &records::Records,
) -> Option<ValueType> {
    if ty.flags() != TypeFlags::Union {
        return None;
    }
    let present = checker.get_non_nullable_type(ty);
    let shape = records.shape(checker, present, udon_int)?;
    let mut value = ValueType::object(shape);
    value.null = nullability::may_be_null(ty);
    value.undefined = nullability::may_be_undefined(ty);
    Some(value)
}

/// Whether some value of the type's storage type, `null` aside, is not a value of the type, for
/// the type itself or the elements of an array, whose synced mirror is exported too.
fn is_narrowed(checker: &mut Checker, ty: tsrs_core::P<Type>) -> bool {
    let ty = checker.get_non_nullable_type(ty);
    if checker.is_array_type_exported(ty) {
        // Why one level: no deeper array has an exported storage, and field typing refuses it. A
        // walk to the bottom would not end on `type G<X> = G<X[]>[]`.
        return match *crate::type_arguments(checker, ty) {
            [element] => leaves_out_values(checker, element),
            _ => false,
        };
    }
    leaves_out_values(checker, ty)
}

/// Whether a scalar type, `null` aside, leaves out values of its storage type. `boolean` is the
/// union of both of its literals, so only one of them alone does.
fn leaves_out_values(checker: &mut Checker, ty: tsrs_core::P<Type>) -> bool {
    let ty = checker.get_non_nullable_type(ty);
    let members = if ty.flags().contains(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    let mut boolean_literals = 0;
    for member in members {
        let flags = member.flags();
        if flags.intersects(
            TypeFlags::StringLiteral
                | TypeFlags::NumberLiteral
                | TypeFlags::BigIntLiteral
                | TypeFlags::TemplateLiteral
                | TypeFlags::StringMapping
                | TypeFlags::Enum
                | TypeFlags::EnumLiteral,
        ) {
            return true;
        }
        if flags.intersects(TypeFlags::BooleanLiteral) {
            boolean_literals += 1;
        }
    }
    boolean_literals == 1
}

/// The nearest inherited declaration that serializes the field of this name.
pub(super) fn inherited_serialized_field(
    checker: &mut Checker,
    declaration: tsrs_core::P<Node>,
    name: &str,
) -> Option<tsrs_core::P<tsrs_ast::Symbol>> {
    let symbol = declaration.parent().and_then(|class| class.symbol())?;
    let declared = checker.get_declared_type_of_symbol_exported(symbol);
    let mut above = crate::check::inheritance::with_bases(checker, declared);
    above.pop();
    // Nearest first: the first base that serializes the name decides.
    for base in above.into_iter().rev() {
        let serialized = checker
            .get_property_of_type_exported(base, name)
            .filter(|property| {
                property.declarations().iter().any(|inherited| {
                    inherited.kind() == Kind::PropertyDeclaration
                        && !inherited.decorators().is_empty()
                })
            });
        if serialized.is_some() {
            return serialized;
        }
    }
    None
}

/// Whether an undecorated field gives a field that a base class serializes another type.
fn retypes_serialized_field(
    checker: &mut Checker,
    declaration: tsrs_core::P<Node>,
    name: &str,
    ty: tsrs_core::P<Type>,
) -> bool {
    inherited_serialized_field(checker, declaration, name)
        .is_some_and(|property| super::super::element_types::symbol_type(checker, property) != ty)
}

/// `error` as the failure of the field `name`, declared at `start` in the checked text.
fn in_field(error: anyhow::Error, name: &str, start: u32) -> anyhow::Error {
    let end = start + u32::try_from(name.len()).unwrap_or(0);
    typeudon_hir::in_construct(
        error.context(format!("field `{name}`")),
        "field",
        typeudon_hir::Origin { start, end },
    )
}
