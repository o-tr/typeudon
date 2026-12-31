//! Translate authenticated checker types into owned runtime storage contracts.
use super::*;
use crate::check::registration::SymbolAt;
use crate::check::value_flow::{Origin, Sink, answered_operands, origin};
use crate::files::GlobalPosition as _;
use crate::wrappers;

// A literal always constructs a present value. A nullable contextual type may
// supply its one payload layout, but never choose between distinct layouts.
pub fn present_context_type(ty: P<Type>) -> P<Type> {
    if ty.flags() != TypeFlags::Union {
        return ty;
    }
    let mut present = ty
        .types()
        .iter()
        .copied()
        .filter(|member| !nullability::is_nullish(*member));
    match (present.next(), present.next()) {
        (Some(member), None) => member,
        _ => ty,
    }
}

/// The storage of `ty` by one family of built-in or host types, which `of` answers for one of
/// its types: that type, or a union of such types with `null` and `undefined`.
pub(super) fn family_type(
    ty: P<Type>,
    of: &mut impl FnMut(P<Type>) -> Option<ValueType>,
) -> Option<ValueType> {
    if let Some(value) = of(ty) {
        return Some(value);
    }
    if ty.flags() != TypeFlags::Union {
        return None;
    }
    let mut value = ValueType {
        payload: None,
        null: false,
        undefined: false,
    };
    for &member in ty.types() {
        let member = match member.flags() {
            TypeFlags::Null => ValueType::NULL,
            TypeFlags::Undefined => ValueType::UNDEFINED,
            _ => family_type(member, of)?,
        };
        value = value.join(member).ok()?;
    }
    value.payload.is_some().then_some(value)
}

/// The kinds of a union of primitive kinds (`number | string`), and whether `null` and
/// `undefined` are beside them.
pub(super) fn mixed_kinds(
    ty: P<Type>,
    udon_int: Option<P<Type>>,
) -> Option<(crate::hir::MixedKinds, bool, bool)> {
    let value = value_type(ty, udon_int).ok()?;
    match value.payload {
        Some(PayloadKind::Mixed(kinds)) => Some((kinds, value.null, value.undefined)),
        _ => None,
    }
}

/// The storage of a member of a union, by `of` for every member but `void`, which is `undefined`
/// there: the result of a function that may return nothing. Why not wherever `void` stands: the
/// result of a function typed `() => void` may be any value, and a call of one is refused as a
/// value.
fn union_member(
    member: P<Type>,
    of: impl FnOnce(P<Type>) -> Result<ValueType>,
) -> Result<ValueType> {
    if member.flags() == TypeFlags::Void {
        Ok(ValueType::UNDEFINED)
    } else {
        of(member)
    }
}

/// The position a value of a checker type is held in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Position {
    /// A local variable, a capture of one, or the value recorded for an expression or operand by
    /// its local type. Temporaries that are spilled use `Signature`.
    Local,
    /// A parameter, result, field or member of a signature.
    Signature,
    /// A field of a record or class layout.
    Field,
}

/// The storage of a value of `ty` where `position` holds it: the one answer for every position
/// that holds a whole value.
pub fn stored_type(
    checker: &mut Checker,
    ty: P<Type>,
    position: Position,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Result<ValueType> {
    let layouts = Layouts::Laid(source_shapes);
    stored_in(
        checker,
        ty,
        position,
        udon_int,
        array_targets,
        layouts,
        records,
    )
}

/// `stored_type` where the layouts may still be being collected.
pub(super) fn stored_in(
    checker: &mut Checker,
    ty: P<Type>,
    position: Position,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<ValueType> {
    let ty = without_polymorphic_this(checker, ty);
    if let Some(value) = records.view_type(ty) {
        return Ok(value);
    }
    if let Some(value) = records.builtin_type(checker, ty) {
        return Ok(value);
    }
    if let Some(kind) = registered_brand(ty, udon_int, records) {
        return Ok(ValueType::plain(kind));
    }
    if ty.flags() == TypeFlags::Union {
        // A local that is `UdonInt` or an integer literal (`cond ? count : 0n`) holds only
        // values of the Int32 range, which the literal's own check enforces. Why not in a
        // signature: no check ranges a literal that a caller passes.
        if position == Position::Local && is_int_literal_union(ty, udon_int) {
            return Ok(ValueType::plain(ScalarKind::UdonInt));
        }
        if let Some(value) = function_or_primitive(checker, ty) {
            return Ok(value);
        }
        let mut members = ty.types().iter();
        let first = members
            .next()
            .ok_or_else(|| anyhow::anyhow!("empty value union"))?;
        let mut member_type = |member: P<Type>| {
            union_member(member, |member| {
                stored_in(
                    checker,
                    member,
                    position,
                    udon_int,
                    array_targets,
                    layouts,
                    records,
                )
            })
        };
        let mut result = member_type(*first)?;
        for member in members {
            result = result.join(member_type(*member)?)?;
        }
        return Ok(result);
    }
    if let Some(storage) = non_union_record_or_map(checker, ty, udon_int, layouts, records)? {
        return Ok(storage);
    }
    if ty.flags() == TypeFlags::Object {
        let kind = canonical_array_kind(checker, ty, array_targets, udon_int, layouts, records)?;
        match position {
            Position::Field => field_holds(checker, ty, kind, array_targets, records)?,
            Position::Local | Position::Signature => {}
        }
        return Ok(ValueType::array(kind));
    }
    value_type(ty, udon_int)
}

/// A union of function values and primitives is held as an `unknown` box, whose kind tells its
/// members apart at run time.
pub fn function_or_primitive(checker: &mut Checker, ty: P<Type>) -> Option<ValueType> {
    let primitive = TypeFlags::NumberLike
        | TypeFlags::StringLike
        | TypeFlags::BooleanLike
        | TypeFlags::BigIntLike;
    let (mut functions, mut primitives) = (false, false);
    let mut value = ValueType::UNKNOWN;
    value.null = false;
    value.undefined = false;
    for &member in ty.types() {
        if nullability::is_nullish(member) {
            value.null |= nullability::is_null(member);
            value.undefined |= nullability::is_undefined(member);
        } else if member.flags().intersects(primitive) {
            primitives = true;
        } else if super::function_tags::is_function_value_type(checker, member) {
            functions = true;
        } else {
            return None;
        }
    }
    (functions && primitives).then_some(value)
}

/// The storage of a class instance, record or map.
/// Keep explicit source owners before rejected views, and maps before structural layout lookup.
fn non_union_record_or_map(
    checker: &mut Checker,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<Option<ValueType>> {
    if let Some(shape) = layouts.declared(ty) {
        return Ok(Some(ValueType::object(shape)));
    }
    reject_view_carrier(records, ty)?;
    if let Some(kind) = records.map_type_in(checker, ty, layouts) {
        return Ok(Some(ValueType::map(kind)));
    }
    Ok(layouts
        .structural(checker, records, ty, udon_int)
        .map(ValueType::object))
}

/// What a record field cannot hold of an array of kind `kind`. Why not every view: a view given
/// to a type after the layouts are fixed is no proof of the layout a record holds. A class that
/// others extend holds the view of its base wherever it is held, and a union of records is closed
/// over its arms.
fn field_holds(
    checker: &mut Checker,
    ty: P<Type>,
    kind: ArrayElementKind,
    array_targets: arrays::Targets,
    records: &records::Records,
) -> Result<()> {
    let (element, depth) = arrays::element_leaf(checker, ty, array_targets)?;
    let mut leaf = kind;
    for _ in 0..depth {
        leaf = match leaf {
            ArrayElementKind::Array(array) => array.element(),
            other => other,
        };
    }
    let held = match leaf {
        ArrayElementKind::View(_) => {
            records.holds_class(element)
                || depth == 0 && !arrays::is_tuple(ty) && records.record_union(element)
        }
        ArrayElementKind::NullOnly
        | ArrayElementKind::Scalar(_)
        | ArrayElementKind::NullHoles(_)
        | ArrayElementKind::SparseNullableScalar(_)
        | ArrayElementKind::NullableScalar(_)
        | ArrayElementKind::Object(_)
        | ArrayElementKind::NullableObject(_)
        | ArrayElementKind::UndefinedObject(_)
        | ArrayElementKind::NullableUndefinedObject(_)
        | ArrayElementKind::NullableView(_)
        | ArrayElementKind::TypedArray(_)
        | ArrayElementKind::List(_)
        | ArrayElementKind::NullableList(_)
        | ArrayElementKind::UndefinedList(_)
        | ArrayElementKind::NullableUndefinedList(_)
        | ArrayElementKind::Promise
        | ArrayElementKind::Array(_) => true,
        ArrayElementKind::Mixed(_)
        | ArrayElementKind::NullableMixed(_)
        | ArrayElementKind::Int32Number
        | ArrayElementKind::Int64BigInt
        | ArrayElementKind::External(_)
        | ArrayElementKind::NullableExternal(_)
        | ArrayElementKind::Vector(_) => false,
    };
    typeudon_hir::ensure_supported!(held, "a record field cannot hold an array of this kind");
    Ok(())
}

/// Declarations of the symbols that appear as an assignment target anywhere in the program.
pub fn assigned_symbols(checker: &mut Checker, nodes: &[P<Node>]) -> HashSet<P<Node>> {
    nodes
        .iter()
        .filter(|node| node.kind() == Kind::Identifier && crate::check::is_written(**node))
        .filter_map(|node| {
            checker
                .get_symbol_at_location_exported(*node)?
                .value_declaration()
        })
        .collect()
}
#[derive(Clone, Copy)]
pub struct SignatureContext<'a> {
    pub udon_int: Option<P<Type>>,
    pub array_targets: arrays::Targets,
    pub assigned: &'a HashSet<P<Node>>,
    pub source_shapes: &'a [(P<Node>, P<Type>, ShapeId)],
    pub records: &'a records::Records,
    pub return_carriers: &'a return_carriers::ReturnCarriers<'a>,
}
/// The returned value of a call with a void result is discarded even
/// when its signature explicitly includes undefined.
pub(super) fn returns_void(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Void
        || ty.flags() == TypeFlags::Union
            && ty
                .types()
                .iter()
                .any(|member| member.flags() == TypeFlags::Void)
            && ty.types().iter().all(|member| {
                member
                    .flags()
                    .intersects(TypeFlags::Void | TypeFlags::Undefined | TypeFlags::Never)
            })
}

/// Whether an authored checked return type reserves a result in the behaviour ABI.
/// An async callable reserves the Promise result even when its fulfillment is void.
/// Ordinary `undefined` alone is a value; void unions and never have no result.
pub fn abi_return_has_value(ty: P<Type>, is_async: bool) -> bool {
    is_async || !(returns_void(ty) || ty.flags() == TypeFlags::Never)
}

/// Project one authored method's checked result, before any lowering can erase or rename it.
/// The raw type is used only by inference spelling, in this very checker program.
pub fn authored_method_result(
    checker: &mut Checker,
    source: &str,
    method: P<Node>,
) -> Option<(SourceOffset, P<Type>, bool)> {
    let start = method.name()?.global_pos()?;
    let signature = checker.get_signature_from_declaration_exported(method);
    let returned = checker.get_return_type_of_signature_exported(signature);
    let is_async = method
        .modifier_flags()
        .contains(tsrs_ast::ModifierFlags::Async);
    Some((
        SourceOffset(tsrs_scanner::skip_trivia(source, start)),
        returned,
        abi_return_has_value(returned, is_async),
    ))
}

pub fn method_signature(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
) -> Result<MethodSignature> {
    callable_signature(checker, declaration, context, false, true)
}

/// The call signature of a concrete function value type, as the closure conversion carries it.
/// Why from the type and not a declaration: a generic function's return or parameter function
/// type has only a parameterized declaration in the source, while each instance gives the call
/// site a concrete type. Returns the signature and whether it has a rest parameter.
pub fn function_type_signature(
    checker: &mut Checker,
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    array_targets: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Result<(MethodSignature, bool)> {
    let type_text = checker.type_to_string_exported(ty);
    let signatures = checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .to_vec();
    let [signature]: [P<tsrs_checker::Signature>; 1] = signatures.try_into().map_err(|_| {
        typeudon_hir::Unsupported::reject(format!(
            "a function value type must have one call signature: `{}`",
            checker.type_to_string_exported(ty)
        ))
    })?;
    if !signature.type_parameters().is_empty() || signature.this_parameter().is_some() {
        typeudon_hir::bail_unsupported!(
            "a function value with a type parameter or a `this` parameter has no representation: `{}`",
            checker.type_to_string_exported(ty)
        );
    }
    let rest = signature.has_rest_parameter();
    let mut parameters = Vec::with_capacity(signature.parameters().len());
    for index in 0..signature.parameters().len() {
        let raw = checker.get_type_at_position_exported(signature, index);
        let value = stored_type(
            checker,
            raw,
            Position::Signature,
            udon_int,
            array_targets,
            source_shapes,
            records,
        )
        .with_context(|| format!("parameter {index} of function type `{type_text}`"))?;
        parameters.push(ParameterSignature {
            ty: value,
            stable_reference: false,
            never: raw.flags() == TypeFlags::Never,
        });
    }
    let return_type = checker.get_return_type_of_signature_exported(signature);
    let return_kind = if !abi_return_has_value(return_type, false) {
        ReturnKind::Void
    } else {
        ReturnKind::Value(
            stored_type(
                checker,
                return_type,
                Position::Signature,
                udon_int,
                array_targets,
                source_shapes,
                records,
            )
            .with_context(|| format!("result of function type `{type_text}`"))?,
        )
    };
    Ok((
        MethodSignature {
            parameters,
            return_kind,
            never: return_type.flags() == TypeFlags::Never,
        },
        rest,
    ))
}

/// The signature of a generator without its return type, which no program that reaches the
/// lowering has: the loops over a generator are written out as its body (`generator_loops`).
/// The parameters of a function whose return type no signature has to hold: a function expression
/// that returns a function value, which `method_signature` refuses.
pub fn function_parameters(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
) -> Result<Vec<ParameterSignature>> {
    callable_signature(checker, declaration, context, false, false)
        .map(|signature| signature.parameters)
}

pub fn generator_signature(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
) -> Result<MethodSignature> {
    callable_signature(checker, declaration, context, false, false)
}

/// One type argument of the type of an iterable. Why it may have none: the program may annotate a
/// generator or a variable with an intersection of iterator types, which the checker cannot be asked
/// the arguments of.
pub fn type_argument(checker: &mut Checker, ty: P<Type>, at: usize) -> Option<P<Type>> {
    ty.object_flags()
        .intersects(ObjectFlags::Reference)
        .then(|| crate::type_arguments(checker, ty).get(at).copied())
        .flatten()
}

/// The signature of the function a pass writes to collect a generator: the generator's own
/// parameters, returning an array of what it yields. Why from the checker: the array type of the
/// collection has no node in the source for a pass to read it from.
pub fn collector_signature(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
    parameters: Vec<ParameterSignature>,
) -> Result<MethodSignature> {
    let SignatureContext {
        udon_int,
        array_targets,
        source_shapes,
        records,
        ..
    } = context;
    let signature = checker.get_signature_from_declaration_exported(declaration);
    let iterator = checker.get_return_type_of_signature_exported(signature);
    let yielded = type_argument(checker, iterator, 0)
        .context("the iterator type of a generator has no yield type")?;
    let yielded = checker.get_widened_literal_type_exported(yielded);
    let array = checker.create_array_type(yielded);
    let array = stored_type(
        checker,
        array,
        Position::Signature,
        udon_int,
        array_targets,
        source_shapes,
        records,
    )?;
    Ok(MethodSignature {
        parameters,
        return_kind: ReturnKind::Value(array),
        never: false,
    })
}

pub fn promise_callback_signature(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
    rejection_reason: bool,
) -> Result<MethodSignature> {
    callable_signature(checker, declaration, context, rejection_reason, true)
}

// An authored callable may have a computed name. Reading Node::text on a
// ComputedPropertyName panics and would replace the actual carrier error.
fn callable_return_diagnostic_name(declaration: P<Node>) -> &'static str {
    declaration
        .name()
        .filter(|name| {
            matches!(
                name.kind(),
                Kind::Identifier
                    | Kind::PrivateIdentifier
                    | Kind::StringLiteral
                    | Kind::NumericLiteral
            )
        })
        .map(|name| name.text())
        .unwrap_or("<anonymous>")
}

fn callable_signature(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
    rejection_reason: bool,
    returns: bool,
) -> Result<MethodSignature> {
    let SignatureContext {
        udon_int,
        array_targets,
        assigned,
        source_shapes,
        records,
        return_carriers,
    } = context;
    let signature = checker.get_signature_from_declaration_exported(declaration);
    let mut parameters = Vec::new();
    for (index, symbol) in signature.parameters().iter().enumerate() {
        let raw_type = super::element_types::symbol_type(checker, *symbol);
        if let Some(rest) = symbol.value_declaration()
            && let Some(positions) = rest_tuples::positions(checker, rest, raw_type)
        {
            for (ty, _) in positions {
                parameters.push(ParameterSignature {
                    ty: stored_type(
                        checker,
                        ty,
                        Position::Signature,
                        udon_int,
                        array_targets,
                        source_shapes,
                        records,
                    )?,
                    stable_reference: false,
                    never: false,
                });
            }
            continue;
        }
        // Why the view before the type: a proven `ArrayLike<number>` parameter's carrier is
        // the typed array class its callers pass, which its written type does not name and
        // no other parameter of that type shares.
        let ty = if let Some(proven) = symbol
            .value_declaration()
            .and_then(|declaration| records.array_like_declaration(declaration))
        {
            Ok(proven)
        } else if (rejection_reason && index == 0 && raw_type.flags() == TypeFlags::Any)
            || raw_type.flags() == TypeFlags::Never
        {
            Ok(ValueType::UNKNOWN)
        } else {
            stored_type(
                checker,
                raw_type,
                Position::Signature,
                udon_int,
                array_targets,
                source_shapes,
                records,
            )
        }
        .map_err(|error| {
            let error = variants::name_tagged_union(checker, raw_type, records, udon_int, error);
            let parameter = symbol.value_declaration().unwrap_or(declaration);
            let start = parameter.global_pos().unwrap_or(0);
            let end = parameter.global_end().unwrap_or(start);
            let callable = declaration
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                .map(|name| name.text())
                .unwrap_or("<anonymous>");
            error.context(crate::hir::Unsupported {
                shapes: Vec::new(),
                ask: None,
                reason: format!(
                    "parameter {} `{}` of `{callable}` has unsupported storage type `{}`",
                    index + 1,
                    symbol.name(),
                    checker.type_to_string_exported(raw_type)
                ),
                origin: crate::hir::Origin { start, end },
            })
        })?;
        let stable_reference = if matches!(
            ty.payload,
            Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_) | PayloadKind::NativeArray(_))
        ) {
            symbol
                .value_declaration()
                .is_none_or(|declaration| !assigned.contains(&declaration))
        } else {
            false
        };
        parameters.push(ParameterSignature {
            ty,
            stable_reference,
            never: raw_type.flags() == TypeFlags::Never,
        });
    }
    // Why a setter is named: one without a body (an abstract one) has no inferred return type, and
    // a setter returns nothing whatever its signature says.
    if matches!(declaration.kind(), Kind::Constructor | Kind::SetAccessor) || !returns {
        return Ok(MethodSignature {
            parameters,
            return_kind: ReturnKind::Void,
            never: false,
        });
    }
    let return_type = element_types::return_type(declaration)
        .unwrap_or_else(|| checker.get_return_type_of_signature_exported(signature));
    let polymorphic_this = polymorphic_this_class(checker, declaration);
    // Why the declaring class's own shape and not a view: a method written `m(): this` returns
    // its receiver, whose concrete class each per-class copy of the method names. A view is for
    // the callers that only know the base type; the view helper reads a concrete result as its
    // member's view when it dispatches (see `dispatch_branch` in `lower_views`).
    let this_shape = polymorphic_this.and_then(|_| {
        let class = super::method_fields::declaring_member(declaration).parent()?;
        source_shapes
            .iter()
            .find(|(owner, _, _)| *owner == class)
            .map(|(_, _, shape)| *shape)
    });

    let return_type = polymorphic_this.unwrap_or(return_type);
    let async_function = declaration.modifier_flags().contains(ModifierFlags::Async);
    let return_type = if async_function {
        checker.get_awaited_type(return_type).ok_or_else(|| {
            typeudon_hir::Unsupported::reject("async return type cannot be awaited".to_string())
        })?
    } else {
        return_type
    };
    let return_kind = if !abi_return_has_value(return_type, false) {
        ReturnKind::Void
    } else if let Some(shape) = this_shape.filter(|_| !async_function) {
        ReturnKind::Value(ValueType::object(shape))
    } else {
        ReturnKind::Value(
            stored_type(
                checker,
                return_type,
                Position::Signature,
                udon_int,
                array_targets,
                source_shapes,
                records,
            )
            .or_else(|error| return_carriers.callable(declaration).ok_or(error))
            .or_else(|error| {
                if rejection_reason {
                    super::promise_handler_returns::proved_rejection_return_carrier(
                        checker,
                        declaration,
                        SignatureContext {
                            udon_int,
                            array_targets,
                            assigned,
                            source_shapes,
                            records,
                            return_carriers,
                        },
                    )
                } else {
                    Err(error)
                }
            })
            .map_err(|error| {
                variants::name_tagged_union(checker, return_type, records, udon_int, error)
            })
            .with_context(|| {
                format!(
                    "return carrier of {}",
                    callable_return_diagnostic_name(declaration)
                )
            })
            .map_err(|error| crate::files::at_node(error, declaration))?,
        )
    };
    let return_kind = if async_function {
        ReturnKind::Async(match return_kind {
            ReturnKind::Void => None,
            ReturnKind::Value(value) => Some(value),
            ReturnKind::Async(_) => unreachable!(),
        })
    } else {
        return_kind
    };
    Ok(MethodSignature {
        parameters,
        return_kind,
        never: !async_function && return_type.flags() == TypeFlags::Never,
    })
}

pub fn system_array_carrier(
    checker: &mut Checker,
    ty: P<Type>,
    operation: crate::hir::SystemArrayCall,
    arrays: arrays::Targets,
    typed: typed_arrays::Targets,
    native: native_arrays::Targets,
    int32: Option<P<Type>>,
) -> Option<ValueType> {
    if let Some(value) = typed
        .value_type(ty)
        .or_else(|| native.value_type(checker, ty))
    {
        return Some(value);
    }
    if !matches!(
        operation,
        crate::hir::SystemArrayCall::Copy | crate::hir::SystemArrayCall::CopyRange
    ) {
        return None;
    }
    let (element, depth) = arrays::element_leaf(checker, ty, arrays).ok()?;
    (depth == 0 && array_scalar_kind(element, int32).ok() == Some(ScalarKind::Number)).then_some(
        ValueType::array(ArrayElementKind::Scalar(ScalarKind::Number)),
    )
}

// Ordinary Number arrays already carry a presence mask. Explicit undefined
// shares that representation; this does not widen nominal native-array T.
pub(super) fn array_scalar_kind(ty: P<Type>, udon_int: Option<P<Type>>) -> Result<ScalarKind> {
    // The element of `never[]`, the type of an empty literal nothing types, has no value to store;
    // the array is held as the Number array an empty tuple is. Why Number: an alias of
    // `number[]` then shares the array and sees its elements, and an alias of another element
    // type finds a different layout, which the backend refuses.
    if ty.flags() == TypeFlags::Never {
        return Ok(ScalarKind::Number);
    }
    if let Ok(value) = value_type(ty, udon_int)
        && let Some(PayloadKind::Scalar(
            kind @ (ScalarKind::Number
            | ScalarKind::String
            | ScalarKind::Boolean
            | ScalarKind::UdonInt
            | ScalarKind::BigInt),
        )) = value.payload
        && !value.null
    {
        return Ok(kind);
    }
    scalar_kind(ty, udon_int)
}

/// The scalar of an element type that has `null`, `undefined` or both beside it, as
/// `(kind, null, undefined)`. An unset presence flag holds the one a type has alone; with both,
/// `null` is a null element under a set flag, which a boxed element can hold. Why only these
/// kinds: they are the ones whose `undefined` elements already ride the presence array.
pub fn holed_scalar(ty: P<Type>, udon_int: Option<P<Type>>) -> Option<(ScalarKind, bool, bool)> {
    let value = value_type(ty, udon_int).ok()?;
    match value.payload {
        Some(PayloadKind::Scalar(
            kind @ (ScalarKind::Number
            | ScalarKind::String
            | ScalarKind::Boolean
            | ScalarKind::UdonInt
            | ScalarKind::BigInt),
        )) if value.null || value.undefined => Some((kind, value.null, value.undefined)),
        _ => None,
    }
}

pub fn scalar_kind(ty: P<Type>, udon_int: Option<P<Type>>) -> Result<ScalarKind> {
    let ty = value_type(ty, udon_int)?;
    if !ty.null
        && !ty.undefined
        && let Some(PayloadKind::Scalar(kind)) = ty.payload
    {
        return Ok(kind);
    }
    typeudon_hir::ensure_supported!(
        !matches!(ty.payload, Some(PayloadKind::Mixed(_))),
        "a union of primitive kinds (`number | string`) is supported as a variable, field, parameter, result, array element or Map value, and is unsupported in this position"
    );
    typeudon_hir::bail_unsupported!("fields require a nonnullable scalar type")
}

/// The polymorphic `this` type of `node` where its value has the layout of the class being
/// lowered: the `this` keyword, a call that hands such a receiver back, and a choice between two
/// of those. With `locals`, also a local that the copy of the member for a class below follows
/// (`this_local`), which holds only while no value of the class is held as a view of it.
pub(super) fn this_in_layout(
    checker: &mut Checker,
    node: P<Node>,
    locals: bool,
) -> Option<P<Type>> {
    if !tsrs_ast::is_expression_node(node) || tsrs_ast::is_part_of_type_node(node) {
        return None;
    }
    match origin(node) {
        Origin::Wraps(inner) => {
            // Why only an assertion asks for the type: it can name another one, while TypeScript
            // may write what the other wrappers answer as `this & {}`.
            if matches!(
                node.kind(),
                Kind::SatisfiesExpression | Kind::AsExpression | Kind::TypeAssertionExpression
            ) {
                this_type_at(checker, node)?;
            }
            // `a && b` answers a falsy `a` too.
            if answered_operands(node).is_none() {
                this_in_layout(checker, node.as_binary_expression().left(), locals)?;
            }
            this_in_layout(checker, inner, locals)
        }
        Origin::Either(one, other) => {
            this_in_layout(checker, one, locals)?;
            this_in_layout(checker, other, locals)
        }
        Origin::Stored if locals => {
            let binary = node.as_binary_expression();
            this_local(checker, binary.left())?;
            this_in_layout(checker, binary.right(), locals)
        }
        Origin::Held => match node.kind() {
            Kind::ThisKeyword => this_type_at(checker, node),
            Kind::Identifier if locals => this_local(checker, node).map(|(ty, _)| ty),
            Kind::CallExpression => {
                let callee = node.expression()?;
                if !matches!(
                    callee.kind(),
                    Kind::PropertyAccessExpression | Kind::ElementAccessExpression
                ) {
                    return None;
                }
                let receiver = callee.expression()?;
                let ty = this_type_at(checker, node)?;
                // `super.m()` runs on the receiver, though `super` is typed as the base.
                if receiver.kind() != Kind::SuperKeyword {
                    this_in_layout(checker, receiver, locals)?;
                }
                Some(ty)
            }
            _ => None,
        },
        Origin::Stored | Origin::Each | Origin::Literal | Origin::Primitive => None,
    }
}

fn this_type_at(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    let ty = checker.get_type_at_location(node);
    (ty.flags().intersects(TypeFlags::TypeParameter) && ty.as_type_parameter().is_this_type())
        .then_some(ty)
}

/// The type and the declaration of the local that `name` names, when it is declared without a type
/// and so takes `this` from what it starts with.
pub(super) fn this_local(checker: &mut Checker, name: P<Node>) -> Option<(P<Type>, P<Node>)> {
    if name.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(name)?;
    let [declaration] = symbol.declarations() else {
        return None;
    };
    let declaration = *declaration;
    if declaration.kind() != Kind::VariableDeclaration || declaration.type_node().is_some() {
        return None;
    }
    let ty = this_type_at(checker, declaration.name()?)?;
    Some((ty, declaration))
}

/// Whether a value in the class's own layout leaves it: it is stored, passed on or joined with a
/// value held another way, rather than only asked for its members.
pub(super) fn leaves_layout(checker: &mut Checker, node: P<Node>, locals: bool) -> bool {
    match super::value_flow::sink(node) {
        Sink::Unused | Sink::Thrown | Sink::Compared | Sink::Member(_) | Sink::Element(_) => false,
        // The expression around the value has it, and answers for itself.
        Sink::Through(parent) => this_in_layout(checker, parent, locals).is_none(),
        // A method declared `this` hands the value back to the one who holds the instance.
        Sink::Returned(function) => !function
            .map(super::method_fields::declaring_member)
            .and_then(super::method_fields::result_type)
            .is_some_and(|result| result.kind() == Kind::ThisType),
        Sink::Initializes(declaration) => {
            !locals
                || declaration
                    .name()
                    .and_then(|name| this_local(checker, name))
                    .is_none()
        }
        Sink::Assigned { target, .. } => !locals || this_local(checker, target).is_none(),
        Sink::Callee(_)
        | Sink::Tag(_)
        | Sink::Argument(_)
        | Sink::ArrayElement(_)
        | Sink::Property { .. }
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Yielded { .. }
        | Sink::Declares(_)
        | Sink::Default(_)
        | Sink::Unknown(_) => true,
    }
}

/// The declaring class for the polymorphic `this` parameter, other types unchanged.
///
/// Why the constraint: the result of a call of `m(): this` through `this`, and a local initialized
/// from it, are the `this` parameter, whose constraint is the declaring class, the only instance a
/// receiver can be once the HIR copies an inherited method per leaf. The `this` keyword keeps its
/// own type, which field reads through `this` rely on.
pub fn without_polymorphic_this(checker: &mut Checker, ty: P<Type>) -> P<Type> {
    if ty.flags().intersects(TypeFlags::TypeParameter)
        && ty.as_type_parameter().is_this_type()
        && let Some(class) = checker.get_constraint_of_type_parameter_exported(ty)
    {
        class
    } else {
        ty
    }
}

/// The instance type of the class that declares a method written `m(): this`.
///
/// Why the declaring class and not the receiver: a subclass gets its own copy of an inherited
/// method from the HIR, so the receiver is always an instance of the class that declares the
/// method and the polymorphic `this` has no other value to stand for. A generic class is left to
/// the diagnostic, because its type arguments are not a name.
fn polymorphic_this_class(checker: &mut Checker, declaration: P<Node>) -> Option<P<Type>> {
    let member = super::method_fields::declaring_member(declaration);
    if super::method_fields::member_kind(member) != Kind::MethodDeclaration
        || super::method_fields::result_type(member)?.kind() != Kind::ThisType
    {
        return None;
    }
    let class = member.parent()?;
    if class.kind() != Kind::ClassDeclaration {
        return None;
    }
    if !class.type_parameters().is_empty() {
        let bound = class.type_parameters().iter().all(|parameter| {
            parameter
                .name()
                .and_then(|name| checker.get_symbol_at_location_exported(name))
                .is_some_and(|symbol| {
                    checker
                        .type_parameter_instance
                        .iter()
                        .any(|(bound, _)| *bound == symbol)
                })
        });
        if !bound {
            return None;
        }
    }
    let symbol = class.symbol()?;
    Some(checker.get_declared_type_of_symbol_exported(symbol))
}

pub fn value_type(ty: P<Type>, udon_int: Option<P<Type>>) -> Result<ValueType> {
    if is_udon_int(ty, udon_int) {
        return Ok(ValueType::plain(ScalarKind::UdonInt));
    }
    let flags = ty.flags();
    if flags.intersects(TypeFlags::Union) {
        let classes: Vec<_> = ty
            .types()
            .iter()
            .filter_map(|member| member.symbol())
            .filter(|symbol| symbol.flags().intersects(SymbolFlags::Class))
            .map(|symbol| symbol.name().to_string())
            .collect();
        typeudon_hir::ensure_supported!(
            classes.len() < 2,
            "values of the classes `{}` are unsupported as one value here: declare a base class or interface they share and give the value that type",
            classes.join("` and `")
        );
        let mut members = ty.types().iter();
        let first = members
            .next()
            .ok_or_else(|| anyhow::anyhow!("empty scalar union"))?;
        let member_type =
            |member: P<Type>| union_member(member, |member| value_type(member, udon_int));
        let mut result = member_type(*first)?;
        for member in members {
            let member = member_type(*member)?;
            if let (Some(left), Some(right)) = (result.payload, member.payload)
                && left != right
            {
                result = result.join(member)?;
                continue;
            }
            result.payload = result.payload.or(member.payload);
            result.null |= member.null;
            result.undefined |= member.undefined;
        }
        return Ok(result);
    }
    // Why not a merged record layout: the members of `A & B` would need one storage class that is
    // both views, and a value that satisfies only one member's shape cannot be told apart at run
    // time. A call through a union of function types is where TypeScript produces such a type.
    if flags.intersects(TypeFlags::Intersection) {
        typeudon_hir::bail_unsupported!(
            "an intersection type (`A & B`) has no representation; it also arises as the parameter of a call through a union of function types such as `((x: A) => R) | ((x: B) => R)`. Declare one named object type that has all the members, or call through a single function type"
        );
    }
    if flags == (TypeFlags::EnumLiteral | TypeFlags::NumberLiteral) {
        return Ok(ValueType::plain(ScalarKind::Number));
    }
    if flags == (TypeFlags::EnumLiteral | TypeFlags::StringLiteral) {
        return Ok(ValueType::plain(ScalarKind::String));
    }
    if flags.intersects(TypeFlags::Enum | TypeFlags::EnumLiteral) {
        typeudon_hir::bail_unsupported!("enum storage requires constant numeric or string members");
    }
    match flags {
        TypeFlags::Unknown => Ok(ValueType::UNKNOWN),
        TypeFlags::Number | TypeFlags::NumberLiteral => Ok(ValueType::plain(ScalarKind::Number)),
        TypeFlags::BigInt | TypeFlags::BigIntLiteral => Ok(ValueType::plain(ScalarKind::BigInt)),
        TypeFlags::String | TypeFlags::StringLiteral | TypeFlags::TemplateLiteral => {
            Ok(ValueType::plain(ScalarKind::String))
        }
        TypeFlags::Boolean | TypeFlags::BooleanLiteral => Ok(ValueType::plain(ScalarKind::Boolean)),
        TypeFlags::Null => Ok(ValueType::NULL),
        TypeFlags::Undefined => Ok(ValueType::UNDEFINED),
        // A `never` return is handled as a void call that ends the path, not as a value (see
        // `callable_signature`). Treating `never` as one more storage type was rejected: no value
        // has it, so a slot or a parameter of that type could only be dead.
        TypeFlags::Never => typeudon_hir::bail_unsupported!(
            "`never` is not supported: no value has that type, so there is nothing to store or pass; a declaration that only an unreachable branch can fill is left out"
        ),
        // Why not a unique integer per `Symbol()` call: identity alone would be representable, but
        // a symbol is also a property key, an enumeration exclusion and a registry entry
        // (`Symbol.for`), and the text-equal symbols must never compare equal, so a partial
        // representation would answer those uses differently from Node.
        TypeFlags::ESSymbol | TypeFlags::UniqueESSymbol => typeudon_hir::bail_unsupported!(
            "`symbol` is not supported: a symbol is a unique key and has no representation in Udon; use a string or number key, or a class instance for identity"
        ),
        _ => typeudon_hir::bail_unsupported!(
            "scalar declarations support one primitive kind with null or undefined"
        ),
    }
}

pub fn canonical_concat_receiver(
    checker: &mut Checker,
    node: P<Node>,
    groups: &[Vec<P<Node>>],
) -> Option<P<Node>> {
    let parent = wrappers::outer(node, wrappers::TYPED).parent();
    let call = parent.filter(|parent| parent.kind() == Kind::CallExpression)?;
    let callee = call
        .expression()
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
    let member = callee.as_property_access_expression();
    let signature = checker.get_resolved_signature_exported(call);
    let declaration = signature.declaration()?;
    let declarations = groups.iter().find(|group| group.contains(&declaration))?;
    checker
        .get_symbol_at_location_exported(member.name())
        .is_some_and(|symbol| symbol.declarations() == declarations.as_slice())
        .then_some(member.expression())
}

pub fn array_element_kind(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Result<ArrayElementKind> {
    if arrays::is_canonical(ty, target) {
        return array_kind(checker, ty, target, udon_int, source_shapes, records)?
            .nested(1)
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "array nesting depth exceeds representation".to_string(),
                )
            });
    }
    array_leaf_kind(
        checker,
        ty,
        target,
        udon_int,
        Layouts::Laid(source_shapes),
        records,
    )
}

/// Where a position finds the layout of a class or record.
#[derive(Clone, Copy)]
pub(super) enum Layouts<'a> {
    /// The records are laid out: the source classes by identity, then any interned layout.
    Laid(&'a [(P<Node>, P<Type>, ShapeId)]),
    /// The records are being collected: only the layouts interned so far.
    Collecting(&'a dyn Fn(P<Type>) -> Option<ShapeId>),
}

impl Layouts<'_> {
    fn declared(self, ty: P<Type>) -> Option<ShapeId> {
        match self {
            Self::Laid(source_shapes) => source_shapes
                .iter()
                .find_map(|(_, expected, shape)| (*expected == ty).then_some(*shape)),
            Self::Collecting(interned) => interned(ty),
        }
    }

    /// The layout a reference held by a Map has.
    pub(super) fn interned(self, records: &records::Records, ty: P<Type>) -> Option<ShapeId> {
        match self {
            Self::Laid(_) => records.reference_shape(ty),
            Self::Collecting(interned) => interned(ty),
        }
    }

    fn structural(
        self,
        checker: &mut Checker,
        records: &records::Records,
        ty: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        match self {
            Self::Laid(_) => records.shape(checker, ty, udon_int),
            Self::Collecting(interned) => interned(ty),
        }
    }
}

/// The element kind of an array whose element type is `ty`: the one answer for every position
/// that holds an array. A position that cannot hold one of the kinds says so itself.
pub(super) fn array_leaf_kind(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<ArrayElementKind> {
    // No element of `[]` can be read through its tuple type. Use the Number[] carrier for
    // a fresh empty JS array; other array element carriers must still pass the type checks.
    if arrays::is_empty_tuple(ty) {
        return Ok(ArrayElementKind::Scalar(ScalarKind::Number));
    }
    if ty.flags() == TypeFlags::Null {
        return Ok(ArrayElementKind::NullOnly);
    }
    let present = checker.get_non_nullable_type(ty);
    if records.is_native_list(present) {
        if let Some(kind) = records.native_list_kind(checker, present) {
            return Ok(ArrayElementKind::list_value_kind(
                kind,
                nullability::may_be_null(ty),
                nullability::may_be_undefined(ty),
            ));
        }
        return Err(native_list_refusal(checker, present));
    }
    // Why the present member is resolved first: a nullable view or record is the same layout
    // as the member, and the element kind records only that `null` is a stored element.
    if ty.flags() == TypeFlags::Union && nullability::may_be_null(ty) && present != ty {
        if arrays::is_canonical(present, target) {
            let element = array_kind_in(checker, present, target, udon_int, layouts, records)?;
            return element
                .nested(1)
                .and_then(ArrayElementKind::with_nullable_outer)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(
                        "array nesting depth exceeds representation".to_string(),
                    )
                });
        }
        match array_leaf_kind(checker, present, target, udon_int, layouts, records) {
            Ok(ArrayElementKind::Object(shape)) => {
                return Ok(ArrayElementKind::record_value_kind(
                    shape,
                    true,
                    nullability::may_be_undefined(ty),
                ));
            }
            Ok(ArrayElementKind::View(view)) => {
                return Ok(ArrayElementKind::NullableView(view));
            }
            _ => {}
        }
    }
    if ty.flags() == TypeFlags::Union
        && nullability::may_be_undefined(ty)
        && !nullability::may_be_null(ty)
        && present != ty
        && let Ok(ArrayElementKind::Object(shape)) =
            array_leaf_kind(checker, present, target, udon_int, layouts, records)
    {
        return Ok(ArrayElementKind::record_value_kind(shape, false, true));
    }
    if let Some(ValueType {
        payload: Some(PayloadKind::View(view)),
        ..
    }) = records.view_type(ty)
    {
        return Ok(ArrayElementKind::View(view));
    }
    if let Some(shape) = records.regexp_value_shape_of(present) {
        let nullable = ty != present
            && ty.flags().intersects(TypeFlags::Union)
            && nullability::may_be_null(ty);
        return Ok(if nullable {
            ArrayElementKind::NullableObject(shape)
        } else {
            ArrayElementKind::Object(shape)
        });
    }
    if records.is_regexp_match_array(present) && present == ty {
        return ArrayElementKind::Scalar(ScalarKind::String)
            .nested(1)
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "array nesting depth exceeds representation".to_string(),
                )
            });
    }
    if let Some(shape) = layouts.declared(ty) {
        return Ok(ArrayElementKind::Object(shape));
    }
    if let Some(kind) = records.scalar_element(ty, udon_int) {
        return Ok(kind);
    }
    // Why not the scalar-field message below: an array of `unknown` is not a field problem, and the
    // author who sees "fields require a nonnullable scalar type" looks for a field that is not
    // there. No single element representation holds every kind a caller may pass, and an array
    // that a callee mutates must stay the caller's own array, so a copy at the call is no answer.
    typeudon_hir::ensure_supported!(
        ty.flags() != TypeFlags::Unknown,
        "an array of `unknown` has no element representation: the elements of an array have one kind that the compiler must know, and a caller's `Item[]` or `number[]` cannot be passed as one array of every kind. Declare the element type (`Item[]`), or a generic function or a method of an ordinary class with a type parameter for the elements (`first<T>(array: T[])`; an interface method cannot be generic this way). A parameter or result written `unknown[]` takes the element type that every call of its member passes, so this refusal reaches a nested `unknown[][]` or a call that passes no array"
    );
    reject_view_carrier(records, ty)?;
    if let Some(kind) = promise_element(checker, ty, records) {
        return Ok(kind);
    }
    if let Some(kind) = records.typed_array_leaf(ty) {
        return Ok(kind);
    }
    if let Some(shape) = layouts.structural(checker, records, ty, udon_int) {
        return Ok(ArrayElementKind::Object(shape));
    }
    match native_kind(checker, ty, &records.native_types) {
        Some(NativeKind::External(class)) => return Ok(ArrayElementKind::External(class)),
        Some(kind @ (NativeKind::Vector3 | NativeKind::Vector2)) => {
            return Ok(ArrayElementKind::Vector(kind));
        }
        _ => {}
    }
    if let Some(ValueType {
        payload: Some(PayloadKind::Native(NativeKind::External(class))),
        ..
    }) = nullable_external(checker, ty, &records.native_types)
    {
        return Ok(ArrayElementKind::NullableExternal(class));
    }
    // Why `null` is its own kind: it is stored as a null payload, which the element's box would
    // otherwise have to read as a union value, and `undefined` is the unset presence flag.
    if let Some((kinds, null, _)) = mixed_kinds(ty, udon_int) {
        return Ok(if null {
            ArrayElementKind::NullableMixed(kinds)
        } else {
            ArrayElementKind::Mixed(kinds)
        });
    }
    array_scalar_kind(ty, udon_int).map(ArrayElementKind::Scalar)
}

/// `Promise<T>` or `Promise<T> | undefined`: an element that is `undefined` is an unset presence
/// flag, so both have the cell reference as the element. Why not `| null`: nothing stores a
/// `null` payload beside a cell.
pub(super) fn promise_element(
    checker: &mut Checker,
    ty: P<Type>,
    records: &records::Records,
) -> Option<ArrayElementKind> {
    let present = checker.get_non_nullable_type(ty);
    // Why the union test: an element typed only `undefined` or `null` has no members.
    if present != ty && ty.flags() == TypeFlags::Union && nullability::may_be_null(ty) {
        return None;
    }
    (records.builtin_type(checker, present)
        == Some(ValueType::builtin(crate::hir::BuiltinKind::Promise)))
    .then_some(ArrayElementKind::Promise)
}

fn reject_view_carrier(records: &records::Records, ty: P<Type>) -> Result<()> {
    if let Some(property) = records.refused_view_field(ty) {
        let field = property.name();
        typeudon_hir::bail_unsupported!(
            "record fields of an interface-view type are not supported (field {field:?})"
        );
    }
    Ok(())
}

/// What a call of the array method `signature` itself answers. Why not the signature's return
/// type alone: a call in an optional chain adds the chain's own `undefined` to it, which is the
/// answer of the chain around the call and no value the method gives. The methods asked here
/// answer an array, or what the callback returns, so absence that neither has is the chain's.
pub fn returned_type(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    chained: bool,
) -> P<Type> {
    let returned = checker.get_return_type_of_signature_exported(signature);
    if chained {
        checker.get_non_nullable_type(returned)
    } else {
        returned
    }
}

/// The type a `reduce` call returns. An unseeded call uses a scalar, or the plain-record
/// element's exact shape when the selected receiver and result agree.
#[allow(clippy::too_many_arguments)]
pub fn reduce_result(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    udon_int: Option<P<Type>>,
    seeded: bool,
    seedless_element: Option<ArrayElementKind>,
    target: arrays::Targets,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    callback: Option<P<Node>>,
    chained: bool,
) -> Option<ValueType> {
    let callback_admits_absence = callback.is_some_and(|callback| {
        let callback = checker.type_at(callback);
        let signatures =
            checker.get_signatures_of_type_exported(callback, tsrs_checker::SignatureKind::Call);
        signatures.iter().any(|&own| {
            let own = checker.get_return_type_of_signature_exported(own);
            checker.get_non_nullable_type(own) != own
        })
    });
    let returned = if callback_admits_absence {
        checker.get_return_type_of_signature_exported(signature)
    } else {
        returned_type(checker, signature, chained)
    };
    if let Some(result) = value_type(returned, udon_int)
        .ok()
        .filter(|result| matches!(result.payload, Some(PayloadKind::Scalar(_))))
    {
        return Some(result);
    }
    if !seeded {
        // Only an ordinary plain record that already has the receiver's checked layout
        // may use the first-element assignment as its initialization. A view, class,
        // nullable element or differently represented record is not this case.
        let Some(ArrayElementKind::Object(shape)) = seedless_element else {
            return None;
        };
        return records
            .matches_plain_record(checker, returned, udon_int, shape)
            .then(|| ValueType::object(shape));
    }
    if let Ok(kind) = array_kind(checker, returned, target, udon_int, source_shapes, records) {
        return Some(ValueType::array(kind));
    }
    stored_type(
        checker,
        returned,
        Position::Local,
        udon_int,
        target,
        source_shapes,
        records,
    )
    .ok()
    .filter(|result| {
        matches!(
            result.payload,
            Some(
                PayloadKind::Object(_)
                    | PayloadKind::View(_)
                    | PayloadKind::Map(_)
                    | PayloadKind::Builtin(typeudon_hir::BuiltinKind::Promise)
            )
        )
    })
}

/// The array type a `filter` call returns: the array of the overload that was chosen, which has
/// the narrowed element type when the callback is a type predicate.
pub fn filter_result(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    chained: bool,
) -> Option<ValueType> {
    let returned = returned_type(checker, signature, chained);
    array_kind(checker, returned, target, udon_int, source_shapes, records)
        .ok()
        .map(ValueType::array)
}

/// The array type a `map` call returns, when its elements are a supported kind. A callback that may
/// return `undefined` gives a result that stores it: the growth analysis counts the returned value,
/// and a later walk over the result asks for the proof that it has no hole, so a result that keeps
/// a hole of its source is refused there and not here.
pub fn map_result(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    chained: bool,
) -> Option<ValueType> {
    let returned = returned_type(checker, signature, chained);
    array_kind(checker, returned, target, udon_int, source_shapes, records)
        .ok()
        .map(ValueType::array)
}

/// The actual return type of a callback with one checked call signature.
pub(super) fn single_callback_return_type(
    checker: &mut Checker,
    callback: P<Type>,
) -> Option<P<Type>> {
    let signatures =
        checker.get_signatures_of_type_exported(callback, tsrs_checker::SignatureKind::Call);
    let [signature] = signatures[..] else {
        return None;
    };
    Some(checker.get_return_type_of_signature_exported(signature))
}

/// The one-level array a `flatMap` call returns: identical checked element
/// layouts for the callback's own array and the result, with no stored
/// `undefined`. Object arrays additionally require the actual return-storage
/// and element-origin proof after allocations are registered.
/// Why the callback's own return type is read and not only the result's element: a callback that
/// returns a plain element (`U | ReadonlyArray<U>` admits it) is not flattened, and a hole and a
/// stored `undefined` are one representation here, so an element that may be `undefined` is refused.
#[allow(clippy::too_many_arguments)]
pub fn flat_map_result(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    callback: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
    chained: bool,
) -> Option<ValueType> {
    let inner = single_callback_return_type(checker, callback)?;
    let returned = returned_type(checker, signature, chained);
    let plain = |checker: &mut Checker, ty: P<Type>| match array_kind(
        checker,
        ty,
        target,
        udon_int,
        source_shapes,
        records,
    )
    .ok()?
    {
        kind @ ArrayElementKind::Scalar(
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean,
        ) if !receiver_elements_admit_undefined(checker, ty, target, udon_int) => Some(kind),
        kind @ ArrayElementKind::Object(_)
            if checker.get_non_nullable_type(ty) == ty
                && !receiver_elements_admit_undefined(checker, ty, target, udon_int) =>
        {
            Some(kind)
        }
        _ => None,
    };
    let (flattened, result) = (plain(checker, inner)?, plain(checker, returned)?);
    (flattened == result).then(|| ValueType::array(result))
}

/// Whether the elements of the array type `ty` may be `undefined` themselves. A hole cannot be
/// told from such an element, and the two behave differently in `forEach`. An array of null holes
/// counts as one: a `null` is present while an absent slot of a result array is a hole, and the
/// two are not told apart there.
pub fn array_elements_admit_undefined(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
) -> bool {
    receiver_elements_admit_undefined(checker, ty, target, udon_int)
        || arrays::element_leaf(checker, ty, target).is_ok_and(|(leaf, depth)| {
            depth == 0
                && holed_scalar(leaf, udon_int)
                    .is_some_and(|(_, null, undefined)| null && !undefined)
        })
}

/// The same for an array that a callback walks: its `null`s are stored elements the callback
/// visits, and the array cannot hold `undefined`, so null holes do not count.
pub fn receiver_elements_admit_undefined(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
) -> bool {
    match arrays::element_leaf(checker, ty, target) {
        Ok((leaf, depth)) => {
            depth == 0
                && (nullability::may_be_undefined(leaf)
                    || value_type(leaf, udon_int).is_ok_and(|element| element.undefined))
        }
        // An interface that extends `Array`, as a match array does, states its element only as
        // its number index.
        Err(_) => checker
            .get_index_type_of_type(ty, checker.number_type)
            .is_some_and(nullability::may_be_undefined),
    }
}

pub fn native_list_refusal(checker: &mut Checker, ty: P<Type>) -> anyhow::Error {
    typeudon_hir::Unsupported::reject(format!(
        "`{}` has no supported representation yet: `UdonList` is recognised but the backend does not lower it",
        checker.type_to_string_exported(ty)
    ))
}

pub fn array_kind(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    records: &records::Records,
) -> Result<ArrayElementKind> {
    let layouts = Layouts::Laid(source_shapes);
    array_kind_in(checker, ty, target, udon_int, layouts, records)
}

fn array_kind_in(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<ArrayElementKind> {
    if records.is_regexp_match_array(checker.get_non_nullable_type(ty)) {
        return Ok(ArrayElementKind::Scalar(ScalarKind::String));
    }
    let (_, kind, depth) = array_leaf_layout(checker, ty, target, udon_int, layouts, records)?;
    kind.nested(depth).ok_or_else(|| {
        typeudon_hir::Unsupported::reject("array nesting depth exceeds representation".to_string())
    })
}

/// The canonical leaf and carrier of an array, after authenticating the
/// layouts of every distinct checker-identical fixed tuple element.
pub(super) fn array_leaf_layout(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<(P<Type>, ArrayElementKind, u32)> {
    let mut equivalent = Vec::new();
    let (leaf, depth) =
        arrays::element_leaf_with_equivalents(checker, ty, target, |other| equivalent.push(other))?;
    let kind = array_leaf_kind(checker, leaf, target, udon_int, layouts, records)?;
    for other in equivalent {
        typeudon_hir::ensure_supported!(
            array_leaf_kind(checker, other, target, udon_int, layouts, records)? == kind,
            "the checked-identical tuple elements do not have the same canonical array element layout"
        );
    }
    Ok((leaf, kind, depth))
}

const MAX_INDEX_SIGNATURE_DEPTH: usize = 32;
// Why a visit budget as well: an interface with two self-instantiating fields doubles the distinct
// types per level, so the depth bound alone still allows billions of visits.
const MAX_INDEX_SIGNATURE_VISITS: usize = 512;

/// The first field, as a dotted path, whose present type has a string index signature.
fn index_signature_field(
    checker: &mut Checker,
    ty: P<Type>,
    records: &records::Records,
    seen: &mut Vec<P<Type>>,
    depth: usize,
) -> Option<String> {
    // Why a depth bound besides the identity check: `interface Scope<T> { child?: Scope<{ parent: T }> }`
    // instantiates a new type at every level, so `seen` never repeats and the walk would not end.
    // The caller rejects the record either way; the bound only decides whether the message names a field.
    if seen.contains(&ty)
        || depth >= MAX_INDEX_SIGNATURE_DEPTH
        || seen.len() >= MAX_INDEX_SIGNATURE_VISITS
    {
        return None;
    }
    seen.push(ty);
    for property in checker.get_properties_of_type_exported(ty) {
        let field = super::element_types::symbol_type(checker, *property);
        let mut members = Vec::new();
        flatten_members(field, &mut members);
        for member in members {
            // Why every admitted storage type is skipped: an authenticated native type such as
            // `DataDictionary`, a project class and an interface view may declare a string index
            // signature and are supported storage, so only the record that failed is blamed.
            if member.flags() != TypeFlags::Object
                || records.builtin_type(checker, member).is_some()
                || records.view_type(member).is_some()
                || records.known_shape(member).is_some()
            {
                continue;
            }
            // Why only a string key: an array or a typed array carries a numeric index signature
            // of its own, which is supported storage and not the dictionary.
            if checker
                .get_index_infos_of_type_exported(member)
                .iter()
                .any(|info| {
                    info.key_type()
                        .flags()
                        .intersects(TypeFlags::String | TypeFlags::TemplateLiteral)
                })
            {
                return Some(property.name().to_string());
            }
            if let Some(inner) = index_signature_field(checker, member, records, seen, depth + 1) {
                return Some(format!("{}.{inner}", property.name()));
            }
        }
    }
    None
}

// A union or an intersection (`Record<string, number> & { version: number }`) holds the
// dictionary as one of its members, and either may nest in the other.
fn flatten_members(ty: P<Type>, out: &mut Vec<P<Type>>) {
    if matches!(ty.flags(), TypeFlags::Union | TypeFlags::Intersection) {
        for member in ty.types() {
            flatten_members(*member, out);
        }
    } else {
        out.push(ty);
    }
}

/// The first property of `ty` whose type is `any`.
fn any_property(checker: &mut Checker, ty: P<Type>) -> Option<String> {
    let properties = checker.get_properties_of_type_exported(ty).to_vec();
    properties.into_iter().find_map(|property| {
        checker
            .get_type_of_symbol_exported(property)
            .flags()
            .intersects(TypeFlags::Any)
            .then(|| property.name().to_string())
    })
}

// Calling `array_kind` directly for every object type nothing else claimed would reject a
// `Promise`, a `Set` or a tuple as a malformed array, and the author would look for an array that
// is not there; this names the type instead.
fn canonical_array_kind(
    checker: &mut Checker,
    ty: P<Type>,
    target: arrays::Targets,
    udon_int: Option<P<Type>>,
    layouts: Layouts<'_>,
    records: &records::Records,
) -> Result<ArrayElementKind> {
    if !arrays::is_canonical(ty, target) {
        arrays::reject_unsupported_tuple(checker, ty)?;
        // Why name it: the class declares an index signature, so the generic refusal below would
        // tell the author to use a Map for a type that is a supported library list in Node.
        if records.is_native_list(ty) {
            return Err(native_list_refusal(checker, ty));
        }
        // Why not a Map behind `Record<string, V>`: in Node an object with an index signature also
        // answers for the names it inherits (`r["toString"]` is a function and `"toString" in r`
        // is true), which a map cannot reproduce for a key that is not known at compile time.
        // Why name `Map<number, V>`: a number is no name of `Object.prototype`, so the refusal is not
        // that of a string key; the table is not a record because a missing key reads `undefined`,
        // which `V` for `table[key]` would hide, and a map says it in its type.
        typeudon_hir::ensure_supported!(
            !checker
                .get_index_infos_of_type_exported(ty)
                .iter()
                .any(|info| info.key_type().flags() == TypeFlags::Number),
            "`{}` has no supported representation: a read of an absent key is `undefined` in Node, which the type `V` of `table[key]` does not say; use `Map<number, V>`",
            checker.type_to_string_exported(ty)
        );
        typeudon_hir::ensure_supported!(
            checker.get_index_infos_of_type_exported(ty).is_empty(),
            "`{}` has no supported representation: an object with an index signature also answers for the members it inherits from Object.prototype (`r[\"toString\"]` is a function in Node), which a map cannot reproduce; use `Map<string, V>` or a key type of string literals",
            checker.type_to_string_exported(ty)
        );
        // Why name the field: the record itself is a plain object, so the generic message below
        // would send the author to look for a missing class or record when the cause is one field
        // whose type has an index signature.
        if let Some(field) = index_signature_field(checker, ty, records, &mut Vec::new(), 0) {
            typeudon_hir::bail_unsupported!(
                "`{}` has no supported representation: field `{field}` has an index signature, and an object with an index signature also answers for the members it inherits from Object.prototype (`r[\"toString\"]` is a function in Node), which a map cannot reproduce; use `Map<string, V>` or a key type of string literals for it",
                checker.type_to_string_exported(ty)
            );
        }
        // Why not the generic message below: a function type is never a storage type, and the
        // author who wrote `(...xs: T[]) => R` looks for the rest parameter as the cause, not for
        // a missing class or record.
        typeudon_hir::ensure_supported!(
            !checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .iter()
                .any(|signature| signature.has_rest_parameter()),
            "`{}` has no supported representation: a function value whose type has a rest parameter cannot be stored, because the packing of its trailing arguments into an array has no function-value representation",
            checker.type_to_string_exported(ty)
        );
        // Why name the property: `IteratorResult<T>` leaves the type of the returned value to a
        // default of `any`, which the author never wrote and the generic message does not show.
        if let Some(property) = any_property(checker, ty) {
            typeudon_hir::bail_unsupported!(
                "`{}` has no supported representation: any types are unsupported in project source, and its property `{property}` is `any`, written or by the default of a type argument; write every type argument (for example `IteratorResult<T, undefined>` instead of `IteratorResult<T>`)",
                checker.type_to_string_exported(ty)
            );
        }
        typeudon_hir::bail_unsupported!(
            "`{}` has no supported representation: an object type must be a class, an interface that a class implements, a record of supported fields, a Map, or the canonical Array or ReadonlyArray of one supported element kind",
            checker.type_to_string_exported(ty)
        );
    }
    array_kind_in(checker, ty, target, udon_int, layouts, records)
}

/// A union of `UdonInt` and bigint literals only.
pub fn is_int_literal_union(ty: P<Type>, udon_int: Option<P<Type>>) -> bool {
    ty.flags() == TypeFlags::Union
        && ty
            .types()
            .iter()
            .any(|member| is_udon_int(*member, udon_int))
        && ty.types().iter().all(|member| {
            is_udon_int(*member, udon_int) || member.flags() == TypeFlags::BigIntLiteral
        })
}

/// The combined checked scalar-brand registry. UdonInt has its own
/// historical canonical declaration; all other brands use Records.
pub fn registered_brand(
    ty: P<Type>,
    udon_int: Option<P<Type>>,
    records: &super::records::Records,
) -> Option<ScalarKind> {
    records
        .branded_scalar(ty)
        .or_else(|| is_udon_int(ty, udon_int).then_some(ScalarKind::UdonInt))
}

pub fn is_udon_int(ty: P<Type>, expected: Option<P<Type>>) -> bool {
    let Some(expected) = expected else {
        return false;
    };
    ty == expected
        || (ty.flags() == TypeFlags::Intersection
            && expected.flags() == TypeFlags::Intersection
            && ty.types().len() == expected.types().len()
            && ty.types().iter().all(|t| expected.types().contains(t)))
}

/// `T | null` for a type the SDK holds by reference: the declared spelling of a value that may be no
/// object. The reference itself carries the null, so the value keeps one payload slot.
pub(super) fn nullable_external(
    checker: &mut Checker,
    ty: P<Type>,
    native_types: &[(P<Type>, NativeKind)],
) -> Option<ValueType> {
    if !ty.flags().intersects(TypeFlags::Union) {
        return None;
    }
    let mut present = None;
    for member in ty.types() {
        if nullability::is_null(*member) {
            continue;
        }
        if present.replace(*member).is_some() {
            return None;
        }
    }
    let kind = native_kind(checker, present?, native_types)?;
    kind.is_reference().then(|| ValueType {
        null: true,
        ..ValueType::native(kind)
    })
}

pub fn native_kind(
    checker: &mut Checker,
    ty: P<Type>,
    native_types: &[(P<Type>, NativeKind)],
) -> Option<NativeKind> {
    for (expected, kind) in native_types {
        if !matches!(kind, NativeKind::List) && ty == *expected {
            return Some(*kind);
        }
        if *kind == NativeKind::List
            && ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && ty.target() == Some(*expected)
        {
            let args = crate::type_arguments(checker, ty);
            // Why the union only: `Add` takes any token, so a list of one arm would hold others.
            if let [element] = args
                && element.flags() == TypeFlags::Union
                && native_types
                    .iter()
                    .any(|(token, kind)| *kind == NativeKind::Token && token == element)
            {
                return Some(*kind);
            }
        }
    }
    // A narrowed `DataToken` is a union of some of its arms.
    if ty.flags() == TypeFlags::Union
        && ty.types().iter().all(|arm| {
            native_types
                .iter()
                .any(|(token, kind)| *kind == NativeKind::Token && token == arm)
        })
    {
        return Some(NativeKind::Token);
    }
    None
}
