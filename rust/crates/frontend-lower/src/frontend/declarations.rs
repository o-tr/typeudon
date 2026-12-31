use super::*;
use crate::check::SourceOffset;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::Site;

pub(super) fn callable<'a, 'b>(
    function: &'b Function<'a>,
    optional_parameters: &HashSet<SourceOffset>,
    signature: &'b check::MethodSignature,
    kind: catalog::CallableKind,
) -> Result<catalog::Callable<'a, 'b>> {
    typeudon_hir::ensure_supported!(
        !function.declare
            && !function.generator
            && function.this_param.is_none()
            && function.type_parameters.is_none(),
        "callables cannot be ambient, generators, or generic"
    );
    let mut parameters = Vec::new();
    for parameter in &function.params.items {
        typeudon_hir::ensure_supported!(
            parameter.decorators.is_empty() && !parameter.has_modifier(),
            "only ordinary scalar parameters are supported"
        );
        let BindingPattern::BindingIdentifier(identifier) = &parameter.pattern else {
            typeudon_hir::bail_unsupported!("parameter destructuring is unsupported");
        };
        let initialization = if let Some(expression) = &parameter.initializer {
            catalog::ParameterInit::Default(expression)
        } else if parameter.optional
            || optional_parameters.contains(&SourceOffset(parameter.span.start))
        {
            catalog::ParameterInit::Optional
        } else {
            catalog::ParameterInit::Required
        };
        parameters.push(catalog::Parameter {
            name: identifier.name.as_str(),
            initialization,
            rest: false,
        });
    }
    if let Some(rest) = &function.params.rest {
        typeudon_hir::ensure_supported!(
            kind != catalog::CallableKind::Constructor,
            "a constructor takes no rest parameter"
        );
        let BindingPattern::BindingIdentifier(identifier) = &rest.rest.argument else {
            typeudon_hir::bail_unsupported!("a rest parameter is a plain name");
        };
        parameters.push(catalog::Parameter {
            name: identifier.name.as_str(),
            initialization: catalog::ParameterInit::Required,
            rest: true,
        });
    }
    let Some(body) = &function.body else {
        typeudon_hir::bail_unsupported!("callables require a body")
    };
    typeudon_hir::ensure_supported!(
        typeudon_frontend_registration::shared::directives_are_inert(&body.directives),
        "callable directives are unsupported"
    );
    ensure!(
        signature.parameters.len() == parameters.len(),
        "callable signature parameter count mismatch"
    );
    Ok(catalog::Callable {
        body,
        parameters,
        signature,
        padding: Vec::new(),
        kind,
        private_instance_method: false,
        object_fields: None,
        object_shape: None,
    })
}

// A type assertion is not a numeric conversion. Only exact literal defaults
// can enter Single heap storage without changing original Node initialization.
pub(super) fn serialized_single_default<'a, 'b>(
    initializer: catalog::FieldInitializer<'a, 'b>,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    let catalog::FieldInitializer::ScalarLiteral(h::ScalarKind::Number, bits) = initializer else {
        return Ok(initializer);
    };
    let value = f64::from_bits(u64::from_str_radix(&bits, 16)?);
    let single = value as f32;
    typeudon_hir::ensure_supported!(
        f64::from(single).to_bits() == value.to_bits(),
        "serialized Single defaults require an exactly representable numeric literal"
    );
    Ok(catalog::FieldInitializer::ScalarLiteral(
        h::ScalarKind::Single,
        format!("{:08x}", single.to_bits()),
    ))
}

/// Heap value of a `!` serialized field before the Inspector assigns it. It is never a proof
/// assumption: the declaration states no value, so any default would be arbitrary.
pub(super) fn inspector_default<'a, 'b>(
    ty: h::ValueType,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    use catalog::FieldInitializer::{Null, ScalarLiteral};
    use h::{NativeKind, PayloadKind, ScalarKind};
    Ok(match ty.payload {
        Some(PayloadKind::Scalar(ScalarKind::Number)) => {
            ScalarLiteral(ScalarKind::Number, format!("{:016x}", 0f64.to_bits()))
        }
        Some(PayloadKind::Scalar(ScalarKind::Single)) => {
            ScalarLiteral(ScalarKind::Single, format!("{:08x}", 0f32.to_bits()))
        }
        Some(PayloadKind::Scalar(
            kind @ (ScalarKind::UdonInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonUInt
            | ScalarKind::UdonULong
            | ScalarKind::UdonByte),
        )) => ScalarLiteral(kind, "0".to_owned()),
        Some(PayloadKind::Scalar(ScalarKind::Boolean)) => {
            ScalarLiteral(ScalarKind::Boolean, "false".to_owned())
        }
        Some(
            PayloadKind::Scalar(ScalarKind::String)
            | PayloadKind::TypedArray(_)
            | PayloadKind::Native(NativeKind::External(_)),
        ) => Null,
        _ => typeudon_hir::bail_unsupported!(
            "serialized field type has no supported Inspector storage representation"
        ),
    })
}

pub(super) fn field_initializer<'a, 'b>(
    expression: &'b Expression<'a>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
    generated: &crate::tsnormalize::Bindings,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    field_initializer_in_domain(expression, checked, ty, generated, true)
}

fn field_initializer_in_domain<'a, 'b>(
    expression: &'b Expression<'a>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
    generated: &crate::tsnormalize::Bindings,
    allow_ordinary_default: bool,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    // Why a runtime store for a union of primitive kinds: its cell holds a box that no heap
    // literal can describe.
    if matches!(
        ty.payload,
        Some(
            h::PayloadKind::Unknown | h::PayloadKind::OpaqueNonThenable | h::PayloadKind::Mixed(_)
        )
    ) {
        return Ok(catalog::FieldInitializer::Runtime(expression, ty));
    }
    match expression {
        Expression::CallExpression(call)
            if ty == h::ValueType::native_array(h::NativeArrayKind::Byte)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.native_byte_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member)) == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if ty == h::ValueType::native_array(h::NativeArrayKind::Int32)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.int32_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member)) == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if ty == h::ValueType::native_array(h::NativeArrayKind::Boolean)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.boolean_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member)) == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if ty == h::ValueType::native_array(h::NativeArrayKind::Single)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.single_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member)) == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if ty == h::ValueType::native_array(h::NativeArrayKind::Int64)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.int64_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member)) == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if matches!(ty.payload, Some(h::PayloadKind::NativeArray(_)))
                && checked.arrays.native_array_factories.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_call(call),
                ) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if ty == h::ValueType::typed_array(h::TypedArrayKind::Uint8)
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if checked.host_calls.byte_array_calls.get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                        == Some(&h::ByteArrayCall::Create)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::CallExpression(call)
            if matches!(ty.payload, Some(h::PayloadKind::TypedArray(_)))
                && checked.arrays.typed_array_literals.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(call.span),
                ) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::NewExpression(new)
            if matches!(ty.payload, Some(h::PayloadKind::TypedArray(_)))
                && (checked.arrays.typed_array_constructors.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_new(new),
                ) || checked.arrays.typed_array_literals.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(new.span),
                )) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        // `new UdonList<E>()` builds the descriptor the field holds.
        Expression::NewExpression(new)
            if matches!(ty.payload, Some(h::PayloadKind::List(_)))
                && checked
                    .arrays
                    .list_constructors
                    .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_new(new)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::NewExpression(_) | Expression::ObjectExpression(_)
            if matches!(ty.payload, Some(h::PayloadKind::View(_))) =>
        {
            let Some(h::PayloadKind::View(view)) = ty.payload else {
                unreachable!()
            };
            // A record and a constructed instance both need a concrete layout
            // registered for this exact view, including when stored in an array.
            let facts = &checked.object_facts;
            let shape = match expression {
                Expression::NewExpression(new) => facts
                    .object_new_shapes
                    .get(&InstancePosition::from_oxc(new.span.start)),
                Expression::ObjectExpression(object) => {
                    record_literal(object, checked)?;
                    facts.record_literals.get(&Site::of_oxc_span(object.span))
                }
                _ => unreachable!(),
            };
            typeudon_hir::ensure_supported!(
                shape.is_some_and(|shape| checked.view_facts.views[&view]
                    .implementations
                    .contains_key(shape)),
                "interface field initializer requires a known implementation"
            );
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        // `new Map()` / `new Set()` (with the literal entries of a constructor list) builds the
        // collection the field holds.
        Expression::NewExpression(new)
            if matches!(ty.payload, Some(h::PayloadKind::Map(_)))
                && checked.host_calls.map_constructors.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(new.span),
                ) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        // A numeric-index object literal builds its map, as `new Map(..)` does.
        Expression::ObjectExpression(object)
            if checked.host_calls.table_literals.contains_key(
                &typeudon_frontend_registration::site::Site::of_oxc_span(object.span),
            ) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::NewExpression(new)
            if matches!(ty.payload, Some(h::PayloadKind::Native(_)))
                && checked.host_calls.native_constructors.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_span(new.span),
                ) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::RegExpLiteral(_) if matches!(ty.payload, Some(h::PayloadKind::Object(_))) => {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::NewExpression(new)
            if matches!(ty.payload, Some(h::PayloadKind::Object(_)))
                && checked
                    .regexp_value_constructions
                    .contains(&Site::of_oxc_new(new)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::StaticMemberExpression(member)
            if matches!(ty.payload, Some(h::PayloadKind::Native(_)))
                && checked
                    .host_calls
                    .native_members
                    .contains_key(&typeudon_frontend_registration::site::Site::of_oxc(member)) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        // Why only a field of the same object: TypeScript rejects reading a field that is
        // initialized later (TS2729), so the one read here is the reference the earlier field
        // already holds, and the two fields then share it as they do in ECMAScript.
        Expression::StaticMemberExpression(member)
            if matches!(member.object, Expression::ThisExpression(_))
                && matches!(ty.payload, Some(h::PayloadKind::Object(_))) =>
        {
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        // `this.first()` runs the method of the same behaviour once, before the first event. Why
        // only a scalar result and literal or field arguments: the initializer then names no value
        // but the method's own, and `check_runtime_field_calls` decides on the lowered program whether the
        // method reads only what Node has initialized by then.
        Expression::CallExpression(call)
            if matches!(ty.payload, Some(h::PayloadKind::Scalar(_)))
                && !call.optional
                && matches!(&call.callee, Expression::StaticMemberExpression(member)
                    if matches!(member.object, Expression::ThisExpression(_)) && !member.optional)
                && checked
                    .project_calls
                    .method_calls
                    .contains_key(&Site::of_oxc_call(call)) =>
        {
            method_call_initializer(call, expression, checked, ty)
        }
        Expression::ParenthesizedExpression(inner) => field_initializer_in_domain(
            &inner.expression,
            checked,
            ty,
            generated,
            allow_ordinary_default,
        ),
        Expression::TSAsExpression(inner) => {
            field_initializer_in_domain(&inner.expression, checked, ty, generated, false)
        }
        Expression::TSSatisfiesExpression(inner) => {
            field_initializer_in_domain(&inner.expression, checked, ty, generated, false)
        }
        Expression::TSTypeAssertion(inner) => {
            field_initializer_in_domain(&inner.expression, checked, ty, generated, false)
        }
        Expression::TSNonNullExpression(inner) => {
            field_initializer_in_domain(&inner.expression, checked, ty, generated, false)
        }
        Expression::ObjectExpression(object)
            if matches!(ty.payload, Some(h::PayloadKind::Object(_))) =>
        {
            record_literal(object, checked)?;
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::ArrayExpression(array)
            if matches!(ty.payload, Some(h::PayloadKind::ExternalArray(..))) =>
        {
            typeudon_hir::ensure_supported!(
                array.elements.is_empty(),
                "an Inspector-filled array of Unity objects or strings takes its contents from the Inspector, so its default must be `[]`"
            );
            Ok(catalog::FieldInitializer::Null)
        }
        // `UdonArray.empty<T>()` is the Node-side default of a fixed Inspector array; the
        // Inspector supplies the Udon value, so no initializer is emitted.
        Expression::CallExpression(call)
            if matches!(
                ty.payload,
                Some(h::PayloadKind::ExternalArray(
                    _,
                    h::ExternalArrayReads::Native
                ))
            ) =>
        {
            udon_array_default(call, checked)
        }
        // A tuple of different element types is a record whose positions are its fields.
        Expression::ArrayExpression(array)
            if matches!(ty.payload, Some(h::PayloadKind::Object(_))) =>
        {
            for item in &array.elements {
                let value = item.as_expression().ok_or_else(|| {
                    anyhow::anyhow!("a tuple field initializer takes plain elements")
                })?;
                field_literal(value, checked)?;
            }
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::ArrayExpression(array) => {
            let Some(h::PayloadKind::Array(element)) = ty.payload else {
                typeudon_hir::bail_unsupported!(
                    "behaviour array fields require a supported array carrier"
                );
            };
            if let Err(error) = array_field_literal(array, element, checked, generated) {
                return ordinary_array_initializer(expression, ty).ok_or(error);
            }
            Ok(catalog::FieldInitializer::Runtime(expression, ty))
        }
        Expression::NullLiteral(_) => {
            // Node would run with null, where an array is read as empty: the two differ.
            typeudon_hir::ensure_supported!(
                !matches!(ty.payload, Some(h::PayloadKind::ExternalArray(..))),
                "an Inspector-filled array of Unity objects or strings takes its contents from the Inspector, so its default must be `[]`, not null"
            );
            Ok(catalog::FieldInitializer::Null)
        }
        Expression::Identifier(id)
            if checked.references.undefined_references.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_ident(id),
            ) =>
        {
            Ok(catalog::FieldInitializer::Undefined)
        }
        _ if allow_ordinary_default => ordinary_field_default(expression, checked, ty, generated),
        _ => scalar_field_initializer(expression, checked, ty),
    }
}

/// Keep the original diagnostic when neither the literal nor the checked
/// ordinary default can supply this field. Propagate internal errors unchanged.
fn ordinary_field_default<'a, 'b>(
    expression: &'b Expression<'a>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
    generated: &crate::tsnormalize::Bindings,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    scalar_field_initializer(expression, checked, ty).or_else(|error| {
        if error.downcast_ref::<typeudon_hir::Unsupported>().is_none() {
            return Err(error);
        }
        match generated.ordinary_field_default(checked, expression, ty) {
            Some(check::FieldDefault::Literal(kind, text)) => {
                Ok(catalog::FieldInitializer::ScalarLiteral(kind, text))
            }
            Some(check::FieldDefault::Runtime) => {
                Ok(catalog::FieldInitializer::Runtime(expression, ty))
            }
            None => Err(error),
        }
    })
}

/// `this.first()` as a field initializer: the scalar result of a method of the same behaviour.
fn method_call_initializer<'a, 'b>(
    call: &'b CallExpression<'a>,
    expression: &'b Expression<'a>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    for argument in &call.arguments {
        let value = argument.as_expression().ok_or_else(|| {
            anyhow::anyhow!("a method call field initializer takes plain arguments")
        })?;
        // Why a field read is allowed: whether the field is one that Node has initialized
        // by then is decided on the lowered program.
        if !matches!(value, Expression::StaticMemberExpression(member)
            if matches!(member.object, Expression::ThisExpression(_)) && !member.optional)
        {
            field_literal(value, checked)?;
        }
    }
    Ok(catalog::FieldInitializer::Runtime(expression, ty))
}

/// `UdonArray.empty<T>()` as the default of an Inspector-filled array.
fn udon_array_default<'a, 'b>(
    call: &CallExpression<'a>,
    checked: &check::CheckedSource,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    // Only the factory itself is dropped: any other receiver or callee could run host
    // effects that Node performs and the Inspector slot would not.
    let direct = matches!(
        &call.callee,
        Expression::StaticMemberExpression(member)
            if checked
                .host_calls
                .udon_array_empty_calls
                .contains(&typeudon_frontend_registration::site::Site::of_oxc(member))
                && !member.optional
                && matches!(&member.object, Expression::Identifier(_))
    );
    typeudon_hir::ensure_supported!(
        direct && call.arguments.is_empty() && !call.optional,
        "an Inspector-filled `UdonArray` field takes `UdonArray.empty<T>()` as its default"
    );
    Ok(catalog::FieldInitializer::Null)
}

/// An initializer that is none of the runtime forms: a literal, or an ordinary array expression.
fn scalar_field_initializer<'a, 'b>(
    expression: &'b Expression<'a>,
    checked: &check::CheckedSource,
    ty: h::ValueType,
) -> Result<catalog::FieldInitializer<'a, 'b>> {
    if let Some(units) = lone_surrogate_literal(expression) {
        return Ok(catalog::FieldInitializer::LoneSurrogateString(units));
    }
    if let Some(initializer) = ordinary_array_initializer(expression, ty) {
        return Ok(initializer);
    }
    let (kind, value) = field_literal(expression, checked).map_err(|error| {
        let error = error.context(format!(
            "field initializer ({})",
            match expression {
                Expression::StaticMemberExpression(member) => format!(
                    "{}.{}",
                    match &member.object {
                        Expression::Identifier(id) => id.name.as_str().to_owned(),
                        _ => "?".to_owned(),
                    },
                    member.property.name
                ),
                _ => "other".to_owned(),
            }
        ));
        let span = oxc_span::GetSpan::span(expression);
        h::in_construct(
            error,
            "field initializer",
            h::Origin {
                start: span.start,
                end: span.end,
            },
        )
    })?;
    Ok(catalog::FieldInitializer::ScalarLiteral(kind, value))
}

/// An array-typed field initialized by an ordinary expression (`new Array(64).fill(0)`, `[...xs]`,
/// `xs.concat(ys)`) is evaluated once before the first event, as Node evaluates it at construction.
/// Whether the project code it runs matches Node's declaration order is decided on the lowered
/// program by `check_runtime_field_calls`.
fn ordinary_array_initializer<'a, 'b>(
    expression: &'b Expression<'a>,
    ty: h::ValueType,
) -> Option<catalog::FieldInitializer<'a, 'b>> {
    // Why records and arrays of them are admitted only through an expression and not a layout of
    // their own: the array is built by the same code a method would run, so its aliases, holes and
    // evaluation order are the ones Node has. Why not nullable, view or host elements: those keep
    // the literal-only rule, which starts them empty and fills them in a method.
    fn plain(element: h::ArrayElementKind) -> bool {
        match element {
            h::ArrayElementKind::NullOnly
            | h::ArrayElementKind::Scalar(_)
            | h::ArrayElementKind::Int32Number
            | h::ArrayElementKind::Int64BigInt => true,
            h::ArrayElementKind::Object(_) => true,
            h::ArrayElementKind::Array(inner) => plain(inner.element()),
            _ => false,
        }
    }
    // Why an array of arrays must be written with array literals all the way down: an inner array
    // built another way (`new Array<T>(n)`, a call) may hold holes, and what the analyses know of
    // the density of the outer array's elements then differs from the literal case.
    fn literals_down(expression: &Expression<'_>, element: h::ArrayElementKind) -> bool {
        let Expression::ArrayExpression(array) = expression.get_inner_expression() else {
            return false;
        };
        let h::ArrayElementKind::Array(inner) = element else {
            return true;
        };
        array.elements.iter().all(|item| {
            item.as_expression()
                .is_some_and(|item| literals_down(item, inner.element()))
        })
    }
    let admitted = match ty.payload {
        Some(h::PayloadKind::Array(element)) => {
            plain(element)
                && (!matches!(element, h::ArrayElementKind::Array(_))
                    || literals_down(expression, element))
        }
        Some(h::PayloadKind::TypedArray(_)) => true,
        _ => false,
    };
    admitted.then_some(catalog::FieldInitializer::Runtime(expression, ty))
}

/// The code units of a string literal, possibly parenthesized or asserted, that holds a lone
/// surrogate. `field_literal` keeps its text in a `String`, which cannot hold one.
fn lone_surrogate_literal(expression: &Expression<'_>) -> Option<std::sync::Arc<[u16]>> {
    match expression.get_inner_expression() {
        Expression::StringLiteral(value) if value.value.as_str().is_none() => {
            Some(value.value.encode_utf16().collect())
        }
        _ => None,
    }
}

fn has_function_site<K>(
    facts: &HashMap<crate::check::SourceSpan, K>,
    span: oxc_span::Span,
) -> bool {
    facts
        .keys()
        .any(|site| site.start == span.start && site.end == span.end)
}

fn has_instance_function_site<K>(
    facts: &HashMap<typeudon_frontend_registration::site::InstanceSpan, K>,
    span: oxc_span::Span,
) -> bool {
    typeudon_frontend_registration::site::InstanceSpan::from_oxc(span)
        .is_some_and(|site| facts.contains_key(&site))
}

/// Whether a record field value is a checked function value, which the closure passes lower to
/// its tag or view object.
fn function_record_value(expression: &Expression<'_>, checked: &check::CheckedSource) -> bool {
    let expression = expression.get_inner_expression();
    let span = expression.span();
    match expression {
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
            has_function_site(&checked.function_tags.functions, span)
                || has_instance_function_site(&checked.function_tags.closure_functions, span)
        }
        // A closure view is an object of a generated class, built where the arrow was written.
        Expression::NewExpression(_) => {
            has_instance_function_site(&checked.function_tags.closure_functions, span)
        }
        Expression::Identifier(_) => {
            has_function_site(&checked.function_tags.named, span)
                || has_instance_function_site(&checked.function_tags.closure_named, span)
        }
        Expression::ConditionalExpression(conditional) => {
            function_record_value(&conditional.consequent, checked)
                && function_record_value(&conditional.alternate, checked)
        }
        Expression::LogicalExpression(logical) => {
            function_record_value(&logical.left, checked)
                && function_record_value(&logical.right, checked)
        }
        Expression::SequenceExpression(sequence) => sequence
            .expressions
            .last()
            .is_some_and(|last| function_record_value(last, checked)),
        _ => false,
    }
}

/// A record initializer runs as a single expression. An array with a registered element
/// layout (including a homogeneous tuple) must reach record construction intact: its elements
/// run in property order and `check_runtime_field_calls` checks their dependencies.
fn record_literal(
    object: &oxc_ast::ast::ObjectExpression<'_>,
    checked: &check::CheckedSource,
) -> Result<()> {
    use oxc_ast::ast::{ObjectPropertyKind, PropertyKind};
    for property in &object.properties {
        let ObjectPropertyKind::ObjectProperty(property) = property else {
            typeudon_hir::bail_unsupported!("record field initializers cannot spread")
        };
        typeudon_hir::ensure_supported!(
            property.kind == PropertyKind::Init && !property.method && !property.computed,
            "record field initializers take plain `name: value` properties"
        );
        let site = Site::of_oxc_expr(property.value.get_inner_expression());
        if !checked.arrays.array_types.contains_key(&site)
            && !function_record_value(&property.value, checked)
        {
            field_literal(&property.value, checked)?;
        }
    }
    Ok(())
}

/// Oxc parses every radix into decimal digits; issue the canonical HIR
/// literal without losing its mathematical sign or arbitrary precision.
pub(super) fn bigint_decimal(
    value: &BigIntLiteral<'_>,
    negative: bool,
) -> Result<h::literals::BigIntLiteral> {
    h::literals::BigIntLiteral::from_decimal_digits(value.value.as_str(), negative)
        .ok_or_else(|| anyhow::anyhow!("invalid BigInt digits"))
}

fn field_literal(
    expression: &Expression<'_>,
    checked: &check::CheckedSource,
) -> Result<(h::ScalarKind, String)> {
    use h::ScalarKind;
    use oxc_syntax::operator::UnaryOperator;
    match expression {
        Expression::ParenthesizedExpression(inner) => field_literal(&inner.expression, checked),
        Expression::TSAsExpression(inner) => field_literal(&inner.expression, checked),
        Expression::TSSatisfiesExpression(inner) => field_literal(&inner.expression, checked),
        Expression::TSTypeAssertion(inner) => field_literal(&inner.expression, checked),
        Expression::TSNonNullExpression(inner) => field_literal(&inner.expression, checked),
        Expression::BigIntLiteral(value) => {
            if let Some(value) = checked.literals.udon_ulong_literals.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span),
            ) {
                Ok((ScalarKind::UdonULong, value.to_string()))
            } else if let Some(value) = checked.literals.udon_uint_literals.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span),
            ) {
                Ok((ScalarKind::UdonUInt, value.to_string()))
            } else if let Some(value) = checked.literals.udon_long_literals.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span),
            ) {
                Ok((ScalarKind::UdonLong, value.to_string()))
            } else if let Some(value) = checked.literals.udon_int_literals.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span),
            ) {
                Ok((ScalarKind::UdonInt, value.to_string()))
            } else {
                Ok((
                    ScalarKind::BigInt,
                    bigint_decimal(value, false)?.into_text(),
                ))
            }
        }
        // A constant of `Math` or `Number` is the number the checker found the global to name.
        Expression::StaticMemberExpression(member)
            if checked.references.global_number_references.contains_key(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(member.span),
            ) =>
        {
            let value = checked.references.global_number_references
                [&typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(member.span)];
            Ok((ScalarKind::Number, format!("{:016x}", value.to_bits())))
        }
        // An entry of a readonly constant table is the literal written in the table.
        Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) => {
            let entry = match expression {
                // Why both tables: a pass before lowering writes `table["a-b"]` as a member whose
                // property carries the key's span, while the checker saw the computed read.
                Expression::StaticMemberExpression(member) => checked
                    .literals
                    .const_table_members
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                    .or_else(|| {
                        checked.literals.const_table_keys.get(
                            &typeudon_frontend_registration::site::Site::<
                                typeudon_frontend_registration::site::Expr,
                            >::of_oxc_span(member.property.span),
                        )
                    }),
                Expression::ComputedMemberExpression(member) => checked
                    .literals
                    .const_table_keys
                    .get(&typeudon_frontend_registration::site::Site::of_oxc_expr(
                        &member.expression,
                    )),
                _ => unreachable!(),
            };
            match entry {
                Some(check::ConstTableEntry::Number(value)) => {
                    Ok((ScalarKind::Number, format!("{:016x}", value.to_bits())))
                }
                Some(check::ConstTableEntry::UdonInt(value)) => {
                    Ok((ScalarKind::UdonInt, value.to_string()))
                }
                Some(check::ConstTableEntry::Boolean(value)) => {
                    Ok((ScalarKind::Boolean, value.to_string()))
                }
                Some(check::ConstTableEntry::String(value)) => {
                    Ok((ScalarKind::String, value.clone()))
                }
                None => {
                    typeudon_hir::bail_unsupported!("fields require scalar literal initializers")
                }
            }
        }
        Expression::BooleanLiteral(value) => Ok((ScalarKind::Boolean, value.value.to_string())),
        Expression::Identifier(id) => {
            let Some(value) = checked.references.global_number_references.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(id.span),
            ) else {
                typeudon_hir::bail_unsupported!("fields require scalar literal initializers")
            };
            Ok((ScalarKind::Number, format!("{:016x}", value.to_bits())))
        }
        Expression::StringLiteral(value) => match value.value.as_str() {
            Some(text) => Ok((ScalarKind::String, text.to_owned())),
            None => typeudon_hir::bail_unsupported!(
                "a string with a lone UTF-16 surrogate is unsupported in an array or object field initializer"
            ),
        },
        Expression::NumericLiteral(value) => Ok(
            if let Some(byte) = checked.literals.udon_byte_literals.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(value.span),
            ) {
                (ScalarKind::UdonByte, byte.to_string())
            } else {
                (
                    ScalarKind::Number,
                    format!("{:016x}", value.value.to_bits()),
                )
            },
        ),
        Expression::UnaryExpression(unary) => {
            if matches!(unary.argument, Expression::BigIntLiteral(_))
                && let Some(value) = checked.literals.udon_long_literals.get(
                    &typeudon_frontend_registration::site::Site::<
                        typeudon_frontend_registration::site::Expr,
                    >::of_oxc_span(unary.span),
                )
            {
                return Ok((ScalarKind::UdonLong, value.to_string()));
            }
            if matches!(unary.argument, Expression::BigIntLiteral(_))
                && let Some(value) = checked.literals.udon_int_literals.get(
                    &typeudon_frontend_registration::site::Site::<
                        typeudon_frontend_registration::site::Expr,
                    >::of_oxc_span(unary.span),
                )
            {
                return Ok((ScalarKind::UdonInt, value.to_string()));
            }
            if let Expression::BigIntLiteral(value) = &unary.argument {
                typeudon_hir::ensure_supported!(
                    unary.operator == UnaryOperator::UnaryNegation,
                    "a bigint field initializer takes a literal or a negated literal"
                );
                return Ok((ScalarKind::BigInt, bigint_decimal(value, true)?.into_text()));
            }
            let value = match &unary.argument {
                Expression::NumericLiteral(value) => value.value,
                Expression::Identifier(id) => {
                    let Some(value) = checked.references.global_number_references.get(
                        &typeudon_frontend_registration::site::Site::<
                            typeudon_frontend_registration::site::Expr,
                        >::of_oxc_span(id.span),
                    ) else {
                        typeudon_hir::bail_unsupported!(
                            "field initializers require scalar literals"
                        )
                    };
                    *value
                }
                _ => typeudon_hir::bail_unsupported!("field initializers require scalar literals"),
            };
            let value = match unary.operator {
                UnaryOperator::UnaryPlus => value,
                UnaryOperator::UnaryNegation => -value,
                _ => typeudon_hir::bail_unsupported!(
                    "a field initializer takes a number literal, optionally under unary `+` or `-`"
                ),
            };
            Ok((ScalarKind::Number, format!("{:016x}", value.to_bits())))
        }
        // `UdonTypeConverters.toUdonInt(0)` is the integer literal of that kind: the call of an
        // authenticated converter on a literal that converts exactly. A value the converter would
        // have to round or reject stays a call, which a field initializer does not admit.
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(member) = &call.callee
                && let Some(converter) = checked
                    .host_calls
                    .udon_converter_calls
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                && let [argument] = call.arguments.as_slice()
                && let Some(argument) = argument.as_expression()
                && let Ok((ScalarKind::Number, bits)) = field_literal(argument, checked)
                && let Ok(bits) = u64::from_str_radix(&bits, 16)
            {
                let value = f64::from_bits(bits);
                let exact = value.fract() == 0.0 && value.is_finite();
                let folded = match converter {
                    h::UdonConverter::ToUdonInt
                        if h::literals::int32_value(value, h::literals::NegativeZero::Zero)
                            .is_some() =>
                    {
                        Some((ScalarKind::UdonInt, (value as i32).to_string()))
                    }
                    h::UdonConverter::ToUdonUInt
                        if exact && (0.0..=f64::from(u32::MAX)).contains(&value) =>
                    {
                        Some((ScalarKind::UdonUInt, (value as u32).to_string()))
                    }
                    h::UdonConverter::ToUdonByte if exact && (0.0..=255.0).contains(&value) => {
                        Some((ScalarKind::UdonByte, (value as u8).to_string()))
                    }
                    // The literal as the Number it is written as: the field's own Single
                    // conversion keeps it only when a float holds it exactly, as it does for
                    // `0.5 as UdonFloat`.
                    // Only a number a float holds exactly: the folded literal is read back by an
                    // enclosing converter, which must not see a value the float would round.
                    h::UdonConverter::ToUdonFloat
                        if value.is_finite() && f64::from(value as f32) == value =>
                    {
                        Some((ScalarKind::Number, format!("{:016x}", value.to_bits())))
                    }
                    _ => None,
                };
                if let Some(folded) = folded {
                    return Ok(folded);
                }
            }
            typeudon_hir::bail_unsupported!("fields require scalar literal initializers")
        }
        _ => typeudon_hir::bail_unsupported!("fields require scalar literal initializers"),
    }
}

/// What the decorators of a serialized field declare.
pub(super) struct SerializedField {
    pub name: String,
    pub sync_mode: Option<h::SyncMode>,
    /// Whether the Inspector (or, for a sub-behaviour, the importer) assigns the field.
    pub inspector: bool,
    pub sub_behaviour: bool,
    pub owner: bool,
}

/// Exported name and sync mode of a field decorated with `@SerializeField` and/or `@UdonSynced`.
pub(super) fn serialized_field_name(
    field: &PropertyDefinition<'_>,
    checked: &check::CheckedSource,
) -> Result<Option<SerializedField>> {
    if field.decorators.is_empty() {
        return Ok(None);
    }
    typeudon_hir::ensure_supported!(
        field.decorators.len() <= 2,
        "serialized fields take at most @SerializeField and @UdonSynced"
    );
    let mut serialized = false;
    let mut sub_behaviour = false;
    let mut owner = false;
    let mut sync_mode = None;
    for decorator in &field.decorators {
        let (callee, arguments) = match &decorator.expression {
            Expression::Identifier(id) => (id, None),
            Expression::CallExpression(call) => {
                let Expression::Identifier(id) = &call.callee else {
                    typeudon_hir::bail_unsupported!(
                        "only the @SerializeField and @UdonSynced decorators of the Udon stubs are supported"
                    );
                };
                typeudon_hir::ensure_supported!(
                    !call.optional && call.type_arguments.is_none(),
                    "only the @SerializeField and @UdonSynced decorators of the Udon stubs are supported"
                );
                (id, Some(&call.arguments))
            }
            _ => typeudon_hir::bail_unsupported!(
                "only the @SerializeField and @UdonSynced decorators of the Udon stubs are supported"
            ),
        };
        match checked.references.host_references.get(
            &typeudon_frontend_registration::site::Site::of_oxc_ident(callee),
        ) {
            Some(check::HostSymbol::SerializeField) if arguments.is_none() => {
                typeudon_hir::ensure_supported!(!serialized, "duplicate @SerializeField");
                serialized = true;
            }
            Some(check::HostSymbol::SubBehaviour) if arguments.is_none() => {
                typeudon_hir::ensure_supported!(
                    field.decorators.len() == 1,
                    "@SubBehaviour cannot be combined with another decorator"
                );
                serialized = true;
                sub_behaviour = true;
            }
            Some(check::HostSymbol::Owner) if arguments.is_none() => {
                typeudon_hir::ensure_supported!(
                    field.decorators.len() == 1,
                    "@Owner cannot be combined with another decorator"
                );
                serialized = true;
                owner = true;
            }
            Some(check::HostSymbol::UdonSynced) => {
                typeudon_hir::ensure_supported!(sync_mode.is_none(), "duplicate @UdonSynced");
                sync_mode = Some(match arguments.map(|a| a.as_slice()) {
                    None | Some([]) => h::SyncMode::None,
                    Some([Argument::StringLiteral(mode)]) => match mode.value.as_str() {
                        Some("None") => h::SyncMode::None,
                        Some("Linear") => h::SyncMode::Linear,
                        Some("Smooth") => h::SyncMode::Smooth,
                        _ => typeudon_hir::bail_unsupported!(
                            "@UdonSynced mode must be \"None\", \"Linear\" or \"Smooth\""
                        ),
                    },
                    Some(_) => {
                        typeudon_hir::bail_unsupported!("@UdonSynced takes one string literal mode")
                    }
                });
            }
            _ => typeudon_hir::bail_unsupported!(
                "only the @SerializeField and @UdonSynced decorators of the Udon stubs are supported"
            ),
        }
    }
    typeudon_hir::ensure_supported!(
        !field.r#static && (!field.readonly || sub_behaviour || owner) && !field.optional,
        "serialized fields must be mutable ordinary instance fields; optional fields are unsupported"
    );
    let PropertyKey::StaticIdentifier(name) = &field.key else {
        typeudon_hir::bail_unsupported!("serialized fields require an identifier name");
    };
    let name = name.name.as_str();
    typeudon_hir::ensure_supported!(
        !h::Event::reserves(name)
            && !name.starts_with("__")
            && name
                .bytes()
                .enumerate()
                .all(|(i, c)| c.is_ascii_alphabetic()
                    || c == b'_'
                    || (i > 0 && c.is_ascii_digit())),
        "serialized field names require an ASCII identifier outside the reserved __ namespace and the exported event labels"
    );
    typeudon_hir::ensure_supported!(
        field.value.is_some() || field.definite,
        "serialized fields require an explicit initializer or a definite-assignment assertion"
    );
    Ok(Some(SerializedField {
        name: name.to_owned(),
        sync_mode,
        inspector: serialized,
        sub_behaviour,
        owner,
    }))
}
pub(super) fn serialized_field_type(ty: h::ValueType, inspector: bool) -> Result<()> {
    use h::{PayloadKind, ScalarKind};
    match ty.payload {
        Some(PayloadKind::Scalar(ScalarKind::String)) => {
            typeudon_hir::ensure_supported!(
                !ty.undefined,
                "serialized string fields cannot include undefined"
            );
            // Only the Inspector can inject a nullable value independently of the
            // source program; synchronization alone does not change field typing.
            typeudon_hir::ensure_supported!(
                !inspector || ty.null,
                "Inspector string fields require string | null without undefined"
            );
        }
        Some(PayloadKind::Scalar(
            ScalarKind::Number
            | ScalarKind::Single
            | ScalarKind::UdonInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonUInt
            | ScalarKind::UdonULong
            | ScalarKind::Boolean,
        )) => typeudon_hir::ensure_supported!(
            !ty.nullable(),
            "serialized numeric and boolean fields require nonnullable scalar types"
        ),
        Some(PayloadKind::TypedArray(h::TypedArrayKind::Uint8)) => typeudon_hir::ensure_supported!(
            ty.null && !ty.undefined,
            "serialized byte arrays require Uint8Array | null without undefined"
        ),
        // The inspector assigns the object, or leaves it empty when the field is nullable; the
        // initializer is only a placeholder.
        Some(PayloadKind::Native(h::NativeKind::External(class))) => {
            typeudon_hir::ensure_supported!(
                !ty.undefined && !class.0.struct_storage.is_some(),
                "serialized Unity object fields cannot be undefined or structs"
            )
        }
        Some(PayloadKind::ExternalArray(..)) => {}
        _ => typeudon_hir::bail_unsupported!(
            "serialized field type has no supported Inspector storage representation"
        ),
    }
    Ok(())
}

/// The elements of an array literal that initializes a field: plain literals, record or interface
/// values, or, for an array of arrays, literals of the inner kind, checked the same way.
fn array_field_literal(
    array: &ArrayExpression<'_>,
    element: h::ArrayElementKind,
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
) -> Result<()> {
    for item in &array.elements {
        let value = item.as_expression().ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "field array initializers require plain literal elements".to_string(),
            )
        })?;
        match element {
            h::ArrayElementKind::NullOnly
            | h::ArrayElementKind::Scalar(_)
            | h::ArrayElementKind::Int32Number
            | h::ArrayElementKind::Int64BigInt
            | h::ArrayElementKind::NullHoles(_)
            | h::ArrayElementKind::SparseNullableScalar(_)
            | h::ArrayElementKind::NullableScalar(_) => {
                // Why not `peel`: `null!` and `null as T` claim a value the element does not hold,
                // and only an element written as `null` or `undefined` is the absent one the
                // checker admitted for this element type. `satisfies` checks without claiming.
                let mut written = value;
                loop {
                    written = match written {
                        Expression::ParenthesizedExpression(inner) => &inner.expression,
                        Expression::TSSatisfiesExpression(inner) => &inner.expression,
                        _ => break,
                    };
                }
                let absent = match written {
                    Expression::NullLiteral(_) => true,
                    Expression::Identifier(id) => checked.references.undefined_references.contains(
                        &typeudon_frontend_registration::site::Site::of_oxc_ident(id),
                    ),
                    _ => false,
                };
                if !absent {
                    field_literal(value, checked)?;
                }
            }
            h::ArrayElementKind::View(view) => {
                field_initializer(value, checked, h::ValueType::view(view), generated)?;
            }
            h::ArrayElementKind::Object(_) => {
                let Expression::ObjectExpression(object) = value.get_inner_expression() else {
                    typeudon_hir::bail_unsupported!(
                        "record array fields require record literal elements"
                    )
                };
                record_literal(object, checked)?;
            }
            h::ArrayElementKind::NullableObject(_)
            | h::ArrayElementKind::UndefinedObject(_)
            | h::ArrayElementKind::NullableUndefinedObject(_)
            | h::ArrayElementKind::NullableView(_) => {
                typeudon_hir::bail_unsupported!(
                    "a field array of nullable records starts empty and is filled in a method"
                )
            }
            h::ArrayElementKind::Mixed(_) | h::ArrayElementKind::NullableMixed(_) => {
                typeudon_hir::bail_unsupported!(
                    "a field array of a union of primitive kinds starts empty and is filled in a method: the Inspector and the network sync hold one kind per array"
                )
            }
            h::ArrayElementKind::External(_) | h::ArrayElementKind::NullableExternal(_) => {
                typeudon_hir::bail_unsupported!(
                    "a field array of host objects is filled by the Inspector; a JS array of them is a local"
                )
            }
            h::ArrayElementKind::Vector(_)
            | h::ArrayElementKind::TypedArray(_)
            | h::ArrayElementKind::List(_)
            | h::ArrayElementKind::NullableList(_)
            | h::ArrayElementKind::UndefinedList(_)
            | h::ArrayElementKind::NullableUndefinedList(_) => {
                typeudon_hir::bail_unsupported!(
                    "a field array of vectors, typed arrays or lists starts empty and is filled in a method"
                )
            }
            h::ArrayElementKind::Promise => {
                typeudon_hir::bail_unsupported!(
                    "a field array of Promises starts empty and is filled in a method"
                )
            }
            h::ArrayElementKind::Array(inner) => {
                let Expression::ArrayExpression(inner_literal) = value.get_inner_expression()
                else {
                    typeudon_hir::bail_unsupported!(
                        "an array of arrays in a field is written with array literals"
                    )
                };
                array_field_literal(inner_literal, inner.element(), checked, generated)?;
            }
        }
    }
    Ok(())
}
