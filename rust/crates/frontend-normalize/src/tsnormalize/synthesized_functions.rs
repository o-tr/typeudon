//! Module functions that a pass writes and the checker never saw.
//!
//! The lowering takes the signature of a module function from the checker, which has no fact for
//! a function that is not in the source. A pass that needs one therefore states the signature
//! itself, in `Bindings::synthesized_functions`, and names each call in `Bindings::function_reads`;
//! the body is ordinary AST that the lowering lowers like any other, so every fact it reads must
//! be absent by construction: the nodes carry the empty span, which no fact is keyed by, and the
//! only span that is not empty is the start of the name, which each function needs of its own
//! because the lowering identifies a function by it. Why the pass chooses that start: only the
//! pass knows which offset of the source no author-written name can have (the start of the
//! construct it replaces).
//!
//! The caller owns the scoping: the function and its parameters are new symbols in a new scope,
//! and a statement of the body that declares more of them has to do the same.
use super::*;
use crate::check::{MethodSignature, ParameterSignature, ReturnKind};

/// Nominal class names the checked view and shape facts identify for a
/// generated signature or field. A missing map or identity is not a name to
/// invent from a carrier spelling.
pub(super) struct NominalNames<'a> {
    pub objects: Option<&'a HashMap<u32, String>>,
    pub views: Option<&'a HashMap<u32, std::vec::Vec<String>>>,
    pub native_owner: Option<(crate::hir::ExternalType, &'a str)>,
}

/// Preserve a written type while adding absence admitted at a generated
/// entry. The omitted value is consumed by the actual initialization.
pub(super) fn include_undefined<'a>(
    annotation: &mut TSTypeAnnotation<'a>,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) {
    let absence = TSType::new_ts_undefined_keyword(SPAN, builder);
    let original = std::mem::replace(&mut annotation.type_annotation, absence);
    annotation.type_annotation = TSType::new_ts_union_type(
        SPAN,
        Vec::from_iter_in(
            [original, TSType::new_ts_undefined_keyword(SPAN, builder)],
            builder,
        ),
        builder,
    );
}

/// A carrier describes the generated value, not the source type it may have
/// been narrowed from. In particular a brand has no ambient spelling here.
pub(super) fn annotation<'a>(
    parameter: &ParameterSignature,
    builder: &oxc_ast::builder::AstBuilder<'a>,
    names: Option<&NominalNames<'_>>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    let ty = if parameter.never {
        TSType::new_ts_never_keyword(SPAN, builder)
    } else {
        value_type(parameter.ty, builder, names)?
    };
    Some(TSTypeAnnotation::boxed(SPAN, ty, builder))
}

/// The checked carrier's printable TypeScript type, shared by generated
/// parameters, fields and result records. A missing checked name or an
/// unrepresented carrier returns `None` rather than a guessed spelling.
pub(super) fn value_type<'a>(
    ty: crate::hir::ValueType,
    builder: &oxc_ast::builder::AstBuilder<'a>,
    names: Option<&NominalNames<'_>>,
) -> Option<TSType<'a>> {
    use crate::hir::{BuiltinKind, PayloadKind};
    let mut parts = Vec::new_in(builder);
    match ty.payload {
        None => {}
        Some(PayloadKind::Scalar(kind)) => parts.push(scalar_type(kind, builder)?),
        Some(PayloadKind::Mixed(kinds)) => {
            for kind in kinds.kinds() {
                parts.push(scalar_type(kind, builder)?);
            }
        }
        Some(PayloadKind::Object(shape)) => {
            let name = builder
                .allocator()
                .alloc_str(names?.objects?.get(&shape.0)?);
            parts.push(TSType::new_ts_type_reference(
                SPAN,
                TSTypeName::new_identifier_reference(SPAN, name, builder),
                None,
                builder,
            ));
        }
        Some(PayloadKind::View(view)) => {
            let names = names?.views?.get(&view.0)?;
            if names.is_empty() {
                return None;
            }
            for name in names {
                let name = builder.allocator().alloc_str(name);
                parts.push(TSType::new_ts_type_reference(
                    SPAN,
                    TSTypeName::new_identifier_reference(SPAN, name, builder),
                    None,
                    builder,
                ));
            }
        }
        Some(PayloadKind::Builtin(BuiltinKind::Error)) => {
            let name = builder
                .allocator()
                .alloc_str(crate::hir::ErrorName::Error.text());
            parts.push(TSType::new_ts_type_reference(
                SPAN,
                TSTypeName::new_identifier_reference(SPAN, name, builder),
                None,
                builder,
            ));
        }
        Some(PayloadKind::Native(crate::hir::NativeKind::External(actual))) => {
            let (expected, name) = names?.native_owner?;
            if actual != expected {
                return None;
            }
            parts.push(TSType::new_ts_type_reference(
                SPAN,
                TSTypeName::new_identifier_reference(
                    SPAN,
                    builder.allocator().alloc_str(name),
                    builder,
                ),
                None,
                builder,
            ));
        }
        Some(
            PayloadKind::Unknown
            | PayloadKind::OpaqueNonThenable
            | PayloadKind::Native(_)
            | PayloadKind::Builtin(BuiltinKind::Promise | BuiltinKind::ReasonPacket)
            | PayloadKind::Map(_)
            | PayloadKind::Array(_)
            | PayloadKind::TypedArray(_)
            | PayloadKind::NativeArray(_)
            | PayloadKind::List(_)
            | PayloadKind::ExternalArray(..),
        ) => return None,
    }
    if ty.null {
        parts.push(TSType::new_ts_null_keyword(SPAN, builder));
    }
    if ty.undefined {
        parts.push(TSType::new_ts_undefined_keyword(SPAN, builder));
    }
    if parts.len() > 1 {
        Some(TSType::new_ts_union_type(SPAN, parts, builder))
    } else {
        parts.pop()
    }
}

/// Positional source annotations for one checked fixed tuple. Clone a direct
/// element once (wide inline tuples must not repeat their full type per
/// position); an actual retained alias uses its compact indexed type rather
/// than guessing the alias's expansion.
pub(super) struct TuplePositionAnnotations<'s, 'a> {
    written: &'s TSTypeAnnotation<'a>,
    direct: Option<std::vec::Vec<(&'s TSType<'a>, bool)>>,
}

impl<'s, 'a> TuplePositionAnnotations<'s, 'a> {
    pub(super) fn new(written: &'s TSTypeAnnotation<'a>, optional: &[bool]) -> Self {
        // A checked tuple can be written with a spread of another tuple. Its
        // syntactic element ordinal is then not its checked position ordinal.
        // Select direct syntax once only when the two complete lists agree.
        let direct = inline_tuple_type(&written.type_annotation)
            .filter(|tuple| tuple.element_types.len() == optional.len())
            .and_then(|tuple| {
                tuple
                    .element_types
                    .iter()
                    .zip(optional)
                    .map(|(element, &checked_optional)| {
                        let (ty, written_optional) = inline_tuple_element(element)?;
                        (written_optional == checked_optional).then_some((ty, checked_optional))
                    })
                    .collect::<Option<std::vec::Vec<_>>>()
            });
        Self { written, direct }
    }

    pub(super) fn at(
        &self,
        position: usize,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> oxc_allocator::Box<'a, TSTypeAnnotation<'a>> {
        use oxc_syntax::number::NumberBase;
        let projected = if let Some(direct) = &self.direct {
            let (element, optional) = direct[position];
            let element = element.clone_in(ctx.allocator());
            if optional {
                TSType::new_ts_union_type(
                    SPAN,
                    Vec::from_array_in([element, TSType::new_ts_undefined_keyword(SPAN, ctx)], ctx),
                    ctx,
                )
            } else {
                element
            }
        } else {
            let position =
                u32::try_from(position).expect("a source tuple position fits its source width");
            let index = TSType::new_ts_literal_type(
                SPAN,
                TSLiteral::new_numeric_literal(
                    SPAN,
                    f64::from(position),
                    None,
                    NumberBase::Decimal,
                    ctx,
                ),
                ctx,
            );
            TSType::new_ts_indexed_access_type(
                SPAN,
                self.written.type_annotation.clone_in(ctx.allocator()),
                index,
                ctx,
            )
        };
        let mut annotation = TSTypeAnnotation::boxed(SPAN, projected, ctx);
        super::assign_annotation_scopes(&mut annotation, ctx);
        annotation
    }
}

/// Source syntax only, after the checker selected a fixed tuple. No additional
/// admission or optionality decision is made here.
fn inline_tuple_type<'s, 'a>(ty: &'s TSType<'a>) -> Option<&'s TSTupleType<'a>> {
    match ty {
        TSType::TSTupleType(tuple) => Some(tuple),
        TSType::TSParenthesizedType(parenthesized) => {
            inline_tuple_type(&parenthesized.type_annotation)
        }
        TSType::TSTypeOperatorType(operator)
            if operator.operator == TSTypeOperatorOperator::Readonly =>
        {
            inline_tuple_type(&operator.type_annotation)
        }
        _ => None,
    }
}

fn inline_tuple_element<'s, 'a>(element: &'s TSTupleElement<'a>) -> Option<(&'s TSType<'a>, bool)> {
    match element {
        TSTupleElement::TSOptionalType(optional) => Some((&optional.type_annotation, true)),
        TSTupleElement::TSNamedTupleMember(named) => {
            let (ty, optional) = inline_tuple_element(&named.element_type)?;
            Some((ty, optional || named.optional))
        }
        TSTupleElement::TSRestType(_) => None,
        element => Some((element.as_ts_type()?, false)),
    }
}

/// The checked two-arm result of a held iterator's `next`, with the generated
/// literal discriminant of each arm. Why the inline union: no source class
/// names the result, and an unannotated `next` is recursively inferred through
/// a generated iterator field.
pub(super) fn result_annotation<'a>(
    iterator: &typeudon_frontend_registration::check::held_iterators::Iterator,
    records: &HashMap<typeudon_hir::ShapeId, crate::check::RecordShape>,
    builder: &oxc_ast::builder::AstBuilder<'a>,
    names: Option<&NominalNames<'_>>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    use crate::check::FieldRole;
    let mut arms = Vec::new_in(builder);
    for (shape, done, finished) in [
        (iterator.yielded, iterator.yielded_done, false),
        (iterator.finished, iterator.finished_done, true),
    ] {
        let layout = records.get(&shape)?;
        let mut members = Vec::new_in(builder);
        for field in &layout.fields {
            if field.role != FieldRole::Declared {
                continue;
            }
            let ty = if field.identity == done.0 {
                TSType::new_ts_literal_type(
                    SPAN,
                    TSLiteral::new_boolean_literal(SPAN, finished, builder),
                    builder,
                )
            } else {
                value_type(field.ty, builder, names)?
            };
            let key = PropertyKey::new_static_identifier(
                SPAN,
                builder.allocator().alloc_str(&field.name),
                builder,
            );
            members.push(TSSignature::new_ts_property_signature(
                SPAN,
                false,
                field.optional,
                !field.mutable,
                key,
                Some(TSTypeAnnotation::boxed(SPAN, ty, builder)),
                builder,
            ));
        }
        arms.push(TSType::new_ts_type_literal(SPAN, members, builder));
    }
    let ty = if arms.len() > 1 {
        TSType::new_ts_union_type(SPAN, arms, builder)
    } else {
        arms.pop()?
    };
    Some(TSTypeAnnotation::boxed(SPAN, ty, builder))
}

fn scalar_type<'a>(
    kind: crate::hir::ScalarKind,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<TSType<'a>> {
    use crate::hir::ScalarKind;
    Some(match kind {
        ScalarKind::Boolean => TSType::new_ts_boolean_keyword(SPAN, builder),
        ScalarKind::Number => TSType::new_ts_number_keyword(SPAN, builder),
        ScalarKind::String => TSType::new_ts_string_keyword(SPAN, builder),
        ScalarKind::BigInt => TSType::new_ts_big_int_keyword(SPAN, builder),
        ScalarKind::Single
        | ScalarKind::UdonByte
        | ScalarKind::UdonInt
        | ScalarKind::UdonUInt
        | ScalarKind::UdonLong
        | ScalarKind::UdonULong => return None,
    })
}

/// One generated capture annotation renderer. Cells use the actual private
/// class identity supplied by the representation owner; ordinary captures
/// require their exact checked source projection.
pub(super) fn capture_annotation<'a>(
    capture: &crate::check::ClosureCapture,
    parameter: &ParameterSignature,
    builder: &oxc_ast::builder::AstBuilder<'a>,
    cells: Option<&HashMap<u32, String>>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    if capture.cell {
        let names = NominalNames {
            objects: cells,
            views: None,
            native_owner: None,
        };
        annotation(parameter, builder, cells.map(|_| &names))
    } else {
        exact_annotation(capture.printable.as_ref()?, parameter.ty, builder)
    }
}

/// Exact checked source type of a generated capture. The runtime signature remains the
/// unchanged checked carrier; the printed type is only a projection of its real source.
pub(super) fn exact_annotation<'a>(
    projection: &crate::check::type_projection::PrintableType,
    carrier: crate::hir::ValueType,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    if !projection.compatible_with(carrier) {
        return None;
    }
    Some(TSTypeAnnotation::boxed(
        SPAN,
        exact_type(projection, builder)?,
        builder,
    ))
}

/// An exact checked projection can replace an annotation during traversal
/// only when it introduces neither lexical references nor new method scopes.
pub(super) fn scope_free_annotation<'a>(
    projection: &crate::check::type_projection::PrintableType,
    carrier: crate::hir::ValueType,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    use crate::check::type_projection::PrintableType as P;
    fn scope_free(projection: &P) -> bool {
        match projection {
            P::Number
            | P::String
            | P::Boolean
            | P::BigInt
            | P::Null
            | P::Undefined
            | P::Unknown
            | P::NumberLiteral(_)
            | P::StringLiteral(_)
            | P::BooleanLiteral(_)
            | P::TaggedFunction(_) => true,
            P::Union(members) => members.iter().all(scope_free),
            P::Record(fields) => fields.iter().all(|field| scope_free(&field.ty)),
            P::Array { element, .. } | P::FixedTuple { element, .. } => scope_free(element),
            P::RegisteredRecord(receipt) => scope_free(receipt.source()),
            P::DirectEntry(receipt) => scope_free(receipt.entry()),
            P::RegisteredCallableRecord(receipt) => {
                receipt.methods().is_empty()
                    && receipt.fields().iter().all(|field| scope_free(&field.ty))
            }
            P::ClosureField(..)
            | P::RootInterface(_)
            | P::RootClass(_)
            | P::RootScalar(_)
            | P::RootEnum(_)
            | P::Reference { .. } => false,
        }
    }
    scope_free(projection).then(|| exact_annotation(projection, carrier, builder))?
}

/// Generated held fields keep the actual checked authored domain. Erased
/// record-callable storage still prints its declared opaque or structural type.
pub(super) fn held_storage_annotation<'a>(
    projection: &crate::check::type_projection::PrintableType,
    carrier: crate::hir::ValueType,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    use crate::check::type_projection::PrintableType;
    if let PrintableType::DirectEntry(entry) = projection
        && let Some(annotation) = exact_annotation(entry.declared(), carrier, builder)
    {
        return Some(annotation);
    }
    if let Some(annotation) = exact_annotation(projection, carrier, builder) {
        return Some(annotation);
    }
    if matches!(projection, PrintableType::Unknown)
        && matches!(carrier.payload, Some(crate::hir::PayloadKind::Object(_)))
    {
        return Some(TSTypeAnnotation::boxed(
            SPAN,
            TSType::new_ts_unknown_keyword(SPAN, builder),
            builder,
        ));
    }
    None
}

/// Consume an actual checked written return at a generated helper boundary.
/// Named or queried annotations still need the existing lexical-home receipt;
/// this renderer only projects a name-independent retained source type.
pub(super) fn retained_return_annotation<'a>(
    proof: &crate::check::type_projection::WrittenReturn,
    actual: &TSTypeAnnotation<'a>,
    source: &str,
    signature: &MethodSignature,
    allocator: &'a Allocator,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    use crate::check::type_projection::PrintableReturn;
    use oxc_ast_visit::Visit;
    use oxc_span::GetSpan;
    struct Names(bool);
    impl<'a> Visit<'a> for Names {
        fn visit_identifier_reference(&mut self, _: &IdentifierReference<'a>) {
            self.0 = true;
        }
    }
    let span = actual.type_annotation.span();
    if span.start != proof.annotation.start
        || span.end != proof.annotation.end
        || !proof.projection.compatible_with(signature)
        || !super::retained_source::annotation_matches(
            allocator,
            source,
            proof.annotation,
            &actual.type_annotation,
        )
    {
        return None;
    }
    let mut names = Names(false);
    names.visit_ts_type_annotation(actual);
    if names.0 {
        return None;
    }
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    let ty = match &proof.projection {
        PrintableReturn::Value(projection) => exact_type(projection, &builder)?,
        PrintableReturn::Unknown => TSType::new_ts_unknown_keyword(SPAN, &builder),
        PrintableReturn::Void => TSType::new_ts_void_keyword(SPAN, &builder),
        PrintableReturn::Never => TSType::new_ts_never_keyword(SPAN, &builder),
    };
    Some(TSTypeAnnotation::boxed(SPAN, ty, &builder))
}

fn root_type<'a>(
    home: &crate::check::type_projection::RootTypeHome,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> TSType<'a> {
    let (start, end) = home.binding_span();
    TSType::new_ts_type_reference(
        SPAN,
        TSTypeName::new_identifier_reference(
            Span::new(start, end),
            builder.allocator().alloc_str(home.name()),
            builder,
        ),
        None,
        builder,
    )
}

/// Qualified enum-member source syntax from the retained enum and member homes.
fn root_enum_type<'a>(
    receipt: &crate::check::type_projection::RootEnum,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> TSType<'a> {
    let (start, end) = receipt.home().binding_span();
    let left = TSTypeName::new_identifier_reference(
        Span::new(start, end),
        builder.allocator().alloc_str(receipt.home().name()),
        builder,
    );
    let (member_start, member_end) = receipt.member().binding_span();
    let right = IdentifierName::new(
        Span::new(member_start, member_end),
        builder.allocator().alloc_str(receipt.member().name()),
        builder,
    );
    TSType::new_ts_type_reference(
        SPAN,
        TSTypeName::new_qualified_name(SPAN, left, right, builder),
        None,
        builder,
    )
}

/// Array type syntax for an authenticated element projection, retaining readonly.
pub(super) fn array_type<'a>(
    element: TSType<'a>,
    readonly: bool,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> TSType<'a> {
    let array = TSType::new_ts_array_type(SPAN, element, builder);
    if readonly {
        TSType::new_ts_type_operator_type(SPAN, TSTypeOperatorOperator::Readonly, array, builder)
    } else {
        array
    }
}

pub(super) fn exact_type<'a>(
    projection: &crate::check::type_projection::PrintableType,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<TSType<'a>> {
    use crate::check::type_projection::PrintableType as P;
    use crate::hir::ScalarKind;
    use oxc_syntax::{number::NumberBase, operator::UnaryOperator};
    let literal = |literal| TSType::new_ts_literal_type(SPAN, literal, builder);
    Some(match projection {
        P::Number => scalar_type(ScalarKind::Number, builder)?,
        P::String => scalar_type(ScalarKind::String, builder)?,
        P::Boolean => scalar_type(ScalarKind::Boolean, builder)?,
        P::BigInt => scalar_type(ScalarKind::BigInt, builder)?,
        P::Null => TSType::new_ts_null_keyword(SPAN, builder),
        P::Undefined => TSType::new_ts_undefined_keyword(SPAN, builder),
        P::Unknown => TSType::new_ts_unknown_keyword(SPAN, builder),
        P::BooleanLiteral(value) => literal(TSLiteral::new_boolean_literal(SPAN, *value, builder)),
        P::StringLiteral(value) => literal(TSLiteral::new_string_literal(
            SPAN,
            builder.allocator().alloc_str(value),
            None,
            builder,
        )),
        P::NumberLiteral(bits) => {
            let number = f64::from_bits(*bits);
            literal(if number < 0.0 {
                TSLiteral::new_unary_expression(
                    SPAN,
                    UnaryOperator::UnaryNegation,
                    Expression::new_numeric_literal(
                        SPAN,
                        -number,
                        None,
                        NumberBase::Decimal,
                        builder,
                    ),
                    builder,
                )
            } else {
                TSLiteral::new_numeric_literal(SPAN, number, None, NumberBase::Decimal, builder)
            })
        }
        P::Union(members) => {
            let mut parts = Vec::new_in(builder);
            for member in members {
                parts.push(exact_type(member, builder)?);
            }
            TSType::new_ts_union_type(SPAN, parts, builder)
        }
        P::RegisteredRecord(receipt) => return exact_type(receipt.source(), builder),
        P::DirectEntry(receipt) => return exact_type(receipt.entry(), builder),
        // The ordinary function-tag authority stores a callable record field as
        // the numeric tag; the normalized declaration must carry that carrier.
        P::ClosureField(..) => return None,
        P::TaggedFunction(_) => scalar_type(ScalarKind::Number, builder)?,
        P::RootInterface(receipt) => root_type(receipt.home(), builder),
        P::RootClass(receipt) => root_type(receipt.home(), builder),
        P::RootScalar(receipt) => root_type(receipt.home(), builder),
        P::RootEnum(receipt) => root_enum_type(receipt, builder),
        P::Array { readonly, element } => {
            array_type(exact_type(element, builder)?, *readonly, builder)
        }
        P::FixedTuple {
            readonly,
            width,
            element,
        } => {
            let mut positions = Vec::new_in(builder);
            for _ in 0..*width {
                positions.push(TSTupleElement::from(exact_type(element, builder)?));
            }
            let tuple = TSType::new_ts_tuple_type(SPAN, positions, builder);
            if *readonly {
                TSType::new_ts_type_operator_type(
                    SPAN,
                    TSTypeOperatorOperator::Readonly,
                    tuple,
                    builder,
                )
            } else {
                tuple
            }
        }
        P::Record(fields) => {
            TSType::new_ts_type_literal(SPAN, exact_record_fields(fields, builder)?, builder)
        }
        P::RegisteredCallableRecord(record) => {
            callable_record_type(record, builder, |ty| exact_type(ty, builder))?
        }
        P::Reference { name, args } => {
            let mut type_args = Vec::new_in(builder);
            for arg in args {
                type_args.push(exact_type(arg, builder)?);
            }
            let reference = TSTypeName::new_identifier_reference(
                SPAN,
                builder.allocator().alloc_str(name),
                builder,
            );
            let params = oxc_allocator::Box::new_in(
                TSTypeParameterInstantiation::new(SPAN, type_args, builder),
                builder,
            );
            TSType::new_ts_type_reference(SPAN, reference, Some(params), builder)
        }
    })
}

pub(super) fn callable_record_type<'a>(
    record: &crate::check::type_projection::RegisteredCallableRecord,
    builder: &oxc_ast::builder::AstBuilder<'a>,
    mut field_type: impl FnMut(&crate::check::type_projection::PrintableType) -> Option<TSType<'a>>,
) -> Option<TSType<'a>> {
    let mut members = Vec::new_in(builder);
    for field in record.fields() {
        members.push(record_field(field, field_type(&field.ty)?, builder)?);
    }
    for method in record.methods() {
        members.push(exact_record_method(method, builder)?);
    }
    Some(TSType::new_ts_type_literal(SPAN, members, builder))
}

fn exact_record_fields<'a>(
    fields: &[crate::check::type_projection::PrintableField],
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<Vec<'a, TSSignature<'a>>> {
    let mut members = Vec::new_in(builder);
    for field in fields {
        members.push(exact_record_field(field, builder)?);
    }
    Some(members)
}

pub(super) fn exact_record_field<'a>(
    field: &crate::check::type_projection::PrintableField,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<TSSignature<'a>> {
    record_field(field, exact_type(&field.ty, builder)?, builder)
}
fn record_field<'a>(
    field: &crate::check::type_projection::PrintableField,
    ty: TSType<'a>,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<TSSignature<'a>> {
    let key = PropertyKey::new_string_literal(
        SPAN,
        builder.allocator().alloc_str(&field.name),
        None,
        builder,
    );
    Some(TSSignature::new_ts_property_signature(
        SPAN,
        false,
        field.optional,
        field.readonly,
        key,
        Some(TSTypeAnnotation::boxed(SPAN, ty, builder)),
        builder,
    ))
}

fn exact_record_method<'a>(
    method: &crate::check::type_projection::PrintableMethod,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<TSSignature<'a>> {
    use crate::check::type_projection::PrintableMethodKind as K;
    let key = PropertyKey::new_string_literal(
        SPAN,
        builder.allocator().alloc_str(&method.name),
        None,
        builder,
    );
    let kind = match method.kind {
        K::Method => TSMethodSignatureKind::Method,
        K::Get => TSMethodSignatureKind::Get,
        K::Set => TSMethodSignatureKind::Set,
    };
    let mut items = Vec::new_in(builder);
    let mut rest = None;
    for (index, parameter) in method.parameters.iter().enumerate() {
        let name = builder.allocator().alloc_str(&format!("p{index}"));
        if parameter.rest {
            rest = Some(FormalParameterRest::boxed(
                SPAN,
                Vec::new_in(builder),
                BindingRestElement::new(
                    SPAN,
                    BindingPattern::new_binding_identifier(SPAN, name, builder),
                    builder,
                ),
                Some(TSTypeAnnotation::boxed(
                    SPAN,
                    exact_type(&parameter.ty, builder)?,
                    builder,
                )),
                builder,
            ));
            continue;
        }
        items.push(FormalParameter::new(
            SPAN,
            Vec::new_in(builder),
            BindingPattern::new_binding_identifier(SPAN, name, builder),
            Some(TSTypeAnnotation::boxed(
                SPAN,
                exact_type(&parameter.ty, builder)?,
                builder,
            )),
            None,
            parameter.optional,
            None,
            false,
            false,
            builder,
        ));
    }
    let returned = if matches!(method.kind, K::Set) {
        None
    } else {
        Some(TSTypeAnnotation::boxed(
            SPAN,
            match &method.returned {
                Some(projection) => exact_type(projection, builder)?,
                None => TSType::new_ts_void_keyword(SPAN, builder),
            },
            builder,
        ))
    };
    Some(TSSignature::new_ts_method_signature(
        SPAN,
        key,
        false,
        false,
        kind,
        None,
        None,
        FormalParameters::boxed(SPAN, FormalParameterKind::Signature, items, rest, builder),
        returned,
        builder,
    ))
}

/// A module function that a pass has declared.
pub struct Declared<'a> {
    /// The declaration, to be spliced into `program.body`.
    pub statement: Statement<'a>,
    name: BoundIdentifier<'a>,
    function: crate::hir::FunctionId,
}

/// Declares a module function of `parameters` and `return_kind`, whose name starts at `start`.
/// `body` receives the parameters in order and returns the statements of the function.
/// The flag on each parameter says whether its carrier is also a valid printed
/// type at every use. Forwarders need the checker's facts for all their targets.
pub fn declare<'a>(
    ctx: &mut TraverseCtx<'a, ()>,
    bindings: &mut Bindings,
    hint: &str,
    start: u32,
    parameters: impl Iterator<Item = (ParameterSignature, bool)>,
    return_kind: ReturnKind,
    body: impl FnOnce(&[BoundIdentifier<'a>], &mut TraverseCtx<'a, ()>) -> Vec<'a, Statement<'a>>,
) -> Declared<'a> {
    let name = ctx.generate_uid_in_root_scope(hint, SymbolFlags::Function);
    declare_named(
        ctx,
        bindings,
        name,
        start,
        parameters.map(|(p, b)| (p, b, None)),
        return_kind,
        body,
    )
}

/// `declare`, for a name the caller made earlier: calls of the function may be written before it
/// is declared.
pub fn declare_named<'a>(
    ctx: &mut TraverseCtx<'a, ()>,
    bindings: &mut Bindings,
    name: BoundIdentifier<'a>,
    start: u32,
    parameters: impl Iterator<
        Item = (
            ParameterSignature,
            bool,
            Option<crate::check::type_projection::PrintableType>,
        ),
    >,
    return_kind: ReturnKind,
    body: impl FnOnce(&[BoundIdentifier<'a>], &mut TraverseCtx<'a, ()>) -> Vec<'a, Statement<'a>>,
) -> Declared<'a> {
    let scope = ctx.create_child_scope(ctx.scoping().root_scope_id(), ScopeFlags::Function);
    let mut bound = std::vec::Vec::new();
    let mut signature = std::vec::Vec::new();
    let mut items = Vec::new_in(ctx);
    let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
    for (checked, projectable, exact) in parameters {
        let parameter = ctx.generate_uid("parameter", scope, SymbolFlags::FunctionScopedVariable);
        items.push(FormalParameter::new(
            SPAN,
            Vec::new_in(ctx),
            parameter.create_binding_pattern(ctx),
            exact
                .as_ref()
                .and_then(|projection| exact_annotation(projection, checked.ty, &builder))
                .or_else(|| {
                    projectable
                        .then(|| annotation(&checked, &builder, None))
                        .flatten()
                }),
            None,
            false,
            None,
            false,
            false,
            ctx,
        ));
        bound.push(parameter);
        signature.push(checked);
    }
    let params =
        FormalParameters::boxed(SPAN, FormalParameterKind::FormalParameter, items, None, ctx);
    let statements = body(&bound, ctx);
    let function_body = FunctionBody::boxed(SPAN, Vec::new_in(ctx), statements, ctx);
    adopt(
        ctx,
        bindings,
        name,
        start,
        (params, function_body, scope),
        MethodSignature {
            parameters: signature,
            return_kind,
            never: false,
        },
    )
}

/// Declares a module function of parameters and a body that exist already, such as those of a
/// function expression the checker saw: their facts stay keyed by their spans. The scope must be
/// a child of the module's, and nothing in the body may read a binding of another function.
pub fn adopt<'a>(
    ctx: &mut TraverseCtx<'a, ()>,
    bindings: &mut Bindings,
    name: BoundIdentifier<'a>,
    start: u32,
    (params, body, scope): (
        oxc_allocator::Box<'a, FormalParameters<'a>>,
        oxc_allocator::Box<'a, FunctionBody<'a>>,
        ScopeId,
    ),
    signature: MethodSignature,
) -> Declared<'a> {
    let id = BindingIdentifier::new(Span::new(start, start), name.name, ctx);
    id.symbol_id.set(Some(name.symbol_id));
    let statement = Statement::new_function_declaration_with_scope_id_and_pure_and_pife(
        SPAN,
        FunctionType::FunctionDeclaration,
        Some(id),
        false,
        false,
        false,
        None,
        None,
        params,
        None,
        Some(body),
        scope,
        false,
        false,
        ctx,
    );
    bindings
        .synthesized_functions
        .insert(SourceOffset(start), signature);
    Declared {
        statement,
        name,
        function: crate::hir::FunctionId(start),
    }
}

/// Whether a generated module binding is still read in the retained program.
/// Callers record each use in `Bindings::function_reads`; unresolved references
/// still appear in scoping when the tree retains a read of the symbol.
pub(super) fn retained_generated_binding(
    scoping: &Scoping,
    symbol: oxc_syntax::symbol::SymbolId,
) -> bool {
    scoping.get_resolved_references(symbol).next().is_some()
}

/// A call of the module function named `name` whose name starts at `start`, which the checker has
/// no fact for.
pub fn call<'a>(
    ctx: &mut TraverseCtx<'a, ()>,
    bindings: &mut Bindings,
    name: &BoundIdentifier<'a>,
    start: u32,
    arguments: Vec<'a, Argument<'a>>,
) -> Expression<'a> {
    let callee = name.create_read_expression(ctx);
    if let Expression::Identifier(identifier) = &callee
        && let Some(reference) = identifier.reference_id.get()
    {
        bindings
            .function_reads
            .insert(reference, crate::hir::FunctionId(start));
    }
    Expression::new_call_expression(SPAN, callee, None, arguments, false, ctx)
}

impl<'a> Declared<'a> {
    /// A call of the function, which the checker has no fact for.
    pub fn call(
        &self,
        ctx: &mut TraverseCtx<'a, ()>,
        bindings: &mut Bindings,
        arguments: Vec<'a, Argument<'a>>,
    ) -> Expression<'a> {
        call(ctx, bindings, &self.name, self.function.0, arguments)
    }
}
