//! Function expressions of a closure signature (`check::FunctionTagFacts::closures`), written as
//! the objects they are held as: each becomes a module function that takes what it captures
//! before its own parameters, and the object is an instance of a class with a field for each
//! captured variable whose one method calls that function. A call through a value becomes a call
//! of that method, which the checker holds as a call of the signature's view.
//!
//! Why classes written as text and parsed: the checker never saw them, so every fact the lowering
//! reads for a class (shape, fields, constructor, method, view target) is keyed by an offset this
//! pass chooses. The text is parsed at an offset past everything the checker numbered, so no node of
//! the classes can hit a fact of the source by its span, and each name that is an identity is at an
//! offset the pass knows.
//!
//! Why the captured variables become parameters named like them: the scoping is rebuilt after the
//! functions are moved, which resolves each read in the body to the parameter with no rebinding.
use super::lexical_queries::{PreparedQueries, moved_function_queries};
use super::literal_substitution::{CapturedLiterals, finish_property};
use super::*;
use crate::check::{
    ClosureCapture, ClosureDispatch, ClosureNamed, MethodSignature, ObjectMethodTarget,
    ParameterSignature, ResolverCall, ReturnKind, SourceSpan,
};
use crate::hir::{FieldId, FunctionId, ShapeId, ViewTarget};
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_span::{GetSpan, SourceType};
use oxc_syntax::reference::ReferenceFlags;
use oxc_traverse::Ancestor;
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};
use typeudon_frontend_registration::top_level;

/// A function expression that has been moved out, and what its class and function need.
struct Moved<'a> {
    signature: usize,
    names: std::vec::Vec<String>,
    /// The captured variables, after the owner when `owner` is set.
    captures: std::vec::Vec<ClosureCapture>,
    /// The class whose `this` the function reads: the function becomes a method of it.
    owner: Option<crate::check::ClosureOwner>,
    owner_created: Option<Span>,
    /// The parameters and body of the function; none for a resolving function, whose method
    /// calls the capture itself (`ClosureFunction::resolver`).
    written: Option<(
        oxc_allocator::Box<'a, FormalParameters<'a>>,
        oxc_allocator::Box<'a, FunctionBody<'a>>,
    )>,
    return_type: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    resolver: Option<bool>,
    class: String,
    function: String,
    /// The parameters of the signature, and how many the function itself takes.
    signature_parameters: usize,
    arrows: usize,
    void: bool,
    /// For each of `names`, the start of the read the `new` hands it over by, where the
    /// capture is followed (`ClosureCapture::followed`).
    created: std::vec::Vec<Option<u32>>,
    /// The span of the function expression, which the `new` that replaces it keeps.
    span: Span,
    /// The wider signatures the object is also held as.
    supers: std::vec::Vec<usize>,
}

/// The object of a module function read as a value of a closure signature: a class whose method
/// calls the function, and the module constant that holds its one instance.
struct NamedValue {
    /// The class that declares `function`, for a method.
    method: Option<ShapeId>,
    /// The method is static: it is called on its class.
    is_static: bool,
    /// The name of that class.
    owner: Option<String>,
    signature: usize,
    function: String,
    /// The start of the function's name, which identifies it.
    start: u32,
    parameters: usize,
    class: String,
    value: String,
    /// The start of each read the constant replaced.
    reads: std::vec::Vec<(u32, u32)>,
    /// The signatures besides `signature` that the object answers for: those the function is
    /// also read as, and those any of them widens to.
    others: std::vec::Vec<usize>,
}

/// The offsets in the parsed text of one `NamedValue`.
#[derive(Default)]
struct NamedNames {
    method: u32,
    call: u32,
    class: u32,
    value: u32,
    /// The `new` expression that makes the instance.
    made: (u32, u32),
    /// The name of the method in the call, for a method.
    receiverless: Option<u32>,
    /// For each of `NamedValue::others`: the offset of its method, of the name of the function
    /// it calls, and of the method name in that call, for a method.
    others: std::vec::Vec<(u32, u32, Option<u32>)>,
    /// The calls of a static method, from the class to the end of the arguments.
    statics: std::vec::Vec<(u32, u32)>,
}

/// The offsets of the names of one class and function in the parsed text.
#[derive(Default)]
struct Names {
    class: u32,
    constructor: u32,
    method: u32,
    function: u32,
    call: u32,
    /// The method of the owner that the forwarding method calls, by the offset of its name there.
    owner_call: u32,
    /// The end of that name.
    owner_call_end: u32,
    owner_invocation: (u32, u32),
    /// For each wider signature the class also answers for: the offset of the forwarding method
    /// and of the name of the call of the class's own method in it.
    forwards: std::vec::Vec<(u32, u32)>,
    /// The span of a resolving function's call.
    call_site: (u32, u32),
    fields: std::vec::Vec<u32>,
    written: std::vec::Vec<u32>,
    read: std::vec::Vec<u32>,
}

fn merge_closure(
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    closure: &Moved<'_>,
    names: &Names,
) {
    merge(
        checked,
        bindings,
        &closure.captures,
        (closure.signature, closure.arrows),
        closure.span,
        (names, closure.owner, closure.owner_created),
        &checked
            .function_tags
            .supers_of(closure.signature)
            .into_iter()
            .zip(&names.forwards)
            .map(|(signature, (method, call))| Forward {
                signature,
                method: *method,
                own_call: Some(*call),
            })
            .collect::<std::vec::Vec<_>>(),
    );
}

enum CapturedField<'a> {
    Closure(String),
    Signature(TSType<'a>),
}

impl<'a> CapturedField<'a> {
    fn duplicate(&self, allocator: &'a Allocator) -> Self {
        match self {
            Self::Closure(class) => Self::Closure(class.clone()),
            Self::Signature(ty) => Self::Signature(ty.clone_in(allocator)),
        }
    }
}

fn duplicate_captured_fields<'a>(
    fields: &HashMap<String, CapturedField<'a>>,
    allocator: &'a Allocator,
) -> HashMap<String, CapturedField<'a>> {
    fields
        .iter()
        .map(|(name, field)| (name.clone(), field.duplicate(allocator)))
        .collect()
}

struct CapturedRecord<'a> {
    shape: ShapeId,
    array: bool,
    fields: HashMap<String, CapturedField<'a>>,
}

/// The closure constructor and the lifted function receive the same
/// captures, except that an owner becomes the method's implicit receiver.
struct CaptureParameters<'s, 'a> {
    allocator: &'a Allocator,
    declared: &'s HashMap<u32, String>,
    captures: &'s [ClosureCapture],
    owner: Option<crate::check::ClosureOwner>,
    signature: Option<&'s MethodSignature>,
    generated: &'s super::closure_storage::GeneratedCaptures,
    checked: &'s CheckedSource,
    records: &'s HashMap<u32, CapturedRecord<'a>>,
    bound_entries: &'s mut HashMap<InstancePosition, std::vec::Vec<BoundEntry>>,
}

impl<'a> CaptureParameters<'_, 'a> {
    fn capture_annotation(
        &self,
        capture: &ClosureCapture,
        carrier: crate::hir::ValueType,
        builder: &oxc_ast::builder::AstBuilder<'a>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        if carrier != capture.ty || capture.ty.null || capture.ty.undefined {
            return None;
        }
        let record = self.records.get(&capture.declaration.oxc_offset())?;
        object_capture_annotation(record, self.checked, builder)
    }

    fn annotate_class(
        &mut self,
        class: &mut Statement<'a>,
        closure: &Moved<'_>,
        names: &Names,
        group: &crate::check::ClosureSignature,
    ) {
        let Statement::ClassDeclaration(class) = class else {
            return;
        };
        let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
        // In printable source the resolver's capture is the actual JS function,
        // not the physical Promise cell. Derive its function annotation from
        // the same checked forwarding entry that calls it.
        let resolver_type = closure.resolver.and_then(|_| {
            let entry = class.body.body.iter_mut().find_map(|element| {
                let ClassElement::MethodDefinition(method) = element else {
                    return None;
                };
                (method.key.span().start == names.method).then_some(method)
            })?;
            annotate_entry_parameters(self.allocator, &mut entry.value.params, group);
            if entry
                .value
                .params
                .items
                .iter()
                .any(|parameter| parameter.type_annotation.is_none())
            {
                return None;
            }
            let mut parameters = entry.value.params.clone_in(self.allocator);
            parameters.kind = FormalParameterKind::Signature;
            Some(TSType::new_ts_function_type(
                SPAN,
                None,
                None,
                parameters,
                TSTypeAnnotation::boxed(
                    SPAN,
                    TSType::new_ts_void_keyword(SPAN, &builder),
                    &builder,
                ),
                &builder,
            ))
        });
        for element in &mut class.body.body {
            if let ClassElement::PropertyDefinition(field) = element {
                if let Some(index) = names
                    .fields
                    .iter()
                    .position(|&site| site == field.key.span().start)
                    && let Some(signature) = self.signature
                    && let Some((capture, parameter)) = self
                        .captures
                        .get(index)
                        .zip(signature.parameters.get(index))
                {
                    field.type_annotation = resolver_type
                        .as_ref()
                        .map(|ty| {
                            TSTypeAnnotation::boxed(SPAN, ty.clone_in(self.allocator), &builder)
                        })
                        .or_else(|| {
                            self.generated
                                .annotation(capture, parameter.ty, &builder)
                                .or_else(|| {
                                    self.capture_annotation(capture, parameter.ty, &builder)
                                })
                        });
                }
                continue;
            }
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            if method.kind == MethodDefinitionKind::Constructor {
                self.annotate(&mut method.value.params, 0);
                if let Some(ty) = resolver_type.as_ref()
                    && let Some(parameter) = method.value.params.items.first_mut()
                {
                    parameter.type_annotation = Some(TSTypeAnnotation::boxed(
                        SPAN,
                        ty.clone_in(self.allocator),
                        &builder,
                    ));
                }
            } else {
                let at = method.key.span().start;
                let entry = if at == names.method && !self.captures.is_empty() {
                    Some(group)
                } else {
                    names.forwards.iter().zip(&closure.supers).find_map(
                        |(&(site, _), &signature)| {
                            (site == at).then(|| &self.checked.function_tags.closures[signature])
                        },
                    )
                };
                if let Some(entry) = entry {
                    annotate_entry_parameters(self.allocator, &mut method.value.params, entry);
                }
            }
        }
    }

    fn annotate(&mut self, params: &mut FormalParameters<'a>, skip: usize) {
        let Some(signature) = self.signature else {
            return;
        };
        let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
        let captures = self.captures.iter().zip(&signature.parameters).skip(skip);
        for (index, (param, (capture, ty))) in params.items.iter_mut().zip(captures).enumerate() {
            if self
                .checked
                .function_tags
                .bound_targets
                .contains(&capture.declaration)
                && !capture.cell
                && !capture.deferred
                && !capture.ty.nullable()
                && capture.ty == ty.ty
                && let BindingPattern::BindingIdentifier(id) = &param.pattern
            {
                use oxc_allocator::UnstableAddress;
                self.bound_entries
                    .entry(capture.declaration)
                    .or_default()
                    .push(if self.generated.has(capture) {
                        BoundEntry::Closure
                    } else {
                        BoundEntry::Tag(id.unstable_address())
                    });
            }
            if let Some(annotation) = self.generated.annotation(capture, ty.ty, &builder) {
                param.type_annotation = Some(annotation);
                continue;
            }
            // A generated cell has a module binding identified by its shape.
            // Ordinary captured values require an authenticated exact source type
            // compatible with this actual storage/entry carrier, never the carrier alone.
            if skip == 0
                && index == 0
                && let Some(owner) = self.owner
                && let Some(native) = owner.native()
                && let Some(name) = self.declared.get(&owner.shape.0)
            {
                let nominal = synthesized_functions::NominalNames {
                    objects: None,
                    views: None,
                    native_owner: Some((native, name)),
                };
                param.type_annotation =
                    synthesized_functions::annotation(ty, &builder, Some(&nominal));
                continue;
            }
            if capture.cell || capture.printable.is_some() {
                param.type_annotation = synthesized_functions::capture_annotation(
                    capture,
                    ty,
                    &builder,
                    Some(self.declared),
                );
            }
            if param.type_annotation.is_none() {
                param.type_annotation = self.capture_annotation(capture, ty.ty, &builder);
            }
        }
    }
}

/// A captured local record has no authored type name. Print its actual checked
/// scalar fields and the generated closure class or checked signature of each
/// callable field so generated closure types remain strict TypeScript.
fn object_capture_annotation<'a>(
    record: &CapturedRecord<'a>,
    checked: &CheckedSource,
    builder: &oxc_ast::builder::AstBuilder<'a>,
) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
    use crate::hir::PayloadKind;
    let layout = checked.object_facts.record_shapes.get(&record.shape)?;
    let mut members = Vec::new_in(builder);
    let mut listed = HashSet::default();
    for field in &layout.fields {
        if field.role != crate::check::FieldRole::Declared {
            return None;
        }
        let ty = match field.ty.payload {
            Some(PayloadKind::Scalar(_)) => {
                synthesized_functions::value_type(field.ty, builder, None)?
            }
            _ => match record.fields.get(&field.name) {
                Some(CapturedField::Closure(class)) => {
                    let reference = TSTypeName::new_identifier_reference(
                        SPAN,
                        builder.allocator().alloc_str(class),
                        builder,
                    );
                    TSType::new_ts_type_reference(SPAN, reference, None, builder)
                }
                Some(CapturedField::Signature(ty)) => ty.clone_in(builder.allocator()),
                None => continue,
            },
        };
        listed.insert(field.name.clone());
        let key = PropertyKey::new_string_literal(
            SPAN,
            builder.allocator().alloc_str(&field.name),
            None,
            builder,
        );
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            field.optional,
            false,
            key,
            Some(TSTypeAnnotation::boxed(SPAN, ty, builder)),
            builder,
        ));
    }
    for (name, field) in &record.fields {
        if listed.contains(name) {
            continue;
        }
        let ty = match field {
            CapturedField::Closure(class) => {
                let reference = TSTypeName::new_identifier_reference(
                    SPAN,
                    builder.allocator().alloc_str(class),
                    builder,
                );
                TSType::new_ts_type_reference(SPAN, reference, None, builder)
            }
            CapturedField::Signature(ty) => ty.clone_in(builder.allocator()),
        };
        let key = PropertyKey::new_string_literal(
            SPAN,
            builder.allocator().alloc_str(name),
            None,
            builder,
        );
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            key,
            Some(TSTypeAnnotation::boxed(SPAN, ty, builder)),
            builder,
        ));
    }
    let element = TSType::new_ts_type_literal(SPAN, members, builder);
    let ty = if record.array {
        synthesized_functions::array_type(element, false, builder)
    } else {
        element
    };
    Some(TSTypeAnnotation::boxed(SPAN, ty, builder))
}

fn plain_function_type<'a>(
    expression: &Expression<'a>,
    allocator: &'a Allocator,
) -> Option<TSType<'a>> {
    let (params, return_type) = match expression {
        Expression::FunctionExpression(function)
            if !function.r#async
                && !function.generator
                && function.type_parameters.is_none()
                && function.this_param.is_none() =>
        {
            (&function.params, function.return_type.as_ref()?)
        }
        Expression::ArrowFunctionExpression(arrow)
            if !arrow.r#async && arrow.type_parameters.is_none() =>
        {
            (&arrow.params, arrow.return_type.as_ref()?)
        }
        _ => return None,
    };
    if params.items.iter().any(|param| {
        param.type_annotation.is_none()
            || param.initializer.is_some()
            || !param.decorators.is_empty()
            || param.accessibility.is_some()
    }) || params.rest.is_some()
    {
        return None;
    }
    let mut params = params.clone_in(allocator);
    params.kind = FormalParameterKind::Signature;
    let return_type = return_type.clone_in(allocator);
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    Some(TSType::new_ts_function_type(
        SPAN,
        None,
        None,
        params,
        return_type,
        &builder,
    ))
}

type CapturedFieldMap<'a> = HashMap<String, CapturedField<'a>>;
type CapturedShapeLiterals<'a> = HashMap<ShapeId, std::vec::Vec<(Span, CapturedFieldMap<'a>)>>;

struct CapturedRecords<'a, 's> {
    allocator: &'a Allocator,
    checked: &'s CheckedSource,
    method_closures: &'s HashMap<u32, String>,
    by_shape: CapturedShapeLiterals<'a>,
}

impl<'a> Visit<'a> for CapturedRecords<'a, '_> {
    fn visit_object_expression(&mut self, expression: &ObjectExpression<'a>) {
        let site = typeudon_frontend_registration::site::Site::of_oxc_span(expression.span);
        if let Some(&shape) = self.checked.object_facts.record_literals.get(&site) {
            let mut fields = HashMap::default();
            for property in &expression.properties {
                let ObjectPropertyKind::ObjectProperty(property) = property else {
                    continue;
                };
                let name = match &property.key {
                    PropertyKey::StaticIdentifier(name) => Some(name.name.to_string()),
                    PropertyKey::StringLiteral(name) => name.value.as_str().map(str::to_owned),
                    _ => None,
                };
                let Some(name) = name else {
                    continue;
                };
                if let Some(class) = self.method_closures.get(&property.key.span().start) {
                    fields.insert(name, CapturedField::Closure(class.clone()));
                } else if let Some(ty) = plain_function_type(&property.value, self.allocator) {
                    fields.insert(name, CapturedField::Signature(ty));
                }
            }
            self.by_shape
                .entry(shape)
                .or_default()
                .push((expression.span, fields));
        }
        walk::walk_object_expression(self, expression);
    }
}

struct DeferredCaptureTypes<'a, 's> {
    allocator: &'a Allocator,
    records: HashMap<u32, CapturedRecord<'a>>,
    checked: &'s CheckedSource,
}

impl<'a, 's> VisitMut<'a> for DeferredCaptureTypes<'a, 's> {
    fn visit_variable_declarator(&mut self, declarator: &mut VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(record) = self.records.get(&id.span.start)
        {
            let builder = oxc_ast::builder::AstBuilder::new(self.allocator);
            if let Some(annotation) = object_capture_annotation(record, self.checked, &builder) {
                declarator.type_annotation = Some(annotation);
            }
        }
        walk_mut::walk_variable_declarator(self, declarator);
    }
}

fn capture_records<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    moved: &[Moved<'_>],
    method_closures: &HashMap<u32, String>,
) -> HashMap<u32, CapturedRecord<'a>> {
    let mut collected = CapturedRecords {
        allocator,
        checked,
        method_closures,
        by_shape: HashMap::default(),
    };
    collected.visit_program(program);
    let mut records: HashMap<u32, CapturedRecord<'a>> = HashMap::default();
    let mut deferred: HashMap<u32, CapturedRecord<'a>> = HashMap::default();
    for capture in moved
        .iter()
        .flat_map(|closure| &closure.captures)
        .filter(|capture| !capture.ty.null && !capture.ty.undefined)
    {
        use crate::hir::{ArrayElementKind, PayloadKind};
        let (shape, array) = match capture.ty.payload {
            Some(PayloadKind::Object(shape)) => (shape, false),
            Some(PayloadKind::Array(ArrayElementKind::Object(shape))) => (shape, true),
            _ => continue,
        };
        let Some(entries) = collected.by_shape.get(&shape) else {
            continue;
        };
        let read = capture.reads.first().map(|read| read.start.offset);
        let Some((_, fields)) = entries
            .iter()
            .find(|(span, _)| read.is_some_and(|at| span.start <= at && at < span.end))
            .or_else(|| (entries.len() == 1).then(|| &entries[0]))
        else {
            continue;
        };
        let offset = capture.declaration.oxc_offset();
        if capture.deferred {
            deferred.insert(
                offset,
                CapturedRecord {
                    shape,
                    array,
                    fields: duplicate_captured_fields(fields, allocator),
                },
            );
        }
        records.insert(
            offset,
            CapturedRecord {
                shape,
                array,
                fields: duplicate_captured_fields(fields, allocator),
            },
        );
    }
    if !deferred.is_empty() {
        let mut annotate = DeferredCaptureTypes {
            allocator,
            records: deferred,
            checked,
        };
        annotate.visit_program(program);
    }
    records
}

fn apply_named_values<'a>(
    allocator: &'a Allocator,
    parsed: &mut impl Iterator<Item = Statement<'a>>,
    statements: &mut std::vec::Vec<Statement<'a>>,
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    named: &[NamedValue],
    named_names: &[NamedNames],
) {
    for (value, names) in named.iter().zip(named_names) {
        let mut class = parsed
            .next()
            .expect("a class was written for each function");
        let constant = parsed
            .next()
            .expect("a constant was written after each class");
        if value.owner.is_none() {
            bindings
                .output_callbacks
                .forwarders
                .insert(names.method, value.start);
        }
        annotate_named_methods(
            allocator,
            &mut class,
            value,
            names,
            &checked.function_tags.closures,
        );
        statements.push(class);
        statements.push(constant);
        let span = Span::new(names.made.0, names.made.1);
        let class_names = Names {
            class: names.class,
            method: names.method,
            ..Names::default()
        };
        merge(
            checked,
            bindings,
            &[],
            (value.signature, 0),
            span,
            (&class_names, None, None),
            &value
                .others
                .iter()
                .zip(&names.others)
                .map(|(signature, (method, ..))| Forward {
                    signature: *signature,
                    method: *method,
                    own_call: None,
                })
                .collect::<std::vec::Vec<_>>(),
        );
        let receiverless = names
            .receiverless
            .into_iter()
            .chain(names.others.iter().filter_map(|(.., name)| *name));
        if value.is_static {
            record_static_calls(checked, value, &names.statics);
        } else if let Some(shape) = value.method {
            for name in receiverless {
                let site = typeudon_frontend_registration::site::Site::of_name_span(
                    name,
                    name + value.function.len() as u32,
                );
                let calls = &mut checked.project_calls;
                calls.receiverless_method_calls.insert(site);
                calls.object_method_calls.insert(
                    site,
                    ObjectMethodTarget {
                        shape,
                        method: value.start,
                    },
                );
            }
        }
    }
}

fn annotate_named_methods<'a>(
    allocator: &'a Allocator,
    class: &mut Statement<'a>,
    value: &NamedValue,
    names: &NamedNames,
    closures: &[crate::check::ClosureSignature],
) {
    let Statement::ClassDeclaration(class) = class else {
        return;
    };
    for element in &mut class.body.body {
        let ClassElement::MethodDefinition(method) = element else {
            continue;
        };
        let at = method.key.span().start;
        let signature = if at == names.method {
            Some(value.signature)
        } else {
            names
                .others
                .iter()
                .position(|(method, ..)| *method == at)
                .map(|index| value.others[index])
        };
        if let Some(signature) = signature {
            annotate_entry_parameters(allocator, &mut method.value.params, &closures[signature]);
        }
    }
}

/// The one writer of the parameter types of every generated entry: the exact checked source
/// projection, or else the carrier the entry receives (a function parameter arrives as its tag).
/// A record or collection without a projection stays unannotated.
fn annotate_entry_parameters<'a>(
    allocator: &'a Allocator,
    params: &mut FormalParameters<'a>,
    group: &crate::check::ClosureSignature,
) {
    annotate_written_parameters(allocator, params, group);
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    for (param, carrier) in params.items.iter_mut().zip(&group.signature.parameters) {
        if param.type_annotation.is_none() {
            param.type_annotation = synthesized_functions::annotation(carrier, &builder, None);
        }
    }
}

/// Why no carrier here: an authored body follows the parameters of a moved function, and it uses
/// them as their source type, which the carrier of an enum is not.
fn annotate_written_parameters<'a>(
    allocator: &'a Allocator,
    params: &mut FormalParameters<'a>,
    group: &crate::check::ClosureSignature,
) {
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    for (param, (projection, carrier)) in params.items.iter_mut().zip(
        group
            .exact_parameters
            .iter()
            .zip(&group.signature.parameters),
    ) {
        if param.type_annotation.is_none() {
            param.type_annotation = projection
                .as_ref()
                .and_then(|ty| synthesized_functions::exact_annotation(ty, carrier.ty, &builder));
        }
    }
}

/// New held entries may use only the actual generated class storage
/// projection of the value consumed by their checked terminal call.
fn verify_trailing_closure_routes(
    checked: &CheckedSource,
    generated: &super::closure_storage::GeneratedCaptures,
) -> anyhow::Result<()> {
    let facts = &checked.function_tags;
    if facts.trailing_receivers.is_empty() {
        return Ok(());
    }
    let projected: HashSet<_> = facts
        .closure_storage_components
        .iter()
        .flat_map(|component| {
            component
                .bindings
                .iter()
                .filter(|binding| {
                    !binding.origins.is_empty()
                        && (binding.annotation.is_some()
                            || binding.inferred_holder && binding.origins.len() == 1
                            || component.ordered.as_ref().is_some_and(|ordered| {
                                ordered.binding_origins.iter().any(|origins| {
                                    origins.declaration == binding.declaration
                                        && origins.materialize
                                })
                            }))
                        && binding
                            .origins
                            .iter()
                            .all(|origin| generated.projected(*origin))
                })
                .flat_map(|binding| &binding.uses)
                .filter(|use_| !use_.write && !use_.type_query)
                .map(|use_| (component.signature, use_.span))
        })
        .collect();
    for (call, receiver) in &facts.trailing_receivers {
        let Some(signature) = InstanceSpan::from_oxc(Span::new(call.start, call.end))
            .and_then(|site| facts.closure_calls.get(&site))
        else {
            continue;
        };
        if !projected.contains(&(*signature, *receiver)) {
            return Err(facts.trailing_receiver_error(*call));
        }
    }
    Ok(())
}

fn verify_generated_capture_routes(
    checked: &CheckedSource,
    moved: &[Moved<'_>],
    generated: &super::closure_storage::GeneratedCaptures,
) -> anyhow::Result<()> {
    let mut remaining = checked
        .function_tags
        .required_callable_capture_reads
        .clone();
    for closure in moved {
        let origin = SourceSpan {
            start: closure.span.start,
            end: closure.span.end,
        };
        for capture in &closure.captures {
            if generated.projected(origin) && generated.has(capture) {
                for read in &capture.reads {
                    remaining.remove(read);
                }
            }
        }
    }
    if !remaining.is_empty() {
        return Err(typeudon_hir::Unsupported::reject(
            "a callable capture of the running behaviour has no complete generated callable type projection",
        ));
    }
    Ok(())
}

pub(super) fn retain_receivers(facts: &mut crate::check::FunctionTagFacts) -> anyhow::Result<()> {
    if facts.receiver_captures.is_empty() {
        return Ok(());
    }
    for function in facts.closure_functions.values_mut() {
        for index in (0..function.captures.len()).rev() {
            let capture = &function.captures[index];
            let Some(receipt) = capture
                .reads
                .iter()
                .find_map(|read| facts.receiver_captures.get(read))
            else {
                continue;
            };
            let Some((owner, projection)) = receipt.retained(capture).filter(|_| {
                function.owner.is_none()
                    && function.resolver.is_none()
                    && capture
                        .reads
                        .iter()
                        .all(|read| facts.receiver_captures.get(read) == Some(receipt))
            }) else {
                typeudon_hir::bail_unsupported!(
                    "a retained closure requires one checked lexical receiver and its exact root class type"
                );
            };
            function.captures.remove(index);
            function.owner = Some(owner);
            function.owner_printable = Some(projection);
        }
    }
    Ok(())
}

fn attach_owner_methods<'a>(
    program: &mut Program<'a>,
    owned: std::vec::Vec<(ShapeId, ClassElement<'a>)>,
) -> anyhow::Result<()> {
    for (owner, method) in owned {
        let mut owners = top_level::classes_mut(program)
            .filter(|class| class.id.as_ref().is_some_and(|id| id.span.start == owner.0));
        let class = owners
            .next()
            .filter(|_| owners.next().is_none())
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "a closure requires a unique retained top-level lexical class declaration",
                )
            })?;
        class.body.body.push(method);
    }
    Ok(())
}

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    dispatch: &mut Dispatch<'a>,
    root_types: &super::retained_source::RootTypes,
) -> anyhow::Result<Scoping> {
    if checked.function_tags.closure_functions.is_empty()
        && checked.function_tags.closure_calls.is_empty()
        && checked.function_tags.closure_named.is_empty()
        && checked.locals.record_entries.is_empty()
    {
        return Ok(scoping);
    }
    let storage = std::mem::take(&mut bindings.closure_storage_prepared);
    let queries = moved_function_queries(
        program,
        &scoping,
        checked,
        |span| {
            InstanceSpan::from_oxc(oxc_span::Span::new(span.start, span.end))
                .is_some_and(|site| checked.function_tags.closure_functions.contains_key(&site))
        },
        |_| false,
    )?;
    let mut pass = ClosureViews::new(allocator, program, &scoping, checked, queries, root_types);
    let scoping = traverse_mut(&mut pass, allocator, program, scoping, ());
    if let Some(declaration) = pass.missing_capture {
        typeudon_hir::bail_unsupported!(
            "a closure capture requires a retained binding for its checked declaration at {declaration:?}"
        );
    }
    *dispatch = pass.dispatch;
    let ClosureViews {
        queries,
        moved,
        view_calls,
        optional_receivers,
        next,
        named,
        class_tests,
        declared,
        method_closures,
        ..
    } = pass;
    queries.finish()?;
    let generated_captures = super::closure_storage::apply(
        allocator,
        program,
        &scoping,
        checked,
        &storage,
        moved
            .iter()
            .map(|closure| super::closure_storage::CreatedClosure {
                site: SourceSpan {
                    start: closure.span.start,
                    end: closure.span.end,
                },
                signature: closure.signature,
                class: &closure.class,
            }),
        bindings,
    )?;
    std::mem::take(&mut bindings.callable_direct_entries).apply(
        allocator,
        program,
        &bindings.synthesized_functions,
        &generated_captures,
    );
    let records = capture_records(allocator, program, checked, &moved, &method_closures);
    verify_generated_capture_routes(checked, &moved, &generated_captures)?;
    verify_trailing_closure_routes(checked, &generated_captures)?;
    record_class_tests(checked, class_tests);
    for (span, ty) in optional_receivers {
        checked.erased.optional_receivers.insert(span, ty);
    }
    for (span, view, member) in view_calls {
        checked.view_facts.view_calls.insert(span, (view, member));
    }
    if moved.is_empty() && named.is_empty() {
        checked.view_facts.next_synthetic = next;
        // Accessor signatures own scopes even if no closure class was added.
        if !checked.locals.record_entries.is_empty() {
            return Ok(super::rebuilt(program));
        }
        return Ok(scoping);
    }
    let base = next;
    let mut text = " ".repeat(base as usize);
    let mut names = std::vec::Vec::new();
    for closure in &moved {
        if let Some((parameters, body)) = &closure.written {
            typeudon_frontend_registration::static_receivers::verify_closure_receiver(
                parameters, body, checked,
            )?;
        }
        names.push(write_class(
            &mut text,
            closure,
            &checked.function_tags.closures,
        ));
    }
    let named_names: std::vec::Vec<NamedNames> = named
        .iter()
        .map(|value| write_named(&mut text, value, &checked.function_tags.closures))
        .collect();
    let text: &'a str = allocator.alloc_str(&text);
    let parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
    let mut statements = std::vec::Vec::new();
    let mut owned = std::vec::Vec::new();
    let mut parsed = parsed.program.body.into_iter();
    for (closure, names) in moved.into_iter().zip(&names) {
        merge_closure(checked, bindings, &closure, names);
        let mut class = parsed
            .next()
            .expect("a class was written for each function");
        let mut capture_parameters = CaptureParameters {
            bound_entries: &mut bindings.bound_entries,
            allocator,
            declared: &declared,
            captures: &closure.captures,
            owner: closure.owner,
            signature: checked
                .project_calls
                .constructor_signatures
                .get(&SourceOffset(names.constructor)),
            generated: &generated_captures,
            checked,
            records: &records,
        };
        capture_parameters.annotate_class(
            &mut class,
            &closure,
            names,
            &checked.function_tags.closures[closure.signature],
        );
        let (items, body) = match closure.written {
            Some((mut params, body)) => {
                annotate_written_parameters(
                    allocator,
                    &mut params,
                    &checked.function_tags.closures[closure.signature],
                );
                (Some(params.unbox().items), Some(body))
            }
            None => (None, None),
        };
        if let Some(rejected) = closure.resolver {
            statements.push(class);
            record_forwarding_call(checked, names.call_site, closure.span.start, rejected);
        } else if let Some(owner) = closure.owner {
            let (Some(items), Some(body)) = (items, body) else {
                unreachable!("only a resolving function has no written body")
            };
            let Some(Statement::ClassDeclaration(mut holder)) = parsed.next() else {
                unreachable!("a holder class was written after each class")
            };
            let Some(ClassElement::MethodDefinition(mut method)) = holder.body.body.pop() else {
                unreachable!("the holder has the method")
            };
            capture_parameters.annotate(&mut method.value.params, 1);
            record_captures(checked, names.function, closure.created);
            method.value.params.items.extend(items);
            method.value.body = Some(body);
            method.value.return_type = closure.return_type;
            owned.push((owner.shape, ClassElement::MethodDefinition(method)));
            statements.push(class);
        } else {
            let (Some(items), Some(body)) = (items, body) else {
                unreachable!("only a resolving function has no written body")
            };
            if closure.captures.is_empty() {
                // A function that captures nothing is the method of its class as it is written.
                let Statement::ClassDeclaration(mut class) = class else {
                    unreachable!("a class was written for each function")
                };
                let method = class
                    .body
                    .body
                    .iter_mut()
                    .find_map(|element| match element {
                        ClassElement::MethodDefinition(method)
                            if method.kind == MethodDefinitionKind::Method =>
                        {
                            Some(method)
                        }
                        _ => None,
                    })
                    .expect("the class has its method");
                for (position, item) in items.into_iter().enumerate() {
                    method.value.params.items.insert(position, item);
                }
                method.value.body = Some(body);
                method.value.return_type = closure.return_type;
                statements.push(Statement::ClassDeclaration(class));
            } else {
                let Some(Statement::FunctionDeclaration(mut function)) = parsed.next() else {
                    unreachable!("a function was written after each class")
                };
                capture_parameters.annotate(&mut function.params, 0);
                record_captures(checked, names.function, closure.created);
                function.params.items.extend(items);
                function.body = Some(body);
                function.return_type = closure.return_type;
                statements.push(Statement::FunctionDeclaration(function));
                statements.push(class);
            }
        }
    }
    apply_named_values(
        allocator,
        &mut parsed,
        &mut statements,
        checked,
        bindings,
        &named,
        &named_names,
    );
    checked.view_facts.next_synthetic = base + u32::try_from(text.len()).unwrap_or(0) + 1;
    attach_owner_methods(program, owned)?;
    let at = program
        .body
        .iter()
        .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
        .count();
    program.body.splice(at..at, statements);
    // The functions were moved and the classes are new: no scope owns them.
    let scoping = oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping();
    let mut reads = Reads {
        calls: names
            .iter()
            .filter(|names| names.call != 0)
            .map(|names| (names.call, names.function))
            .collect(),
        found: std::vec::Vec::new(),
    };
    reads.visit_program(program);
    for (reference, function) in reads.found {
        bindings
            .function_reads
            .insert(reference, FunctionId(function));
    }
    bind_named_reads(program, checked, bindings, dispatch, &named, &named_names);
    Ok(scoping)
}

fn bind_named_reads<'a>(
    program: &Program<'a>,
    checked: &CheckedSource,
    bindings: &mut Bindings,
    dispatch: &mut Dispatch<'a>,
    named: &[NamedValue],
    named_names: &[NamedNames],
) {
    let mut found = NamedReads {
        calls: named
            .iter()
            .zip(named_names)
            .flat_map(|(value, names)| {
                std::iter::once(names.call)
                    .chain(names.others.iter().map(|(_, call, _)| *call))
                    .map(|call| (call, value.start))
            })
            .collect(),
        values: named
            .iter()
            .zip(named_names)
            .map(|(value, names)| {
                (
                    names.value,
                    checked.function_tags.closures[value.signature].view,
                )
            })
            .collect(),
        reads: named
            .iter()
            .zip(named_names)
            .flat_map(|(value, names)| value.reads.iter().map(|read| (*read, names.value)))
            .collect(),
        function_reads: std::vec::Vec::new(),
        constants: std::vec::Vec::new(),
        template_reads: std::vec::Vec::new(),
    };
    found.visit_program(program);
    found.bind_values(bindings);
    if !dispatch.reads.is_empty() {
        dispatch.named.reads = found.reads;
    }
    for (reference, function) in found.function_reads {
        bindings
            .function_reads
            .insert(reference, FunctionId(function));
    }
    for (symbol, view) in found.constants {
        bindings
            .locals
            .insert(symbol, SyntheticBinding::FunctionValue { view });
    }
}

impl NamedReads {
    fn bind_values(&mut self, bindings: &mut Bindings) {
        for (reference, value) in self.template_reads.drain(..) {
            bindings
                .template_reads
                .insert(reference, SourceOffset(value));
        }
    }
}

/// The classes each `instanceof` of a view that the pass wrote accepts, as the lowering reads them.
fn record_class_tests(
    checked: &mut CheckedSource,
    tests: std::vec::Vec<(Span, std::vec::Vec<ShapeId>)>,
) {
    for (span, shapes) in tests {
        let site = typeudon_frontend_registration::site::Site::of_oxc_span(span);
        let tests = &mut checked.view_facts.view_instanceof;
        tests.insert(site, (shapes, false));
    }
}

/// The calls of the static method of `value` that the pass wrote, as the lowering reads them.
fn record_static_calls(checked: &mut CheckedSource, value: &NamedValue, calls: &[(u32, u32)]) {
    let shape = value.method.expect("a static method has its class");
    for &(start, end) in calls {
        let site =
            typeudon_frontend_registration::site::Site::of_oxc_call_span(Span::new(start, end));
        let target = crate::check::ProjectFunctionCall::Other(FunctionId(value.start));
        checked.project_calls.static_calls.insert(site, target);
        checked
            .project_calls
            .static_call_receivers
            .insert(site, shape);
    }
}

/// The call a resolving function's object makes, lowered as the executor's own calls are.
fn record_forwarding_call(
    checked: &mut CheckedSource,
    site: (u32, u32),
    read: u32,
    rejected: bool,
) {
    // The object settles the Promise of the executor whose resolving function `read` names.
    let resolves = &mut checked.host_calls.executor_resolves;
    let offset = InstancePosition::from_oxc(site.0);
    if let Some(&value) = resolves.get(&InstancePosition::from_oxc(read)) {
        resolves.insert(offset, value);
    }
    let call = ResolverCall {
        offset,
        rejected,
        later: true,
    };
    checked.host_calls.promise_executors.insert(
        typeudon_frontend_registration::site::Site::synthetic(site.0, site.1),
        Some(vec![call]),
    );
}

/// The symbols and references the passes need for the objects of `NamedValue`s, found by the
/// offsets of the text.
#[derive(Default)]
struct NamedReads {
    /// The offset of each class method's call of its function, and the function's start.
    calls: HashMap<u32, u32>,
    /// The offset of each constant's name, and the view the constant holds.
    values: HashMap<u32, crate::hir::ViewId>,
    /// The span of each read that names a constant, and the offset of the constant's name. Why
    /// the end too: the receiver of a method read starts where the read does.
    reads: HashMap<(u32, u32), u32>,
    function_reads: std::vec::Vec<(oxc_syntax::reference::ReferenceId, u32)>,
    constants: std::vec::Vec<(SymbolId, crate::hir::ViewId)>,
    template_reads: std::vec::Vec<(oxc_syntax::reference::ReferenceId, u32)>,
}

impl<'a> Visit<'a> for NamedReads {
    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        if let Some(view) = self.values.get(&identifier.span.start)
            && let Some(symbol) = identifier.symbol_id.get()
        {
            self.constants.push((symbol, *view));
        }
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let Some(reference) = identifier.reference_id.get() else {
            return;
        };
        if let Some(function) = self.calls.get(&identifier.span.start) {
            self.function_reads.push((reference, *function));
        }
        if let Some(value) = self
            .reads
            .get(&(identifier.span.start, identifier.span.end))
        {
            self.template_reads.push((reference, *value));
        }
    }
}

/// The names of the binding identifiers of the program, by the start of each.
#[derive(Default)]
struct Declared {
    names: HashMap<u32, String>,
}

impl<'a> Visit<'a> for Declared {
    fn visit_binding_identifier(&mut self, identifier: &BindingIdentifier<'a>) {
        self.names
            .insert(identifier.span.start, identifier.name.to_string());
    }
}

/// The reads of the module function that each class's method calls, by the start of the callee.
struct Reads {
    calls: HashMap<u32, u32>,
    found: std::vec::Vec<(oxc_syntax::reference::ReferenceId, u32)>,
}

impl<'a> Visit<'a> for Reads {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        if let Some(function) = self.calls.get(&identifier.span.start)
            && let Some(reference) = identifier.reference_id.get()
        {
            self.found.push((reference, *function));
        }
    }
}

/// The name of the method a forwarding method calls.
pub(super) const FORWARD_CALL: &str = "__Fn";

/// Writes the methods through which an object of signature `own` answers the calls through the
/// wider signatures `supers`, each calling the object's own method, and records the offset of each.
fn write_forwards(
    text: &mut String,
    supers: &[usize],
    taken: usize,
    closures: &[crate::check::ClosureSignature],
    names: &mut std::vec::Vec<(u32, u32)>,
) {
    let at = |text: &String| u32::try_from(text.len()).expect("the text is within u32");
    for wide in supers {
        let signature = &closures[*wide].signature;
        let named = |count: usize| {
            (0..count)
                .map(|index| format!("a{index}"))
                .collect::<std::vec::Vec<_>>()
                .join(", ")
        };
        let method = at(text);
        let passed = named(signature.parameters.len());
        text.push_str(&format!("__Fnw{wide}({passed}) {{ "));
        if signature.return_kind != ReturnKind::Void {
            text.push_str("return ");
        }
        text.push_str("this.");
        let call = at(text);
        let given = signature.parameters.len();
        let arguments = (0..taken)
            .map(|index| {
                if index < given {
                    format!("a{index}")
                } else {
                    "void 0".to_owned()
                }
            })
            .collect::<std::vec::Vec<_>>()
            .join(", ");
        text.push_str(&format!("{FORWARD_CALL}({arguments}); }} "));
        names.push((method, call));
    }
}

/// Writes the class and the function of `closure` at the end of `text`, and returns the offset of
/// each name in it.
fn write_class(
    text: &mut String,
    closure: &Moved<'_>,
    closures: &[crate::check::ClosureSignature],
) -> Names {
    let mut names = Names::default();
    let at = |text: &String| u32::try_from(text.len()).expect("the text is within u32");
    let count = closure.captures.len();
    text.push_str("class ");
    names.class = at(text);
    text.push_str(&closure.class);
    text.push_str(" { ");
    for index in 0..count {
        names.fields.push(at(text));
        text.push_str(&format!("c{index}; "));
    }
    if count > 0 {
        names.constructor = at(text);
        text.push_str("constructor(");
        text.push_str(
            &(0..count)
                .map(|index| format!("c{index}"))
                .collect::<std::vec::Vec<_>>()
                .join(", "),
        );
        text.push_str(") { ");
        for index in 0..count {
            names.written.push(at(text));
            text.push_str("this.");
            text.push_str(&format!("c{index} = c{index}; "));
        }
        text.push_str("} ");
    }
    names.method = at(text);
    text.push_str("__Fn(");
    if count == 0 {
        // The method takes the parameters the function does not write, after the ones it does,
        // under names the function's own parameters cannot spell.
        text.push_str(
            &(closure.arrows..closure.signature_parameters)
                .map(|index| format!("__omitted{index}"))
                .collect::<std::vec::Vec<_>>()
                .join(", "),
        );
        text.push_str(") {} ");
        write_forwards(
            text,
            &closure.supers,
            closure.signature_parameters,
            closures,
            &mut names.forwards,
        );
        text.push_str("}\n");
        return names;
    }
    let parameters = closure.signature_parameters;
    text.push_str(
        &(0..parameters)
            .map(|index| format!("a{index}"))
            .collect::<std::vec::Vec<_>>()
            .join(", "),
    );
    text.push_str(if closure.void { ") { " } else { ") { return " });
    if closure.resolver.is_some() {
        names.read.push(at(text));
        names.call_site.0 = at(text);
        text.push_str(if parameters == 0 {
            "this.c0()"
        } else {
            "this.c0(a0)"
        });
        names.call_site.1 = at(text);
        text.push_str("; } ");
        write_forwards(
            text,
            &closure.supers,
            closure.signature_parameters,
            closures,
            &mut names.forwards,
        );
        text.push_str("}\n");
        return names;
    }
    let first = usize::from(closure.owner.is_some());
    if closure.owner.is_some() {
        names.owner_invocation.0 = at(text);
        names.read.push(at(text));
        text.push_str("this.c0.");
        names.owner_call = at(text);
        names.owner_call_end = names.owner_call
            + u32::try_from(closure.function.len()).expect("the text is within u32");
    } else {
        names.call = at(text);
    }
    text.push_str(&closure.function);
    text.push('(');
    for index in first..count {
        if index > first {
            text.push_str(", ");
        }
        names.read.push(at(text));
        text.push_str("this.");
        text.push_str(&format!("c{index}"));
    }
    for index in 0..closure.arrows {
        if count > first || index > 0 {
            text.push_str(", ");
        }
        text.push_str(&format!("a{index}"));
    }
    text.push(')');
    names.owner_invocation.1 = at(text);
    text.push_str("; } ");
    write_forwards(
        text,
        &closure.supers,
        closure.signature_parameters,
        closures,
        &mut names.forwards,
    );
    text.push_str(if closure.owner.is_some() {
        "}\nclass __Holder { "
    } else {
        "}\nfunction "
    });
    names.function = at(text);
    text.push_str(&closure.function);
    text.push('(');
    text.push_str(
        &closure
            .names
            .iter()
            .map(String::as_str)
            .collect::<std::vec::Vec<_>>()
            .join(", "),
    );
    text.push_str(if closure.owner.is_some() {
        ") {} }\n"
    } else {
        ") {}\n"
    });
    names
}

/// Writes the class and the constant of `value` at the end of `text`, and returns the offset of
/// each name in it. Each method takes its signature's parameters and passes the function as many
/// arguments as it has parameters, `undefined` for those the signature lacks.
fn write_named(
    text: &mut String,
    value: &NamedValue,
    closures: &[crate::check::ClosureSignature],
) -> NamedNames {
    let mut names = NamedNames::default();
    let at = |text: &String| u32::try_from(text.len()).expect("the text is within u32");
    let listed = |signature: &crate::check::MethodSignature| {
        (0..signature.parameters.len())
            .map(|index| format!("a{index}"))
            .collect::<std::vec::Vec<_>>()
            .join(", ")
    };
    let method = |text: &mut String, name: &str, signature: usize| {
        let closure = &closures[signature].signature;
        let start = at(text);
        text.push_str(name);
        text.push('(');
        text.push_str(&listed(closure));
        text.push_str(if closure.return_kind == ReturnKind::Void {
            ") { "
        } else {
            ") { return "
        });
        let from = at(text);
        let receiverless = value
            .owner
            .as_ref()
            .filter(|_| !value.is_static)
            .map(|owner| {
                // The method reads no `this`: the lowering passes the call no receiver, so what is
                // written before its name only makes it a member call.
                text.push_str(owner);
                text.push_str(".prototype.");
                at(text)
            });
        if let Some(owner) = value.owner.as_ref().filter(|_| value.is_static) {
            text.push_str(owner);
            text.push('.');
        }
        let call = at(text);
        text.push_str(&value.function);
        text.push('(');
        // A signature with an optional parameter widens to one that passes fewer arguments
        // than the function takes.
        let passed = (0..value.parameters)
            .map(|index| {
                if index < closure.parameters.len() {
                    format!("a{index}")
                } else {
                    "void 0".to_owned()
                }
            })
            .collect::<std::vec::Vec<_>>()
            .join(", ");
        text.push_str(&passed);
        text.push(')');
        let whole = (from, at(text));
        text.push_str("; } ");
        (start, call, receiverless, whole)
    };
    text.push_str("class ");
    names.class = at(text);
    text.push_str(&value.class);
    text.push_str(" { ");
    let whole;
    (names.method, names.call, names.receiverless, whole) = method(text, "__Fn", value.signature);
    names.statics.push(whole);
    for other in &value.others {
        let written = method(text, &format!("__Fnw{other}"), *other);
        names.others.push((written.0, written.1, written.2));
        names.statics.push(written.3);
    }
    text.push_str("}\nconst ");
    names.value = at(text);
    text.push_str(&value.value);
    text.push_str(" = ");
    let made = at(text);
    text.push_str("new ");
    text.push_str(&value.class);
    text.push_str("()");
    names.made = (made, at(text));
    text.push_str(";\n");
    names
}

/// A further method of a class, through which its object answers for another signature.
struct Forward {
    signature: usize,
    /// The offset of the method's name.
    method: u32,
    /// The offset of the name of the call of the class's own method in it, when it calls that.
    own_call: Option<u32>,
}

/// Records which captures the leading parameters of the function at `name` stand for.
fn record_captures(checked: &mut CheckedSource, name: u32, created: std::vec::Vec<Option<u32>>) {
    for &at in created.iter().flatten() {
        checked
            .capture_creations
            .insert(SourceSpan { start: at, end: at });
    }
    checked.capture_parameters.insert(
        name,
        created
            .into_iter()
            .map(|at| {
                at.map_or(
                    crate::hir::CaptureEntry::Unfollowed,
                    crate::hir::CaptureEntry::Snapshot,
                )
            })
            .collect(),
    );
}

/// Records what the lowering reads for the class and function written for `closure`.
fn merge(
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    captures: &[ClosureCapture],
    (signature, arrows): (usize, usize),
    span: Span,
    (names, owner, owner_created): (&Names, Option<crate::check::ClosureOwner>, Option<Span>),
    forwards: &[Forward],
) {
    let closure = &checked.function_tags.closures[signature];
    let (view, member) = (closure.view, closure.member);
    let method_signature = closure.signature.clone();
    let shape = ShapeId(names.class);
    bindings
        .output_callables
        .insert(shape, SourceOffset(names.method));
    let objects = &mut checked.object_facts;
    objects.source_object_shapes.insert(shape);
    objects.source_constructed_shapes.insert(shape);
    objects.retained_object_shapes.insert(shape);
    let construction = typeudon_frontend_registration::site::Site::of_oxc_new_span(span);
    objects
        .object_new_shapes
        .insert(construction.position(), shape);
    for (offset, capture) in names.fields.iter().zip(captures) {
        objects
            .field_types
            .insert(SourceOffset(*offset), capture.ty);
    }
    for (index, offset) in names.fields.iter().enumerate() {
        // `this.c<index>`, written at the start of each of these.
        let length = u32::try_from("this.".len() + format!("c{index}").len())
            .expect("the text is within u32");
        for property in [names.written[index], names.read[index]] {
            checked.references.field_references.insert(
                typeudon_frontend_registration::site::Site::synthetic(property, property + length),
                FieldId(*offset),
            );
        }
    }
    let calls = &mut checked.project_calls;
    calls
        .method_signatures
        .insert(SourceOffset(names.method), method_signature.clone());
    if !captures.is_empty() {
        calls.constructor_signatures.insert(
            SourceOffset(names.constructor),
            MethodSignature {
                parameters: captures
                    .iter()
                    .map(|capture| ParameterSignature {
                        ty: capture.ty,
                        stable_reference: false,
                        never: false,
                    })
                    .collect(),
                return_kind: ReturnKind::Void,
                never: false,
            },
        );
        calls
            .constructor_calls
            .insert(construction, FunctionId(names.constructor));
    }
    let views = &mut checked.view_facts;
    views
        .views
        .get_mut(&view)
        .expect("the checker registered the view of the signature")
        .implementations
        .insert(
            shape,
            HashMap::from_iter([(member, ViewTarget::Method(FunctionId(names.method)))]),
        );
    // The views the class answers for with the member and method it does so by, so that a union
    // of any of them lists the class too.
    let mut answers = vec![(view, member, ViewTarget::Method(FunctionId(names.method)))];
    for forward in forwards {
        let wide = &checked.function_tags.closures[forward.signature];
        answers.push((
            wide.view,
            wide.member,
            ViewTarget::Method(FunctionId(forward.method)),
        ));
    }
    add_to_unions(&mut checked.view_facts, shape, &answers);
    let views = &mut checked.view_facts;
    for forward in forwards {
        let wide = &checked.function_tags.closures[forward.signature];
        views
            .views
            .get_mut(&wide.view)
            .expect("the checker registered the view of the signature")
            .implementations
            .insert(
                shape,
                HashMap::from_iter([(wide.member, ViewTarget::Method(FunctionId(forward.method)))]),
            );
        let calls = &mut checked.project_calls;
        calls
            .method_signatures
            .insert(SourceOffset(forward.method), wide.signature.clone());
        if let Some(call) = forward.own_call {
            calls.object_method_calls.insert(
                typeudon_frontend_registration::site::Site::of_name_span(
                    call,
                    call + FORWARD_CALL.len() as u32,
                ),
                ObjectMethodTarget {
                    shape,
                    method: names.method,
                },
            );
        }
    }
    let views = &mut checked.view_facts;
    // Why the coercion the check recorded stays for a union: an arrow written where a union of
    // views is expected is held as that union's view, and the member's view is only the object's own.
    let key = SourceSpan {
        start: span.start,
        end: span.end,
    };
    let union_held = views
        .view_coercions
        .get(&key)
        .is_some_and(|held| views.union_views.contains_key(held));
    if !union_held {
        views.view_coercions.insert(key, view);
    }
    let calls = &mut checked.project_calls;
    let mut parameters: std::vec::Vec<_> = captures
        .iter()
        .skip(usize::from(owner.is_some()))
        .map(|capture| ParameterSignature {
            ty: capture.ty,
            stable_reference: false,
            never: false,
        })
        .collect();
    parameters.extend(method_signature.parameters.iter().take(arrows).cloned());
    // No function was written for a resolving function.
    if captures.is_empty() || (owner.is_none() && names.function == 0) {
        return;
    }
    let function = MethodSignature {
        parameters,
        return_kind: method_signature.return_kind,
        never: false,
    };
    if let Some(owner) = owner {
        calls
            .method_signatures
            .insert(SourceOffset(names.function), function);
        if let (Some(source), Some(created)) = (owner.source, owner_created) {
            let read = names.read[0];
            checked
                .nominal_behaviours
                .transport_capture(
                    source,
                    typeudon_frontend_registration::site::Site::of_oxc_span(created),
                    typeudon_frontend_registration::site::Site::synthetic(
                        read,
                        read + "this.c0".len() as u32,
                    ),
                    SourceOffset(names.fields[0]),
                )
                .expect("the checked closure retained its actual source owner");
            calls.method_calls.insert(
                typeudon_frontend_registration::site::Site::synthetic(
                    names.owner_invocation.0,
                    names.owner_invocation.1,
                ),
                FunctionId(names.function),
            );
        } else {
            calls.object_method_calls.insert(
                typeudon_frontend_registration::site::Site::of_name_span(
                    names.owner_call,
                    names.owner_call_end,
                ),
                ObjectMethodTarget {
                    shape: owner.shape,
                    method: names.function,
                },
            );
        }
    } else {
        bindings
            .synthesized_functions
            .insert(SourceOffset(names.function), function);
    }
}

/// Keep the checked member in the program until ordered evaluation has
/// stabilized its receiver. The generated constants and class tests still
/// get their identities in the same pass as every other held value.
#[derive(Default)]
pub(super) struct Dispatch<'a> {
    reads: HashMap<InstanceSpan, Selection<'a>>,
    named: NamedReads,
    unsupported: Option<Span>,
}

pub(super) fn object_method_call_registered(
    checked: &CheckedSource,
    call: &CallExpression<'_>,
) -> bool {
    let Expression::StaticMemberExpression(member) = &call.callee else {
        return false;
    };
    object_method_call_registered_member(checked, member)
}

fn object_method_call_registered_member(
    checked: &CheckedSource,
    member: &StaticMemberExpression<'_>,
) -> bool {
    typeudon_frontend_registration::check::literal_methods::object_method_target_for_member(
        checked, member,
    )
    .is_some()
}

struct Selection<'a> {
    last: (Span, &'a str),
    tests: std::vec::Vec<(Span, &'a str, (Span, &'a str))>,
}

impl<'a> Dispatch<'a> {
    pub(super) fn finish(
        mut self,
        allocator: &'a Allocator,
        program: &mut Program<'a>,
        scoping: Scoping,
        bindings: &mut Bindings,
    ) -> anyhow::Result<Scoping> {
        if self.reads.is_empty() {
            return Ok(scoping);
        }
        let scoping = traverse_mut(&mut self, allocator, program, scoping, ());
        if let Some(span) = self.unsupported {
            return Err(crate::check::unsupported(
                "a held method needs its receiver evaluated once here: assign the receiver to a `const` first".into(),
                span,
            ));
        }
        self.named.bind_values(bindings);
        Ok(scoping)
    }
}

impl<'a> Traverse<'a, ()> for Dispatch<'a> {
    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Expression::StaticMemberExpression(member) = expression else {
            return;
        };
        let span = member.span;
        let Some(selection) = InstanceSpan::from_oxc(span).and_then(|site| self.reads.get(&site))
        else {
            return;
        };
        if !matches!(
            member.object,
            Expression::Identifier(_) | Expression::ThisExpression(_)
        ) {
            self.unsupported.get_or_insert(span);
            return;
        }
        *expression = selection.render(&member.object, span, ctx);
        self.named.visit_expression(expression);
    }
}

impl<'a> Selection<'a> {
    fn render(
        &self,
        receiver: &Expression<'a>,
        span: Span,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let root_read = |ctx: &mut TraverseCtx<'a, ()>, at: Span, name: &'a str| {
            let symbol = ctx
                .scoping()
                .get_binding(ctx.scoping().root_scope_id(), name.into());
            ctx.create_ident_expr(at, name.into(), symbol, ReferenceFlags::Read)
        };
        let mut value = root_read(ctx, self.last.0, self.last.1);
        let count = self.tests.len();
        for (index, &(at, class, (site, name))) in self.tests.iter().enumerate() {
            let right = root_read(ctx, SPAN, class);
            let then = root_read(ctx, site, name);
            let left = receiver.clone_in_with_semantic_ids(ctx.allocator());
            let is =
                Expression::new_binary_expression(at, left, BinaryOperator::Instanceof, right, ctx);
            let at = if index + 1 == count { span } else { SPAN };
            value = Expression::new_conditional_expression(at, is, then, value, ctx);
        }
        value
    }
}

struct ClosureViews<'s, 'a> {
    queries: PreparedQueries,
    dispatch: Dispatch<'a>,
    checked: &'s CheckedSource,
    allocator: &'a Allocator,
    enums: super::enums::CapturedEnums<'s>,
    /// The literal of each constant of a function that the checker lists in
    /// `FunctionTagFacts::literal_constants`.
    literals: CapturedLiterals<'a>,
    facts: crate::check::FunctionTagFacts,
    views: HashMap<crate::hir::ViewId, crate::hir::ViewMemberId>,
    declared: HashMap<u32, String>,
    missing_capture: Option<InstancePosition>,
    /// The next offset no node of the source and no fact of the checker is keyed by.
    next: u32,
    moved: std::vec::Vec<Moved<'a>>,
    union_calls: HashMap<SourceSpan, crate::check::UnionCall>,
    view_calls: std::vec::Vec<(InstanceSpan, crate::hir::ViewId, crate::hir::ViewMemberId)>,
    optional_receivers: std::vec::Vec<(SourceSpan, crate::hir::ValueType)>,
    /// The module functions read as values, in the order of the first read.
    named: std::vec::Vec<NamedValue>,
    /// The `instanceof` tests of views the pass wrote, with the shapes each accepts.
    class_tests: std::vec::Vec<(Span, std::vec::Vec<ShapeId>)>,
    /// `CheckedSource::captured_narrowed_reads`.
    narrowed: HashSet<typeudon_frontend_registration::site::InstanceSpan>,
    root_types: &'s super::retained_source::RootTypes,
    /// Authenticated actual allocation snapshot types, separate from direct lift call receipts.
    capture_projections:
        HashMap<(InstanceSpan, InstancePosition), crate::check::type_projection::PrintableType>,
    /// The generated closure class of each object literal method, by the
    /// start of its property key span.
    method_closures: HashMap<u32, String>,
}

impl<'s, 'a> ClosureViews<'s, 'a> {
    fn new(
        allocator: &'a Allocator,
        program: &mut Program<'a>,
        scoping: &Scoping,
        checked: &'s CheckedSource,
        queries: PreparedQueries,
        root_types: &'s super::retained_source::RootTypes,
    ) -> Self {
        let capture_projections = super::local_functions::capture_projection::allocations(
            allocator, program, scoping, checked,
        );
        let mut declared = Declared::default();
        declared.visit_program(program);
        let enums = super::enums::CapturedEnums::new(
            program,
            checked,
            !checked.function_tags.closure_functions.is_empty(),
        );
        Self {
            queries,
            checked,
            allocator,
            enums,
            dispatch: Dispatch::default(),
            literals: CapturedLiterals::default(),
            facts: checked.function_tags.clone(),
            views: checked.view_facts.function_members.clone(),
            union_calls: checked.view_facts.union_calls.clone(),
            declared: declared.names,
            missing_capture: None,
            next: checked.view_facts.next_synthetic,
            moved: std::vec::Vec::new(),
            view_calls: std::vec::Vec::new(),
            optional_receivers: std::vec::Vec::new(),
            named: std::vec::Vec::new(),
            class_tests: std::vec::Vec::new(),
            narrowed: checked.captured_narrowed_reads.clone(),
            capture_projections,
            root_types,
            method_closures: HashMap::default(),
        }
    }
}

impl<'a> Traverse<'a, ()> for ClosureViews<'_, 'a> {
    fn enter_ts_type(&mut self, ty: &mut TSType<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.queries.consume(ty, ctx);
    }

    fn enter_variable_declaration(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.literals.collect(
            declaration,
            ctx.scoping(),
            &self.facts.literal_constants,
            self.allocator,
        );
    }

    fn enter_expression(&mut self, expression: &mut Expression<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.enums.enter(expression, |span| {
            InstanceSpan::from_oxc(oxc_span::Span::new(span.start, span.end))
                .is_some_and(|site| self.facts.closure_functions.contains_key(&site))
        });
    }

    fn exit_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        parameters::held_method(property);
        finish_property(property);
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let span = expression.span();
        let key = InstanceSpan::from_oxc(span);
        self.enums.leave(expression, |span| {
            InstanceSpan::from_oxc(oxc_span::Span::new(span.start, span.end))
                .is_some_and(|site| self.facts.closure_functions.contains_key(&site))
        });
        if self
            .enums
            .replace(expression, &self.literals, self.allocator, ctx)
        {
            return;
        }
        match expression {
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                let Some(key) = key else {
                    return;
                };
                let Some(function) = self.facts.closure_functions.get(&key).cloned() else {
                    return;
                };
                let mut names = std::vec::Vec::with_capacity(function.captures.len());
                for capture in &function.captures {
                    let Some(name) = self.declared.get(&capture.declaration.oxc_offset()) else {
                        self.missing_capture.get_or_insert(capture.declaration);
                        return;
                    };
                    names.push(name.clone());
                }
                let (params, body, inner_scope, return_type) =
                    match std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx)) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let arrow = arrow.unbox();
                            let inner_scope = arrow.scope_id.get();
                            let body = parameters::arrow_body(
                                arrow.body,
                                self.facts.closures[function.signature]
                                    .signature
                                    .return_kind
                                    == ReturnKind::Void,
                                ctx,
                            );
                            (arrow.params, body, inner_scope, arrow.return_type)
                        }
                        Expression::FunctionExpression(function) => {
                            let function = function.unbox();
                            (
                                function.params,
                                function.body.expect("a function expression has a body"),
                                function.scope_id.get(),
                                function.return_type,
                            )
                        }
                        _ => unreachable!(),
                    };
                let mut body = body;
                let mut params = params;
                default_prologue(&mut params, &mut body, ctx);
                if let Some(inner) = inner_scope {
                    self.literals
                        .replace_body(&mut body, ctx.scoping(), inner, self.allocator);
                }
                let mut captures = function.captures;
                for capture in &mut captures {
                    if capture.printable.is_none() {
                        capture.printable = self
                            .capture_projections
                            .get(&(key, capture.declaration))
                            .cloned();
                    }
                }
                let class = ctx.generate_uid_in_root_scope("closure", SymbolFlags::Class);
                let function_name =
                    ctx.generate_uid_in_root_scope("closure", SymbolFlags::Function);
                if let Ancestor::ObjectPropertyValue(property) = ctx.parent() {
                    self.method_closures
                        .insert(property.key().span().start, class.name.to_string());
                }
                let mut arguments = Vec::with_capacity_in(names.len() + 1, ctx);
                let mut owner_created = None;
                if let Some(owner) = function.owner {
                    let owner_span = if owner.source.is_some() {
                        let at = self.next;
                        self.next += 4;
                        let span = Span::new(at, at + 4);
                        owner_created = Some(span);
                        span
                    } else {
                        SPAN
                    };
                    arguments.push(Argument::from(Expression::new_this_expression(
                        owner_span, ctx,
                    )));
                    captures.insert(
                        0,
                        ClosureCapture {
                            body_guarded: false,
                            declaration: InstancePosition::authored(0),
                            cell: false,
                            deferred: false,
                            ty: owner.carrier,
                            printable: self
                                .root_types
                                .owner_projection(owner, function.owner_printable),
                            reads: std::vec::Vec::new(),
                        },
                    );
                }
                let mut created = std::vec::Vec::new();
                let owned = usize::from(function.owner.is_some());
                for (name, capture) in names.iter().zip(&captures[owned..]) {
                    let at = capture
                        .followed(InstancePosition::from_oxc(span.start), &self.narrowed)
                        .then(|| {
                            let at = self.next;
                            self.next += 1;
                            at
                        });
                    created.push(at);
                    arguments.push(Argument::from(Expression::new_identifier(
                        at.map_or(SPAN, |at| Span::new(at, at)),
                        ctx.allocator().alloc_str(name) as &str,
                        ctx,
                    )));
                }
                let callee = Expression::new_identifier(SPAN, class.name, ctx);
                *expression = Expression::new_new_expression(span, callee, None, arguments, ctx);
                let signature_parameters = self.facts.closures[function.signature]
                    .signature
                    .parameters
                    .len();
                let arrows = params.items.len();
                self.moved.push(Moved {
                    signature: function.signature,
                    signature_parameters,
                    arrows,
                    void: self.facts.closures[function.signature]
                        .signature
                        .return_kind
                        == ReturnKind::Void,
                    created,
                    names,
                    captures,
                    owner: function.owner,
                    owner_created,
                    written: Some((params, body)),
                    return_type: return_type
                        .filter(|annotation| self.queries.retains_type(annotation)),
                    resolver: None,
                    class: class.name.to_string(),
                    function: function_name.name.to_string(),
                    span,
                    supers: self.facts.supers_of(function.signature),
                });
            }
            Expression::Identifier(_)
                if key.is_some_and(|key| self.facts.closure_functions.contains_key(&key)) =>
            {
                self.resolver_object(expression, key.expect("checked above"), span, ctx);
            }
            Expression::Identifier(identifier) => {
                let Some(key) = key else {
                    return;
                };
                let Some(read) = self.facts.closure_named.get(&key).copied() else {
                    return;
                };
                let name = self.named_value(read, &identifier.name, span, ctx);
                *expression = Expression::new_identifier(span, name, ctx);
            }
            Expression::StaticMemberExpression(_) | Expression::PrivateFieldExpression(_) => {
                let Some(key) = key else {
                    return;
                };
                let Some(read) = self.facts.closure_named.get(&key).copied() else {
                    return;
                };
                if let Some(tests) = self.facts.closure_dispatch.get(&key).cloned()
                    && let Expression::StaticMemberExpression(access) = expression
                    && !object_method_call_registered_member(self.checked, access)
                {
                    let selection = self.prepare_dispatch(tests, read, &access.property.name, ctx);
                    if read.computed_receiver {
                        self.dispatch.reads.insert(key, selection);
                    } else {
                        *expression = selection.render(&access.object, span, ctx);
                    }
                    return;
                }
                let (member, receiver) =
                    match std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx)) {
                        Expression::StaticMemberExpression(access) => {
                            let access = access.unbox();
                            (access.property.name.to_string(), access.object)
                        }
                        Expression::PrivateFieldExpression(access) => {
                            let access = access.unbox();
                            (format!("#{}", access.field.name), access.object)
                        }
                        _ => unreachable!(),
                    };
                let name = self.named_value(read, &member, span, ctx);
                let value = Expression::new_identifier(span, name, ctx);
                // The receiver is evaluated before the value is taken; a name or `this` has
                // nothing to evaluate.
                *expression = match receiver {
                    Expression::Identifier(_) | Expression::ThisExpression(_) => value,
                    receiver => Expression::new_sequence_expression(
                        span,
                        Vec::from_array_in([receiver, value], ctx),
                        ctx,
                    ),
                };
            }
            Expression::CallExpression(call) => self.view_call(call, ctx),
            _ => {}
        }
    }

    fn exit_chain_expression(
        &mut self,
        chain: &mut ChainExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let ChainElement::CallExpression(call) = &mut chain.expression {
            self.view_call(call, ctx);
        }
    }
}

impl<'a> ClosureViews<'_, 'a> {
    /// Replaces a read of a resolving function by the object that calls it, which takes the
    /// read as its one capture.
    fn resolver_object(
        &mut self,
        expression: &mut Expression<'a>,
        key: InstanceSpan,
        span: Span,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let function = self.facts.closure_functions[&key].clone();
        let Some(rejected) = function.resolver else {
            return;
        };
        let Expression::Identifier(read) =
            std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
        else {
            unreachable!("a resolving function is read by name")
        };
        // Why a read at no span: the facts of the read's own span are those of the object.
        let read = Expression::new_identifier(SPAN, read.name, ctx);
        let class = ctx.generate_uid_in_root_scope("closure", SymbolFlags::Class);
        let callee = Expression::new_identifier(SPAN, class.name, ctx);
        let arguments = Vec::from_array_in([Argument::from(read)], ctx);
        *expression = Expression::new_new_expression(span, callee, None, arguments, ctx);
        let closure = &self.facts.closures[function.signature];
        let parameters = closure.signature.parameters.len();
        self.moved.push(Moved {
            signature: function.signature,
            signature_parameters: parameters,
            arrows: parameters,
            void: true,
            created: std::vec::Vec::new(),
            names: std::vec::Vec::new(),
            captures: function.captures,
            owner: None,
            owner_created: None,
            written: None,
            return_type: None,
            resolver: Some(rejected),
            class: class.name.to_string(),
            function: String::new(),
            span,
            supers: self.facts.supers_of(function.signature),
        });
    }

    fn prepare_dispatch(
        &mut self,
        tests: std::vec::Vec<ClosureDispatch>,
        last: ClosureNamed,
        member: &str,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Selection<'a> {
        let last = self.dispatched_value(last, member, ctx);
        let mut arms = std::vec::Vec::new();
        for test in tests.into_iter().rev() {
            let class = ctx
                .allocator()
                .alloc_str(&self.declared[&test.class.offset]) as &str;
            let at = Span::new(self.next, self.next + 1);
            self.next += 2;
            self.class_tests.push((at, test.shapes));
            arms.push((at, class, self.dispatched_value(test.named, member, ctx)));
        }
        Selection { last, tests: arms }
    }

    /// The object of one of the methods a dispatched read may give. Why a span of its own: the
    /// objects are told apart by the span of the read that names them.
    fn dispatched_value(
        &mut self,
        read: ClosureNamed,
        member: &str,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> (Span, &'a str) {
        let at = Span::new(self.next, self.next + 1);
        self.next += 2;
        let name = self.named_value(read, member, at, ctx);
        (at, name)
    }

    /// The name of the object that `read` of the function or method `function` gives, at `span`.
    fn named_value(
        &mut self,
        read: ClosureNamed,
        function: &str,
        span: Span,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> &'a str {
        let ClosureNamed {
            signature,
            function: start,
            parameters,
            method,
            is_static,
            ..
        } = read;
        let index = match self
            .named
            .iter()
            .position(|value| value.start == start.offset)
        {
            Some(index) => index,
            None => {
                let class = ctx.generate_uid_in_root_scope("named", SymbolFlags::Class);
                let value = ctx.generate_uid_in_root_scope("named", SymbolFlags::ConstVariable);
                // Why the name: the text of the method call names it, so that the normalized
                // program calls the method in Node too.
                let owner = method.map(|shape| {
                    self.declared
                        .get(&shape.0)
                        .cloned()
                        .expect("the class of a method is declared in the program")
                });
                self.named.push(NamedValue {
                    method,
                    is_static,
                    owner,
                    signature,
                    function: function.to_string(),
                    start: start.offset,
                    parameters,
                    class: class.name.to_string(),
                    value: value.name.to_string(),
                    reads: std::vec::Vec::new(),
                    others: std::vec::Vec::new(),
                });
                self.named.len() - 1
            }
        };
        // One object stands for a function however it is held, so that its reads compare equal.
        let mut answered = self.facts.supers_of(signature);
        answered.push(signature);
        let value = &mut self.named[index];
        for other in answered {
            if other != value.signature && !value.others.contains(&other) {
                value.others.push(other);
            }
        }
        self.named[index].reads.push((span.start, span.end));
        ctx.allocator().alloc_str(&self.named[index].value)
    }

    /// A call through a value of a closure signature becomes a call of the view's method. A `?.`
    /// of the call moves to the member, which reaches the method through the same `?.`.
    fn view_call(&mut self, call: &mut CallExpression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let key = SourceSpan {
            start: call.span.start,
            end: call.span.end,
        };
        let Some(site) = InstanceSpan::from_oxc(call.span) else {
            return;
        };
        let mut entry = "__Fn";
        let (view, member, optional) = if let Some(&signature) = self.facts.closure_calls.get(&site)
        {
            let closure = &self.facts.closures[signature];
            if self.facts.result_forwards.contains(&key) {
                entry = ctx.ast.allocator().alloc_str(&format!("__Fnw{signature}"));
            }
            parameters::held_call(call, &self.facts, closure.signature.parameters.len(), ctx);
            (
                closure.view,
                self.views[&closure.view],
                self.facts.closure_optional_receivers.get(&site).copied(),
            )
        } else if let Some(&target) = self.union_calls.get(&key) {
            (target.view, target.member, target.optional_receiver)
        } else {
            return;
        };
        let property = self.next;
        self.next += 2;
        // The member that takes the call's `?.` is an optional receiver at a span of its own.
        let receiver = Span::new(property + 1, property + 2);
        if call.optional
            && let Some(ty) = optional
        {
            self.optional_receivers.push((
                SourceSpan {
                    start: receiver.start,
                    end: receiver.end,
                },
                ty,
            ));
        }
        let callee = std::mem::replace(&mut call.callee, Expression::new_null_literal(SPAN, ctx));
        call.callee = Expression::new_static_member_expression(
            receiver,
            callee,
            IdentifierName::new(Span::new(property, property), entry, ctx),
            call.optional,
            ctx,
        );
        call.optional = false;
        self.view_calls.push((site, view, member));
    }
}

/// Lists the class of `shape` as an implementation of each union of views that has a view the
/// class answers for. The union's shared members are answered by the member of the view that
/// has the class; a union with a shared member that none of those views gives is left as it was.
fn add_to_unions(
    facts: &mut crate::check::ViewFacts,
    shape: ShapeId,
    answers: &[(crate::hir::ViewId, crate::hir::ViewMemberId, ViewTarget)],
) {
    let unions: std::vec::Vec<_> = facts
        .union_views
        .iter()
        .filter(|(_, parts)| {
            parts
                .views
                .iter()
                .any(|view| answers.iter().any(|(answered, _, _)| answered == view))
        })
        .map(|(union, parts)| (*union, parts.clone()))
        .collect();
    for (union, parts) in unions {
        let targets: Option<HashMap<_, _>> = parts
            .shared
            .iter()
            .map(|(shared, per_view)| {
                answers.iter().find_map(|(answered, member, target)| {
                    let index = parts.views.iter().position(|view| view == answered)?;
                    (per_view[index] == *member).then_some((*shared, *target))
                })
            })
            .collect();
        if let Some(targets) = targets
            && let Some(view) = facts.views.get_mut(&union)
        {
            view.implementations.insert(shape, targets);
        }
    }
}

/// Moves each default of `params` into a statement at the start of `body`. Why no block around the
/// assignment: a block needs a scope, which a later traversal of the program requires of it.
pub(super) fn default_prologue<'a>(
    params: &mut FormalParameters<'a>,
    body: &mut FunctionBody<'a>,
    ctx: &mut TraverseCtx<'a, ()>,
) {
    // A default is a statement at the start of the body, as the parameter that the
    // signature declares with `undefined` in its type is then assigned. Why not a
    // default on the parameter: the lowering then carries the presence of each
    // parameter through the body, which costs more than the assignment.
    let mut prologue = Vec::new_in(ctx);
    for item in &mut params.items {
        let (Some(default), BindingPattern::BindingIdentifier(id)) =
            (item.initializer.take(), &item.pattern)
        else {
            continue;
        };
        // The default no longer makes this formal optional in TypeScript.
        // Its actual incoming undefined now reaches the generated prologue.
        if let Some(annotation) = &mut item.type_annotation {
            synthesized_functions::include_undefined(
                annotation,
                &oxc_ast::builder::AstBuilder::new(ctx.allocator()),
            );
        }
        let bound = BoundIdentifier::from_binding_ident(id);
        let test = Expression::new_binary_expression(
            SPAN,
            bound.create_read_expression(ctx),
            BinaryOperator::StrictEquality,
            Expression::new_unary_expression(
                SPAN,
                UnaryOperator::Void,
                Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, ctx),
                ctx,
            ),
            ctx,
        );
        let assign = Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                bound.create_write_target(ctx),
                default.unbox(),
                ctx,
            ),
            ctx,
        );
        prologue.push(Statement::new_if_statement(SPAN, test, assign, None, ctx));
    }
    if !prologue.is_empty() {
        body.statements.splice(0..0, prologue);
    }
}

pub(super) enum BoundEntry {
    Closure,
    Tag(oxc_allocator::Address),
}
