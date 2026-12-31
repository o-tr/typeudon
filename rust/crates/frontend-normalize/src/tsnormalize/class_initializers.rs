//! A field initializer that runs code, as the first statement after `super(...)` of the
//! constructor of its class (or the first of a root's).
//!
//! A field whose initializer is a function value that holds `this` is moved as well, in every
//! class: the object of that value holds the instance, which can be handed over only once every
//! field has a value. Making a function has no effect and cannot throw, so it is made after all
//! other initializers, in declaration order. That moves when the field gets its value, so it
//! stays where it is (and the backend refuses it) when another initializer reads `this`
//! outside a function it only holds, or a parameter default of the constructor does: either
//! could read the field first.
//!
//! The layout of a kept class starts every field before the constructor runs, and ECMAScript
//! starts the fields of a derived class when its `super(...)` returns, after the arguments of
//! that call and the constructors above it. A literal reads nothing and runs nothing, so where it
//! starts is unobservable unless an ancestor reads or writes that slot. Admission marks those
//! declarations for a store too. Writing the initializers as statements gives
//! them every rewrite a constructor statement gets, in the order ECMAScript runs them: the
//! field stores in declaration order, then parameter property assignments, then the body.
//!
//! The field keeps its declaration without the value, which the layout reads as a field that
//! starts unassigned and is written before the constructor ends. The store's target is recorded
//! under the offset of the field's own name, like a parameter property's.
use super::host;
use crate::check::{CheckedSource, ObjectFieldTarget, SourceOffset};
use oxc_allocator::Allocator;
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::syntax_effects::is_constant;
use typeudon_hir::PayloadKind;

/// Reading `this` before the base constructor returns throws. A captured
/// parameter or a source statement can precede the call in a derived class.
pub(super) fn after_super(body: &FunctionBody<'_>) -> usize {
    body.statements
        .iter()
        .position(|statement| {
            matches!(statement, Statement::ExpressionStatement(call)
                if matches!(&call.expression, Expression::CallExpression(call)
                    if matches!(call.callee, Expression::Super(_))))
        })
        .map_or(0, |index| index + 1)
}

/// Moves the initializers of the classes of kept hierarchies, and those that hold `this` in any
/// class. Returns whether anything moved.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    bindings: &mut super::Bindings,
) -> bool {
    let extends = &checked.object_facts.class_extends;
    let closures = &checked.function_tags.closure_functions;
    let holds_this = |value: &Expression<'_>| {
        let span = value.get_inner_expression().span();
        typeudon_frontend_registration::site::InstanceSpan::from_oxc(span)
            .and_then(|site| closures.get(&site))
            .is_some_and(|function| function.owner.is_some())
    };
    let builder = AstBuilder::new(allocator);
    let mut moved_any = construct_runtime_fields(&builder, allocator, program, checked, bindings);
    if extends.is_empty() && closures.values().all(|function| function.owner.is_none()) {
        return moved_any;
    }
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let Some(id_span) = class.id.as_ref().map(|id| id.span) else {
            continue;
        };
        let shape = crate::hir::ShapeId(id_span.start);
        let kept = extends.contains_key(&shape) || extends.values().any(|base| *base == shape);
        let ordered = checked.object_facts.ordered_initializers.get(&shape);
        let defers = !reads_this_early(&class.body);
        if !kept && !defers {
            continue;
        }
        let mut stores = std::vec::Vec::new();
        let mut held = std::vec::Vec::new();
        for member in &mut class.body.body {
            let ClassElement::PropertyDefinition(field) = member else {
                continue;
            };
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                continue;
            };
            if field.r#static || field.computed || field.declare {
                continue;
            }
            let Some(initializer) = &field.value else {
                continue;
            };
            let holds = defers && holds_this(initializer);
            let needs_store = kept
                && (!is_constant(initializer)
                    || ordered
                        .is_some_and(|fields| fields.contains(&SourceOffset(name.span.start))));
            if !holds && !needs_store {
                continue;
            }
            let (name_span, name) = (name.span, name.name);
            let value = field.value.take().expect("a field with an initializer");
            bindings.parameter_fields.insert(
                SourceOffset(name_span.start),
                ObjectFieldTarget {
                    shape,
                    field: name_span.start,
                },
            );
            bindings
                .moved_initializer_fields
                .insert(SourceOffset(name_span.start));
            let list = if holds { &mut held } else { &mut stores };
            list.push(store(&builder, name_span, name.as_str(), value));
        }
        stores.append(&mut held);
        if stores.is_empty() {
            continue;
        }
        if !class.body.body.iter().any(|member| {
            matches!(member, ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor)
        }) {
            let constructor = default_constructor(&builder, allocator, id_span, checked, &stores);
            class.body.body.push(constructor);
            bindings.default_constructors.insert(shape);
        }
        let constructor = class.body.body.iter_mut().find_map(|member| match member {
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                method.value.body.as_mut()
            }
            _ => None,
        });
        let body = constructor.expect("a class that runs field code has a constructor");
        let index = after_super(body);
        let mut rest = body.statements.split_off(index);
        for statement in stores {
            body.statements.push(statement);
        }
        body.statements.append(&mut rest);
        moved_any = true;
    }
    moved_any
}

/// Gives a helper class without a constructor one when a field of it may be absent or holds its
/// value in a box, or must evaluate code for each instance. A ready object has a literal in every
/// slot, and neither `undefined` or `null` of a reference type nor a box has such a literal; a
/// constructed object starts each field from its initializer.
fn construct_runtime_fields<'a>(
    builder: &AstBuilder<'a>,
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    bindings: &mut super::Bindings,
) -> bool {
    let mut added = false;
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let Some(id_span) = class.id.as_ref().map(|id| id.span) else {
            continue;
        };
        let shape = crate::hir::ShapeId(id_span.start);
        if class.heritage.is_some()
            || checked.object_facts.class_extends.contains_key(&shape)
            || checked
                .object_facts
                .record_classes
                .contains(&SourceOffset(id_span.start))
            || !host::is_object_helper(class, checked)
            || host::is_declared_behaviour(class, checked)
        {
            continue;
        }
        let constructed = class.body.body.iter().any(|member| {
            matches!(member, ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor)
        });
        if constructed {
            continue;
        }
        if !needs_constructed_field(class, checked) {
            if !runtime_ordinary_fields(class, checked, bindings) {
                continue;
            }
            bindings.ordinary_constructors.insert(shape);
        }
        let constructor = default_constructor(builder, allocator, id_span, checked, &[]);
        class.body.body.push(constructor);
        bindings.default_constructors.insert(shape);
        added = true;
    }
    added
}

/// A ready layout holds only literals. Switching the class to a constructor
/// must not silently admit an unrelated initializer (for example a mutable
/// module read). Check the entire instance before changing its layout.
fn runtime_ordinary_fields(
    class: &Class<'_>,
    checked: &CheckedSource,
    bindings: &super::Bindings,
) -> bool {
    use crate::check::FieldDefault;
    let mut runtime = false;
    for member in &class.body.body {
        let ClassElement::PropertyDefinition(field) = member else {
            continue;
        };
        if field.r#static || field.declare {
            continue;
        }
        let PropertyKey::StaticIdentifier(name) = &field.key else {
            return false;
        };
        let Some(ty) = checked
            .object_facts
            .field_types
            .get(&SourceOffset(name.span.start))
        else {
            return false;
        };
        let Some(value) = &field.value else {
            return false;
        };
        match bindings.ordinary_field_default(checked, value, *ty) {
            Some(FieldDefault::Literal(..)) => {}
            Some(FieldDefault::Runtime) => runtime = true,
            None => return false,
        }
    }
    runtime
}

/// Whether a field of the class may hold no function value, starts as a boxed value, or holds an
/// object that is assigned later.
fn needs_constructed_field(class: &Class<'_>, checked: &CheckedSource) -> bool {
    class.body.body.iter().any(|member| {
        let ClassElement::PropertyDefinition(field) = member else {
            return false;
        };
        let PropertyKey::StaticIdentifier(name) = &field.key else {
            return false;
        };
        // A `!` object is assigned after construction, so no literal stands for it.
        let assigned_later = field.definite
            && field.value.is_none()
            && !field.r#static
            && checked
                .object_facts
                .object_field_shapes
                .contains_key(&SourceOffset(name.span.start));
        if assigned_later {
            return true;
        }
        !field.r#static
            && !field.declare
            && checked
                .object_facts
                .field_types
                .get(&SourceOffset(name.span.start))
                .is_some_and(|ty| match ty.payload {
                    Some(PayloadKind::View(_)) => ty.nullable(),
                    Some(
                        PayloadKind::Unknown
                        | PayloadKind::OpaqueNonThenable
                        | PayloadKind::Mixed(_),
                    ) => field.value.is_some(),
                    _ => false,
                })
    })
}

/// A synthesized free call has no receiver to supply the helper being built.
pub fn field_uses_receiver(value: &Expression<'_>) -> bool {
    let mut reads = ReadsThis(false);
    reads.visit_expression(value);
    reads.0
}

/// Whether code that runs while the fields are initialized can read a field through `this`: an
/// initializer other than a function it only holds, or a parameter default of the constructor.
fn reads_this_early(body: &ClassBody<'_>) -> bool {
    let mut reads = ReadsThis(false);
    for member in &body.body {
        match member {
            ClassElement::PropertyDefinition(field) if !field.r#static => {
                if let Some(value) = &field.value
                    && !matches!(
                        value.get_inner_expression(),
                        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
                    )
                {
                    reads.visit_expression(value);
                }
            }
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor =>
            {
                reads.visit_formal_parameters(&method.value.params);
            }
            _ => {}
        }
    }
    reads.0
}

/// Whether the code names `this`, in a function it contains too: that function may be run.
struct ReadsThis(bool);

impl<'a> Visit<'a> for ReadsThis {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.0 = true;
    }
}

/// `constructor(argument0, ...) { super(argument0, ...); }`, or an empty constructor for a root,
/// at the span of the class name: the constructor the class inherits, written out so that the
/// stores of its initializers have a body. The parameters are the ones the base's constructor
/// takes; the base's own defaults answer for an argument a call leaves out.
fn default_constructor<'a>(
    builder: &AstBuilder<'a>,
    allocator: &'a Allocator,
    span: oxc_span::Span,
    checked: &CheckedSource,
    stores: &[Statement<'a>],
) -> ClassElement<'a> {
    // Why a name unused by the initializers: a parameter would capture a free name they read.
    let mut used = Names::default();
    for store in stores {
        used.visit_statement(store);
    }
    let mut stem = String::from("argument");
    while used.0.iter().any(|name| name.starts_with(&stem)) {
        stem.push('_');
    }
    let shape = crate::hir::ShapeId(span.start);
    let derived = checked.object_facts.class_extends.contains_key(&shape);
    let optional = checked
        .object_facts
        .inherited_constructors
        .get(&shape)
        .map_or(&[][..], |(_, optional)| optional.as_slice());
    let signature = checked
        .project_calls
        .constructor_signatures
        .get(&SourceOffset(span.start));
    // A default before a required argument accepts undefined but
    // cannot be omitted from the argument list.
    let required = optional
        .iter()
        .rposition(|&omitted| !omitted)
        .map_or(0, |i| i + 1);
    let names: std::vec::Vec<&'a str> = (0..optional.len())
        .map(|index| allocator.alloc_str(&format!("{stem}{index}")))
        .collect();
    let mut items = oxc_allocator::Vec::new_in(builder);
    for (index, name) in names.iter().enumerate() {
        // Forwarding does not make a required argument optional. The
        // checked inherited signature already accounts for base defaults.
        let annotation = signature
            .and_then(|signature| signature.parameters.get(index))
            .and_then(|parameter| {
                super::synthesized_functions::annotation(parameter, builder, None)
            });
        items.push(FormalParameter::new(
            span,
            oxc_allocator::Vec::new_in(builder),
            BindingPattern::new_binding_identifier(span, *name, builder),
            annotation,
            None::<oxc_allocator::Box<'a, Expression<'a>>>,
            index >= required,
            None,
            false,
            false,
            builder,
        ));
    }
    let params = FormalParameters::boxed(
        span,
        FormalParameterKind::FormalParameter,
        items,
        None::<oxc_allocator::Box<'a, FormalParameterRest<'a>>>,
        builder,
    );
    let mut body = FunctionBody::boxed(
        span,
        oxc_allocator::Vec::new_in(builder),
        oxc_allocator::Vec::new_in(builder),
        builder,
    );
    if derived {
        let mut arguments = oxc_allocator::Vec::new_in(builder);
        for name in &names {
            arguments.push(Argument::from(Expression::new_identifier(
                span, *name, builder,
            )));
        }
        let call = Expression::new_call_expression(
            span,
            Expression::new_super(span, builder),
            None::<oxc_allocator::Box<'a, TSTypeParameterInstantiation<'a>>>,
            arguments,
            false,
            builder,
        );
        body.statements
            .push(Statement::new_expression_statement(span, call, builder));
    }
    let function = Function::boxed(
        span,
        FunctionType::FunctionExpression,
        None::<BindingIdentifier<'a>>,
        false,
        false,
        false,
        None::<oxc_allocator::Box<'a, TSTypeParameterDeclaration<'a>>>,
        None::<oxc_allocator::Box<'a, TSThisParameter<'a>>>,
        params,
        None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
        Some(body),
        builder,
    );
    ClassElement::new_method_definition(
        span,
        MethodDefinitionType::MethodDefinition,
        oxc_allocator::Vec::new_in(builder),
        PropertyKey::new_static_identifier(span, "constructor", builder),
        function,
        MethodDefinitionKind::Constructor,
        false,
        false,
        false,
        false,
        None,
        builder,
    )
}

/// The names the references of a statement read.
#[derive(Default)]
struct Names(std::vec::Vec<String>);

impl<'a> Visit<'a> for Names {
    fn visit_identifier_reference(&mut self, reference: &IdentifierReference<'a>) {
        self.0.push(reference.name.to_string());
        walk::walk_identifier_reference(self, reference);
    }
}

/// `this.name = value;`
pub(super) fn store<'a>(
    builder: &AstBuilder<'a>,
    name_span: oxc_span::Span,
    name: &'a str,
    value: Expression<'a>,
) -> Statement<'a> {
    store_at(builder, value.span(), name_span, name, value)
}

/// A generated parameter read has no authored span. Its store belongs to
/// the parameter declaration, while the destination retains the field id.
pub(super) fn store_at<'a>(
    builder: &AstBuilder<'a>,
    span: oxc_span::Span,
    name_span: oxc_span::Span,
    name: &'a str,
    value: Expression<'a>,
) -> Statement<'a> {
    typeudon_frontend_registration::mutable_cell::this_field_store(
        builder, span, name_span, name, value,
    )
}
