//! Preserve instance type declarations without evaluating a type-only module.
use super::inferred_returns::MemberTypes;
use super::interface_form::interface_form;
use super::text_form::{Piece, TextForm};
use crate::check::SourceOffset;
use anyhow::Result;
use oxc_allocator::{Allocator, Box, GetAllocator};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_span::GetSpan;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::syntax_effects::is_constant;
use typeudon_hir::HashSet;

fn public(accessibility: Option<TSAccessibility>) -> bool {
    matches!(accessibility, None | Some(TSAccessibility::Public))
}

/// The offsets of the identifiers in a file that name a base class, by what the base is.
/// `runtime` holds the plain classes of a runtime module: they stay real classes in the linked
/// source and nothing constructs the erased subclass, so the subclass is only a type over the
/// base's own layout.
#[derive(Default)]
pub(super) struct Bases {
    pub projected: HashSet<SourceOffset>,
    pub kept: HashSet<SourceOffset>,
    pub runtime: HashSet<SourceOffset>,
    /// The identifiers that name the library's `Error`. A type-only class over it stays a class,
    /// as one over a plain class of a runtime module does.
    pub error: HashSet<SourceOffset>,
    /// Erasable computed keys by original expression position, with the full authored key range.
    pub computed_keys: ComputedKeys,
    /// Original checked result-slot disposition of each authored ordinary method.
    pub authored_methods:
        typeudon_hir::HashMap<SourceOffset, typeudon_frontend_registration::check::AuthoredMethod>,
    /// The checked type of each member and method parameter that writes none.
    pub member_types: MemberTypes,
}

impl Bases {
    /// The checked type, in linked names, of the member or parameter named at `name`, where the
    /// source writes none.
    pub fn checked_type(&self, name: Span) -> Option<&str> {
        self.member_types
            .get(&SourceOffset(name.start))
            .map(|checked| checked.text.as_str())
    }
}

pub(super) const UNSUPPORTED_BASE: &str = "type-only class inheritance is supported only from TypeUdonBehaviour, another type-only class, Error or a plain class of a runtime module";

pub(super) type ComputedKeys = typeudon_hir::HashMap<SourceOffset, (Span, String)>;

/// The projection is said by edits of the class's text in `form`. What is returned is only what a
/// later step still reads: a class that stays one, whose expressions the linker's walk checks. The readonly literal initializers of a
/// projected interface are carried by a class named `carrier` (see `project_property`).
pub(super) fn project<'a>(
    mut class: Class<'a>,
    allocator: &'a Allocator,
    bases: &Bases,
    carrier: &str,
    form: &mut TextForm,
) -> Result<Option<Statement<'a>>> {
    let Bases {
        projected: projected_bases,
        kept,
        runtime: runtime_bases,
        error: error_bases,
        authored_methods: _,
        computed_keys: _,
        member_types: _,
    } = bases;
    // An interface that extends a class has no representation as a value, so a class whose base
    // stays a class stays one too. An ambient class is erased by the transform.
    let mut class_based = false;
    let base = match &class.heritage {
        None => None,
        Some(heritage) => {
            let mut expression = &heritage.expression;
            expression = expression.get_inner_expression();
            let authenticated = heritage.type_arguments.is_none()
                && matches!(expression, Expression::Identifier(base)
                    if projected_bases.contains(&SourceOffset(base.span.start))
                        || runtime_bases.contains(&SourceOffset(base.span.start))
                        || error_bases.contains(&SourceOffset(base.span.start)));
            typeudon_hir::ensure_supported!(authenticated, "{UNSUPPORTED_BASE}");
            let Expression::Identifier(base) = expression else {
                unreachable!()
            };
            typeudon_hir::ensure_supported!(
                !(needs_nominal_carrier(&class)
                    && projected_bases.contains(&SourceOffset(base.span.start))
                    && !kept.contains(&SourceOffset(base.span.start))),
                "a type-only class with methods or optional properties cannot extend a type-only class that is projected to an interface"
            );
            class_based = !class.declare
                && (runtime_bases.contains(&SourceOffset(base.span.start))
                    || kept.contains(&SourceOffset(base.span.start)));
            Some((base.span, base.name))
        }
    };
    // Why the class is changed and not only its text: `interface_form` reads the base's range from
    // it, so that the wrappers go with what precedes the base.
    let mut wrapper = None;
    if let (Some((span, name)), Some(heritage)) = (base, class.heritage.as_mut()) {
        let written = heritage.expression.span();
        if written != span {
            wrapper = Some([
                Span::new(written.start, span.start),
                Span::new(span.end, written.end),
            ]);
        }
        heritage.expression = Expression::new_identifier(span, name, &AstBuilder::new(allocator));
    }
    // An Error subclass is recognised by its own constructor, which a dormant class would
    // replace with a `throw`, so it stays as written: the later class checks admit the
    // constructor-only shape and refuse every other.
    if matches!(&class.heritage, Some(heritage)
        if matches!(heritage.expression.get_inner_expression(), Expression::Identifier(base)
            if error_bases.contains(&SourceOffset(base.span.start))))
    {
        unwrap_base(wrapper, form);
        return Ok(Some(Statement::ClassDeclaration(Box::new_in(
            class,
            &AstBuilder::new(allocator),
        ))));
    }
    // Nothing lowers a type-only class, so no later check can show that an assertion on one of
    // its fields is the Inspector's. A plain private or protected field that is assigned before
    // any read is not: the Inspector fills serialized fields, which carry a decorator, and no
    // outsider reaches a private one, so the same proof as for a class that is lowered decides.
    let indexes = crate::definite_assignment::ClassIndexes::default();
    typeudon_hir::ensure_supported!(
        !class.body.body.iter().any(|member| matches!(member,
                ClassElement::PropertyDefinition(field)
                    if field.definite
                        && (field.value.is_some()
                            || !crate::definite_assignment::proven_field(&indexes, &class, field, None)))),
        "definite-assignment assertions are unsupported in a type-only class"
    );
    let builder = AstBuilder::new(allocator);
    if needs_nominal_carrier(&class) || class_based {
        project_computed_keys(&mut class, bases, &builder, form, true)?;
        unwrap_base(wrapper, form);
        return Ok(Some(dormant_class(class, bases, &builder, form)?));
    }
    // A structural interface keeps ordinary type parameters, their constraints and defaults as
    // written by the checked declaration. A `const`/variance parameter, a private or protected
    // instance member (which makes the class nominal) and a behaviour value remain outside the
    // projection.
    let generic = class.type_parameters.is_some();
    let projected_generic = !generic
        || (class.type_parameters.as_ref().is_some_and(|parameters| {
            parameters
                .params
                .iter()
                .all(|parameter| !parameter.r#const && !parameter.r#in && !parameter.out)
        }) && !has_non_public_instance_member(&class));
    typeudon_hir::ensure_supported!(
        projected_generic,
        "type-only class generics unsupported unless the class keeps its methods"
    );
    project_computed_keys(&mut class, bases, &builder, form, false)?;
    if let Some(id) = &class.id {
        interface_form(&class, id, form);
    }
    let carrier = allocator.alloc_str(carrier);
    let mut carried = std::vec::Vec::new();
    let class_end = class.span.end;
    for member in class.body.unbox().body {
        match member {
            ClassElement::PropertyDefinition(field) => {
                let class_name = class
                    .id
                    .as_ref()
                    .map_or("<anonymous>", |id| id.name.as_str());
                project_property(field, class_name, bases, carrier, &mut carried, form)?;
            }
            ClassElement::MethodDefinition(method) => {
                check_parameters(method)?;
            }
            ClassElement::TSIndexSignature(index) => {
                // An ordinary structural instance index signature is already its
                // interface signature. Keep the written key/value types and readonly
                // modifier; the linked check owns its supported storage and uses.
                typeudon_hir::ensure_supported!(
                    !index.r#static,
                    "unsupported type-only class member"
                );
            }
            ClassElement::StaticBlock(_) => {}
            _ => typeudon_hir::bail_unsupported!("unsupported type-only class member"),
        }
    }
    if !carried.is_empty() {
        let mut pieces = vec![Piece::Text(format!(" class {carrier} {{"))];
        for (index, value) in carried.into_iter().enumerate() {
            pieces.push(Piece::Text(format!(" readonly _{index} = ")));
            pieces.push(Piece::Source(value));
            pieces.push(Piece::Text(";".to_owned()));
        }
        pieces.push(Piece::Text(" }".to_owned()));
        form.splice(Span::new(class_end, class_end), pieces);
    }
    typeudon_hir::ensure_supported!(class.id.is_some(), "type-only classes require names");
    Ok(None)
}

/// Consume the checked source key once, before either projected member form reads its span.
/// The full range includes the brackets; retaining only the expression would keep an erased
/// binding reference or produce an invalid interface signature.
fn project_computed_keys<'a>(
    class: &mut Class<'a>,
    bases: &Bases,
    builder: &AstBuilder<'a>,
    form: &mut TextForm,
    nominal: bool,
) -> Result<()> {
    for member in &mut class.body.body {
        let (key, computed) = match member {
            ClassElement::PropertyDefinition(field)
                if !field.r#static
                    && (nominal || public(field.accessibility))
                    && field.decorators.is_empty() =>
            {
                let field = &mut **field;
                (&mut field.key, &mut field.computed)
            }
            ClassElement::MethodDefinition(method)
                if !method.r#static
                    && (nominal || public(method.accessibility))
                    && method.decorators.is_empty() =>
            {
                let method = &mut **method;
                (&mut method.key, &mut method.computed)
            }
            _ => continue,
        };
        if !*computed {
            continue;
        }
        let Some((range, name)) = bases.computed_keys.get(&SourceOffset(key.span().start)) else {
            continue;
        };
        // Nominal storage and direct method carriers still use identifier slots. The
        // structural interface instead preserves arbitrary checked string property identities.
        if nominal && !oxc_syntax::identifier::is_identifier_name(name) {
            continue;
        }
        // A computed method named "constructor" is an ordinary member, not a constructor.
        // It cannot be expressed by this ordinary member projection.
        if tsrs_scanner::lookup_keyword(name) == tsrs_ast::Kind::ConstructorKeyword {
            continue;
        }
        let text = serde_json::to_string(name)?;
        *key = PropertyKey::new_string_literal(
            *range,
            builder.allocator().alloc_str(name),
            None,
            builder,
        );
        *computed = false;
        form.replace(*range, text);
    }
    Ok(())
}

/// Whether a generic class has an instance member that a structural interface cannot keep:
/// a private/protected member or private parameter property is part of its nominal identity.
fn has_non_public_instance_member(class: &Class<'_>) -> bool {
    class.body.body.iter().any(|member| match member {
        ClassElement::PropertyDefinition(field) => {
            !field.r#static
                && (!public(field.accessibility)
                    || matches!(field.key, PropertyKey::PrivateIdentifier(_)))
        }
        ClassElement::MethodDefinition(method) if !method.r#static => {
            if method.kind == MethodDefinitionKind::Constructor {
                method
                    .value
                    .params
                    .items
                    .iter()
                    .any(|parameter| parameter.has_modifier() && !public(parameter.accessibility))
            } else {
                !public(method.accessibility)
                    || matches!(method.key, PropertyKey::PrivateIdentifier(_))
            }
        }
        _ => false,
    })
}

/// A public property of a type-only class as an interface signature; the initializers that name
/// a fresh type go to `carried`.
///
/// A `readonly` property initialized with a literal is not written as the literal type:
/// TypeScript gives it the fresh literal type of its initializer, which widens when it is
/// copied into a mutable binding (`let l = rule.label; l = "other"`), and a written literal
/// type never widens. Only an initializer yields a fresh type, so the initializer moves to
/// property `_<index>` of the class `carrier`, and the member is typed as that property.
/// `typeof` of a constant would not do: a type query yields the regular literal type. The
/// carrier is not ambient because no later stage lowers an ambient class; like a class that
/// stays a class, nothing constructs it, so it leaves nothing in the program.
fn project_property(
    field: Box<'_, PropertyDefinition<'_>>,
    class_name: &str,
    bases: &Bases,
    carrier: &str,
    carried: &mut std::vec::Vec<Span>,
    form: &mut TextForm,
) -> Result<()> {
    let field = field.unbox();
    if field.r#static
        || !public(field.accessibility)
        || matches!(field.key, PropertyKey::PrivateIdentifier(_))
    {
        form.replace(field.span, "");
        return Ok(());
    }
    typeudon_hir::ensure_supported!(
        !field.computed,
        "type-only class properties require explicit types and ordinary keys"
    );
    // Decorators and modifiers: an interface member takes `readonly` only.
    let start = field.decorators.first().map_or(field.span.start, |first| {
        first.span.start.min(field.span.start)
    });
    let key = field.key.span();
    if start < key.start {
        let modifiers = if field.readonly { "readonly " } else { "" };
        form.replace(Span::new(start, key.start), modifiers);
    }
    let value = field.value.as_ref().map(GetSpan::span);
    let optional = if field.optional { "?" } else { "" };
    if let Some(annotation) = &field.type_annotation {
        if field.definite {
            form.replace(Span::new(key.end, annotation.span.start), "");
        }
        if let Some(value) = value {
            form.replace(Span::new(annotation.span.end, value.end), "");
        }
    } else if let Some(checked) = bases.member_types.get(&SourceOffset(key.start)) {
        // The type that stands for the initializer, up to its end.
        let typed = Span::new(key.end, value.map_or(key.end, |value| value.end));
        // Only parentheses are transparent: an assertion or `satisfies` changes the inferred type.
        // Why only what reads nothing: the carrier keeps the initializer in the program.
        let fresh = field
            .value
            .as_ref()
            .map(|value| value.without_parentheses())
            .filter(|value| field.readonly && checked.literal && is_constant(value));
        if let Some(fresh) = fresh {
            let name = carried.len();
            carried.push(fresh.span());
            form.replace(typed, format!("{optional}: {carrier}[\"_{name}\"]"));
        } else {
            form.replace(typed, format!("{optional}: {}", checked.text));
        }
    } else {
        typeudon_hir::bail_unsupported!(
            "type-only class `{}`: property `{}` {}",
            class_name,
            written_key(&field.key),
            UNWRITTEN
        );
    }
    Ok(())
}

/// What a refusal says of a property whose checked type `LinkedTypes` does not write.
pub(super) const UNWRITTEN: &str = "needs a written type; the type of its initializer has no form the projection can write, so annotate it (`name: T = ...`)";

fn check_parameters(method: Box<'_, MethodDefinition<'_>>) -> Result<()> {
    if method.kind == MethodDefinitionKind::Constructor {
        let function = method.unbox().value.unbox();
        for parameter in function.params.unbox().items {
            if !parameter.has_modifier() || !public(parameter.accessibility) {
                return Ok(());
            }
            let BindingPattern::BindingIdentifier(_) = parameter.pattern else {
                typeudon_hir::bail_unsupported!(
                    "type-only parameter properties require identifier bindings"
                )
            };
            typeudon_hir::ensure_supported!(
                parameter.type_annotation.is_some(),
                "type-only parameter properties require explicit types"
            );
        }
    }
    Ok(())
}

/// The names of the top-level classes of a module that need a nominal carrier, which stay
/// classes unless they belong to a behaviour lineage.
pub(super) fn kept_class_names(program: &Program<'_>) -> std::vec::Vec<String> {
    program
        .body
        .iter()
        .filter_map(top_level::declared_class)
        // An ambient class is erased by the transform, so no class could extend it at run time.
        .filter(|class| !class.declare && needs_nominal_carrier(class))
        .filter_map(|class| class.id.as_ref().map(|id| id.name.to_string()))
        .collect()
}

// A nominal carrier keeps method identity and optional instance fields together.
// A structural projection would lose the implementation or property-presence
// contract. Actual values must still satisfy the existing exact class carrier.
fn needs_nominal_carrier(class: &Class<'_>) -> bool {
    class.body.body.iter().any(|member| match member {
        ClassElement::PropertyDefinition(field) => !field.r#static && field.optional,
        ClassElement::MethodDefinition(method) if !method.r#static => {
            method.kind != MethodDefinitionKind::Constructor
                || method
                    .value
                    .params
                    .items
                    .iter()
                    .any(|parameter| parameter.optional && parameter.has_modifier())
        }
        _ => false,
    })
}

/// The name a refusal quotes for a property: the identifier or the string it is written as.
fn written_key<'a>(key: &'a PropertyKey<'_>) -> &'a str {
    match key {
        PropertyKey::StaticIdentifier(name) => name.name.as_str(),
        PropertyKey::StringLiteral(text) => text.value.as_str().unwrap_or("<computed>"),
        _ => "<computed>",
    }
}

fn dormant_class<'a>(
    mut class: Class<'a>,
    bases: &Bases,
    builder: &AstBuilder<'a>,
    form: &mut TextForm,
) -> Result<Statement<'a>> {
    typeudon_hir::ensure_supported!(
        class.decorators.is_empty(),
        "type-only nominal class decorators unsupported"
    );
    for member in &class.body.body {
        match member {
            ClassElement::PropertyDefinition(field) => typeudon_hir::ensure_supported!(
                !field.computed && field.decorators.is_empty(),
                "type-only nominal class computed or decorated properties unsupported"
            ),
            ClassElement::MethodDefinition(method) => typeudon_hir::ensure_supported!(
                !method.computed
                    && method.decorators.is_empty()
                    && method
                        .value
                        .params
                        .items
                        .iter()
                        .all(|p| p.decorators.is_empty()),
                "type-only nominal class computed or decorated methods unsupported"
            ),
            ClassElement::StaticBlock(_) => {}
            _ => typeudon_hir::bail_unsupported!("unsupported type-only nominal class member"),
        }
    }
    // Declaration-time execution belongs to the erased module.
    for member in &class.body.body {
        if match member {
            ClassElement::PropertyDefinition(field) => field.r#static,
            ClassElement::MethodDefinition(method) => method.r#static,
            ClassElement::StaticBlock(_) => true,
            _ => false,
        } {
            form.gone(member.span());
        }
    }
    class.body.body.retain(|member| match member {
        ClassElement::PropertyDefinition(field) => !field.r#static,
        ClassElement::MethodDefinition(method) => !method.r#static,
        ClassElement::StaticBlock(_) => false,
        _ => unreachable!(),
    });
    // No program constructs a class it reaches only as a type, and no instance crosses from
    // another behaviour, so no code of the class runs here: not a method, not the constructor,
    // not a field initializer. Keeping any of it would tie this program to everything it reads in
    // a module that was erased, so the text replaces each body by a `throw`, which satisfies any
    // return type and leaves no normal exit that would owe the fields a value. What is written is
    // then all that types a use, so a return type and the type of a field or of a defaulted
    // constructor parameter have to be written.
    //
    // A class that extends another and declares no constructor is the exception: the inherited
    // constructor is the one that would have to throw, and writing it out needs the parameters of
    // the base, which are not known here. Its field initializers stay under the erased-reference
    // rule.
    let derived = class.heritage.is_some();
    let constructed = class.body.body.iter().any(|member| {
        matches!(member, ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor)
    });
    let class_name = class
        .id
        .as_ref()
        .map_or("<anonymous>", |id| id.name.as_str())
        .to_owned();
    let mut cleared = false;
    let mut first_constructor = None;
    for member in class.body.body.iter_mut() {
        let method = match member {
            ClassElement::PropertyDefinition(field) => {
                // An abstract or ambient field declares no storage to initialize.
                if !((derived && !constructed)
                    || field.declare
                    || field.r#type != PropertyDefinitionType::PropertyDefinition)
                {
                    cleared |= dormant_field(field, &class_name, bases, form)?;
                }
                continue;
            }
            ClassElement::MethodDefinition(method) => method,
            _ => unreachable!(),
        };
        if method.kind == MethodDefinitionKind::Constructor {
            // In front of the first of the constructor and its overloads.
            let at = *first_constructor.get_or_insert(method.span.start);
            dormant_constructor(&mut method.value, derived, at, bases, form)?;
            continue;
        }
        let setter = method.kind == MethodDefinitionKind::Set;
        let checked = bases.checked_type(method.key.span());
        let function = &mut method.value;
        if function.body.is_none() {
            continue;
        }
        if function.return_type.is_none()
            && let Some(text) = checked
        {
            form.insert(function.params.span.end, format!(": {text}"));
        }
        typeudon_hir::ensure_supported!(
            function.return_type.is_some() || checked.is_some() || setter,
            "type-only class methods require explicit return types and ordinary keys"
        );
        erase_defaults(&mut function.params, false, bases, form)?;
        if let Some(body) = function.body.take() {
            form.replace(body.span, if setter { "{}" } else { "{ throw 0; }" });
        }
    }
    // A class without a base and without a constructor gets one, so that its fields, which lost
    // their initializers, are owed no value either.
    if !derived && !constructed && cleared {
        form.replace(
            Span::new(class.body.span.end - 1, class.body.span.end - 1),
            ";constructor() { throw 0; }",
        );
    }
    Ok(Statement::ClassDeclaration(Box::new_in(class, builder)))
}

/// The constructor of a dormant class.
fn dormant_constructor(
    function: &mut Function<'_>,
    derived: bool,
    at: u32,
    bases: &Bases,
    form: &mut TextForm,
) -> Result<()> {
    // A literal default reads nothing, and it is the only default a base constructor may
    // have (`hierarchy::class_table_admission`), so it stays. Any other becomes an
    // optional parameter, as on a method. On a parameter property that would add
    // `undefined` to the type of the field, so the field is declared on its own first,
    // with the type as written.
    for parameter in &function.params.items {
        if parameter
            .initializer
            .as_ref()
            .is_none_or(|default| is_constant(default))
            || !parameter.has_modifier()
        {
            continue;
        }
        let Some(annotation) = &parameter.type_annotation else {
            typeudon_hir::bail_unsupported!("type-only method parameters require explicit types")
        };
        let BindingPattern::BindingIdentifier(_) = &parameter.pattern else {
            typeudon_hir::bail_unsupported!(
                "type-only parameter properties require identifier bindings"
            )
        };
        let start = parameter.span.start;
        let name = parameter.pattern.span().start;
        form.splice(
            Span::new(at, at),
            vec![
                Piece::Source(Span::new(start, annotation.span.end)),
                Piece::Text("; ".to_owned()),
            ],
        );
        form.replace(Span::new(start, name), "");
    }
    // In the body such a parameter held its default where the argument was left out; in
    // the `super(...)` that stays it is read as that value still.
    let defaulted: std::vec::Vec<_> = function
        .params
        .items
        .iter()
        .filter(|parameter| {
            parameter
                .initializer
                .as_ref()
                .is_some_and(|default| !is_constant(default))
        })
        .filter_map(|parameter| match &parameter.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name),
            _ => None,
        })
        .collect();
    erase_defaults(&mut function.params, true, bases, form)?;
    let Some(body) = function.body.as_mut() else {
        return Ok(());
    };
    // A derived constructor has to call `super`, and the call is checked against the
    // base's constructor, so it stays as written and what it reads stays under the
    // erased-reference rule. Only a leading call can stay alone: one that follows other
    // statements may read what they declared.
    typeudon_hir::ensure_supported!(
        !derived
            || matches!(body.statements.first(), Some(Statement::ExpressionStatement(first))
                        if matches!(&first.expression, Expression::CallExpression(call)
                            if matches!(call.callee, Expression::Super(_)))),
        "the constructor of a type-only class that extends a class has to start with `super(...)`"
    );
    body.statements.truncate(usize::from(derived));
    if let Some(call) = body.statements.first_mut() {
        use oxc_ast_visit::Visit;
        Present {
            names: &defaulted,
            form: &mut *form,
        }
        .visit_statement(call);
    }
    let span = body.span;
    match body.statements.first() {
        Some(call) => form.replace(Span::new(call.span().end, span.end - 1), "; throw 0; "),
        None => form.replace(span, "{ throw 0; }"),
    }
    Ok(())
}

/// Takes the initializer out of a field of a dormant class, unless it reads nothing; whether it
/// did.
fn dormant_field(
    field: &mut PropertyDefinition<'_>,
    class_name: &str,
    bases: &Bases,
    form: &mut TextForm,
) -> Result<bool> {
    // A literal reads nothing, so it stays, and with it the type it gives a field that has none
    // written.
    if field.value.as_ref().is_some_and(is_constant) {
        return Ok(false);
    }
    let key = field.key.span();
    let value = field.value.as_ref().map(GetSpan::span);
    if let Some(annotation) = &field.type_annotation {
        if let Some(value) = value {
            form.replace(Span::new(annotation.span.end, value.end), "");
        }
        if field.definite {
            form.replace(Span::new(key.end, annotation.span.start), "");
        }
    } else if let Some(text) = bases.checked_type(key) {
        let optional = if field.optional { "?" } else { "" };
        // The type stands for the initializer, up to its end.
        let typed = Span::new(key.end, value.map_or(key.end, |value| value.end));
        form.replace(typed, format!("{optional}: {text}"));
    } else {
        typeudon_hir::bail_unsupported!(
            "type-only class `{class_name}`: property `{}` {UNWRITTEN}",
            written_key(&field.key)
        );
    }
    field.value = None;
    Ok(true)
}

/// Writes `name!` for each read of one of `names`.
struct Present<'a, 'b> {
    names: &'b [Ident<'a>],
    form: &'b mut TextForm,
}

impl<'a> oxc_ast_visit::Visit<'a> for Present<'a, '_> {
    fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
        // `{ name }` says the property too, which keeps its name.
        if property.shorthand
            && let Expression::Identifier(value) = &property.value
            && self.names.contains(&value.name)
        {
            self.form
                .insert(value.span.end, format!(": {}", value.name));
        }
        oxc_ast_visit::walk::walk_object_property(self, property);
    }

    fn visit_expression(&mut self, expression: &Expression<'a>) {
        let Expression::Identifier(id) = expression else {
            oxc_ast_visit::walk::walk_expression(self, expression);
            return;
        };
        if self.names.contains(&id.name) {
            // Why the space: `a!==1` would read as another operator.
            self.form.insert(id.span.end, "! ");
        }
    }
}

/// The checked type of a parameter that has a default and writes no type. An erased method still
/// needs the type of each of its arguments.
fn checked_parameter_type<'b>(
    parameter: &FormalParameter<'_>,
    bases: &'b Bases,
) -> Option<&'b str> {
    let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
        return None;
    };
    bases.checked_type(name.span)
}

/// Takes the default values of the parameters, a literal one of a `constructor` excepted. A
/// trailing default becomes an optional parameter. One before a required parameter cannot: its
/// argument is still required, and may be `undefined`.
fn erase_defaults(
    params: &mut FormalParameters<'_>,
    constructor: bool,
    bases: &Bases,
    form: &mut TextForm,
) -> Result<()> {
    let required = params
        .items
        .iter()
        .rposition(|parameter| parameter.initializer.is_none() && !parameter.optional);
    for (index, parameter) in params.items.iter_mut().enumerate() {
        let Some(default) = parameter
            .initializer
            .take_if(|default| !(constructor && is_constant(default)))
        else {
            continue;
        };
        // A binding pattern cannot be optional, and it cannot destructure `undefined`.
        typeudon_hir::ensure_supported!(
            matches!(parameter.pattern, BindingPattern::BindingIdentifier(_)),
            "a destructured parameter of a type-only class takes only a literal default"
        );
        let trailing = required.is_none_or(|required| index > required);
        let name_end = parameter.pattern.span().end;
        let default_end = default.span().end;
        if let Some(annotation) = &parameter.type_annotation {
            form.replace(Span::new(annotation.span.end, default_end), "");
            let written_type = annotation.type_annotation.span();
            if trailing {
                form.insert(name_end, "?");
            } else {
                form.insert(written_type.start, "(");
                form.insert(written_type.end, ") | undefined");
            }
        } else if let Some(text) = checked_parameter_type(parameter, bases) {
            let text = if trailing {
                format!("?: {text}")
            } else {
                format!(": ({text}) | undefined")
            };
            form.replace(Span::new(name_end, default_end), text);
        } else {
            typeudon_hir::bail_unsupported!("type-only method parameters require explicit types")
        }
    }
    Ok(())
}

/// Takes the wrappers off a base that stays a class.
fn unwrap_base(wrapper: Option<[Span; 2]>, form: &mut TextForm) {
    for span in wrapper.into_iter().flatten() {
        form.replace(span, "");
    }
}
