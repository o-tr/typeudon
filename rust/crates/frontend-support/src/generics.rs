//! Finite monomorphization of checker-authenticated generic class instantiations and generic
//! function calls.
mod check;
mod copies;
mod correlated_calls;
pub mod heritage;
mod nested;
use crate::check::SourceOffset;
use anyhow::Result;
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    String,
    Number,
    Boolean,
}
impl Primitive {
    fn spelling(self) -> &'static str {
        match self {
            Self::String => "string",
            Self::Number => "number",
            Self::Boolean => "boolean",
        }
    }
}
/// The written type is resolved by the same module scope, which the checker verifies.
#[derive(Clone)]
enum Argument {
    Primitive(Primitive),
    /// Inferred types without a source span, and whether the text holds the same type in a copy
    /// (`writable`).
    Written(typeudon_frontend_registration::check::Spelling, bool),
    /// The instance checker binds the original template. The emitted copy
    /// instead refers to the specialization selected at this checked use.
    Nested(
        typeudon_frontend_registration::check::Spelling,
        SourceOffset,
    ),
    /// A written type argument is borrowed from the original source, so it names the type as is.
    Source(Span),
    /// The checker preserved a constrained literal rather than widening it.
    Literal {
        text: std::sync::Arc<str>,
        key: Option<std::sync::Arc<str>>,
    },
    /// A concrete type written from a function instance's substituted type parameter.
    Text(std::sync::Arc<str>),
}
/// A declaration that can have type parameters: a class, a function or an interface.
enum Generic<'s, 'a> {
    Class(&'s Class<'a>),
    Function(&'s Function<'a>),
    Interface(&'s TSInterfaceDeclaration<'a>),
}
impl<'a> Generic<'_, 'a> {
    fn parameters(&self) -> Option<&TSTypeParameterDeclaration<'a>> {
        match self {
            Self::Class(class) => class.type_parameters.as_deref(),
            Self::Function(function) => function.type_parameters.as_deref(),
            Self::Interface(interface) => interface.type_parameters.as_deref(),
        }
    }
    fn identity(&self) -> Option<SourceOffset> {
        let id = match self {
            Self::Class(class) => class.id.as_ref(),
            Self::Function(function) => function.id.as_ref(),
            Self::Interface(interface) => Some(&interface.id),
        };
        id.map(|id| SourceOffset(id.span.start))
    }
}
fn generic_of<'s, 'a>(statement: &'s Statement<'a>) -> Option<Generic<'s, 'a>> {
    Some(match statement {
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::ClassDeclaration(class) => Generic::Class(class),
            Declaration::FunctionDeclaration(function) => Generic::Function(function),
            Declaration::TSInterfaceDeclaration(interface) => Generic::Interface(interface),
            _ => return None,
        },
        Statement::ClassDeclaration(class) => Generic::Class(class),
        Statement::FunctionDeclaration(function) => Generic::Function(function),
        Statement::TSInterfaceDeclaration(interface) => Generic::Interface(interface),
        _ => return None,
    })
}
pub use copies::{
    CopyOrigins, FunctionCopy, ProgramCopies, TemplateCopy, instantiate as instantiate_copies,
    program as program_copies, shift_copies,
};
pub use correlated_calls::dispatch_correlated_calls;
fn template(statement: &Statement<'_>) -> Option<SourceOffset> {
    let declaration = generic_of(statement)?;
    declaration.parameters()?;
    declaration.identity()
}

fn method_template(element: &ClassElement<'_>) -> Option<SourceOffset> {
    let ClassElement::MethodDefinition(method) = element else {
        return None;
    };
    method.value.type_parameters.as_ref()?;
    let PropertyKey::StaticIdentifier(name) = &method.key else {
        return None;
    };
    Some(SourceOffset(name.span.start))
}

/// The names of the generic interfaces that a class implements, or that an interface which a
/// class implements extends, all the way up. Why only these templates: a generic interface that no
/// class implements has no view to dispatch through, and specializing it would rename the records
/// and function-typed interfaces that later stages already accept.
fn view_templates(program: &Program<'_>) -> HashSet<String> {
    let mut interfaces: HashMap<&str, (bool, Vec<&str>)> = HashMap::default();
    let mut named: Vec<&str> = Vec::new();
    for statement in &program.body {
        match generic_of(statement) {
            Some(Generic::Interface(interface)) => {
                interfaces.insert(
                    interface.id.name.as_str(),
                    (
                        interface.type_parameters.is_some(),
                        interface
                            .extends
                            .iter()
                            .filter_map(|base| match &base.type_name {
                                TSTypeName::IdentifierReference(name) => Some(name.name.as_str()),
                                _ => None,
                            })
                            .collect(),
                    ),
                );
            }
            Some(Generic::Class(class)) => {
                named.extend(class.implements.iter().filter_map(|implemented| {
                    match &implemented.expression {
                        TSTypeName::IdentifierReference(name) => Some(name.name.as_str()),
                        _ => None,
                    }
                }));
            }
            _ => {}
        }
    }
    let mut seen: HashSet<&str> = HashSet::default();
    let mut found: HashSet<String> = HashSet::default();
    while let Some(name) = named.pop() {
        if let Some((generic, bases)) = interfaces.get(name)
            && seen.insert(name)
        {
            if *generic {
                found.insert(name.to_owned());
            }
            named.extend(bases.iter().copied());
        }
    }
    found
}

/// Whether `source` declares any generic template whose instances the lowering must copy.
pub fn has_template_source(source: &str) -> bool {
    crate::shared_parse::with(source, |syntax| {
        syntax.is_some_and(|syntax| has_templates(&syntax.program))
    })
}

fn has_templates(program: &Program<'_>) -> bool {
    let interfaces = view_templates(program);
    program.body.iter().any(|statement| {
        template(statement).is_some_and(|_| match generic_of(statement) {
            Some(Generic::Interface(interface)) => interfaces.contains(interface.id.name.as_str()),
            _ => true,
        }) || match generic_of(statement) {
            Some(Generic::Class(class)) if class.type_parameters.is_none() => class
                .body
                .body
                .iter()
                .any(|element| method_template(element).is_some()),
            _ => false,
        }
    })
}

/// The name of the library interface of the arrays that cannot be written to.
const READONLY_ARRAY: &str = "ReadonlyArray";

/// Whether the type is the library's array, and `Some(true)` when it is the read-only one.
/// Why the checker decides: only the global `Array` and `ReadonlyArray` are array types to it, and
/// a type of the program with such a name is not.
fn library_array(
    checker: &mut tsrs_checker::Checker,
    ty: tsrs_core::P<tsrs_checker::Type>,
) -> Option<bool> {
    checker.is_array_type_exported(ty).then(|| {
        ty.target()
            .unwrap_or(ty)
            .symbol()
            .is_some_and(|symbol| symbol.name() == READONLY_ARRAY)
    })
}

/// One instantiation of a generic function that `source` calls outside any template: the request
/// for its registration (the function's declaration and the first call that the checker resolves
/// to that instantiation), the name its copy has, and every call of it. The
/// registration of the function body under the instantiation takes the request (see
/// `typeudon_frontend_registration::check::check_instances`). A call inside a template is made by the
/// instantiations of that template, so it is not listed.
#[derive(Clone)]
pub struct FunctionInstance {
    /// The instance's number among those of the plan and of the nested calls (see `nested`).
    pub id: usize,
    pub declaration: SourceOffset,
    /// The first call of it, or the call inside another instance that reaches it.
    pub call: SourceOffset,
    pub name: String,
    /// The type each type parameter is given, as written (see `plain_argument`).
    pub arguments: Vec<String>,
    pub calls: Vec<SourceOffset>,
    /// The calls inside the body of an instance (its `id`) that this instance answers.
    pub within: Vec<(usize, SourceOffset)>,
}

/// The types an instance of a retained function is written with: number, string, boolean, null
/// and undefined, literals, classes, interfaces, aliases, records, enums and arrays or unions of
/// them. Why these: the copy writes the type again from its text, which is also what the checker
/// of the instance binds; `plain_shape` checks the written form the copy reparses.
fn plain_argument(source: &str, argument: &Argument) -> Option<String> {
    let text = match argument {
        Argument::Primitive(primitive) => return Some(primitive.spelling().to_owned()),
        Argument::Written(spelling, true) if spelling.len() <= 256 => spelling.to_string(),
        Argument::Literal { text, .. } if text.len() <= 256 => text.to_string(),
        Argument::Source(span) if span.end - span.start <= 256 => {
            source[span.start as usize..span.end as usize].to_owned()
        }
        Argument::Text(text) if text.len() <= 256 => text.to_string(),
        _ => return None,
    };
    plain_shape(&text).map(|_| text)
}

/// Whether `text` is a type that `plain_argument` admits, and whether it is a union.
fn plain_shape(text: &str) -> Option<bool> {
    if text.len() > 256 {
        return None;
    }
    fn plain_parameters(params: &FormalParameters<'_>) -> bool {
        params.rest.is_none()
            && params.items.iter().all(|parameter| {
                matches!(parameter.pattern, BindingPattern::BindingIdentifier(_))
                    && parameter.decorators.is_empty()
                    && parameter.initializer.is_none()
                    && parameter
                        .type_annotation
                        .as_ref()
                        .is_some_and(|annotation| plain(&annotation.type_annotation))
            })
    }
    fn plain_result(ty: &TSType<'_>) -> bool {
        matches!(ty, TSType::TSVoidKeyword(_)) || plain(ty)
    }
    fn plain(ty: &TSType<'_>) -> bool {
        match ty {
            TSType::TSNumberKeyword(_)
            | TSType::TSStringKeyword(_)
            | TSType::TSBooleanKeyword(_)
            | TSType::TSNullKeyword(_)
            | TSType::TSUndefinedKeyword(_) => true,
            // A class or an interface: the planner admits no other name.
            // The arguments of a generic alias are plain types too: the planner refuses a
            // generic class or interface instance before this is asked.
            TSType::TSTypeReference(reference) => {
                matches!(reference.type_name, TSTypeName::IdentifierReference(_))
                    && reference
                        .type_arguments
                        .as_ref()
                        .is_none_or(|arguments| arguments.params.iter().all(plain))
            }
            // A string, number or boolean literal, negative numbers included.
            TSType::TSLiteralType(literal) => matches!(
                &literal.literal,
                TSLiteral::StringLiteral(_)
                    | TSLiteral::NumericLiteral(_)
                    | TSLiteral::BooleanLiteral(_)
                    | TSLiteral::UnaryExpression(_)
            ),
            TSType::TSArrayType(array) => plain(&array.element_type),
            TSType::TSParenthesizedType(inner) => plain(&inner.type_annotation),
            TSType::TSFunctionType(function) => {
                function.type_parameters.is_none()
                    && function.this_param.is_none()
                    && plain_parameters(&function.params)
                    && plain_result(&function.return_type.type_annotation)
            }
            // A record of plain properties or capture-free methods, which the instance checker
            // lays out from its source declaration.
            TSType::TSTypeLiteral(record) => record.members.iter().all(|member| match member {
                TSSignature::TSPropertySignature(property) => {
                    !property.computed
                        && property
                            .type_annotation
                            .as_ref()
                            .is_some_and(|annotation| plain(&annotation.type_annotation))
                }
                TSSignature::TSMethodSignature(method) => {
                    !method.computed
                        && method.type_parameters.is_none()
                        && method.this_param.is_none()
                        && plain_parameters(&method.params)
                        && method
                            .return_type
                            .as_ref()
                            .is_some_and(|annotation| plain_result(&annotation.type_annotation))
                }
                _ => false,
            }),
            TSType::TSUnionType(union) => union.types.iter().all(plain),
            _ => false,
        }
    }
    let allocator = Allocator::default();
    let wrapped = allocator.alloc_str(&format!("type A = {text};"));
    let parsed = Parser::new(&allocator, wrapped, SourceType::ts()).parse();
    let [Statement::TSTypeAliasDeclaration(alias)] = parsed.program.body.as_slice() else {
        return None;
    };
    (parsed.diagnostics.is_empty() && plain(&alias.type_annotation)).then(|| {
        matches!(
            alias.type_annotation.without_parenthesized(),
            TSType::TSUnionType(_)
        )
    })
}

fn function_instances_in_plan(source: &str, plan: &check::Plan) -> Result<Vec<FunctionInstance>> {
    let functions: HashSet<SourceOffset> = plan
        .templates
        .iter()
        .filter(|(_, template)| template.function)
        .map(|(&identity, _)| identity)
        .collect();
    let Some(closure) = nested::closure(source, plan, &functions) else {
        // Only a retained function is left in the text, and the planner retains one only when the
        // instances its calls make can be followed.
        typeudon_hir::bail_unsupported!(
            "the instances of generic functions that call each other cannot be followed"
        )
    };
    let top = plan.instances.len();
    let mut calls: HashMap<usize, Vec<SourceOffset>> = HashMap::default();
    for (&call, &instance) in &plan.uses {
        calls.entry(instance).or_default().push(call);
    }
    let mut found: Vec<FunctionInstance> = Vec::new();
    let mut listed: HashSet<usize> = HashSet::default();
    for (id, instance) in plan.instances.iter().enumerate() {
        if !plan.templates[&instance.template].function {
            continue;
        }
        let Some(mut calls) = calls.remove(&id) else {
            continue;
        };
        calls.sort_by_key(|call| call.0);
        let Some(&first) = calls.first() else {
            continue;
        };
        let Some(arguments) = instance
            .arguments
            .iter()
            .map(|argument| plain_argument(source, argument))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        listed.insert(id);
        found.push(FunctionInstance {
            id,
            declaration: instance.template,
            call: first,
            name: instance.name.clone(),
            arguments,
            calls,
            within: Vec::new(),
        });
    }
    // The instances only a nested call reaches, which are numbered after the plan's.
    let mut serial = 0;
    for (index, reached) in closure.reached.iter().enumerate() {
        let id = top + index;
        let name = loop {
            let name = format!("__tu_generic_nested_{serial}");
            serial += 1;
            if !plan.occupied.contains(&name) {
                break name;
            }
        };
        typeudon_hir::ensure_supported!(
            listed.contains(&reached.via.0),
            "a generic function called inside another is reached by an instance that is not called"
        );
        listed.insert(id);
        found.push(FunctionInstance {
            id,
            declaration: reached.template,
            call: reached.via.1,
            name,
            arguments: reached.arguments.clone(),
            calls: Vec::new(),
            within: Vec::new(),
        });
    }
    let positions: HashMap<usize, usize> = found
        .iter()
        .enumerate()
        .map(|(position, found)| (found.id, position))
        .collect();
    for edge in &closure.edges {
        let (Some(&callee), true) = (
            positions.get(&edge.callee),
            positions.contains_key(&edge.outer),
        ) else {
            typeudon_hir::bail_unsupported!(
                "a call inside a generic function is answered by an instance that is not listed"
            )
        };
        found[callee].within.push((edge.outer, edge.call));
    }
    found.sort_by_key(|found| (found.declaration.0, found.call.0, found.id));
    Ok(found)
}

/// Syntax sites that must be accounted for by the existing checker plan before a template can
/// be removed. A shared spelling selects the sites to audit, not the binding: only the checker
/// can exclude a reference, and an unclassified site keeps the function from the per-instance path.
fn function_reference_sites(
    program: &Program<'_>,
    shadowed: &HashSet<SourceOffset>,
) -> HashMap<String, HashSet<SourceOffset>> {
    struct References<'a> {
        sites: HashMap<String, HashSet<SourceOffset>>,
        shadowed: &'a HashSet<SourceOffset>,
    }
    impl<'a> oxc_ast_visit::Visit<'a> for References<'_> {
        fn visit_identifier_reference(&mut self, reference: &IdentifierReference<'a>) {
            if let Some(sites) = self.sites.get_mut(reference.name.as_str()) {
                let site = SourceOffset(reference.span.start);
                if !self.shadowed.contains(&site) {
                    sites.insert(site);
                }
            }
        }
    }
    let mut references = References {
        sites: program
            .body
            .iter()
            .filter_map(|statement| {
                let Generic::Function(function) = generic_of(statement)? else {
                    return None;
                };
                function.type_parameters.as_ref()?;
                Some((function.id.as_ref()?.name.to_string(), HashSet::default()))
            })
            .collect(),
        shadowed,
    };
    if !references.sites.is_empty() {
        oxc_ast_visit::Visit::visit_program(&mut references, program);
    }
    references.sites
}

/// The generic functions that are lowered per instance: a function declaration whose instances
/// can be bound in checkers of their own, whose body is straight-line enough for the copy to be
/// made on the syntax tree, and that no template names in a way the copies do not answer. The
/// copy reads the facts the checker registers for the body under the instance (`check_instances`),
/// which carries the types of primitives, classes, records, enums and function types; records at
/// the call boundary are laid out from concrete call types and shared through the record seed, so
/// signatures with type literals and bodies with inferred record results stay as written too.
/// Generic class/interface template references in the body are rewritten to the concrete
/// specialization in the copy; a function with any other shape is refused by the round instead
/// of being copied as text.
fn retained_functions(
    source: &str,
    program: &Program<'_>,
    plan: &check::Plan,
) -> HashSet<SourceOffset> {
    struct Plain {
        plain: bool,
    }
    impl<'a> oxc_ast_visit::Visit<'a> for Plain {
        fn visit_class(&mut self, _: &Class<'a>) {
            self.plain = false;
        }
    }
    let references = function_reference_sites(program, &plan.shadowed_function_references);
    let call_sites = plan.function_call_sites();
    let mut retained = HashSet::default();
    for statement in &program.body {
        let Some(Generic::Function(function)) = generic_of(statement) else {
            continue;
        };
        let Some(identity) = template(statement) else {
            continue;
        };
        let Some(template) = plan
            .templates
            .get(&identity)
            .filter(|template| template.function)
        else {
            continue;
        };
        let span = function.span;
        let nested = plan.nested_calls.iter().any(|call| call.callee == identity);
        let name = function.id.as_ref().map_or("", |id| id.name.as_str());
        // Whether a template names the function in a way the copies do not answer is the
        // fixpoint's question below (`nested_calls`, `nested_other`).
        let left_to_refusal = plan.nested_other.contains(&identity)
            || call_sites
                .get(&identity)
                .is_none_or(|calls| references.get(name) != Some(calls))
            || plan.unwritable.contains(&identity)
            || plan
                .uses
                .keys()
                .any(|use_| span.start <= use_.0 && use_.0 < span.end);
        let mut body = Plain { plain: true };
        if let Some(block) = &function.body {
            oxc_ast_visit::Visit::visit_function_body(&mut body, block);
        }
        oxc_ast_visit::Visit::visit_formal_parameters(&mut body, &function.params);
        if let Some(annotation) = &function.return_type {
            oxc_ast_visit::Visit::visit_ts_type_annotation(&mut body, annotation);
        }
        let parameters_ok = template.parameters
            == function
                .type_parameters
                .as_ref()
                .map_or(0, |p| p.params.len());
        let plain_arguments_ok = plan.instances_of(identity).all(|instance| {
            instance
                .arguments
                .iter()
                .all(|argument| plain_argument(source, argument).is_some())
        });
        if !left_to_refusal
            && parameters_ok
            && body.plain
            && (plan.has_instances(identity) || nested)
            && plain_arguments_ok
        {
            retained.insert(identity);
        }
    }
    // A function calls the ones it names through copies of them, and a copy of a function is
    // called only from copies: each call must be one both of whose functions are retained, and
    // the instances the calls lead to must be followable.
    loop {
        let before = retained.len();
        let held = retained.clone();
        retained.retain(|identity| {
            plan.nested_calls.iter().all(|call| {
                (call.outer != *identity && call.callee != *identity)
                    || (call.arguments.is_some()
                        && held.contains(&call.outer)
                        && held.contains(&call.callee))
            })
        });
        match nested::closure(source, plan, &retained) {
            None => retained
                .retain(|identity| plan.nested_calls.iter().all(|call| call.outer != *identity)),
            // Why only the called ones: functions that only name each other have no instance,
            // and a copy needs one to bind its type parameters.
            Some(closure) => {
                let called: HashSet<SourceOffset> = plan
                    .instances
                    .iter()
                    .map(|instance| instance.template)
                    .chain(closure.reached.iter().map(|reached| reached.template))
                    .collect();
                retained.retain(|identity| called.contains(identity));
            }
        }
        if retained.len() == before {
            return retained;
        }
    }
}

fn canonical_type_key(text: &str) -> String {
    typeudon_frontend_registration::check::canonical_type_key(text)
}

fn argument_key(source: &str, argument: &Argument) -> String {
    let text = match argument {
        Argument::Primitive(primitive) => primitive.spelling().to_owned(),
        Argument::Written(spelling, _) | Argument::Nested(spelling, _) => spelling.to_string(),
        Argument::Literal { text, .. } => text.to_string(),
        Argument::Text(text) => text.to_string(),
        Argument::Source(span) => source[span.start as usize..span.end as usize].to_owned(),
    };
    canonical_type_key(&text)
}

fn is_identifier_name(text: &str) -> bool {
    let mut characters = text.chars();
    characters
        .next()
        .is_some_and(|c| c == '_' || c == '$' || c.is_ascii_alphabetic())
        && characters.all(|c| c == '_' || c == '$' || c.is_ascii_alphanumeric())
}

/// Refuses generic functions that the retained-expression copy path cannot lower per instance.
/// Generic classes, interfaces and methods are validated by the copy environment; this keeps the
/// generic function refusal messages.
pub(in crate::generics) fn validate_template_functions(
    source: &str,
    plan: &mut check::Plan,
) -> Result<()> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    typeudon_hir::ensure_supported!(
        parsed.diagnostics.is_empty(),
        "Oxc generic parse: {}",
        crate::location::diagnostic_messages(parsed.diagnostics.iter())
    );
    let program = parsed.program;
    if !has_templates(&program) {
        return Ok(());
    }
    plan.retained = retained_functions(source, &program, plan);
    for statement in &program.body {
        let Some(identity) =
            template(statement).filter(|identity| plan.templates.contains_key(identity))
        else {
            continue;
        };
        let Some(Generic::Function(function)) = generic_of(statement) else {
            continue;
        };
        if plan.retained.contains(&identity) {
            continue;
        }
        let kept = plan.nested.contains(&identity);
        let used = !plan.deferred.contains(&identity) && plan.has_instances(identity);
        let unwritable = plan.unwritable.contains(&identity);
        if kept && !used {
            typeudon_hir::ensure_supported!(
                !(plan.deferred.contains(&identity) && plan.has_instances(identity)),
                "generic templates that name each other in a cycle are unsupported"
            );
            continue;
        }
        typeudon_hir::ensure_supported!(
            unwritable || plan.has_instances(identity),
            "generic function requires a concrete instantiation"
        );
        let name = function.id.as_ref().map_or("", |id| id.name.as_str());
        typeudon_hir::bail_unsupported!(
            "generic function `{name}` is not supported by per-instance lowering"
        );
    }
    Ok(())
}
