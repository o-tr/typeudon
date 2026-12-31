//! The copy of a retained generic function for each of its instances, made on the syntax tree.
use super::*;
use anyhow::Context as _;
use oxc_allocator::CloneIn;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::VisitMut;
use std::sync::Arc;
use typeudon_frontend_registration::check::correlated_key_calls::CorrelatedCall;
use typeudon_frontend_registration::check::{
    InstanceEnvironment, InstanceKind, InstanceRequest, InstanceUse, InstanceUseKind,
    TemplateInstance,
};
use typeudon_frontend_registration::site::{
    ArgumentLiterals, InstancePosition, MAX_INSTANCE_TEXT, MAX_INSTANCES, shift_offset,
};
use typeudon_frontend_registration::top_level;

/// One instance of a generic function that stays as written in the text: its number, which the
/// facts the checker registered for it carry, the name of its copy and every call it answers.
#[derive(Clone, Debug)]
pub struct FunctionCopy {
    /// The offset of the declaration's name, which identifies the generic function.
    pub declaration: SourceOffset,
    /// The name offset of every declaration of the function: its overload signatures and the
    /// implementation whose body is copied for this instance.
    pub declarations: Vec<SourceOffset>,
    pub instance: u32,
    pub name: String,
    /// The type each type parameter of the function is given, as written.
    pub arguments: Vec<String>,
    pub calls: Vec<SourceOffset>,
    /// The calls this copy answers that are made inside the body of another copy: the number of
    /// that copy and the offset of the call.
    pub within: Vec<(u32, SourceOffset)>,
    /// Generic class/interface template references inside this function, rewritten to the
    /// concrete specialization for this instance.
    template_rewrites: Vec<TemplateRewrite>,
    method_rewrites: Vec<MethodUse>,
    /// The appended alias declaration names, by type parameter index, which name what the
    /// instance checker binds.
    pub bindings: Vec<u32>,
}

/// One generic class/interface template reference inside a generic function and the concrete
/// specialization that replaces it in the function's copy for one instance.
#[derive(Clone, Debug)]
struct TemplateRewrite {
    reference: check::TemplateReference,
    specialized: String,
}

impl FunctionCopy {
    /// The offset the name of the copy has in the offsets of the copy, which is its `FunctionId`.
    pub fn name_start(&self) -> u32 {
        shift_offset(self.declaration.0, self.instance)
    }
}

/// One concrete instantiation of a generic class, interface or method template lowered as a
/// syntax-tree copy.
#[derive(Clone, Debug)]
pub struct TemplateCopy {
    pub declaration: SourceOffset,
    pub kind: InstanceKind,
    pub instance: u32,
    pub name: String,
    /// Concrete type argument texts, one per template parameter, as written/substituted.
    pub arguments: Vec<String>,
    template_rewrites: Vec<TemplateRewrite>,
    pub method_rewrites: Vec<MethodUse>,
    pub bindings: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct DirectUse {
    pub offset: SourceOffset,
    pub kind: InstanceUseKind,
    pub specialized: String,
}

#[derive(Clone, Debug)]
pub struct MethodUse {
    pub offset: SourceOffset,
    pub specialized: String,
}

/// All copies of one program's generic declarations, with their checker registration requests.
#[derive(Clone, Default)]
pub struct ProgramCopies {
    /// Checker-bound type parameter references by declaration and authored site.
    substitutions: HashMap<SourceOffset, HashMap<SourceOffset, usize>>,
    /// Inner copy named by an outer instance and its type parameter position.
    nested_arguments: HashMap<(u32, usize), String>,
    pub functions: Vec<FunctionCopy>,
    pub templates: Vec<TemplateCopy>,
    pub requests: Vec<InstanceRequest>,
    /// The source every instance checker sees: the program's text with one alias per concrete type
    /// argument appended (`InstanceSource`).
    pub source: Arc<str>,
    argument_aliases: HashMap<u32, Span>,
    pub numbers: Vec<u32>,
    pub environment: InstanceEnvironment,
    pub direct_uses: Vec<DirectUse>,
    pub method_uses: Vec<MethodUse>,
    /// The calls split into one instance per key, by the called member's name, each key with the
    /// name of its copy.
    pub correlated_uses: HashMap<SourceOffset, CorrelatedCall<String>>,
}

fn argument_text(source: &str, argument: &Argument) -> String {
    let mut output = String::new();
    match argument {
        Argument::Primitive(primitive) => output.push_str(primitive.spelling()),
        Argument::Written(spelling, _) | Argument::Nested(spelling, _) => {
            spelling.write_to(&mut output)
        }
        Argument::Literal { text, .. } => {
            output.push('(');
            output.push_str(text);
            output.push(')');
        }
        Argument::Source(span) => {
            output.push('(');
            output.push_str(&source[span.start as usize..span.end as usize]);
            output.push(')');
        }
        Argument::Text(text) => output.push_str(text),
    }
    output
}

struct Expansion {
    plan: check::Plan,
    resolved: Vec<ResolvedUse>,
    resolved_methods: Vec<ResolvedMethodCall>,
}

/// One concrete outer template instance, identified by the template and its canonical arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct OuterKey {
    template: SourceOffset,
    arguments: Vec<String>,
}

impl OuterKey {
    fn from_plan(source: &str, plan: &check::Plan, index: usize) -> Self {
        let instance = &plan.instances[index];
        Self {
            template: instance.template,
            arguments: instance
                .arguments
                .iter()
                .map(|argument| argument_key(source, argument))
                .collect(),
        }
    }

    fn from_text(template: SourceOffset, arguments: &[String]) -> Self {
        Self {
            template,
            arguments: arguments
                .iter()
                .map(|argument| canonical_type_key(argument))
                .collect(),
        }
    }
}

#[derive(Clone)]
struct ResolvedMethodCall {
    outer: OuterKey,
    inner_instance: usize,
    member: SourceOffset,
}

#[derive(Clone)]
struct ResolvedUse {
    outer: OuterKey,
    inner_instance: usize,
    template: SourceOffset,
    reference: check::TemplateReference,
    use_offset: SourceOffset,
    use_kind: InstanceUseKind,
}

struct NestedSeed {
    template: SourceOffset,
    given: Vec<(String, bool)>,
    key: OuterKey,
}

fn expand_template_uses(source: &str, mut plan: check::Plan) -> Result<Expansion> {
    let functions: HashSet<SourceOffset> = plan
        .templates
        .iter()
        .filter(|(_, template)| template.function)
        .map(|(&identity, _)| identity)
        .collect();
    let closure = super::nested::closure(source, &plan, &functions)
        .context("the instances of generic functions that call each other cannot be followed")?;
    let nested_seeds: Vec<NestedSeed> = closure
        .reached
        .iter()
        .map(|reached| NestedSeed {
            template: reached.template,
            given: reached
                .arguments
                .iter()
                .map(|text| (text.clone(), plain_shape(text) == Some(true)))
                .collect(),
            key: OuterKey::from_text(reached.template, &reached.arguments),
        })
        .collect();
    let mut instance_by_key: HashMap<(SourceOffset, Vec<String>), usize> = HashMap::default();
    for (index, instance) in plan.instances.iter().enumerate() {
        let key = instance
            .arguments
            .iter()
            .map(|argument| argument_key(source, argument))
            .collect();
        instance_by_key
            .entry((instance.template, key))
            .or_insert(index);
    }
    let mut uses_by_template: HashMap<SourceOffset, Vec<check::TemplateUse>> = HashMap::default();
    for use_ in &plan.template_uses {
        let referenced = &plan.templates[&use_.template];
        if referenced.function || referenced.method {
            continue;
        }
        uses_by_template
            .entry(use_.outer)
            .or_default()
            .push(use_.clone());
    }
    let mut method_calls_by_template: HashMap<SourceOffset, Vec<check::NestedMethodCall>> =
        HashMap::default();
    for call in &plan.nested_method_calls {
        method_calls_by_template
            .entry(call.outer)
            .or_default()
            .push(call.clone());
    }
    let mut resolved = Vec::new();
    let mut resolved_methods = Vec::new();
    let mut plan_cursor = 0usize;
    let mut nested_cursor = 0usize;
    while plan_cursor < plan.instances.len() || nested_cursor < nested_seeds.len() {
        let (template, given, outer) = if plan_cursor < plan.instances.len() {
            let index = plan_cursor;
            plan_cursor += 1;
            let instance = &plan.instances[index];
            let given: Vec<(String, bool)> = instance
                .arguments
                .iter()
                .map(|argument| {
                    let text = argument_text(source, argument);
                    let union = plain_shape(&text) == Some(true);
                    (text, union)
                })
                .collect();
            (
                instance.template,
                given,
                OuterKey::from_plan(source, &plan, index),
            )
        } else {
            let seed = &nested_seeds[nested_cursor];
            nested_cursor += 1;
            (seed.template, seed.given.clone(), seed.key.clone())
        };
        let uses = uses_by_template.get(&template).cloned().unwrap_or_default();
        for use_ in uses {
            let arguments: Vec<Argument> = use_
                .arguments
                .iter()
                .map(|ty| {
                    let (text, union) = ty.write(&given);
                    let text = if union { format!("({text})") } else { text };
                    Argument::Text(Arc::from(text))
                })
                .collect();
            let key: Vec<String> = arguments
                .iter()
                .map(|argument| argument_key(source, argument))
                .collect();
            let inner = if let Some(&known) = instance_by_key.get(&(use_.template, key.clone())) {
                known
            } else {
                let added = plan.add_instance(use_.template, arguments);
                instance_by_key.insert((use_.template, key), added);
                added
            };
            resolved.push(ResolvedUse {
                outer: outer.clone(),
                inner_instance: inner,
                template: use_.template,
                reference: use_.reference,
                use_offset: use_.use_offset,
                use_kind: use_.use_kind,
            });
        }
        for call in method_calls_by_template
            .get(&template)
            .cloned()
            .unwrap_or_default()
        {
            let Some(arguments) = call.arguments.as_ref() else {
                // The call would be left naming the template, which has no code.
                typeudon_hir::bail_unsupported!(
                    "a generic method call in a generic body whose type arguments cannot be written for the copy"
                );
            };
            let arguments: Vec<Argument> = arguments
                .iter()
                .map(|ty| {
                    let (text, union) = ty.write(&given);
                    let text = if union { format!("({text})") } else { text };
                    Argument::Text(Arc::from(text))
                })
                .collect();
            let key: Vec<String> = arguments
                .iter()
                .map(|argument| argument_key(source, argument))
                .collect();
            let inner = if let Some(&known) = instance_by_key.get(&(call.callee, key.clone())) {
                known
            } else {
                let added = plan.add_instance(call.callee, arguments);
                instance_by_key.insert((call.callee, key), added);
                added
            };
            resolved_methods.push(ResolvedMethodCall {
                outer: outer.clone(),
                inner_instance: inner,
                member: call.member,
            });
        }
    }
    Ok(Expansion {
        plan,
        resolved,
        resolved_methods,
    })
}

/// A cycle of generic templates cannot be expanded to a fixed point by copies: each copy still
/// names another template of the cycle. Recursive generic functions are handled by their own
/// naming rule; only references to a different template close a cycle.
fn refuse_template_cycles(plan: &check::Plan) -> Result<()> {
    let mut edges: HashMap<SourceOffset, Vec<SourceOffset>> = HashMap::default();
    for call in &plan.nested_calls {
        if call.outer != call.callee {
            edges.entry(call.outer).or_default().push(call.callee);
        }
    }
    for call in &plan.nested_method_calls {
        if call.outer != call.callee {
            edges.entry(call.outer).or_default().push(call.callee);
        }
    }
    for use_ in &plan.template_uses {
        if use_.outer != use_.template {
            edges.entry(use_.outer).or_default().push(use_.template);
        }
    }
    let instantiated: HashSet<SourceOffset> = plan
        .instances
        .iter()
        .map(|instance| instance.template)
        .collect();
    let mut state: HashMap<SourceOffset, u8> = HashMap::default();
    fn visit(
        node: SourceOffset,
        edges: &HashMap<SourceOffset, Vec<SourceOffset>>,
        state: &mut HashMap<SourceOffset, u8>,
    ) -> bool {
        match state.get(&node).copied() {
            Some(1) => return true,
            Some(2) => return false,
            _ => {}
        }
        state.insert(node, 1);
        if let Some(next) = edges.get(&node) {
            for &target in next {
                if visit(target, edges, state) {
                    return true;
                }
            }
        }
        state.insert(node, 2);
        false
    }
    let mut nodes: Vec<SourceOffset> = edges.keys().copied().collect();
    nodes.sort_by_key(|offset| offset.0);
    for node in nodes {
        if !instantiated.contains(&node) {
            continue;
        }
        state.clear();
        if visit(node, &edges, &mut state) {
            typeudon_hir::bail_unsupported!(
                "generic templates that name each other in a cycle are unsupported"
            );
        }
    }
    Ok(())
}

fn template_kind(plan: &check::Plan, template: SourceOffset) -> InstanceKind {
    let template = &plan.templates[&template];
    if template.function {
        InstanceKind::Function
    } else if template.method {
        InstanceKind::Method
    } else if template.interface {
        InstanceKind::Interface
    } else {
        InstanceKind::Class
    }
}

/// A copied body must not name a generic function that the copy plan will remove. The checker
/// records each nested call by declaration and call site; the function copies carry the matching
/// rewrites by caller instance. Check the two sides before the plan can publish any copies.
/// Deferred templates that have no copy need no rewrite.
fn verify_nested_function_edges(
    plan: &check::Plan,
    functions: &[FunctionCopy],
    templates: &[TemplateCopy],
) -> Result<()> {
    let mut required: HashMap<SourceOffset, Vec<&check::NestedCall>> = HashMap::default();
    for call in &plan.nested_calls {
        required.entry(call.outer).or_default().push(call);
    }
    let mut rewrites: HashMap<(u32, SourceOffset), SourceOffset> = HashMap::default();
    for callee in functions {
        for &site in &callee.within {
            typeudon_hir::ensure_supported!(
                rewrites.insert(site, callee.declaration).is_none(),
                "a generic nested call has more than one copy rewrite"
            );
        }
    }
    for (declaration, instance) in functions
        .iter()
        .map(|copy| (copy.declaration, copy.instance))
        .chain(
            templates
                .iter()
                .map(|copy| (copy.declaration, copy.instance)),
        )
    {
        if let Some(calls) = required.get(&declaration) {
            for call in calls {
                typeudon_hir::ensure_supported!(
                    rewrites.remove(&(instance, call.call)) == Some(call.callee),
                    "a nested generic call has no matching function copy rewrite"
                );
            }
        }
    }
    typeudon_hir::ensure_supported!(
        rewrites.is_empty(),
        "a nested generic call rewrite has no matching caller copy"
    );
    Ok(())
}

/// Builds every lowerable copy of the generic declarations of `source` and the instantiation
/// environment the checker registration uses for class and interface types.
pub fn program(source: &str) -> Result<ProgramCopies> {
    let mut plan = check::plan(source)?;
    super::validate_template_functions(source, &mut plan)?;
    let Expansion {
        plan,
        resolved,
        resolved_methods,
    } = expand_template_uses(source, plan)?;
    refuse_template_cycles(&plan)?;
    let found = function_instances_in_plan(source, &plan)?;
    let mut template_indices: Vec<usize> = (0..plan.instances.len())
        .filter(|&index| {
            let template = &plan.templates[&plan.instances[index].template];
            !template.function
        })
        .collect();
    // The function copies already account for the function instances in the plan. Only
    // the remaining template copies need additional virtual instance IDs.
    typeudon_hir::ensure_supported!(
        source.len() < MAX_INSTANCE_TEXT
            && found
                .len()
                .checked_add(template_indices.len())
                .is_some_and(|count| count <= MAX_INSTANCES as usize),
        "generic instances need an offset range the text is too long or too many for"
    );
    let mut plan_number: HashMap<usize, u32> = HashMap::default();
    for (found, number) in found.iter().zip(1u32..) {
        plan_number.insert(found.id, number);
    }
    let function_count = found.len() as u32;
    let mut functions = Vec::with_capacity(found.len());
    let mut requests: Vec<InstanceRequest> = Vec::new();
    let mut shared = InstanceSource::new(source, &plan);
    for (found, instance) in found.iter().cloned().zip(1u32..) {
        let outer = if found.id < plan.instances.len() {
            OuterKey::from_plan(source, &plan, found.id)
        } else {
            OuterKey::from_text(found.declaration, &found.arguments)
        };
        let mut template_rewrites = Vec::new();
        let mut seen_specialized = HashSet::default();
        for use_ in resolved.iter().filter(|use_| use_.outer == outer) {
            let specialized = plan.instances[use_.inner_instance].name.clone();
            if seen_specialized.insert((
                use_.template,
                specialized.clone(),
                format!("{:?}", use_.reference),
            )) {
                template_rewrites.push(TemplateRewrite {
                    reference: use_.reference.clone(),
                    specialized,
                });
            }
        }
        let method_rewrites: Vec<MethodUse> = resolved_methods
            .iter()
            .filter(|call| call.outer == outer)
            .map(|call| MethodUse {
                offset: call.member,
                specialized: plan.instances[call.inner_instance].name.clone(),
            })
            .collect();
        let copy_bindings = shared.bind(&found.arguments)?;
        let declarations = plan
            .templates
            .get(&found.declaration)
            .map(|template| template.declarations.clone())
            .unwrap_or_else(|| vec![found.declaration]);
        functions.push(FunctionCopy {
            declaration: found.declaration,
            declarations,
            instance,
            name: found.name.clone(),
            arguments: found.arguments.clone(),
            calls: found.calls.clone(),
            within: found
                .within
                .iter()
                .map(|(outer, call)| plan_number.get(outer).map(|number| (*number, *call)))
                .collect::<Option<_>>()
                .context("a call inside a generic function has no copy of the caller")?,
            template_rewrites,
            method_rewrites,
            bindings: copy_bindings.clone(),
        });
        requests.push(InstanceRequest {
            declaration: found.declaration,
            kind: InstanceKind::Function,
            bindings: copy_bindings,
        });
    }
    template_indices.sort_by_key(|&index| {
        (
            plan.instances[index].template.0,
            plan.instances[index].name.clone(),
        )
    });
    let mut nested_arguments = HashMap::default();
    let mut templates = Vec::with_capacity(template_indices.len());
    for (offset, &plan_index) in template_indices.iter().enumerate() {
        let instance = function_count + offset as u32 + 1;
        plan_number.insert(plan_index, instance);
        let specialization = &plan.instances[plan_index];
        let kind = template_kind(&plan, specialization.template);
        let arguments: Vec<String> = specialization
            .arguments
            .iter()
            .map(|argument| argument_text(source, argument))
            .collect();
        let outer = OuterKey::from_plan(source, &plan, plan_index);
        let mut template_rewrites = Vec::new();
        let mut seen = HashSet::default();
        for use_ in resolved.iter().filter(|use_| use_.outer == outer) {
            let specialized = plan.instances[use_.inner_instance].name.clone();
            if seen.insert((
                use_.template,
                specialized.clone(),
                format!("{:?}", use_.reference),
            )) {
                template_rewrites.push(TemplateRewrite {
                    reference: use_.reference.clone(),
                    specialized,
                });
            }
        }
        let method_rewrites: Vec<MethodUse> = resolved_methods
            .iter()
            .filter(|call| call.outer == outer)
            .map(|call| MethodUse {
                offset: call.member,
                specialized: plan.instances[call.inner_instance].name.clone(),
            })
            .collect();
        let copy_bindings = shared.bind(&arguments)?;
        for (position, argument) in specialization.arguments.iter().enumerate() {
            if let Argument::Nested(_, site) = argument {
                let Some(&inner) = plan.uses.get(site) else {
                    typeudon_hir::bail_unsupported!(
                        "a nested type argument requires a concrete specialization"
                    );
                };
                nested_arguments.insert((instance, position), plan.instances[inner].name.clone());
            }
        }
        templates.push(TemplateCopy {
            declaration: specialization.template,
            kind,
            instance,
            name: specialization.name.clone(),
            arguments,
            template_rewrites,
            method_rewrites,
            bindings: copy_bindings.clone(),
        });
        requests.push(InstanceRequest {
            declaration: specialization.template,
            kind,
            bindings: copy_bindings,
        });
    }
    verify_nested_function_edges(&plan, &functions, &templates)?;
    let numbers: Vec<u32> = (1..=requests.len() as u32).collect();
    let mut outer_numbers: HashMap<OuterKey, u32> = HashMap::default();
    for index in 0..plan.instances.len() {
        if let Some(&number) = plan_number.get(&index) {
            outer_numbers.insert(OuterKey::from_plan(source, &plan, index), number);
        }
    }
    for (index, found) in found.iter().enumerate() {
        if found.id >= plan.instances.len() {
            outer_numbers.insert(
                OuterKey::from_text(found.declaration, &found.arguments),
                index as u32 + 1,
            );
        }
    }
    let (mut environment, direct_uses, method_uses) = instance_environment(
        source,
        &plan,
        &resolved,
        &resolved_methods,
        &plan_number,
        &outer_numbers,
    );
    let correlated_uses = plan
        .correlated_uses
        .iter()
        .filter_map(|(&member, call)| {
            let named = call.try_map(|&instance| Some(plan.instances[instance].name.clone()))?;
            Some((member, named))
        })
        .collect();
    let substitutions = plan
        .templates
        .into_iter()
        .filter(|(_, template)| !template.function && !template.method)
        .map(|(declaration, template)| (declaration, template.substitutions))
        .collect();
    environment.function_inputs.extend(
        functions
            .iter()
            .filter(|copy| copy.within.is_empty() && !copy.calls.is_empty())
            .map(|copy| (copy.instance, copy.calls.clone())),
    );
    Ok(ProgramCopies {
        substitutions,
        nested_arguments,
        correlated_uses,
        functions,
        templates,
        requests,
        source: shared.text.into(),
        argument_aliases: shared.argument_aliases,
        numbers,
        environment,
        direct_uses,
        method_uses,
    })
}

fn instance_environment(
    source: &str,
    plan: &check::Plan,
    resolved: &[ResolvedUse],
    resolved_methods: &[ResolvedMethodCall],
    plan_number: &HashMap<usize, u32>,
    outer_numbers: &HashMap<OuterKey, u32>,
) -> (InstanceEnvironment, Vec<DirectUse>, Vec<MethodUse>) {
    // The environment learns every concrete class/interface type a registration checker can
    // encounter, with use sites that materialize the type in that checker.
    let mut items = Vec::new();
    for (plan_index, instance) in plan.instances.iter().enumerate() {
        let kind = template_kind(plan, instance.template);
        if !matches!(kind, InstanceKind::Class | InstanceKind::Interface) {
            continue;
        }
        let Some(&number) = plan_number.get(&plan_index) else {
            continue;
        };
        let mut uses = Vec::new();
        for (offset, &used) in &plan.uses {
            if used == plan_index {
                let kind = plan
                    .use_kinds
                    .get(offset)
                    .copied()
                    .unwrap_or(InstanceUseKind::TypeReference);
                uses.push(InstanceUse {
                    offset: *offset,
                    kind,
                    enclosing: None,
                });
            }
        }
        for use_ in resolved {
            if use_.inner_instance != plan_index {
                continue;
            }
            let enclosing = outer_numbers.get(&use_.outer).copied();
            uses.push(InstanceUse {
                offset: use_.use_offset,
                kind: use_.use_kind,
                enclosing,
            });
        }
        items.push(TemplateInstance {
            declaration: instance.template,
            kind,
            instance: number,
            uses,
            arguments: instance
                .arguments
                .iter()
                .map(|argument| argument_key(source, argument))
                .collect(),
        });
    }
    let mut method_uses = HashMap::default();
    for (offset, &used) in &plan.method_uses {
        if let Some(&number) = plan_number.get(&used) {
            method_uses.insert(*offset, number);
        }
    }
    let mut nested_method_uses = HashMap::default();
    for call in resolved_methods {
        if let (Some(&outer), Some(&inner)) = (
            outer_numbers.get(&call.outer),
            plan_number.get(&call.inner_instance),
        ) {
            nested_method_uses.insert((outer, call.member), inner);
        }
    }
    let correlated_uses = plan
        .correlated_uses
        .iter()
        .filter_map(|(&member, call)| {
            let numbered = call.try_map(|instance| plan_number.get(instance).copied())?;
            Some((member, numbered))
        })
        .collect();
    let environment = InstanceEnvironment {
        function_inputs: HashMap::default(),
        items,
        correlated_uses,
        method_uses,
        method_declarations: HashMap::default(),
        nested_method_uses,
    };
    let mut direct_uses = Vec::new();
    for (offset, &plan_index) in &plan.uses {
        let template = &plan.instances[plan_index].template;
        let kind = template_kind(plan, *template);
        if matches!(kind, InstanceKind::Class | InstanceKind::Interface) {
            direct_uses.push(DirectUse {
                offset: *offset,
                kind: plan
                    .use_kinds
                    .get(offset)
                    .copied()
                    .unwrap_or(InstanceUseKind::TypeReference),
                specialized: plan.instances[plan_index].name.clone(),
            });
        }
    }
    let mut method_uses = Vec::new();
    for (offset, &plan_index) in &plan.method_uses {
        method_uses.push(MethodUse {
            offset: *offset,
            specialized: plan.instances[plan_index].name.clone(),
        });
    }
    (environment, direct_uses, method_uses)
}

/// The program's text with a unique type alias appended for each concrete type argument, which
/// the instance checkers bind the type parameters to.
///
/// Why one text for all instances and not one each: a text is parsed, bound and diagnosed as a
/// whole, so a text per instance costs the whole program once per instance.
struct InstanceSource {
    text: String,
    occupied: HashSet<String>,
    serial: usize,
    /// The offset of the alias name, by the argument it stands for.
    aliases: HashMap<String, u32>,
    argument_aliases: HashMap<u32, Span>,
}

impl InstanceSource {
    fn new(source: &str, plan: &check::Plan) -> Self {
        Self {
            text: source.to_owned(),
            occupied: plan.occupied.clone(),
            serial: 0,
            aliases: HashMap::default(),
            argument_aliases: HashMap::default(),
        }
    }

    /// The alias-name offsets of `arguments`, appending an alias for each new one.
    fn bind(&mut self, arguments: &[String]) -> Result<Vec<u32>> {
        let mut bindings = Vec::with_capacity(arguments.len());
        for argument in arguments {
            if let Some(&known) = self.aliases.get(argument) {
                bindings.push(known);
                continue;
            }
            let name = loop {
                let candidate = format!("__tu_arg_{}", self.serial);
                self.serial += 1;
                if self.occupied.insert(candidate.clone()) {
                    break candidate;
                }
            };
            let start = self.text.len() as u32;
            let name_start = start + "\ntype ".len() as u32;
            self.text
                .push_str(&format!("\ntype {name} = {argument};\n"));
            self.argument_aliases
                .insert(name_start, Span::new(start, self.text.len() as u32));
            self.aliases.insert(argument.clone(), name_start);
            bindings.push(name_start);
        }
        typeudon_hir::ensure_supported!(
            self.text.len() < MAX_INSTANCE_TEXT,
            "a generic template instance source is too long for the offset range"
        );
        Ok(bindings)
    }
}

/// Rewrites generic class/interface template references in a cloned function to the concrete
/// specialization names that replace them for the instance.
struct TemplateRewriter<'r, 'a> {
    allocator: &'a Allocator,
    rewrites: &'r [TemplateRewrite],
}

impl<'a> VisitMut<'a> for TemplateRewriter<'_, 'a> {
    fn visit_ts_type_reference(&mut self, node: &mut TSTypeReference<'a>) {
        let span = node.type_name.span();
        if let Some(rewrite) = self.rewrites.iter().find(|rewrite| {
            matches!(
                &rewrite.reference,
                check::TemplateReference::Type { name, .. }
                    if name.0 == span.start && name.1 == span.end
            )
        }) && let TSTypeName::IdentifierReference(identifier) = &mut node.type_name
        {
            identifier.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
            return;
        }
        oxc_ast_visit::walk_mut::walk_ts_type_reference(self, node);
    }

    fn visit_new_expression(&mut self, node: &mut NewExpression<'a>) {
        if let Expression::Identifier(identifier) = &mut node.callee
            && let Some(rewrite) = self.rewrites.iter().find(|rewrite| {
                matches!(
                    &rewrite.reference,
                    check::TemplateReference::New { name, .. }
                        if name.0 == identifier.span.start && name.1 == identifier.span.end
                )
            })
        {
            identifier.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_new_expression(self, node);
    }

    fn visit_class_heritage(&mut self, node: &mut ClassHeritage<'a>) {
        if let Expression::Identifier(identifier) = &mut node.expression
            && let Some(rewrite) = self.rewrites.iter().find(|rewrite| {
                matches!(&rewrite.reference, check::TemplateReference::Heritage { name }
                    if *name == (identifier.span.start, identifier.span.end))
            })
        {
            identifier.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_class_heritage(self, node);
    }

    fn visit_ts_class_implements(&mut self, node: &mut TSClassImplements<'a>) {
        if let TSTypeName::IdentifierReference(identifier) = &mut node.expression
            && let Some(rewrite) = self.rewrites.iter().find(|rewrite| {
                matches!(
                    &rewrite.reference,
                    check::TemplateReference::Heritage { name, .. } | check::TemplateReference::Type { name, .. }
                        if name.0 == identifier.span.start && name.1 == identifier.span.end
                )
            })
        {
            identifier.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_ts_class_implements(self, node);
    }

    fn visit_ts_interface_heritage(&mut self, node: &mut TSInterfaceHeritage<'a>) {
        if let TSTypeName::IdentifierReference(identifier) = &mut node.type_name
            && let Some(rewrite) = self.rewrites.iter().find(|rewrite| {
                matches!(
                    &rewrite.reference,
                    check::TemplateReference::Heritage { name, .. }
                        if name.0 == identifier.span.start && name.1 == identifier.span.end
                )
            })
        {
            identifier.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_ts_interface_heritage(self, node);
    }
}

/// Moves every span of what it visits into the range of offsets of `instance`.
struct Shift {
    instance: u32,
}

impl<'a> VisitMut<'a> for Shift {
    fn visit_span(&mut self, span: &mut Span) {
        span.start = shift_offset(span.start, self.instance);
        span.end = shift_offset(span.end, self.instance);
    }
}

/// Moves every span of what it visits to `Span`.
struct Respan<'s> {
    parameter: Span,
    instance: u32,
    offset: u32,
    literals: &'s mut ArgumentLiterals,
}

impl VisitMut<'_> for Respan<'_> {
    fn visit_string_literal(&mut self, literal: &mut StringLiteral<'_>) {
        let spelling = Span::new(
            self.offset + literal.span.start,
            self.offset + literal.span.end,
        );
        self.literals.record(
            self.instance,
            self.parameter,
            spelling,
            literal.value.as_bytes(),
        );
        literal.span = self.parameter;
    }

    fn visit_span(&mut self, span: &mut Span) {
        *span = self.parameter;
    }
}

/// Writes the argument of the instance where the function's body names one of its type
/// parameters. Why here and not through the checker: the lowering reads the type a declaration
/// writes, and the copy has no type parameter to resolve it by.
enum Parameters<'c> {
    Template(&'c TemplateCopy),
    Callable(&'c [(String, u32)]),
}

struct Arguments<'c, 'a> {
    instance: u32,
    copies: &'c ProgramCopies,
    literals: &'c mut ArgumentLiterals,
    builder: AstBuilder<'a>,
    parameters: Parameters<'c>,
    allocator: &'a Allocator,
}

impl<'a> VisitMut<'a> for Arguments<'_, 'a> {
    fn visit_ts_type(&mut self, ty: &mut TSType<'a>) {
        if let TSType::TSTypeReference(reference) = ty
            && reference.type_arguments.is_none()
            && let TSTypeName::IdentifierReference(name) = &reference.type_name
        {
            let (position, argument) = match self.parameters {
                Parameters::Template(copy) => {
                    // A local type parameter with the same name belongs to its own declaration.
                    let Some(&position) = self.copies.substitutions[&copy.declaration]
                        .get(&SourceOffset(reference.span.start))
                    else {
                        return;
                    };
                    (position, &copy.bindings[position])
                }
                Parameters::Callable(parameters) => {
                    let Some((position, (_, argument))) = parameters
                        .iter()
                        .enumerate()
                        .find(|(_, (parameter, _))| name.name == parameter.as_str())
                    else {
                        return;
                    };
                    (position, argument)
                }
            };
            if let Some(specialized) = self.copies.nested_arguments.get(&(self.instance, position))
                && let TSTypeName::IdentifierReference(identifier) = &mut reference.type_name
            {
                identifier.name = self.allocator.alloc_str(specialized).into();
                return;
            }
            let span = reference.span;
            let declaration = self.copies.argument_aliases[argument];
            let wrapped = self
                .allocator
                .alloc_str(declaration.source_text(&self.copies.source));
            let mut parsed = Parser::new(self.allocator, wrapped, SourceType::ts()).parse();
            let Some(Statement::TSTypeAliasDeclaration(mut alias)) = parsed.program.body.pop()
            else {
                unreachable!("an argument was parsed as a type when it was admitted");
            };
            let mut written = std::mem::replace(
                &mut alias.type_annotation,
                TSType::new_ts_any_keyword(span, &self.builder),
            );
            // Every node of the type stands where the parameter was written.
            // Only the alias in the instance checker contains the literal's spelling.
            Respan {
                parameter: span,
                instance: self.instance,
                offset: declaration.start,
                literals: self.literals,
            }
            .visit_ts_type(&mut written);
            *ty = written;
            return;
        }
        oxc_ast_visit::walk_mut::walk_ts_type(self, ty);
    }
}

/// Names the callee of each call in `calls` by the copy that answers it.
struct Retarget<'c, 'a> {
    allocator: &'a Allocator,
    calls: &'c HashMap<u32, &'c str>,
}

impl<'a> VisitMut<'a> for Retarget<'_, 'a> {
    fn visit_call_expression(&mut self, call: &mut CallExpression<'a>) {
        if let Expression::Identifier(callee) = &mut call.callee
            && let Some(name) = self.calls.get(&call.span.start)
        {
            callee.name = self.allocator.alloc_str(name).into();
            // The copy has no type parameter to give an argument to.
            call.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_call_expression(self, call);
    }
}

/// Original declarations of the copies that were actually relocated in this AST.
#[derive(Clone, Default)]
pub struct CopyOrigins(Vec<(u32, Span)>);

impl CopyOrigins {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn shift(&mut self, instance: u32, span: Span) -> Shift {
        self.0.push((instance, span));
        Shift { instance }
    }

    /// The actual text range of an authored span, including an authenticated relocated copy.
    /// Keep the virtual span for checked sites; only consumers of the original text use this.
    pub fn authored_span(&self, source: &str, span: Span) -> Option<Span> {
        let origin = typeudon_hir::Origin {
            start: span.start,
            end: span.end,
        };
        let authored = self
            .original(origin)
            .map_or(span, |origin| Span::new(origin.start, origin.end));
        source.get(authored.start as usize..authored.end as usize)?;
        Some(authored)
    }

    pub fn original(&self, origin: typeudon_hir::Origin) -> Option<typeudon_hir::Origin> {
        let (instance, authored) = InstancePosition::decode_span(origin.start, origin.end)?;
        // Why not strip the instance bits alone: a failure can name ordinary or generated nodes,
        // not just a copy, and only the relocating pass knows what text the instance owns.
        (instance != 0
            && !authored.is_empty()
            && self
                .0
                .iter()
                .any(|&(copy, span)| copy == instance && span.contains_inclusive(authored)))
        .then_some(typeudon_hir::Origin {
            start: authored.start,
            end: authored.end,
        })
    }
}

impl ProgramCopies {
    /// The concrete class still denotes the exact relocated template
    /// declaration issued by this specialization, not just its printed name.
    pub fn retained_class_copy(
        &self,
        origins: &CopyOrigins,
        class: &Class<'_>,
    ) -> Option<&TemplateCopy> {
        let id = class.id.as_ref()?;
        if class.type_parameters.is_some() {
            return None;
        }
        let (instance, authored) = InstancePosition::decode_span(id.span.start, id.span.end)?;
        if instance == 0 || authored.is_empty() {
            return None;
        }
        let original = origins.original(typeudon_hir::Origin {
            start: id.span.start,
            end: id.span.end,
        })?;
        let body = origins.original(typeudon_hir::Origin {
            start: class.span.start,
            end: class.span.end,
        })?;
        if original.start != authored.start
            || original.end != authored.end
            || body.start > original.start
            || body.end < original.end
        {
            return None;
        }
        let mut matches = self.templates.iter().filter(|copy| {
            matches!(copy.kind, InstanceKind::Class)
                && copy.instance == instance
                && copy.declaration.0 == original.start
                && copy.name == id.name.as_str()
        });
        let copy = matches.next()?;
        matches.next().is_none().then_some(copy)
    }
}

/// Relocate before semantic analysis so even the first check can distinguish
/// two substitutions for the same parameter. The semantic pass restores symbol spans.
pub fn shift_copies(program: &mut Program<'_>, copies: &ProgramCopies) -> CopyOrigins {
    let mut origins = CopyOrigins::default();
    for statement in &mut program.body {
        if let Some(class) = top_level::declared_class_mut(statement) {
            if let Some(id) = &class.id
                && let Some(copy) = copies
                    .templates
                    .iter()
                    .find(|copy| copy.name == id.name.as_str())
            {
                origins.shift(copy.instance, class.span).visit_class(class);
                continue;
            }
            for element in &mut class.body.body {
                if let ClassElement::MethodDefinition(method) = element
                    && let PropertyKey::StaticIdentifier(name) = &method.key
                    && let Some(copy) = copies
                        .templates
                        .iter()
                        .find(|copy| copy.name == name.name.as_str())
                {
                    origins
                        .shift(copy.instance, method.span)
                        .visit_method_definition(method);
                }
            }
            continue;
        }
        if let Statement::TSInterfaceDeclaration(interface) = statement
            && let Some(copy) = copies
                .templates
                .iter()
                .find(|copy| copy.name == interface.id.name.as_str())
        {
            origins
                .shift(copy.instance, interface.span)
                .visit_ts_interface_declaration(interface);
        }
    }
    for statement in &mut program.body {
        let Some(function) = top_level::declared_function_mut(statement) else {
            continue;
        };
        let Some(name) = function.id.as_ref().map(|id| id.name.as_str()) else {
            continue;
        };
        if let Some(copy) = copies.functions.iter().find(|copy| copy.name == name) {
            origins
                .shift(copy.instance, function.span)
                .visit_function(function, oxc_semantic::ScopeFlags::Function);
        }
    }
    origins
}

fn template_declaration<'a, 'b>(
    statement: &'b mut Statement<'a>,
) -> Option<TemplateDeclaration<'b, 'a>> {
    match statement {
        Statement::ClassDeclaration(class) => Some(TemplateDeclaration::Class(class)),
        Statement::TSInterfaceDeclaration(interface) => {
            Some(TemplateDeclaration::Interface(interface))
        }
        Statement::ExportDeclaration(export) => match &mut export.declaration {
            Declaration::ClassDeclaration(class) => Some(TemplateDeclaration::Class(class)),
            Declaration::TSInterfaceDeclaration(interface) => {
                Some(TemplateDeclaration::Interface(interface))
            }
            _ => None,
        },
        _ => None,
    }
}

enum TemplateDeclaration<'b, 'a> {
    Class(&'b mut Class<'a>),
    Interface(&'b mut TSInterfaceDeclaration<'a>),
}

impl<'a> TemplateDeclaration<'_, 'a> {
    fn name_span(&self) -> Option<Span> {
        match self {
            Self::Class(class) => class.id.as_ref().map(|id| id.span),
            Self::Interface(interface) => Some(interface.id.span),
        }
    }
    fn has_type_parameters(&self) -> bool {
        match self {
            Self::Class(class) => class.type_parameters.is_some(),
            Self::Interface(interface) => interface.type_parameters.is_some(),
        }
    }
    fn remove_type_parameters(&mut self) {
        match self {
            Self::Class(class) => class.type_parameters = None,
            Self::Interface(interface) => interface.type_parameters = None,
        }
    }
    fn rename(&mut self, allocator: &'a Allocator, name: &str) {
        match self {
            Self::Class(class) => {
                if let Some(id) = &mut class.id {
                    id.name = allocator.alloc_str(name).into();
                }
            }
            Self::Interface(interface) => {
                interface.id.name = allocator.alloc_str(name).into();
            }
        }
    }
    fn visit_arguments(&mut self, mut visitor: Arguments<'_, 'a>) {
        match self {
            Self::Class(class) => visitor.visit_class(class),
            Self::Interface(interface) => visitor.visit_ts_interface_declaration(interface),
        }
    }
    fn visit_rewrites(&mut self, allocator: &'a Allocator, rewrites: &[TemplateRewrite]) {
        let mut visitor = TemplateRewriter {
            allocator,
            rewrites,
        };
        match self {
            Self::Class(class) => visitor.visit_class(class),
            Self::Interface(interface) => visitor.visit_ts_interface_declaration(interface),
        }
    }
    fn visit_method_rewrites(&mut self, allocator: &'a Allocator, rewrites: &[MethodUse]) {
        let mut visitor = MethodRewriter {
            allocator,
            rewrites,
        };
        match self {
            Self::Class(class) => visitor.visit_class(class),
            Self::Interface(interface) => visitor.visit_ts_interface_declaration(interface),
        }
    }
}

struct MethodRewriter<'r, 'a> {
    allocator: &'a Allocator,
    rewrites: &'r [MethodUse],
}

impl<'a> VisitMut<'a> for MethodRewriter<'_, 'a> {
    fn visit_call_expression(&mut self, node: &mut CallExpression<'a>) {
        if let Expression::StaticMemberExpression(member) = &mut node.callee
            && let Some(rewrite) = self
                .rewrites
                .iter()
                .find(|rewrite| rewrite.offset.0 == member.property.span.start)
        {
            member.property.name = self.allocator.alloc_str(&rewrite.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_call_expression(self, node);
    }
}

struct DirectRewriter<'r, 'a> {
    allocator: &'a Allocator,
    uses: &'r [DirectUse],
    methods: &'r [MethodUse],
}

impl<'a> VisitMut<'a> for DirectRewriter<'_, 'a> {
    fn visit_ts_type_reference(&mut self, node: &mut TSTypeReference<'a>) {
        if let Some(use_) = self.uses.iter().find(|use_| {
            use_.kind == InstanceUseKind::TypeReference && use_.offset.0 == node.span.start
        }) && let TSTypeName::IdentifierReference(identifier) = &mut node.type_name
        {
            identifier.name = self.allocator.alloc_str(&use_.specialized).into();
            node.type_arguments = None;
            return;
        }
        oxc_ast_visit::walk_mut::walk_ts_type_reference(self, node);
    }

    fn visit_new_expression(&mut self, node: &mut NewExpression<'a>) {
        if let Some(use_) = self.uses.iter().find(|use_| {
            use_.kind == InstanceUseKind::NewExpression && use_.offset.0 == node.span.start
        }) && let Expression::Identifier(identifier) = &mut node.callee
        {
            identifier.name = self.allocator.alloc_str(&use_.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_new_expression(self, node);
    }

    fn visit_ts_class_implements(&mut self, node: &mut TSClassImplements<'a>) {
        let start = match &node.expression {
            TSTypeName::IdentifierReference(identifier) => identifier.span.start,
            _ => node.span.start,
        };
        if let TSTypeName::IdentifierReference(identifier) = &mut node.expression
            && let Some(use_) = self.uses.iter().find(|use_| {
                matches!(
                    use_.kind,
                    InstanceUseKind::Heritage | InstanceUseKind::TypeReference
                ) && (use_.offset.0 == node.span.start || use_.offset.0 == start)
            })
        {
            identifier.name = self.allocator.alloc_str(&use_.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_ts_class_implements(self, node);
    }

    fn visit_ts_interface_heritage(&mut self, node: &mut TSInterfaceHeritage<'a>) {
        let start = match &node.type_name {
            TSTypeName::IdentifierReference(identifier) => identifier.span.start,
            _ => node.span.start,
        };
        if let TSTypeName::IdentifierReference(identifier) = &mut node.type_name
            && let Some(use_) = self.uses.iter().find(|use_| {
                matches!(
                    use_.kind,
                    InstanceUseKind::Heritage | InstanceUseKind::TypeReference
                ) && (use_.offset.0 == node.span.start || use_.offset.0 == start)
            })
        {
            identifier.name = self.allocator.alloc_str(&use_.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_ts_interface_heritage(self, node);
    }

    fn visit_call_expression(&mut self, node: &mut CallExpression<'a>) {
        if let Expression::StaticMemberExpression(member) = &mut node.callee
            && let Some(use_) = self
                .methods
                .iter()
                .find(|use_| use_.offset.0 == member.property.span.start)
        {
            member.property.name = self.allocator.alloc_str(&use_.specialized).into();
            node.type_arguments = None;
        }
        oxc_ast_visit::walk_mut::walk_call_expression(self, node);
    }
}

/// Replaces each generic template declaration of `program` by one declaration per instance, with
/// the name its copy has and the types its instance writes, and names the copy at each use.
pub fn instantiate<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    copies: &ProgramCopies,
) -> Result<ArgumentLiterals> {
    let mut literals = ArgumentLiterals::new(copies.source.clone(), program.source_text.len());
    instantiate_functions(allocator, program, copies, &mut literals)?;
    // Class and interface templates are replaced by their concrete copies.
    let builder = AstBuilder::new(allocator);
    let statements = std::mem::replace(&mut program.body, oxc_allocator::Vec::new_in(&builder));
    let mut body = oxc_allocator::Vec::with_capacity_in(statements.len(), &builder);
    for mut statement in statements {
        let Some(declaration) = template_declaration(&mut statement) else {
            body.push(statement);
            continue;
        };
        if !declaration.has_type_parameters() {
            body.push(statement);
            continue;
        }
        let Some(name_span) = declaration.name_span() else {
            body.push(statement);
            continue;
        };
        let instances: Vec<&TemplateCopy> = copies
            .templates
            .iter()
            .filter(|copy| {
                matches!(copy.kind, InstanceKind::Class | InstanceKind::Interface)
                    && copy.declaration.0 == name_span.start
            })
            .collect();
        if instances.is_empty() {
            let is_interface = matches!(declaration, TemplateDeclaration::Interface(_));
            if is_interface {
                body.push(statement);
                continue;
            }
            typeudon_hir::ensure_supported!(
                false,
                "generic class requires a concrete instantiation"
            );
            unreachable!();
        }
        for copy in instances {
            let mut written = statement.clone_in(allocator);
            let mut declaration = template_declaration(&mut written).unwrap();
            declaration.remove_type_parameters();
            declaration.rename(allocator, &copy.name);
            declaration.visit_arguments(Arguments {
                instance: copy.instance,
                copies,
                literals: &mut literals,
                builder: AstBuilder::new(allocator),
                parameters: Parameters::Template(copy),
                allocator,
            });
            declaration.visit_rewrites(allocator, &copy.template_rewrites);
            declaration.visit_method_rewrites(allocator, &copy.method_rewrites);
            body.push(written);
        }
    }
    program.body = body;
    // Generic methods of ordinary classes become sibling methods named by their copy.
    for statement in &mut program.body {
        let Some(class) = top_level::declared_class_mut(statement) else {
            continue;
        };
        let elements =
            std::mem::replace(&mut class.body.body, oxc_allocator::Vec::new_in(&builder));
        let mut rewritten = oxc_allocator::Vec::with_capacity_in(elements.len(), &builder);
        for mut element in elements {
            let ClassElement::MethodDefinition(method) = &mut element else {
                rewritten.push(element);
                continue;
            };
            if method.value.type_parameters.is_none() {
                rewritten.push(element);
                continue;
            }
            let Some(name_span) = (match &method.key {
                PropertyKey::StaticIdentifier(name) => Some(name.span),
                _ => None,
            }) else {
                rewritten.push(element);
                continue;
            };
            let instances: Vec<&TemplateCopy> = copies
                .templates
                .iter()
                .filter(|copy| {
                    copy.kind == InstanceKind::Method && copy.declaration.0 == name_span.start
                })
                .collect();
            if instances.is_empty() {
                // A generic method no call reaches is dropped.
                continue;
            }
            for copy in instances {
                let mut written = element.clone_in(allocator);
                let ClassElement::MethodDefinition(method) = &mut written else {
                    unreachable!("clone of a method element is a method element");
                };
                let parameters: Vec<String> = method
                    .value
                    .type_parameters
                    .as_ref()
                    .map(|parameters| {
                        parameters
                            .params
                            .iter()
                            .map(|parameter| parameter.name.name.to_string())
                            .collect()
                    })
                    .unwrap_or_default();
                let arguments: Vec<(String, u32)> = parameters
                    .into_iter()
                    .zip(copy.bindings.iter().copied())
                    .collect();
                if let PropertyKey::StaticIdentifier(name) = &mut method.key {
                    name.name = allocator.alloc_str(&copy.name).into();
                }
                method.value.type_parameters = None;
                Arguments {
                    instance: copy.instance,
                    copies,
                    literals: &mut literals,
                    builder: AstBuilder::new(allocator),
                    parameters: Parameters::Callable(&arguments),
                    allocator,
                }
                .visit_function(&mut method.value, oxc_semantic::ScopeFlags::Function);
                TemplateRewriter {
                    allocator,
                    rewrites: &copy.template_rewrites,
                }
                .visit_function(&mut method.value, oxc_semantic::ScopeFlags::Function);
                MethodRewriter {
                    allocator,
                    rewrites: &copy.method_rewrites,
                }
                .visit_function(&mut method.value, oxc_semantic::ScopeFlags::Function);
                rewritten.push(written);
            }
        }
        class.body.body = rewritten;
    }
    DirectRewriter {
        allocator,
        uses: &copies.direct_uses,
        methods: &copies.method_uses,
    }
    .visit_program(program);
    Ok(literals)
}

/// Replaces each generic function declaration of `program` by one declaration per instance of it,
/// with the name its copy has and the types its instance writes, and names the copy at each call.
pub fn instantiate_functions<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    program_copies: &ProgramCopies,
    literals: &mut ArgumentLiterals,
) -> Result<()> {
    let copies = &program_copies.functions;
    let mut by_declaration: HashMap<u32, Vec<&FunctionCopy>> = HashMap::default();
    let mut overloads: HashSet<u32> = HashSet::default();
    for copy in copies {
        by_declaration
            .entry(copy.declaration.0)
            .or_default()
            .push(copy);
        for declaration in &copy.declarations {
            if declaration.0 != copy.declaration.0 {
                overloads.insert(declaration.0);
            }
        }
    }
    let mut named: HashMap<u32, &str> = HashMap::default();
    let mut inside: HashMap<u32, HashMap<u32, &str>> = HashMap::default();
    for copy in copies {
        for call in &copy.calls {
            named.insert(call.0, copy.name.as_str());
        }
        for (outer, call) in &copy.within {
            inside
                .entry(*outer)
                .or_default()
                .insert(call.0, copy.name.as_str());
        }
    }
    let builder = AstBuilder::new(allocator);
    let statements = std::mem::replace(&mut program.body, oxc_allocator::Vec::new_in(&builder));
    let mut body = oxc_allocator::Vec::with_capacity_in(statements.len(), &builder);
    for statement in statements {
        let Some(function) = top_level::declared_function(&statement) else {
            body.push(statement);
            continue;
        };
        if function
            .id
            .as_ref()
            .is_some_and(|id| overloads.contains(&id.span.start))
        {
            continue;
        }
        let Some(instances) = function
            .id
            .as_ref()
            .and_then(|id| by_declaration.get(&id.span.start))
        else {
            if function.type_parameters.is_some() {
                // A generic function that only another deferred template names is not
                // retained.
                continue;
            }
            body.push(statement);
            continue;
        };
        for copy in instances {
            let mut written = statement.clone_in(allocator);
            let Some(function) = top_level::declared_function_mut(&mut written) else {
                unreachable!("a clone of a function declaration is one");
            };
            let parameters: Vec<_> = function
                .type_parameters
                .iter()
                .flat_map(|declared| &declared.params)
                .zip(copy.bindings.iter().copied())
                .map(|(parameter, argument)| (parameter.name.name.to_string(), argument))
                .collect();
            function.type_parameters = None;
            Arguments {
                instance: copy.instance,
                copies: program_copies,
                literals,
                builder: AstBuilder::new(allocator),
                parameters: Parameters::Callable(&parameters),
                allocator,
            }
            .visit_function(function, oxc_semantic::ScopeFlags::Function);
            TemplateRewriter {
                allocator,
                rewrites: &copy.template_rewrites,
            }
            .visit_function(function, oxc_semantic::ScopeFlags::Function);
            MethodRewriter {
                allocator,
                rewrites: &copy.method_rewrites,
            }
            .visit_function(function, oxc_semantic::ScopeFlags::Function);
            if let Some(calls) = inside.get(&copy.instance) {
                Retarget { allocator, calls }
                    .visit_function(function, oxc_semantic::ScopeFlags::Function);
            }
            if let Some(id) = &mut function.id {
                id.name = allocator.alloc_str(&copy.name).into();
            }
            body.push(written);
        }
    }
    program.body = body;
    Retarget {
        allocator,
        calls: &named,
    }
    .visit_program(program);
    Ok(())
}
