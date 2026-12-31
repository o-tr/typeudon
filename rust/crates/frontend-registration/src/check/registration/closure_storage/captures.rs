//! Generated capture storage consumes the same closed callable component as
//! authored storage. The initial domain is an immutable, present single
//! allocation; mutable and unresolved capture-time origins remain unproved.
use super::*;

pub(super) fn mark(
    facts: &FunctionTagFacts,
    source: &str,
    bindings: &mut HashMap<P<Node>, Binding>,
) {
    let mut reads: HashMap<u32, HashSet<SourceSpan>> = HashMap::default();
    for capture in facts
        .closure_functions
        .values()
        .flat_map(|function| &function.captures)
        .chain(
            facts
                .local_functions
                .values()
                .flat_map(|function| &function.captures),
        )
    {
        if capture.generated_callable_capture().is_none() {
            continue;
        }
        for read in &capture.reads {
            reads
                .entry(capture.declaration.offset)
                .or_default()
                .insert(SourceSpan {
                    start: read.start.offset,
                    end: read.end,
                });
        }
    }
    let required: HashSet<_> = facts
        .closure_functions
        .iter()
        .filter_map(|(site, function)| {
            (site.start.instance == 0
                && function.captures.iter().any(|capture| {
                    capture
                        .reads
                        .iter()
                        .any(|read| facts.required_callable_capture_reads.contains(read))
                }))
            .then_some(SourceSpan {
                start: site.start.offset,
                end: site.end,
            })
        })
        .collect();
    for (&declaration, binding) in bindings {
        if binding.inferred_exact
            && binding.printable.annotation.is_none()
            && (binding.printable.method.is_some() || tsrs_ast::is_var_const(declaration))
            && (binding
                .printable
                .initializer
                .is_some_and(|site| required.contains(&site))
                || binding.returned.iter().any(|statement| {
                    statement
                        .expression()
                        .and_then(|value| mixed_reads::span(value, source))
                        .is_some_and(|site| required.contains(&site))
                }))
        {
            binding.printable.inferred_holder = true;
        }
        let immutable = if binding.bound_target {
            binding.inputs.len() == 1
        } else {
            tsrs_ast::is_var_const(declaration) && binding.inputs.is_empty()
        };
        if !immutable
            || binding.field.is_some()
            || binding.printable.null
            || binding.printable.undefined
            || !(binding.inferred_exact || binding.printable.annotation.is_some())
        {
            continue;
        }
        if let Some(sites) = reads.get(&binding.printable.declaration.start) {
            binding.printable.capture_reads = sorted(sites.clone());
        }
    }
}

pub(super) fn authenticates_reads(binding: &ClosureStorageBinding) -> bool {
    binding.capture_reads.iter().all(|read| {
        binding
            .uses
            .iter()
            .any(|use_| use_.span == *read && !use_.write && !use_.type_query)
    })
}

pub(super) fn complete_component(
    component: &ClosureStorageComponent,
    origins: &HashSet<SourceSpan>,
    members: &[P<Node>],
    bindings: &HashMap<P<Node>, Binding>,
    uses: &HashMap<P<Node>, Uses>,
) -> bool {
    let selected = members.iter().any(|node| bindings[node].bound_target);
    let factory = members.iter().any(|node| uses[node].factory_origin);
    if !selected
        && !factory
        && component
            .bindings
            .iter()
            .all(|binding| binding.capture_reads.is_empty())
    {
        return true;
    }
    // Only a closed chain of immutable copies of one generated factory
    // result may authorize a captured selection. Other captured formals
    // need their own entrance proof.
    if selected != factory {
        return false;
    }
    origins.len() == 1
        && members
            .iter()
            .zip(&component.bindings)
            .all(|(node, binding)| {
                let input = if bindings[node].bound_target {
                    !binding.capture_reads.is_empty() && binding.arguments.len() == 1
                } else {
                    binding.arguments.is_empty()
                };
                input
                    && binding.constant
                    && !binding.null
                    && !binding.undefined
                    && binding.property.is_none()
                    && !binding.uses.iter().any(|use_| use_.write)
            })
}
