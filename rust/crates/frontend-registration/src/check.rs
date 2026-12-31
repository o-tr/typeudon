//! The part of this module that registration needs on top of `typeudon_frontend_check`.

// A module that has a half in both crates is the upper one here; it re-exports the lower.
#![allow(hidden_glob_reexports)]
pub use typeudon_frontend_check::check::*;
pub(crate) mod class_evaluations;
pub mod class_expressions;
mod class_keys;
mod decorators;
pub use decorators::identity_static_field;
pub use decorators::normalize_classes as normalize_class_decorators;
pub mod held_generators;
use crate::site::InstancePosition;
use crate::site::InstanceSpan;
use crate::wrappers;
mod instance_slice;
mod literal_reads;
mod operand_effects;
mod regexp_match;
mod registration;
pub use registration::deferred_element;
pub use typeudon_frontend_check::check::registration::is_record_string_key;
pub mod set_iterators;
use crate::files::GlobalPosition as _;
use crate::hir::{ArrayElementKind, NativeKind, PayloadKind, ScalarKind, ShapeId, ValueType};
use anyhow::{Context as _, Result};
use held_as::{UnionArms, union_arms};
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol, SymbolFlags};
use tsrs_checker::{
    Checker, ContextFlags, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags,
};
use tsrs_compiler::Context;
use tsrs_core::P;
use typeudon_hir::{HashMap, HashSet};

use crate::hir::{MathIntrinsic, NativeMember, StringMember, UdonConverter};

use integer_literals::*;
use types::*;

pub fn check(
    source: &str,
    behaviour_owners: &[u32],
    generated: &GeneratedNames,
) -> Result<CheckedSource> {
    let _scope = ModuleScope::enter(generated.behaviour_classes.values());
    check_with_callbacks(source, behaviour_owners, generated)
}

/// `held` is what the stages that erase a held behaviour recorded: the offsets of `behaviour_owner`.
pub fn check_with_callbacks(
    source: &str,
    held: &[u32],
    generated: &GeneratedNames,
) -> Result<CheckedSource> {
    check_with_callbacks_environment(source, held, generated, &InstanceEnvironment::default())
}

/// `check_with_callbacks` with the concrete generic class and interface instances the original
/// text uses, so their checker types map to the instantiated declarations the lowering emits.
pub fn check_with_callbacks_environment(
    source: &str,
    held: &[u32],
    generated: &GeneratedNames,
    environment: &InstanceEnvironment,
) -> Result<CheckedSource> {
    check_registering(source, held, generated, None, None, None, environment)
}

/// The facts of every instantiation that `requests` name: the declaration is registered once more
/// per request, by a checker whose type parameters of that declaration read as the types that the
/// request binds, so the narrowing in the body is that of the instance.
/// Why the project-wide tables (the records, the views) come from the whole text again and not
/// from the body alone: the body's facts refer to them. The sites of the body carry the instance
/// number, which `numbers` gives per request.
///
/// `copied` is `source` with the aliases that the requests' bindings name appended.
#[allow(clippy::too_many_arguments)]
pub fn check_instances(
    source: &str,
    held: &[u32],
    generated: &GeneratedNames,
    requests: &[InstanceRequest],
    seed: &records::RecordSeed,
    copied: &str,
    numbers: &[u32],
    environment: &InstanceEnvironment,
) -> Result<Vec<CheckedInstance>> {
    let slices = instance_slice::texts(
        copied,
        registration_extra_libs(generated),
        requests,
        &seed.decisions,
    );
    let instances = requests
        .iter()
        .zip(numbers)
        .zip(&slices)
        .map(|((request, &instance), slice)| {
            let mut body = (0, 0);
            let facts = check_registering(
                slice.as_deref().unwrap_or(copied),
                held,
                generated,
                Some(RegistrationInstance::Generic {
                    request,
                    number: instance,
                    body: &mut body,
                }),
                Some(records::RecordSeed {
                    instance,
                    sliced: slice.is_some(),
                    ..seed.clone()
                }),
                Some(source.len()),
                environment,
            )
            .context(INSTANCE_SIGNATURES_HINT)?;
            Ok(CheckedInstance {
                instance,
                body,
                facts,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    evaluate_copies(copied, generated, seed, &instances)?;
    Ok(instances)
}

/// The program that `source` is registered from.
fn registration_program(source: &str, generated: &GeneratedNames) -> std::rc::Rc<InputProgram> {
    let extra_libs = registration_extra_libs(generated);
    if may_use_object_values(source) {
        input_program_for_registration(source, extra_libs)
    } else {
        input_program_with_libs(source, extra_libs)
    }
}

/// Evaluates the module once for all of `instances`: with the project methods that the conversions
/// to text of the copies run beside those of the text. Why together: the conversion of one copy can
/// run the body of another.
fn evaluate_copies(
    source: &str,
    generated: &GeneratedNames,
    seed: &records::RecordSeed,
    instances: &[CheckedInstance],
) -> Result<()> {
    let own = |instance: &CheckedInstance| !instance.facts.object_facts.conversions.is_empty();
    if !instances.iter().any(own) {
        return Ok(());
    }
    let mut conversions = (*seed.conversions).clone();
    for instance in instances {
        conversions.extend(&instance.facts.object_facts.conversions);
    }
    let program = registration_program(source, generated);
    let Some(file) = program.get_source_file(&input_path()) else {
        return Ok(());
    };
    let mut scratch = CheckedSource {
        generated: generated.clone(),
        ..CheckedSource::default()
    };
    let iterators = prepare_held_iterators(&program, &program.context, file, source, &mut scratch)?;
    let mut checker =
        program.instance_checker(|checker| held_iterators::types(checker, &iterators));
    checker.keep_value_types = true;
    evaluate_conversions(
        &mut checker,
        file.as_node(),
        &source::nodes_without(file.as_node(), source, &seed.unreached),
        source,
        generated,
        &conversions,
    )
}

/// Checks `source` once per scope under its own instance number. A scope's checker sees the
/// declarations in `overrides` with the given types, so the narrowing of a copy is that copy's.
pub fn check_scope_instances(
    source: &str,
    held: &[u32],
    generated: &GeneratedNames,
    scopes: &[ScopeInstance],
    seed: &records::RecordSeed,
    environment: &InstanceEnvironment,
) -> Result<Vec<CheckedInstance>> {
    let instances = scopes
        .iter()
        .map(|scope| {
            let facts = check_registering(
                source,
                held,
                generated,
                Some(RegistrationInstance::Scope {
                    from: scope.from,
                    to: scope.to,
                    instance: scope.instance,
                    overrides: scope.overrides.clone(),
                }),
                Some(records::RecordSeed {
                    instance: scope.instance,
                    // Scope overrides can change non-generic parameter types too.
                    array_like: None,
                    ..seed.clone()
                }),
                None,
                environment,
            )?;
            Ok(CheckedInstance {
                instance: scope.instance,
                body: (scope.from, scope.to),
                facts,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    evaluate_copies(source, generated, seed, &instances)?;
    Ok(instances)
}

#[allow(clippy::too_many_arguments)]
fn register_source(
    source: &str,
    program: &InputProgram,
    ctx: &Context,
    generated: &GeneratedNames,
    messages: &[String],
    structural_arguments: Option<HashSet<P<Node>>>,
    instance: Option<RegistrationInstance<'_>>,
    append_start: Option<usize>,
    environment: &InstanceEnvironment,
    primary: bool,
    checked: &mut CheckedSource,
) -> Result<()> {
    let mut metadata_error = None;
    if messages.is_empty()
        && let Some(file) = program.get_source_file(&input_path())
    {
        let mut pooled;
        let mut owned;
        let mut _scope = None;
        let held = prepare_held_iterators(program, ctx, file, source, checked)?;
        let instance_request = match &instance {
            Some(RegistrationInstance::Generic { request, .. }) => Some((*request).clone()),
            _ => None,
        };
        // The types that the instance's type parameters have, in its own checker.
        let mut bound_types: Vec<P<Type>> = Vec::new();
        let checker: &mut Checker = match instance {
            Some(RegistrationInstance::Generic {
                request,
                number,
                body,
            }) => {
                let bound = instance_checker(program, file, source, request, &held)?;
                owned = bound.checker;
                bound_types = bound.types;
                let (from, to) = bound.body;
                *body = (from, to);
                _scope = Some(crate::site::InstanceScope::enter(from, to, number));
                &mut owned
            }
            Some(RegistrationInstance::Scope {
                from,
                to,
                instance,
                overrides,
            }) => {
                owned = program.instance_checker(|checker| {
                    let mut types =
                        declaration_type_overrides(checker, file.as_node(), source, &overrides);
                    types.extend(held_iterators::types(checker, &held));
                    types
                });
                _scope = Some(crate::site::InstanceScope::enter(from, to, instance));
                &mut owned
            }
            None => {
                pooled = program.get_type_checker_for_file(ctx, file);
                if held.is_empty() {
                    &mut pooled
                } else {
                    owned =
                        program.instance_checker(|checker| held_iterators::types(checker, &held));
                    &mut owned
                }
            }
        };
        // Why here: the program's diagnostics are in and this checker's bindings are installed, so
        // every check from now on only answers a question.
        checker.keep_value_types = true;
        let mut host = host_registry::HostRegistry::trusted(program);
        host.prepare_source_arrays(program, checker, generated.regexp_prefix.is_some());
        host.prepare_storage(program, checker, file.statements().nodes(), generated);
        let mut input = source::SourceInventory::collect(
            checker,
            file.as_node(),
            source,
            checked,
            &mut metadata_error,
            instance_request.as_ref(),
            structural_arguments.unwrap_or_default(),
            append_start.map(|start| {
                let bindings = instance_request
                    .as_ref()
                    .map(|request| &request.bindings[..]);
                (start, bindings.unwrap_or(&[]))
            }),
            program
                .get_source_files()
                .iter()
                .filter(|lib| program.is_source_file_default_library(lib.path()))
                .map(|lib| lib.as_node())
                .collect(),
            &host,
        );
        let _method_fields = method_fields::register(
            program,
            checker,
            file.as_node(),
            &mut input,
            checked,
            (&generated.helper_declarations, &host),
        );
        literal_keys::collect_computed_members(checker, source, &input.source_nodes, checked);
        if primary {
            checked.primitive_aliases =
                primitive_aliases::references(checker, file.as_node(), source, &input.source_nodes);
        }
        evaluate_and_collect_names(
            checker,
            file.as_node(),
            &mut input,
            generated,
            checked,
            metadata_error.is_none(),
        )?;
        registration::collect_static_this(
            checker,
            &input.class_declarations,
            &input.nodes,
            source,
            checked,
        );
        let host = host.complete(
            program,
            checker,
            &input,
            &mut metadata_error,
            generated,
            generated.regexp_prefix.is_some(),
        );
        let (elements, _element_facts_guard) = element_types::register(
            checker,
            source,
            &input,
            &host,
            checked,
            instance_request.is_some(),
            metadata_error.is_none(),
        )?;
        let _expanding_types_guard = expanding_types::install(checker, &input.source_nodes);
        record_source_behaviour_facts(checker, &input, &host, generated, primary, checked);
        // A checked implicit held invocation reaches the tag judgment as
        // an ordinary typed call. The original String argument is deliberately
        // not exempted from the ordinary any-parameter tag refusal.
        if primary
            && generated.whole_program
            && metadata_error.is_none()
            && generated.local_evaluation_initializers.is_empty()
            && generated.empty_instance_literals.is_empty()
            && let Some(request) = conversion_members::plan_held_calls(checker, &host, &input)
        {
            return Err(request.into());
        }
        let project = project_types::ProjectTypes::collect(
            program,
            file.as_node(),
            checker,
            &input,
            &host,
            checked,
            &mut metadata_error,
            environment,
            instance_request.as_ref(),
            &bound_types,
            &held,
        )?;
        (
            checked.object_facts.complete_record_key_shapes,
            checked.object_facts.complete_record_primitive_fields,
        ) = project.records.complete_record_key_facts(checker);
        let returns = return_carriers::ReturnCarriers::analyze(
            checker,
            input
                .declarations
                .iter()
                .chain(&input.function_declarations)
                .copied(),
            &project.records,
            &input.module_declarations,
            &input.source_nodes,
            host.core.udon_int,
        );
        let nodes = input.body_nodes();
        let iterator_seed;
        let strict_presence;
        {
            let mut registration = registration::Registration {
                program,
                invocation_names: Default::default(),
                held_records: value_flow::HeldObjects::default(),
                pending_array_storage: Vec::new(),
                pending_callable_arrays: Vec::new(),
                pending_record_aliases: HashMap::default(),
                closed_index_records: HashMap::default(),
                pending_retained_calls: Vec::new(),
                pending_to_json_literals: Vec::new(),
                pending_held_to_json: None,
                pending_json_dispatches: Vec::new(),
                checker: &mut *checker,
                input: &input,
                host: &host,
                project: &project,
                returns: &returns,
                checked,
                metadata_error: &mut metadata_error,
                environment,
                extended: std::cell::OnceCell::new(),
                code: std::rc::Rc::new(code_free::ProjectCode::collect(&input.source_nodes)),
                promise_flows: std::collections::HashMap::new(),
                thenables: Vec::new(),
                holders_of_thenables: Default::default(),
                thenable_plans: Default::default(),
                strict_presence: Default::default(),
                constructions: Default::default(),
                holders: held_as::Holders::default(),
                unshared_captures: std::collections::HashSet::new(),
                calls: called_body::CalledBodies::default(),
                listings: class_keys::KeyListings::default(),
                local_uses: source::LocalBindingUses::new(&input.written_nodes),
                sequence_operand_frontier: operand_types::OrderedOperandFrontier::default(),
                type_home_identities: HashMap::default(),
                caught_conversion_candidates: Default::default(),
            };
            registration.declarations()?;
            registration.register_object_assigns();
            iterator_seed =
                set_iterators::register(&mut registration, &nodes, instance_request.is_some());
            registration.register_source_flow()?;
            strict_presence = registration.strict_presence;
        }
        let mut conversions = module_evaluation::Conversions::default();
        let verdicts = collect_registration_facts(
            checker,
            source,
            &input,
            &nodes,
            &project.records,
            &strict_presence,
            checked,
        );
        if metadata_error.is_none() {
            let file = file.as_node();
            conversions = collect_conversions(checker, file, source, &input, &host, checked);
            // The conversions of a copy wait for those of the others (`evaluate_copies`).
            if primary {
                evaluate_conversions(
                    checker,
                    file,
                    &input.source_nodes,
                    source,
                    generated,
                    &conversions,
                )?;
            }
        }
        // The normal view registration above has finalized these same reserved ViewIds.
        checked.object_facts.closed_local_view_slots = project
            .records
            .local_stored_views
            .iter()
            .filter_map(|plan| Some((plan.slot?, plan.id)))
            .collect();
        // Move the final layouts, matching the pre-refactor ownership boundary.
        drop(returns);
        checked.object_facts.widened_shapes = project.records.widened.clone();
        checked.object_facts.tuple_shapes = project.records.tuple_shapes();
        if primary {
            checked.object_facts.record_seed = Some(records::RecordSeed {
                unreached: checked.erased.unreached_declarations.clone().into(),
                hierarchy: project.admitted_hierarchy,
                slot_zero: verdicts.slot_zero,
                elements: Some(elements),
                set_iterators: iterator_seed.into(),
                evaluated: Some(input.evaluated.clone()),
                conversions: conversions.into(),
                ..project.records.seed_of(project.function_tags.judged)
            });
        } else {
            checked.object_facts.conversions = conversions;
        }
        checked.object_facts.record_header_terms =
            project.records.header_terms(&checked.view_facts);
        checked.object_facts.record_shapes = project.records.shapes;
        if primary {
            collect_behaviour_views(&program.program, file.as_node(), source, checker, checked)?;
        }
    }
    if let Some(error) = metadata_error {
        return Err(error);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_registering(
    source: &str,
    held: &[u32],
    generated: &GeneratedNames,
    instance: Option<RegistrationInstance<'_>>,
    seed: Option<records::RecordSeed>,
    append_start: Option<usize>,
    environment: &InstanceEnvironment,
) -> Result<CheckedSource> {
    let is_instance = instance.is_some();
    let primary = instance.is_none();
    let program = registration_program(source, generated);
    let ctx = &program.context;
    let verdict = verdict(&program);
    let verdict = match &instance {
        Some(RegistrationInstance::Generic { request, .. }) => {
            instance_verdict(&program, source, request, verdict)
        }
        _ => verdict,
    };
    let span = verdict.span;
    // The original diagnostics stay on the program. Only final registration uses
    // the assignment proof for a value held in a union of callable signatures.
    let structural_arguments = function_tags::proved_uses(&program, source, &verdict);
    let proved_metadata =
        structural_arguments.is_none() && proved_metadata_optional_reads(&program, &verdict);
    let slot_zero_messages = structural_arguments.is_none().then(|| {
        let carried = seed.as_ref().and_then(|seed| seed.slot_zero.as_ref());
        exec_slot_zero::keep_messages(&program, ctx, source, &verdict, generated, carried)
    });
    let messages = if structural_arguments.is_some() || proved_metadata {
        &[][..]
    } else {
        slot_zero_messages.as_deref().unwrap_or(&verdict.messages)
    };
    // Keep every pointer-bearing catalog and checker handle inside this scope.
    // An immediate phase error retains precedence over accumulated metadata errors,
    // but cannot bypass releasing the one-shot checker arena.
    let mut checked = CheckedSource {
        generated: generated.clone(),
        reference_numbers: program.references.clone(),
        object_facts: ObjectFacts {
            record_seed: seed,
            ..ObjectFacts::default()
        },
        erased: ErasedFacts {
            behaviour_owners: held.iter().copied().map(SourceOffset).collect(),
            ..ErasedFacts::default()
        },
        ..CheckedSource::default()
    };
    let result = register_source(
        source,
        &program,
        ctx,
        generated,
        messages,
        structural_arguments,
        instance,
        append_start,
        environment,
        primary,
        &mut checked,
    );
    plan_sub_behaviour_helpers(source, primary, &mut checked)?;
    if !messages.is_empty() {
        return Err(TypeScriptDiagnostics::listing(span, messages, &verdict).into());
    }
    if let Err(error) = result {
        if !is_instance && let Some(name) = crate::class_values::find_source(source, &checked) {
            return Err(error.context(crate::ClassValueUse(name)));
        }
        return Err(error);
    }
    if primary {
        declared_reads::refuse_unproved_uses(source, registration_extra_libs(generated))?;
    }
    Ok(checked)
}
