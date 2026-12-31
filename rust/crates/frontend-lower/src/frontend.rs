mod abi;
mod array_iteration;
mod assembly;
mod async_elements;
mod callback_body;
mod callbacks;
mod calls;
mod captures;
mod catalog;
mod collection;
mod construction;
mod declarations;
mod element_read;
mod expressions;
mod for_await;
mod labeled;
mod live_sets;
mod map_entries;
mod map_entry_arrays;
mod members;
mod modify;
pub mod number_slots;
mod object_assign;
mod operators;
mod promise_executor;
mod push_items;
mod record_arguments;
mod set_iterators;
mod statements;
mod text_order;
mod tuple_spreads;
mod typed_set_array;

pub use assembly::{CopyCandidate, Pending, PostLowering, Verdict};
use assembly::{GlobalDeclaration, lower_owned};
use declarations::*;
use operators::*;
use typeudon_frontend_support::syntax_effects::is_constant;
use typeudon_hir::{HashMap, HashSet};
use typeudon_semantics::property_name::property_name;

use crate::check::{SourceOffset, WriteReach};
use crate::{
    CompileOptions, check,
    tsnormalize::{Normalization, OrdinaryDeclaration, host},
};
use anyhow::{Result, bail, ensure};
use oxc_ast::ast::*;
mod literal_methods;
/// What the module's evaluation runs, in source order: its variables, the static fields of its
/// classes, and each unbroken run of its other statements.
fn module_declarations<'a, 'src>(program: &'a Program<'src>) -> Vec<GlobalDeclaration<'a, 'src>> {
    use typeudon_frontend_registration::shared::runs_in_module;
    program
        .body
        .chunk_by(|first, second| runs_in_module(first) && runs_in_module(second))
        .flat_map(|run| match &run[0] {
            statement if runs_in_module(statement) => vec![GlobalDeclaration::Statements(run)],
            Statement::VariableDeclaration(declaration) => {
                vec![GlobalDeclaration::Variables(declaration.as_ref())]
            }
            Statement::ClassDeclaration(class) => class
                .body
                .body
                .iter()
                .filter_map(|member| match member {
                    ClassElement::PropertyDefinition(field) if field.r#static => {
                        Some(GlobalDeclaration::Static(field.as_ref()))
                    }
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        })
        .collect()
}

/// The static fields and methods of each class of a kept hierarchy, by name.
fn static_declarations(
    program: &Program<'_>,
    checked: &check::CheckedSource,
    generated: &crate::tsnormalize::Bindings,
) -> Vec<(h::ShapeId, Vec<assembly::StaticSlot>)> {
    let facts = &checked.object_facts.static_extends;
    program
        .body
        .iter()
        .filter_map(|statement| {
            let Statement::ClassDeclaration(class) = statement else {
                return None;
            };
            let shape = h::ShapeId(class.id.as_ref()?.span.start);
            (facts.contains_key(&shape) || facts.values().any(|base| *base == shape)).then(|| {
                let members = class
                    .body
                    .body
                    .iter()
                    .filter_map(|member| match member {
                        ClassElement::PropertyDefinition(field) if field.r#static => {
                            let name = property_name(&field.key)?.into_owned();
                            Some(assembly::StaticSlot::Field(
                                name,
                                SourceOffset(field.key.span().start),
                            ))
                        }
                        ClassElement::MethodDefinition(method)
                            if method.r#static
                                && method.kind != MethodDefinitionKind::Constructor =>
                        {
                            let name = match &method.key {
                                PropertyKey::StaticIdentifier(name) => generated.member_name(name),
                                key => h::MemberName::Property(property_name(key)?.into_owned()),
                            };
                            // The normalization has made each accessor a method of its own
                            // name; the checker's declarations tell which ones were accessors.
                            let identity = method.key.span().start;
                            let accessor = checked
                                .accessors
                                .getter_declarations
                                .contains(&SourceOffset(identity))
                                || checked
                                    .accessors
                                    .setter_declarations
                                    .contains(&SourceOffset(identity));
                            let slot: fn(_, _) -> _ = if accessor {
                                assembly::StaticSlot::Accessor
                            } else {
                                assembly::StaticSlot::Method
                            };
                            Some(slot(name, h::FunctionId(identity)))
                        }
                        _ => None,
                    })
                    .collect();
                (shape, members)
            })
        })
        .collect()
}

/// The generated helper functions of the source, found by the names the helpers are declared under.
#[derive(Default)]
struct HelperFunctions<'a> {
    ordinary_declarations: HashMap<h::FunctionId, OrdinaryDeclaration<'a>>,
    number_text: Option<h::FunctionId>,
    number_integer_text: Option<h::FunctionId>,
    number_fixed: Option<h::FunctionId>,
    number_exponential: Option<h::FunctionId>,
    number_parse_int: Option<h::FunctionId>,
    number_radix: Option<h::FunctionId>,
    bigint_radix: Option<h::FunctionId>,
    number_precision: Option<h::FunctionId>,
    bigint: [Option<h::FunctionId>; 13],
    string_chars: Option<h::FunctionId>,
    number_parse: Option<h::FunctionId>,
    number_from_string: Option<h::FunctionId>,
    string_pad: Option<h::FunctionId>,
    string_replace: Option<h::FunctionId>,
    object_is_number: Option<h::FunctionId>,
    relative_position: Option<h::FunctionId>,
    string_replace_all: Option<h::FunctionId>,
    string_code_point: Option<h::FunctionId>,
    string_char_codes: Option<h::FunctionId>,
    math_composed: Vec<(h::MathIntrinsic, h::FunctionId)>,
    json: JsonHelpers,
    array_at: HashMap<&'static str, h::FunctionId>,
    array_flat: ArrayAtHelpers,
    regexp_test: Option<h::FunctionId>,
    /// The matchers written for constant patterns, by name.
    regexp_matchers: HashMap<String, h::FunctionId>,
    regexp_test_groups: Option<h::FunctionId>,
    regexp_at_start: Option<h::FunctionId>,
    regexp_match: Option<h::FunctionId>,
    regexp_match_groups: Option<h::FunctionId>,
    regexp_match_at_start: Option<h::FunctionId>,
    regexp_held: Option<h::FunctionId>,
    regexp_match_first: Option<h::FunctionId>,
    regexp_match_first_optional: Option<h::FunctionId>,
    regexp_match_all: Option<h::FunctionId>,
    regexp_match_all_optional: Option<h::FunctionId>,
    regexp_match_all_starts: Option<h::FunctionId>,
    regexp_find_all: Option<h::FunctionId>,
    regexp_search: Option<h::FunctionId>,
    regexp_search_groups: Option<h::FunctionId>,
    regexp_replace: Option<h::FunctionId>,
    regexp_replace_groups: Option<h::FunctionId>,
    regexp_replace_at_start: Option<h::FunctionId>,
    regexp_split: Option<h::FunctionId>,
    regexp_split_groups: Option<h::FunctionId>,
    regexp_split_optional: Option<h::FunctionId>,
    regexp_value_shape: Option<h::ShapeId>,
    regexp_value_constructor: Option<h::FunctionId>,
    regexp_value_test: Option<h::FunctionId>,
    regexp_value_exec: Option<h::FunctionId>,
    regexp_value_exec_index: Option<h::FunctionId>,
    regexp_value_methods: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    regexp_value_setters: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    regexp_value_replace: Option<h::FunctionId>,
    regexp_value_replace_fn: Option<h::FunctionId>,
    regexp_value_replace_all_fn: Option<h::FunctionId>,
    regexp_value_replace_all: Option<h::FunctionId>,
    regexp_value_split: Option<h::FunctionId>,
    regexp_value_match: Option<h::FunctionId>,
    regexp_value_match_global: Option<h::FunctionId>,
    regexp_value_match_all: Option<h::FunctionId>,
    regexp_value_search: Option<h::FunctionId>,
}

/// Finds the helper functions among the top-level functions of `program` and adds every one of
/// them to `methods`.
fn scan_helpers<'a, 'b>(
    program: &'a Program<'b>,
    checked: &'a check::CheckedSource,
    options: &CompileOptions<'_>,
    optional_parameters: &'a HashSet<SourceOffset>,
    normalized: &'a Normalization<'b>,
    methods: &mut HashMap<h::FunctionId, catalog::Callable<'a, 'b>>,
) -> Result<HelperFunctions<'b>> {
    let mut helpers = HelperFunctions::default();
    scan_regexp_value_class(program, checked, &mut helpers);
    scan_helper_functions(
        program,
        checked,
        options,
        optional_parameters,
        normalized,
        methods,
        &mut helpers,
    )?;
    Ok(helpers)
}

fn scan_regexp_value_class(
    program: &Program<'_>,
    checked: &check::CheckedSource,
    helpers: &mut HelperFunctions<'_>,
) {
    let regexp_value_class_name = checked.generated.regexp_value_class.as_deref();
    let regexp_value_test_name = checked.generated.regexp_value_test.as_deref();
    let regexp_value_exec_name = checked.generated.regexp_value_exec.as_deref();
    let regexp_value_exec_index_name = checked.generated.regexp_value_exec_index.as_deref();
    let regexp_value_last_index_write_name =
        checked.generated.regexp_value_last_index_write.as_deref();
    for statement in &program.body {
        let Statement::ClassDeclaration(class) = statement else {
            continue;
        };
        if let Some(class_name) = regexp_value_class_name
            && let Some(id) = &class.id
            && id.name.as_str() == class_name
        {
            helpers.regexp_value_shape = Some(h::ShapeId(id.span.start));
            for element in &class.body.body {
                if let ClassElement::MethodDefinition(method) = element {
                    if method.kind == MethodDefinitionKind::Constructor {
                        helpers.regexp_value_constructor = Some(h::FunctionId(method.span.start));
                    } else if method.kind == MethodDefinitionKind::Method
                        && let PropertyKey::StaticIdentifier(name) = &method.key
                    {
                        let id = h::FunctionId(name.span.start);
                        if Some(name.name.as_str()) == regexp_value_test_name {
                            helpers.regexp_value_test = Some(id);
                        }
                        if Some(name.name.as_str()) == regexp_value_exec_name {
                            helpers.regexp_value_exec = Some(id);
                        }
                        if Some(name.name.as_str()) == regexp_value_exec_index_name {
                            helpers.regexp_value_exec_index = Some(id);
                        }
                        if Some(name.name.as_str()) == regexp_value_last_index_write_name {
                            helpers.regexp_value_setters.insert(
                                typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember::LastIndex,
                                id,
                            );
                        }
                        if let Some((_, member)) =
                            typeudon_frontend_registration::check::regexp_patterns::VALUE_MEMBERS
                                .iter()
                                .find(|(member_name, _)| *member_name == name.name.as_str())
                        {
                            helpers.regexp_value_methods.insert(*member, id);
                        }
                    }
                }
            }
        }
    }
}

fn scan_helper_functions<'a, 'b>(
    program: &'a Program<'b>,
    checked: &'a check::CheckedSource,
    options: &CompileOptions<'_>,
    optional_parameters: &'a HashSet<SourceOffset>,
    normalized: &'a Normalization<'b>,
    methods: &mut HashMap<h::FunctionId, catalog::Callable<'a, 'b>>,
    helpers: &mut HelperFunctions<'b>,
) -> Result<()> {
    let generated = &normalized.bindings;
    for statement in &program.body {
        if let Statement::FunctionDeclaration(function) = statement {
            let name = function.id.as_ref().ok_or_else(|| {
                typeudon_hir::Unsupported::reject("functions require a name".to_string())
            })?;
            if function.generator && normalized.type_only_generator(function, checked) {
                continue;
            }
            let identity = name.span.start;
            record_helper_function(name.name.as_str(), identity, checked, options, helpers);
            // A generator that is still here has a use that is not written out as its body, and the
            // checker gave it no signature (see the diagnostic below).
            typeudon_hir::ensure_supported!(
                !function.generator,
                "generator `{}` is used in a way that is not a `for...of`, a collection or a held iterator written out in place, or it is generic, or a loop over it would copy a function or a value of a type with no representation",
                name.name
            );
            let written_signature = checked
                .project_calls
                .function_signatures
                .get(&SourceOffset(identity));
            let signature = written_signature
                .or_else(|| generated.synthesized_functions.get(&SourceOffset(identity)))
                .ok_or_else(|| anyhow::anyhow!("function lacks a tsrs-resolved signature"))?;
            let function_id = h::FunctionId(identity);
            if methods.contains_key(&function_id) {
                helpers.ordinary_declarations.remove(&function_id);
            } else if (written_signature.is_some()
                || generated.ordinary_generated_function(function_id))
                && let Some(declaration) = normalized.ordinary_declaration(function)
            {
                helpers
                    .ordinary_declarations
                    .insert(function_id, declaration);
            }
            methods.insert(
                function_id,
                callable(
                    function,
                    optional_parameters,
                    signature,
                    catalog::CallableKind::FreeFunction,
                )?,
            );
        }
    }
    Ok(())
}

fn record_helper_function(
    name: &str,
    identity: u32,
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
    helpers: &mut HelperFunctions<'_>,
) {
    let generated = &checked.generated;
    let id = h::FunctionId(identity);
    if generated.regexp_matchers.contains(name) {
        helpers.regexp_matchers.insert(name.to_owned(), id);
    }
    if generated.regexp_test.as_deref() == Some(name) {
        helpers.regexp_test = Some(id);
    }
    if generated.regexp_test_groups.as_deref() == Some(name) {
        helpers.regexp_test_groups = Some(id);
    }
    if generated.regexp_at_start.as_deref() == Some(name) {
        helpers.regexp_at_start = Some(id);
    }
    if generated.regexp_value_replace.as_deref() == Some(name) {
        helpers.regexp_value_replace = Some(id);
    }
    if generated.regexp_value_replace_fn.as_deref() == Some(name) {
        helpers.regexp_value_replace_fn = Some(id);
    }
    if generated.regexp_value_replace_all_fn.as_deref() == Some(name) {
        helpers.regexp_value_replace_all_fn = Some(id);
    }
    if generated.regexp_value_replace_all.as_deref() == Some(name) {
        helpers.regexp_value_replace_all = Some(id);
    }
    if generated.regexp_value_split.as_deref() == Some(name) {
        helpers.regexp_value_split = Some(id);
    }
    if generated.regexp_value_match.as_deref() == Some(name) {
        helpers.regexp_value_match = Some(id);
    }
    if generated.regexp_value_match_global.as_deref() == Some(name) {
        helpers.regexp_value_match_global = Some(id);
    }
    if generated.regexp_value_match_all.as_deref() == Some(name) {
        helpers.regexp_value_match_all = Some(id);
    }
    if generated.regexp_value_search.as_deref() == Some(name) {
        helpers.regexp_value_search = Some(id);
    }
    if generated.regexp_match.as_deref() == Some(name) {
        helpers.regexp_match = Some(id);
    }
    if generated.regexp_match_groups.as_deref() == Some(name) {
        helpers.regexp_match_groups = Some(id);
    }
    if generated.regexp_match_at_start.as_deref() == Some(name) {
        helpers.regexp_match_at_start = Some(id);
    }
    if generated.regexp_held.as_deref() == Some(name) {
        helpers.regexp_held = Some(id);
    }
    if generated.regexp_match_first.as_deref() == Some(name) {
        helpers.regexp_match_first = Some(id);
    }
    if generated.regexp_match_first_optional.as_deref() == Some(name) {
        helpers.regexp_match_first_optional = Some(id);
    }
    if generated.regexp_match_all.as_deref() == Some(name) {
        helpers.regexp_match_all = Some(id);
    }
    if generated.regexp_match_all_optional.as_deref() == Some(name) {
        helpers.regexp_match_all_optional = Some(id);
    }
    if generated.regexp_match_all_starts.as_deref() == Some(name) {
        helpers.regexp_match_all_starts = Some(id);
    }
    if generated.regexp_find_all.as_deref() == Some(name) {
        helpers.regexp_find_all = Some(id);
    }
    if generated.regexp_search.as_deref() == Some(name) {
        helpers.regexp_search = Some(id);
    }
    if generated.regexp_search_groups.as_deref() == Some(name) {
        helpers.regexp_search_groups = Some(id);
    }
    if generated.regexp_replace.as_deref() == Some(name) {
        helpers.regexp_replace = Some(id);
    }
    if generated.regexp_replace_groups.as_deref() == Some(name) {
        helpers.regexp_replace_groups = Some(id);
    }
    if generated.regexp_replace_at_start.as_deref() == Some(name) {
        helpers.regexp_replace_at_start = Some(id);
    }
    if generated.regexp_split.as_deref() == Some(name) {
        helpers.regexp_split = Some(id);
    }
    if generated.regexp_split_groups.as_deref() == Some(name) {
        helpers.regexp_split_groups = Some(id);
    }
    if generated.regexp_split_optional.as_deref() == Some(name) {
        helpers.regexp_split_optional = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_TEXT_NAME {
        helpers.number_text = Some(id);
    }
    if options.number_integer_text && name == crate::NUMBER_INTEGER_TEXT_NAME {
        helpers.number_integer_text = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_FIXED_NAME {
        helpers.number_fixed = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_PARSE_INT_NAME {
        helpers.number_parse_int = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_RADIX_NAME {
        helpers.number_radix = Some(id);
    }
    if options.number_printer && name == crate::BIGINT_RADIX_NAME {
        helpers.bigint_radix = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_EXPONENTIAL_NAME {
        helpers.number_exponential = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_PRECISION_NAME {
        helpers.number_precision = Some(id);
    }
    if options.string_helpers && name == crate::STRING_CHARS_NAME {
        helpers.string_chars = Some(id);
    }
    if options.bigint_helpers
        && let Some(slot) = [
            crate::BIGINT_ADD_NAME,
            crate::BIGINT_SUB_NAME,
            crate::BIGINT_MUL_NAME,
            crate::BIGINT_NEG_NAME,
            crate::BIGINT_DIV_NAME,
            crate::BIGINT_REM_NAME,
            crate::BIGINT_POW_NAME,
            crate::BIGINT_SHL_NAME,
            crate::BIGINT_SHR_NAME,
            crate::BIGINT_NOT_NAME,
            crate::BIGINT_AND_NAME,
            crate::BIGINT_OR_NAME,
            crate::BIGINT_XOR_NAME,
        ]
        .iter()
        .position(|helper| name == *helper)
    {
        helpers.bigint[slot] = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_PARSE_NAME {
        helpers.number_parse = Some(id);
    }
    if options.number_printer && name == crate::NUMBER_FROM_STRING_NAME {
        helpers.number_from_string = Some(id);
    }
    if options.string_helpers && name == crate::STRING_PAD_NAME {
        helpers.string_pad = Some(id);
    }
    if options.string_helpers
        && let Some(intrinsic) = composed_math_intrinsic(name)
    {
        helpers.math_composed.push((intrinsic, id));
    }
    if options.string_helpers && name == crate::STRING_CODE_POINT_NAME {
        helpers.string_code_point = Some(id);
    }
    if options.string_helpers && name == crate::STRING_CHAR_CODES_NAME {
        helpers.string_char_codes = Some(id);
    }
    if options.string_helpers && name == crate::OBJECT_IS_NUMBER_NAME {
        helpers.object_is_number = Some(id);
    }
    if options.string_helpers && name == crate::RELATIVE_POSITION_NAME {
        helpers.relative_position = Some(id);
    }
    if options.string_helpers && name == crate::STRING_REPLACE_NAME {
        helpers.string_replace = Some(id);
    }
    if options.string_helpers && name == crate::STRING_REPLACE_ALL_NAME {
        helpers.string_replace_all = Some(id);
    }
    if options.string_helpers
        && let Some(&helper) = crate::ARRAY_AT_NAMES.iter().find(|helper| **helper == name)
    {
        helpers.array_at.insert(helper, id);
    }
    if options.string_helpers && name == crate::ARRAY_FLAT_NUMBERS_NAME {
        helpers.array_flat.numbers = Some(id);
    }
    if options.string_helpers && name == crate::ARRAY_FLAT_STRINGS_NAME {
        helpers.array_flat.strings = Some(id);
    }
    if options.string_helpers && name == crate::ARRAY_FLAT_BOOLEANS_NAME {
        helpers.array_flat.booleans = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRING_NAME {
        helpers.json.string = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEANS_NAME {
        helpers.json.booleans = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRINGS_NAME {
        helpers.json.strings = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEAN_ROWS_NAME {
        helpers.json.boolean_rows = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRING_ROWS_NAME {
        helpers.json.string_rows = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEAN_CUBES_NAME {
        helpers.json.boolean_cubes = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRING_CUBES_NAME {
        helpers.json.string_cubes = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEAN_HYPERCUBES_NAME {
        helpers.json.boolean_hypercubes = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRING_HYPERCUBES_NAME {
        helpers.json.string_hypercubes = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBER_HYPERCUBES_NAME {
        helpers.json.number_hypercubes = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBER_CUBES_NAME {
        helpers.json.number_cubes = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBER_ROWS_NAME {
        helpers.json.number_rows = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBERS_NAME {
        helpers.json.numbers = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBERS_OR_NULL_NAME {
        helpers.json.numbers_or_null = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEANS_OR_NULL_NAME {
        helpers.json.booleans_or_null = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRINGS_OR_NULL_NAME {
        helpers.json.strings_or_null = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBERS_NULLABLE_NAME {
        helpers.json.numbers_nullable = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEANS_NULLABLE_NAME {
        helpers.json.booleans_nullable = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRINGS_NULLABLE_NAME {
        helpers.json.strings_nullable = Some(id);
    }
    if options.number_printer && name == crate::JSON_NUMBERS_UNDEFINED_NAME {
        helpers.json.numbers_undefined = Some(id);
    }
    if options.string_helpers && name == crate::JSON_BOOLEANS_UNDEFINED_NAME {
        helpers.json.booleans_undefined = Some(id);
    }
    if options.string_helpers && name == crate::JSON_STRINGS_UNDEFINED_NAME {
        helpers.json.strings_undefined = Some(id);
    }
}

fn assemble_bigint_helpers(ids: [Option<h::FunctionId>; 13]) -> h::BigIntHelpers {
    let [
        add,
        sub,
        mul,
        neg,
        div,
        rem,
        pow,
        shl,
        shr,
        not,
        and,
        or,
        xor,
    ] = ids;
    h::BigIntHelpers {
        add,
        sub,
        mul,
        neg,
        div,
        rem,
        pow,
        shl,
        shr,
        not,
        and,
        or,
        xor,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn lower<'src>(
    program: &Program<'src>,
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
    optional_parameters: &HashSet<SourceOffset>,
    normalized: &Normalization<'src>,
    behaviour_sync_mode: Option<h::BehaviourSyncMode>,
    stage: &dyn PostLowering,
) -> Result<crate::hir::Program> {
    let generated = &normalized.bindings;
    typeudon_hir::ensure_supported!(
        typeudon_frontend_registration::shared::directives_are_inert(&program.directives),
        "top-level directives are unsupported"
    );
    let class = behaviour_class(program, checked, options.entry_classes, options.entry_name)?;
    let default_signature = check::MethodSignature {
        parameters: Vec::new(),
        return_kind: check::ReturnKind::Void,
        never: false,
    };
    let catalog::ClassInventory {
        mut methods,
        fields,
        mut objects,
        start,
        events,
        exports,
        unexported,
        interface_identities,
        callable_by_name,
        construct,
        below_body,
        construct_assigned,
        asserted,
        overrides,
        field_aliases,
        undefined_halves,
    } = catalog::collect_classes(
        program,
        class,
        checked,
        options,
        optional_parameters,
        generated,
        &default_signature,
    )?;
    let HelperFunctions {
        ordinary_declarations,
        number_text,
        number_integer_text,
        number_fixed,
        number_exponential,
        number_parse_int,
        number_radix,
        bigint_radix,
        number_precision,
        bigint,
        string_chars,
        number_parse,
        number_from_string,
        string_pad,
        string_replace,
        object_is_number,
        relative_position,
        string_replace_all,
        string_code_point,
        string_char_codes,
        math_composed,
        json,
        array_at,
        array_flat,
        regexp_test,
        regexp_matchers,
        regexp_test_groups,
        regexp_at_start,
        regexp_match,
        regexp_match_groups,
        regexp_match_at_start,
        regexp_held,
        regexp_match_first,
        regexp_match_first_optional,
        regexp_match_all,
        regexp_match_all_optional,
        regexp_match_all_starts,
        regexp_find_all,
        regexp_search,
        regexp_search_groups,
        regexp_replace,
        regexp_replace_groups,
        regexp_replace_at_start,
        regexp_split,
        regexp_split_groups,
        regexp_split_optional,
        regexp_value_shape,
        regexp_value_constructor,
        regexp_value_test,
        regexp_value_exec,
        regexp_value_exec_index,
        regexp_value_methods,
        regexp_value_setters,
        regexp_value_replace,
        regexp_value_replace_fn,
        regexp_value_replace_all_fn,
        regexp_value_replace_all,
        regexp_value_split,
        regexp_value_match,
        regexp_value_match_global,
        regexp_value_match_all,
        regexp_value_search,
    } = scan_helpers(
        program,
        checked,
        options,
        optional_parameters,
        normalized,
        &mut methods,
    )?;
    literal_methods::collect(program, checked, optional_parameters, &mut methods)?;
    // Not an error: the host raises only the events a class declares, so a class that answers
    // others without a `Start` is a complete program.
    let selectable = start.is_some()
        || (options.method_name.is_none()
            && !(events.is_empty()
                && !exports
                    .iter()
                    .any(|export| export.selectable() || export.async_peer)
                && !fields
                    .iter()
                    .any(|field| field.synced_array_kind().is_some())));
    if !selectable {
        let method = options.method_name.unwrap_or("Start");
        // Only the source's own shape is the program author's to fix: a method that the request
        // names is an error of the request, which no change to the source answers.
        if options.method_name.is_none() {
            typeudon_hir::bail_unsupported!("selected method {method:?} is required");
        }
        return Err(
            typeudon_hir::RequestError(format!("selected method {method:?} is required")).into(),
        );
    }
    let modules = module_declarations(program);
    let statics = static_declarations(program, checked, generated);
    let regexp_constants =
        typeudon_frontend_regexp::regexp_constants::substitutable_patterns(checked);
    let regexp_constructor_strings: HashMap<u32, (String, String)> =
        typeudon_frontend_regexp::regexp_constants::folded_constructors(
            program,
            &normalized.scoping,
        )
        .into_iter()
        .map(|folded| (folded.expression, (folded.pattern, folded.flags)))
        .collect();
    for (shape, record) in &checked.object_facts.record_shapes {
        objects.shapes.insert(
            *shape,
            record
                .fields
                .iter()
                .map(|field| catalog::ReadyField::ConstructedValue {
                    identity: field.identity,
                    ty: field.ty,
                    mutable: field.mutable,
                })
                .collect(),
        );
    }
    objects.validate()?;
    for method in methods.values() {
        let result = match method.signature.return_kind {
            check::ReturnKind::Void => None,
            check::ReturnKind::Value(ty) => Some(ty),
            check::ReturnKind::Async(ty) => ty,
        };
        for ty in method
            .signature
            .parameters
            .iter()
            .map(|parameter| parameter.ty)
            .chain(result)
        {
            if let Some(h::PayloadKind::Object(shape)) = ty.payload {
                // A generated callable can retain the checked identity of a local class.
                // That identity alone supplies no layout for its instances.
                typeudon_hir::ensure_supported!(
                    objects.shapes.contains_key(&shape),
                    "object signatures require an admitted Ready shape"
                );
            }
        }
    }
    let bigint_helpers = options
        .bigint_helpers
        .then_some(assemble_bigint_helpers(bigint));
    lower_owned(
        assembly::ClassCatalog {
            methods: &methods,
            ordinary_declarations: &ordinary_declarations,
            normalized,
            fields: &fields,
            modules: &modules,
            objects: &objects,
            statics: &statics,
            regexp_constants: &regexp_constants,
            regexp_constructor_strings: &regexp_constructor_strings,
        },
        checked,
        assembly::EntryPoints {
            start,
            events: &events,
            exports: &exports,
            unexported,
            interface_identities,
            callable_by_name,
            construct,
            below_body,
            construct_assigned,
            asserted,
            overrides,
            field_aliases,
            undefined_halves,
            number_text,
            number_integer_text,
            number_fixed,
            number_exponential,
            number_parse_int,
            number_radix,
            bigint_radix,
            number_precision,
            bigint_helpers,
            string_chars,
            number_parse,
            number_from_string,
            string_pad,
            string_replace,
            object_is_number,
            relative_position,
            string_replace_all,
            string_code_point,
            string_char_codes,
            math_composed,
            json,
            array_at,
            array_flat,
            regexp_test,
            regexp_matchers,
            regexp_test_groups,
            regexp_at_start,
            regexp_match,
            regexp_match_groups,
            regexp_match_at_start,
            regexp_held,
            regexp_match_first,
            regexp_match_first_optional,
            regexp_match_all,
            regexp_match_all_optional,
            regexp_match_all_starts,
            regexp_find_all,
            regexp_search,
            regexp_search_groups,
            regexp_replace,
            regexp_replace_groups,
            regexp_replace_at_start,
            regexp_split,
            regexp_split_groups,
            regexp_split_optional,
            regexp_value_shape,
            regexp_value_constructor,
            regexp_value_test,
            regexp_value_exec,
            regexp_value_exec_index,
            regexp_value_methods,
            regexp_value_setters,
            regexp_value_replace,
            regexp_value_replace_fn,
            regexp_value_replace_all_fn,
            regexp_value_replace_all,
            regexp_value_split,
            regexp_value_match,
            regexp_value_match_global,
            regexp_value_match_all,
            regexp_value_search,
        },
        options,
        generated,
        assembly::OwnClass {
            name: class.id.as_ref().unwrap().name.as_str(),
            shape: h::ShapeId(class.id.as_ref().unwrap().span.start),
            sync_mode: behaviour_sync_mode,
            sub_behaviour: host::is_sub_behaviour(class, checked),
        },
        stage,
    )
}

/// The source declares no behaviour class named after its file: a helper module, which a project
/// compiles through its importers and which has no program of its own.
#[derive(Debug)]
pub struct NoBehaviourClass;

impl std::fmt::Display for NoBehaviourClass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "expected a behaviour class")
    }
}

impl std::error::Error for NoBehaviourClass {}

fn is_behaviour_candidate(class: &Class<'_>, checked: &check::CheckedSource) -> bool {
    !host::is_static_helper(class, checked)
        && !host::is_constructor_helper(class, checked)
        && !host::is_object_helper(class, checked)
}

/// Whether evaluating the class declaration itself, as module load does, can have an effect: a
/// static initializer that is not a literal, a static block, a computed key, or a decorator.
/// Instance fields and methods run only on construction or call, so a class without any of these
/// can be left out of a program.
fn has_load_time_effects(class: &Class<'_>) -> bool {
    !class.decorators.is_empty()
        || class.body.body.iter().any(|element| match element {
            ClassElement::StaticBlock(_) => true,
            ClassElement::PropertyDefinition(field) => {
                field.computed
                    || !field.decorators.is_empty()
                    || (field.r#static
                        && field
                            .value
                            .as_ref()
                            .is_some_and(|value| !is_constant(value)))
            }
            ClassElement::MethodDefinition(method) => {
                method.computed || !method.decorators.is_empty()
            }
            ClassElement::AccessorProperty(_) => true,
            _ => false,
        })
}

/// Drops every behaviour class but the entry's, so that a file holds one program. A class whose
/// declaration has load-time effects is not dropped: Node would run them, so the file is rejected
/// instead. A file without the entry's class keeps its classes: it is a helper, and `lower`
/// reports it as one.
///
/// Why an undeclared class beside the entry's stays: it is a helper there, whether or not
/// anything makes an instance of it, and the entry's class may reach its static members.
///
/// Why a class that the retained program names as a value stays, whatever it declares: the entry's
/// class may read its static members or test `instanceof` against it without anything making an
/// instance of it, and such a class is a helper of the program, not a second behaviour. Type
/// positions do not count, since they are erased and name no declaration at run time.
pub fn retain_entry_class(
    program: &mut Program<'_>,
    checked: &mut check::CheckedSource,
    scoping: &oxc_semantic::Scoping,
    options: &CompileOptions<'_>,
) -> Result<()> {
    let Some(requested) = entry_name(program, checked, options).map(str::to_owned) else {
        return Ok(());
    };
    // An imported class carries a generated name that the entry file may share; it is not the
    // entry's, so it neither stands for the program nor makes the entry's other classes droppable.
    let named = |class: &Class<'_>| {
        class.id.as_ref().is_some_and(|id| {
            id.name.as_str() == requested
                && options
                    .entry_classes
                    .is_none_or(|owned| owned.iter().any(|owned| owned == &requested))
        })
    };
    if !program.body.iter().any(|statement| {
        matches!(statement, Statement::ClassDeclaration(class)
            if named(class) && host::is_program_behaviour(class, checked))
    }) {
        return Ok(());
    }
    let entry_shape = program
        .body
        .iter()
        .find_map(|statement| match statement {
            Statement::ClassDeclaration(class) if named(class) => {
                class.id.as_ref().map(|id| h::ShapeId(id.span.start))
            }
            _ => None,
        })
        .expect("a class was named the entry above");
    let mut dropped: Vec<&Class<'_>> = Vec::new();
    let mut reached: Vec<&Statement<'_>> = Vec::new();
    for statement in &program.body {
        match statement {
            Statement::ClassDeclaration(class)
                if is_behaviour_candidate(class, checked)
                    && !named(class)
                    // A base stays with the leaf that it belongs to: the chain of another leaf is
                    // not part of this program.
                    && !class.id.as_ref().is_some_and(|id| {
                        checked
                            .object_facts
                            .chain_bases
                            .get(&h::ShapeId(id.span.start))
                            .is_some_and(|leaf| leaf == &entry_shape)
                    })
                    && host::is_declared_behaviour(class, checked) =>
            {
                dropped.push(class)
            }
            _ => reached.push(statement),
        }
    }
    while let Some(statement) = reached.pop() {
        let mut values = ValueReferences {
            scoping,
            symbols: HashSet::default(),
        };
        oxc_ast_visit::Visit::visit_statement(&mut values, statement);
        let (named, rest): (Vec<_>, Vec<_>) =
            dropped.into_iter().partition(|class| values.names(class));
        dropped = rest;
        for class in named {
            typeudon_hir::ensure_supported!(
                !host::is_declared_behaviour(class, checked),
                "the program of the behaviour class {requested:?} uses the behaviour class {:?} as a value (a static member, or instanceof), which is not part of it: move what it reads into a helper class",
                class.id.as_ref().map_or("", |id| id.name.as_str())
            );
            reached.extend(program.body.iter().find(
                |statement| matches!(statement, Statement::ClassDeclaration(other) if std::ptr::eq(&**other, class)),
            ));
        }
    }
    for class in &dropped {
        typeudon_hir::ensure_supported!(
            !has_load_time_effects(class),
            "behaviour class {:?} has load-time effects, and only the class named after the file is compiled",
            class.id.as_ref().map_or("", |id| id.name.as_str())
        );
    }
    let shape = |class: &Class<'_>| class.id.as_ref().map(|id| h::ShapeId(id.span.start));
    let behaviours: HashSet<_> = dropped.iter().filter_map(|class| shape(class)).collect();
    let dropped: Vec<_> = dropped.iter().map(|class| class.span.start).collect();
    // The iterators that a dropped behaviour holds of its own generators run its methods.
    let iterators = checked.held_iterators.of_behaviours.iter();
    let iterators: HashSet<_> = iterators
        .filter(|(_, behaviour)| behaviours.contains(behaviour))
        .map(|(iterator, _)| *iterator)
        .collect();
    for iterator in &iterators {
        for view in checked.view_facts.views.values_mut() {
            view.implementations.remove(iterator);
        }
    }
    program.body.retain(|statement| match statement {
        Statement::ClassDeclaration(class) => {
            !dropped.contains(&class.span.start)
                && shape(class).is_none_or(|shape| !iterators.contains(&shape))
        }
        _ => true,
    });
    Ok(())
}

/// The declarations a statement names where a value is read, by symbol, so a local that shadows
/// a class does not count as that class.
///
/// Why a name without a symbol is not matched by its spelling: it is a global (`RangeError`,
/// which normalization also writes), and a sibling class of that spelling that nothing names
/// would be kept for it.
struct ValueReferences<'s> {
    scoping: &'s oxc_semantic::Scoping,
    symbols: HashSet<oxc_semantic::SymbolId>,
}

impl ValueReferences<'_> {
    fn names(&self, class: &Class<'_>) -> bool {
        class
            .id
            .as_ref()
            .and_then(|id| id.symbol_id.get())
            .is_some_and(|symbol| self.symbols.contains(&symbol))
    }
}

impl<'a> oxc_ast_visit::Visit<'a> for ValueReferences<'_> {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        self.symbols.extend(
            identifier
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id()),
        );
    }
    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_ts_class_implements(&mut self, _: &TSClassImplements<'a>) {}
}

/// The rules for a synced field against the mode of its behaviour, as the VRChat documentation of
/// synced variables and sync modes and UdonSharp (MIT) state them: nothing syncs on `None` and a
/// synced array needs `Manual`. Interpolation is admitted only for the numeric types of `interpolates`,
/// and never on a `Manual` behaviour; every other type is refused instead of assumed to interpolate. A field is
/// checked here, after lowering, because a synced JavaScript array exists only as its mirror field
/// by then.
pub fn check_synced_fields(fields: &[h::Field], mode: Option<h::BehaviourSyncMode>) -> Result<()> {
    for field in fields {
        let Some(sync) = field.sync_mode else {
            continue;
        };
        let name = field.serialized_name.as_deref().unwrap_or_default();
        typeudon_hir::ensure_supported!(
            mode != Some(h::BehaviourSyncMode::None),
            "synced field {name} cannot be on a behaviour with syncMode \"None\", since nothing is synchronized"
        );
        typeudon_hir::ensure_supported!(
            mode != Some(h::BehaviourSyncMode::Continuous)
                || !matches!(field.ty.payload, Some(h::PayloadKind::NativeArray(_))),
            "synced array {name} is not supported by Continuous sync; use syncMode \"Manual\""
        );
        typeudon_hir::ensure_supported!(
            sync == h::SyncMode::None || mode != Some(h::BehaviourSyncMode::Manual),
            "synced field {name} uses {sync:?} interpolation, which cannot be used with Manual sync"
        );
        typeudon_hir::ensure_supported!(
            sync == h::SyncMode::None || interpolates(field.ty),
            "synced field {name} uses {sync:?} interpolation: only numeric fields (number, UdonInt, UdonUInt, UdonLong, UdonULong, UdonFloat) can interpolate"
        );
    }
    Ok(())
}

/// Whether a synced field of this type accepts `Linear` and `Smooth`. Why a nullable type is
/// refused: it is stored boxed, and the numeric types listed are the ones the per-mode sync rules of the credited
/// UdonSharp revision (see NOTICE, reference reading) allow to interpolate; a nullable type is not listed here.
fn interpolates(ty: h::ValueType) -> bool {
    use h::ScalarKind::{Number, Single, UdonInt, UdonLong, UdonUInt, UdonULong};
    !ty.nullable()
        && matches!(
            ty.payload,
            Some(h::PayloadKind::Scalar(
                Number | Single | UdonInt | UdonLong | UdonUInt | UdonULong
            ))
        )
}

/// Several remaining classes are rejected later, so the options are taken only when exactly one
/// declares any; picking among them here would hide that rejection.
pub fn retained_behaviour_options(
    program: &Program<'_>,
    options: &std::collections::HashMap<String, h::BehaviourOptions>,
) -> h::BehaviourOptions {
    let mut declared = program.body.iter().filter_map(|statement| match statement {
        Statement::ClassDeclaration(class) => class
            .id
            .as_ref()
            .and_then(|id| options.get(id.name.as_str())),
        _ => None,
    });
    match (declared.next(), declared.next()) {
        (Some(only), None) => only.clone(),
        _ => h::BehaviourOptions::default(),
    }
}

/// `h::placed` for a construct of the normalized program.
pub(super) fn located(
    error: anyhow::Error,
    what: &'static str,
    span: oxc_span::Span,
) -> anyhow::Error {
    let origin = h::Origin {
        start: span.start,
        end: span.end,
    };
    h::placed(error, what, origin)
}

pub(super) use crate::check::unsupported;

/// A file's `@UdonBehaviour()` class that is named otherwise is no program, and reading the file as
/// a helper module would drop it without a word. An abstract class is a base only, and a class that
/// reached this program through an import is its own module's.
fn refuse_misnamed_behaviour(
    program: &Program<'_>,
    checked: &check::CheckedSource,
    entry_classes: Option<&[String]>,
    entry: Option<&str>,
) -> Result<()> {
    let Some(entry) = entry else { return Ok(()) };
    let misnamed = program.body.iter().find_map(|statement| match statement {
        Statement::ClassDeclaration(class)
            if !class.r#abstract
                && is_behaviour_candidate(class, checked)
                && host::is_program_behaviour(class, checked)
                && !host::is_sub_behaviour(class, checked) =>
        {
            class.id.as_ref().map(|id| id.name.as_str()).filter(|name| {
                *name != entry
                    && entry_classes.is_none_or(|owned| owned.iter().any(|owned| owned == name))
            })
        }
        _ => None,
    });
    if let Some(name) = misnamed {
        typeudon_hir::ensure_supported!(
            false,
            "the @UdonBehaviour() class `{name}` is not named after its file, so it is no program: rename the file to `{name}.ts` or give the class the file's name, or, if it is only a base class, remove the decorator (and declare it abstract)"
        );
    }
    Ok(())
}

pub fn behaviour_class<'a, 'b>(
    program: &'b Program<'a>,
    checked: &check::CheckedSource,
    entry_classes: Option<&[String]>,
    entry: Option<&str>,
) -> Result<&'b Class<'a>> {
    let mut targets = Vec::new();
    for statement in &program.body {
        match statement {
            Statement::ClassDeclaration(class) => {
                // Only the entry's own classes count: a class that reached the linked program
                // through an import carries a generated name, and is its own module's program.
                let name = class.id.as_ref().map(|id| id.name.as_str());
                let owned = entry_classes.is_none_or(|entry_classes| {
                    name.is_some_and(|name| entry_classes.iter().any(|owned| owned == name))
                });
                if owned
                    && entry.is_none_or(|entry| name == Some(entry))
                    && is_behaviour_candidate(class, checked)
                    && host::is_program_behaviour(class, checked)
                {
                    targets.push(class.as_ref());
                }
            }
            Statement::FunctionDeclaration(_) | Statement::VariableDeclaration(_) => {}
            statement if typeudon_frontend_registration::shared::runs_in_module(statement) => {}
            _ => typeudon_hir::bail_unsupported!(
                "only one behaviour class, static helpers and top-level functions are supported"
            ),
        }
    }
    match targets.as_slice() {
        [only] => Ok(only),
        [] => {
            refuse_misnamed_behaviour(program, checked, entry_classes, entry)?;
            Err(NoBehaviourClass.into())
        }
        _ => typeudon_hir::bail_unsupported!(
            "a source compiled without a file declares several behaviour classes: name the entry, as a file is named after its class"
        ),
    }
}

/// The name of the class that is the program: the entry file's name, or for a source compiled in
/// memory without one, its one class that extends the base (a root with the decorator, or a
/// sub-behaviour without).
/// A helper that calls the behaviour which built it calls the program's own methods, so that
/// behaviour has to be the program.
pub fn check_behaviour_owners(
    program: &Program<'_>,
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
) -> Result<()> {
    if checked.erased.behaviour_owner_shapes.is_empty() {
        return Ok(());
    }
    let entry = entry_name(program, checked, options);
    let entry = program.body.iter().find_map(|statement| match statement {
        Statement::ClassDeclaration(class) => class
            .id
            .as_ref()
            .filter(|id| Some(id.name.as_str()) == entry)
            .map(|id| h::ShapeId(id.span.start)),
        _ => None,
    });
    typeudon_hir::ensure_supported!(
        checked
            .erased
            .behaviour_owner_shapes
            .iter()
            .all(|shape| Some(*shape) == entry),
        "a helper class that holds the behaviour which built it is supported only in that behaviour's own program: this program is another behaviour's"
    );
    Ok(())
}

/// The name of the class whose program is compiled, when one is.
pub fn entry_name<'p>(
    program: &'p Program<'_>,
    checked: &check::CheckedSource,
    options: &'p CompileOptions<'_>,
) -> Option<&'p str> {
    if let Some(name) = options.entry_name {
        return Some(name);
    }
    let mut declared = program.body.iter().filter_map(|statement| match statement {
        Statement::ClassDeclaration(class) if host::is_program_behaviour(class, checked) => {
            class.id.as_ref().map(|id| id.name.as_str())
        }
        _ => None,
    });
    match (declared.next(), declared.next()) {
        (Some(only), None) => Some(only),
        _ => None,
    }
}

pub fn optional_parameter_spans(program: &Program<'_>) -> HashSet<SourceOffset> {
    use oxc_ast_visit::Visit;
    #[derive(Default)]
    struct Parameters(HashSet<SourceOffset>);
    impl<'a> Visit<'a> for Parameters {
        fn enter_node(&mut self, kind: oxc_ast::AstKind<'a>) {
            if let oxc_ast::AstKind::Function(function) = kind {
                self.0.extend(
                    function
                        .params
                        .items
                        .iter()
                        .filter(|parameter| parameter.optional)
                        .map(|parameter| SourceOffset(parameter.span.start)),
                );
            }
        }
    }
    let mut parameters = Parameters::default();
    parameters.visit_program(program);
    parameters.0
}

// Borrowed source inventory is confined to the frontend and is consumed into owned HIR.

use crate::hir as h;
use oxc_span::GetSpan;

/// The compiler-owned functions behind `Array.prototype.flat`, by element kind.
#[derive(Clone, Copy, Default)]
struct ArrayAtHelpers {
    numbers: Option<h::FunctionId>,
    strings: Option<h::FunctionId>,
    booleans: Option<h::FunctionId>,
}

/// The functions of the helper sources that write values as JSON text.
#[derive(Clone, Copy, Default)]
struct JsonHelpers {
    string: Option<h::FunctionId>,
    numbers: Option<h::FunctionId>,
    booleans: Option<h::FunctionId>,
    strings: Option<h::FunctionId>,
    numbers_or_null: Option<h::FunctionId>,
    booleans_or_null: Option<h::FunctionId>,
    strings_or_null: Option<h::FunctionId>,
    numbers_nullable: Option<h::FunctionId>,
    booleans_nullable: Option<h::FunctionId>,
    strings_nullable: Option<h::FunctionId>,
    numbers_undefined: Option<h::FunctionId>,
    booleans_undefined: Option<h::FunctionId>,
    strings_undefined: Option<h::FunctionId>,
    number_rows: Option<h::FunctionId>,
    boolean_rows: Option<h::FunctionId>,
    string_rows: Option<h::FunctionId>,
    number_cubes: Option<h::FunctionId>,
    boolean_cubes: Option<h::FunctionId>,
    string_cubes: Option<h::FunctionId>,
    number_hypercubes: Option<h::FunctionId>,
    boolean_hypercubes: Option<h::FunctionId>,
    string_hypercubes: Option<h::FunctionId>,
}

/// What is kept beside a variable that carries a match (`check::regexp_match`).
#[derive(Clone)]
struct RegexpMatchLocals {
    /// Only a holder that mixes plain arrays and match records needs a run-time tag.
    present: Option<h::Binding>,
    binding: h::Binding,
    input: h::Binding,
    index: h::Binding,
    /// The match array as the call returned it, which the named groups are read from. Why not
    /// the array itself: the program may write its elements, which leaves `groups` as it was.
    groups: Option<h::Binding>,
    /// Holds a written value while what is kept beside it is stored.
    result: h::Binding,
    /// The named groups that every match the variable can hold has, or `None` where two of them
    /// differ.
    names: Option<Vec<(String, usize)>>,
}

impl RegexpMatchLocals {
    fn group_names(&self) -> Result<Vec<(String, usize)>> {
        self.names.clone().ok_or_else(|| {
            unsupported(
                "`groups` of a variable is read only where every match it can hold has the same \
                 named groups"
                    .to_owned(),
                oxc_span::SPAN,
            )
        })
    }
}

/// Where a receiver that is read once is held.
#[derive(Clone, Copy)]
enum SpilledReceiver {
    Local(h::BindingId),
    Module(h::BindingId),
}

/// The arm of a split generic method call that is being lowered.
struct SplitArm {
    member: SourceOffset,
    /// Where the key of each read by the key starts.
    reads: Vec<u32>,
    key: String,
}

struct Builder<'c> {
    split_arm: Option<SplitArm>,
    checked: &'c check::CheckedSource,
    generated: &'c crate::tsnormalize::Bindings,
    normalized: &'c Normalization<'c>,
    ordinary_declarations: &'c HashMap<h::FunctionId, OrdinaryDeclaration<'c>>,
    functions: HashMap<h::FunctionId, (h::CallableKind, Option<h::ShapeId>)>,
    shapes: HashSet<h::ShapeId>,
    scopes: Vec<HashMap<String, h::Binding>>,
    rejection_parameter: Option<h::BindingId>,
    deferred_reason_claims: HashMap<
        typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::ArrowFn>,
        (h::BindingId, h::ValueType),
    >,
    /// A callback call whose loop was placed before its statement, by the call's start, and the
    /// binding that holds its result.
    hoisted: HashMap<u32, h::BindingId>,
    /// The receivers of the updates being lowered that were read once into a temporary, by span,
    /// and the read of that temporary.
    /// Set where an expression whose value is discarded must still be a value, so a setter that
    /// returns nothing cannot stand there.
    value_required: bool,
    /// The methods generated for classes, which their class table entries declare.
    yielding_setters: Vec<(h::ShapeId, h::FunctionId)>,
    spilled_receivers: HashMap<(u32, u32), SpilledReceiver>,
    /// The conditions already evaluated into a temporary in front of the statement, by span.
    held_operands: HashMap<(u32, u32), h::BindingId>,
    /// The temporaries that expressions of the statement being lowered declared, which the
    /// block of that statement binds.
    pending_temporaries: Vec<(h::Binding, h::Literal)>,
    /// Hidden input and index locals reserved for a checked metadata binding, by its binding.
    regexp_match_locals:
        HashMap<typeudon_frontend_registration::site::InstancePosition, RegexpMatchLocals>,
    /// Hidden match-array locals reserved for checked groups object patterns, by pattern start.
    regexp_groups_pattern_roots:
        HashMap<typeudon_frontend_registration::site::InstancePosition, h::Binding>,
    /// Hidden per-property locals for defaulted groups destructuring entries, by target start.
    regexp_groups_default_temps:
        HashMap<typeudon_frontend_registration::site::InstancePosition, h::Binding>,
    /// How many blocks are being lowered: a temporary needs one to bind it.
    temporary_scopes: u32,
    /// See `h::ModuleOrigins::frozen`.
    frozen_arrays: Vec<h::BindingId>,
    /// Whether the initializer of a variable of the module is being lowered, whose temporaries are
    /// variables of the module declared before it.
    module_initializer: bool,
    /// The functions made to hold the statements of a module.
    module_statement_functions: h::HashSet<h::FunctionId>,
    /// The receiver and key of a record read by a key with effects, held in locals before the
    /// statement, by the start of the key.
    /// Set while the loops of a guarded branch are hoisted.
    in_guarded_branch: bool,
    /// Receiver and key snapshots named by the exact checked selection.
    record_key_locals: HashMap<
        typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::Expr>,
        (h::Binding, h::Binding),
    >,
    /// Set around the walk of the left operand of a `+` whose right operand has an effect: the
    /// text of an array there is made after that effect, so it is not hoisted in front of it.
    text_after_effects: bool,
    /// The calls of Promise executors' resolving functions, by where each starts.
    executor_calls:
        HashMap<typeudon_frontend_registration::site::InstancePosition, check::ResolverCall>,
    /// Where the author raises an error; lowering raises others at the author's positions.
    authored_raises: HashSet<(u32, u32)>,
    modules: HashMap<SourceOffset, h::Binding>,
    /// Generated operands have no source offset. Their Oxc symbols identify
    /// the distinct module slots even when several occupy the same statement.
    module_operands: HashMap<oxc_semantic::SymbolId, h::BindingId>,
    next_binding: u32,
    /// The classes that type a binding this lowering created.
    bound_shapes: h::HashSet<h::ShapeId>,
    next_expr: u32,
    /// The start of a postfix update whose value nothing reads.
    unused_update: Option<u32>,
    /// The expression statement being lowered is an `await`, not yet reached.
    statement_awaits: bool,
    /// Nothing reads the value of the `await` whose operand is being lowered.
    await_unread: bool,
    /// What lowering found the program to need.
    pub(super) demands: typeudon_hir::DemandSet,
    /// The lowered expressions whose source type includes `undefined`.
    absent_exprs: HashSet<h::ExprId>,
    permutation_stores: HashSet<h::ExprId>,
    checked_direct_calls: h::CheckedDirectCalls,
    present_exprs: HashSet<h::ExprId>,
    asserted_reads: HashSet<h::ExprId>,
    filled_reads: HashSet<h::ExprId>,
    /// The sites of `asserted_field_reads` whose read is in `asserted_reads`.
    marked_record_reads: HashSet<
        typeudon_frontend_registration::site::Site<
            typeudon_frontend_registration::site::MemberName,
        >,
    >,
    captured_narrowed_reads: HashSet<h::ExprId>,
    capture_creations: HashMap<h::ExprId, u32>,
    capture_parameters: HashMap<h::BindingId, h::CaptureEntry>,
    source_parameters: HashSet<h::BindingId>,
    written_calls: HashSet<h::ExprId>,
    narrowed_field_reads: HashSet<h::ExprId>,
    literals: h::LiteralReads,
    ordinary_constant_bindings:
        HashMap<h::BindingId, (oxc_allocator::Address, h::constant::Constant)>,
    /// The reads lowered as tests of which arm the value is: what they give is read from the value,
    /// whatever its type says.
    arm_reads: std::collections::HashSet<oxc_span::Span>,
    tested_types: HashMap<h::ExprId, h::ValueType>,
    unity_reads: HashSet<h::ExprId>,
    captured_unity_reads: HashSet<h::ExprId>,
    read_references: HashMap<h::ExprId, u64>,
    suspensions: HashSet<h::ExprId>,
    /// Why a receiver is exempt from the projection of its variable: the union's helper takes the union's view.
    unprojected: Option<u32>,
    /// The wrappers of a conditional-spread branch are copied as the arm's own record, not as
    /// the union view the branch is coerced to when it is the conditional's value.
    skip_view_coercions: Vec<crate::check::SourceSpan>,
    /// The start of the optional call through an interface that a statement discards: it is then
    /// lowered to its helper call, and `optional_void_test` holds the test it runs under.
    discards_optional_call: Option<u32>,
    /// The start and end of the call that a statement makes and drops the value of. Why both
    /// ends: `a.b().c()` starts where `a.b()` does.
    discarded_call: Option<(u32, u32)>,
    optional_void_test: Option<h::Expr>,
    property_projecting: Vec<u32>,
    tuple_rows: HashMap<h::ExprId, usize>,
    operand_types: HashMap<h::ExprId, h::ValueType>,
    target_types: HashMap<h::ExprId, h::ValueType>,
    /// The destructuring roots whose source is a fixed tuple, by binding, with its length.
    tuple_roots: HashMap<h::BindingId, usize>,
    /// The array and the position of each snapshot iterator of a `Set`, by the start of its
    /// declaration.
    set_iterators: HashMap<SourceOffset, (h::Binding, h::Binding)>,
    /// Those of `set_iterators` that walk an array.
    array_iterator_locals: HashMap<SourceOffset, set_iterators::ReservedArray>,
    /// The source, values and element shapes of each held `Map.entries()` iterator.
    map_iterator_entries: HashMap<SourceOffset, set_iterators::MapEntryIterator>,
    /// What the iterators of arrays declared by the statement being lowered require of them.
    /// Left over at the end for a declaration that no statement holds, which is refused.
    iterator_requirements: Vec<h::Stmt>,
    /// The set, log and position table of each set that changes while an iterator is held, by the
    /// start of its declaration. Why not found by name: a block may shadow the name at a `next()`.
    live_states: HashMap<SourceOffset, live_sets::LiveSet>,
    /// The `done` and element locals of the held results by the start of their declaration, with
    /// the declaration of their iterator.
    set_results: HashMap<SourceOffset, (h::Binding, h::Binding, SourceOffset)>,
    next_stmt: u32,
    /// Exact checked constructor context while its body is lowered, with its receiver binding.
    active_receiver_initializer: Option<(SourceOffset, h::BindingId)>,
    receiver_initializers: HashMap<h::FunctionId, h::ReceiverInitializations>,
    /// Local receiver reads emitted by the shared identifier constructor, for this body only.
    receiver_reads: HashSet<h::ExprId>,
    /// Exact operation expressions emitted by the call/store constructors and not yet consumed
    /// by the statement that evaluates them.
    receiver_operations: HashMap<h::ExprId, crate::tsnormalize::NormalizedReceiverInitialization>,
    consumed_super_sites: HashSet<
        typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::Expr>,
    >,
    /// Synthetic path endings requiring proof independently of their own insertion.
    assumed_ends: HashSet<h::StmtId>,
    never_bindings: HashSet<h::BindingId>,
    /// The direct project calls for which the source checker claimed a non-returning result.
    nonreturning_calls: HashSet<h::FunctionId>,
    /// The `const` locals that hold a bigint literal, with the literal: the operand of a division,
    /// a power or a shift, whose value the helpers need at compile time.
    bigint_constants: HashMap<h::BindingId, h::Literal>,
    /// The locals initialized by an array element read, with the shape they hold: the
    /// element may be absent, so a member read through the local is checked.
    /// See `CompileOptions::ask_printer_for_conversions`.
    ask_printer_for_conversions: bool,
    current_shape: Option<h::ShapeId>,
    /// Whether a constructor, with its field initializers, is being lowered.
    constructing: bool,
    /// The compiled behaviour class: the only behaviour class whose value `this` is.
    behaviour_shape: h::ShapeId,
    /// Synchronous event targets by source name, with the ABI label when exported.
    event_targets: HashMap<String, assembly::EventTarget>,
    /// What runs where the code of a class above the selected one calls a method that a class
    /// below it overrides.
    overrides: HashMap<h::FunctionId, h::FunctionId>,
    /// A field that a `declare` field of a class below restates, by the identity of the restating
    /// declaration: the field it stands for.
    field_aliases: HashMap<h::FieldId, h::FieldId>,
    /// The accessors of a class above the selected one whose property a class below it declares
    /// with the other half only: JavaScript leaves this half undefined for the program.
    undefined_halves: HashSet<h::FunctionId>,
    /// The function that prints a `Number`, when the linked source declares it.
    number_text: Option<h::FunctionId>,
    /// The function that implements `toFixed`, when the linked source declares it.
    number_fixed: Option<h::FunctionId>,
    /// The functions that implement `toExponential` and `toPrecision`, when the source declares them.
    number_exponential: Option<h::FunctionId>,
    /// The function that implements `parseInt` with a power-of-two radix, when the source declares it.
    number_parse_int: Option<h::FunctionId>,
    /// The function that implements `toString(radix)`, when the source declares it.
    number_radix: Option<h::FunctionId>,
    regexp_test: Option<h::FunctionId>,
    /// The matchers written for constant patterns, by name.
    regexp_matchers: HashMap<String, h::FunctionId>,
    regexp_test_groups: Option<h::FunctionId>,
    regexp_at_start: Option<h::FunctionId>,
    regexp_match: Option<h::FunctionId>,
    regexp_match_groups: Option<h::FunctionId>,
    regexp_match_at_start: Option<h::FunctionId>,
    regexp_held: Option<h::FunctionId>,
    regexp_match_first: Option<h::FunctionId>,
    regexp_match_first_optional: Option<h::FunctionId>,
    regexp_match_all: Option<h::FunctionId>,
    regexp_match_all_optional: Option<h::FunctionId>,
    regexp_match_all_starts: Option<h::FunctionId>,
    regexp_find_all: Option<h::FunctionId>,
    regexp_search: Option<h::FunctionId>,
    regexp_search_groups: Option<h::FunctionId>,
    regexp_replace: Option<h::FunctionId>,
    regexp_replace_groups: Option<h::FunctionId>,
    regexp_replace_at_start: Option<h::FunctionId>,
    regexp_split: Option<h::FunctionId>,
    regexp_split_groups: Option<h::FunctionId>,
    regexp_split_optional: Option<h::FunctionId>,
    regexp_value_shape: Option<h::ShapeId>,
    regexp_value_constructor: Option<h::FunctionId>,
    regexp_value_test: Option<h::FunctionId>,
    regexp_value_exec: Option<h::FunctionId>,
    regexp_value_exec_index: Option<h::FunctionId>,
    regexp_value_methods: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    regexp_value_setters: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    regexp_value_replace: Option<h::FunctionId>,
    regexp_value_replace_fn: Option<h::FunctionId>,
    regexp_value_replace_all_fn: Option<h::FunctionId>,
    regexp_value_replace_all: Option<h::FunctionId>,
    regexp_value_split: Option<h::FunctionId>,
    regexp_value_match: Option<h::FunctionId>,
    regexp_value_match_global: Option<h::FunctionId>,
    regexp_value_match_all: Option<h::FunctionId>,
    regexp_value_search: Option<h::FunctionId>,
    regexp_constants: HashMap<
        typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::CallExpr>,
        crate::check::ConstantPattern,
    >,
    regexp_constructor_strings: HashMap<u32, (String, String)>,
    /// The function that implements `bigint.toString(radix)`, when the source declares it.
    bigint_radix: Option<h::FunctionId>,
    number_precision: Option<h::FunctionId>,
    /// The function that implements `parseFloat`, when the source declares it.
    number_parse: Option<h::FunctionId>,
    /// The function that implements `Number(text)` and `+text`, when the source declares it.
    number_from_string: Option<h::FunctionId>,
    string_pad: Option<h::FunctionId>,
    string_replace: Option<h::FunctionId>,
    object_is_number: Option<h::FunctionId>,
    relative_position: Option<h::FunctionId>,
    string_replace_all: Option<h::FunctionId>,
    string_code_point: Option<h::FunctionId>,
    string_chars: Option<h::FunctionId>,
    string_char_codes: Option<h::FunctionId>,
    math_composed: Vec<(h::MathIntrinsic, h::FunctionId)>,
    /// The functions that write a string and arrays as JSON text, when the source declares them.
    json: JsonHelpers,
    array_at: HashMap<&'static str, h::FunctionId>,
    array_flat: ArrayAtHelpers,
    /// The `<identity>#<Class>(` each class reached only as a type has as its type id's prefix.
    type_id_prefixes: &'c [(String, crate::TypeIdPrefix)],
    /// The behaviour classes that carry `@UdonBehaviour`, by the linker's name.
    root_classes: &'c [String],
    async_peer_calls: bool,
    sync_peer_calls: bool,
    async_peer_fields: HashSet<h::FieldId>,
    /// The program a `@SubBehaviour` field built with arguments holds, by the field's name.
    sub_programs: &'c [(String, String, String)],
    /// The interfaces the compiled class exports wrappers for: only these may be stood for by
    /// its own handle. The identities are those of the wrappers the class really emits, since the
    /// callee's callback checks the segment those wrappers make.
    own_interface_exports: HashSet<String>,
    /// The sync mode the class's decorator states; `None` when it states none.
    behaviour_sync_mode: Option<h::BehaviourSyncMode>,
    /// The function that calls a method of another behaviour, once per class and method.
    behaviour_calls: HashMap<(String, String), calls::BehaviourCallFunction>,
    /// The loop each `UdonList` callback lowers to and the binding that holds the list it walks,
    /// checked once the program exists (`list_alias`).
    list_callback_loops: Vec<(h::StmtId, h::BindingId)>,
    /// See `Pending::sort_loops`.
    sort_loops: Vec<(h::StmtId, h::BindingId)>,
    sort_comparisons: Vec<(h::StmtId, h::BindingId)>,
    /// The functions among `behaviour_calls` that check a behaviour handle and return it.
    /// The locals initialized by an array element read, which may be absent: their text is
    /// "undefined" then, without a call of `toString`.
    element_locals: HashSet<h::BindingId>,
    /// The functions `element_text` made, with the type of the element each takes.
    element_texts: HashMap<h::FunctionId, h::ValueType>,
    /// The functions among `behaviour_calls` that call a method of another behaviour.
    behaviour_call_helpers: HashSet<h::FunctionId>,
    behaviour_call_abis: HashMap<h::FunctionId, h::BehaviourCallAbi>,
    owner_reference_targets: HashMap<h::ViewId, HashMap<h::ViewMemberId, h::ViewTarget>>,
    handover_candidates: Vec<h::HandoverCandidate>,
    /// The helpers among those that throw when the callee left a string or array result null.
    checked_results: HashSet<h::FunctionId>,
    /// The labeled loops being lowered, innermost last, and how many loops and switches enclose
    /// the statement being lowered.
    labels: Vec<labeled::Label>,
    breakables: usize,
    /// The callback body being expanded into its method's loop, when a `return` in it leaves
    /// early: where the returned value goes.
    callback_return: Option<callback_body::ReturnTarget>,
    /// The callables with a rest parameter: the position of it, and the array it receives.
    rest_parameters: HashMap<h::FunctionId, (usize, h::ArrayElementKind)>,
    /// The spread arguments of the call being lowered: their position in its argument list, and
    /// the array each spreads.
    spreads: Vec<(usize, h::Expr)>,
    /// Whether the call being lowered spread a tuple into positions, which only a call of a
    /// project function may do: a host call checks its arity on the written arguments.
    tuple_spread_expanded: bool,
    /// What the callable whose body is being lowered returns.
    body_return: h::ReturnKind,
    /// How many `try` statements with a `finally` the statement being lowered is inside, in their
    /// body or `catch` (a `return` in the `finally` itself is not run through it again).
    finalizing: usize,
    /// The flag of the function being lowered that marks a returned `Promise.resolve(value)`
    /// whose adoption waits are still owed, once one was lowered, and how many were.
    adoption: Option<h::Binding>,
    adopting_returns: usize,
    step: Option<for_await::Step>,
    /// How many `try` statements the statement being lowered is inside, whichever block.
    tries: usize,
    /// The Promises returned inside `try`, whose adoption the outermost `try` owes once it has
    /// been left, and how many such returns were lowered.
    returned: Vec<labeled::ReturnedCell>,
    cell_returns: usize,
    /// The locals that hold the receiver of a tag read of more than two arms where no statement can
    /// hold a constant, until the function being lowered takes them into its body.
    tag_receivers: Vec<h::Binding>,
    /// The objects a `JSON.stringify` writes by the record a function returns, which the lowering
    /// writes once every function is lowered (`json_made`).
    json_made: Vec<calls::DeferredJsonMade>,
    /// The questions about an object's keys, answered with the same facts.
    deferred_keys: Vec<calls::DeferredKeys>,
    /// The classes a test of a view answered from the keys of their layout.
    class_keys_relied_on: Vec<crate::check::ListedClass>,
    /// In the body of a JSON writer, the locals that hold the records being written of each
    /// shape that holds itself.
    json_open: Vec<(h::ShapeId, h::Binding)>,
    /// The record shapes of which this program builds an object by copying the keys of another
    /// (`ShapeFacts::copied`), whose key order the writers therefore do not know.
    copied_shapes: HashSet<h::ShapeId>,
    /// The next identity in the shared namespace for callable helpers materialized after lowering.
    next_deferred_callable: u32,
    /// The constructors that must assign the fields of an instance first, in declaration order,
    /// for the text written from its class to have the keys in order (`json_constructors`).
    json_constructed: Vec<calls::ConstructorOrder>,
    /// The text `JSON.stringify(this)` writes for each class below the class of the method, by
    /// the span of the call (`Objects::json_this`).
    json_this: h::HashMap<(u32, u32), Vec<(h::ShapeId, h::ExprKind)>>,
    /// The `x instanceof this` tests of static members lowered so far
    /// (`Objects::static_this_tests`).
    static_this_tests: h::HashMap<(u32, u32), h::StaticThisTest>,
    /// The writer of each distinct object already deferred, so a shape delegated to from
    /// several arms of a tagged writer has one writer, not one per arm: without this, tagged
    /// nesting multiplies writers by the arm counts at every depth.
    json_writers: Vec<(check::JsonMade, h::FunctionId)>,
    /// The rows writer of each distinct checked array element plan already deferred.
    json_rows_writers: Vec<(check::JsonRows, h::FunctionId)>,
    /// Deferred key queries whose answer waits for the prepared program's shared proof.
    pending_keys: Vec<calls::key_lists::PendingKeyQuery>,
    /// Deferred JSON record writers whose order waits for the same proof.
    pending_json: Vec<calls::json_made::PendingJsonWriter>,
}
impl Builder<'_> {
    // These helpers may reference one another before assembly can insert their bodies. Reserve
    // them here rather than counting the entries of individual deferred maps.
    fn reserve_deferred_callable(&mut self) -> Result<h::FunctionId> {
        let id = self.next_deferred_callable;
        typeudon_hir::ensure_supported!(
            id >= typeudon_hir_passes::split_entries::SYNTHETIC_FUNCTIONS,
            "no deferred callable identity remains"
        );
        self.next_deferred_callable -= 1;
        Ok(h::FunctionId(id))
    }

    fn binding(&mut self, name: &str, ty: h::ValueType, mutable: bool) -> h::Binding {
        if let Some(h::PayloadKind::Object(shape)) = ty.payload {
            self.bound_shapes.insert(shape);
        }
        let id = h::BindingId(self.next_binding);
        self.next_binding += 1;
        h::Binding {
            id,
            name: name.into(),
            declared: ty,
            mutable,
            generated: false,
            label_jump_flag: false,
        }
    }
    fn lookup(&self, name: &str) -> Result<h::Binding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name))
            .cloned()
            .ok_or_else(|| anyhow::anyhow!("unbound local {name}"))
    }
    fn origin(span: oxc_span::Span) -> h::Origin {
        h::Origin {
            start: span.start,
            end: span.end,
        }
    }
}

/// The helpers of `STRING_TEXT_SOURCE` behind `Math.cbrt`, `log2`, `expm1`, `log1p`, `asinh`,
/// `acosh` and `atanh`, and the folds over the array of a spread call's arguments (`Max` and `Min`
/// have no other helper), by the function each implements.
const COMPOSED_MATH_HELPERS: [(&str, h::MathIntrinsic); 9] = [
    ("__typeudon_math_cbrt", h::MathIntrinsic::Cbrt),
    ("__typeudon_math_log2", h::MathIntrinsic::Log2),
    ("__typeudon_math_expm1", h::MathIntrinsic::Expm1),
    ("__typeudon_math_log1p", h::MathIntrinsic::Log1p),
    ("__typeudon_math_asinh", h::MathIntrinsic::Asinh),
    ("__typeudon_math_acosh", h::MathIntrinsic::Acosh),
    ("__typeudon_math_atanh", h::MathIntrinsic::Atanh),
    ("__typeudon_math_max_of", h::MathIntrinsic::Max),
    ("__typeudon_math_min_of", h::MathIntrinsic::Min),
];

fn composed_math_intrinsic(name: &str) -> Option<h::MathIntrinsic> {
    COMPOSED_MATH_HELPERS
        .iter()
        .find(|(helper, _)| *helper == name)
        .map(|(_, intrinsic)| *intrinsic)
}
