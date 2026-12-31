//! The compiler's helper sources are linked whole, and a program calls a few of their functions.
use crate::analysis::call_graph;
use crate::hir::{FunctionId, HashSet, Program, ViewMember, ViewTarget, flow::Index};

/// The functions the initializers outside any function call: those of behaviour fields, of
/// persistent objects and of ready objects' fields. Why not the call graph's roots alone: they
/// are the events and the module initializers, which leave these out.
pub(super) fn initializer_calls<'a>(index: &'a Index<'_>) -> impl Iterator<Item = FunctionId> + 'a {
    index
        .initialiser_calls()
        .iter()
        .chain(index.ready_calls())
        .map(|site| site.callee)
}

/// View contracts retain identities even where a dispatch is not directly called. In particular,
/// a generated method may implement a user view, so absence of a direct call alone is not enough
/// to remove it. Constructors likewise remain referenced by object-layout metadata.
fn metadata_roots(program: &Program) -> impl Iterator<Item = FunctionId> + '_ {
    let members = program
        .objects
        .views
        .values()
        .flat_map(|view| {
            view.members.values().flat_map(|member| match member {
                ViewMember::Field { get, set, .. } => [Some(*get), *set],
                ViewMember::Method {
                    function, present, ..
                } => [Some(*function), *present],
            })
        })
        .flatten();
    let implementations = program
        .objects
        .views
        .values()
        .flat_map(|view| {
            view.implementations
                .values()
                .flat_map(|members| members.values())
                .flat_map(|target| match target {
                    ViewTarget::Field(_) | ViewTarget::FieldCall(_) | ViewTarget::Absent => {
                        [None, None]
                    }
                    ViewTarget::Method(function)
                    | ViewTarget::Getter(function)
                    | ViewTarget::Setter(function) => [Some(*function), None],
                    ViewTarget::Accessors { getter, setter } => [Some(*getter), Some(*setter)],
                })
        })
        .flatten();
    members
        .chain(implementations)
        .chain(program.objects.constructors.values().copied())
        // A view with no constructed implementation has no lowered dispatch.
        .filter(|id| program.functions.contains_key(id))
}

/// Removes the functions among `helpers` (the declarations of the linked helper sources) that
/// nothing in the program can call.
/// Why here and not by linking less text: which helpers a program needs is known only once it is
/// lowered, and a body that stays is validated, analyzed and emitted like any other, which was
/// most of the time of compiling a program that prints one number.
/// Why only helpers: a function the author wrote is validated even when nothing calls it, so that
/// an unsupported construct in it is still reported.
pub fn unlink_unreached(program: &mut Program, helpers: &HashSet<FunctionId>) {
    if helpers.is_empty() {
        return;
    }
    let index = Index::build(program);
    let calls = call_graph::view(program, &index);
    // The emitter calls these without a call expression in the IR: a template or a concatenation
    // prints a number, a spread splits a string, a bigint operator is a call only once emitted,
    // and so is the number parser that `Number` of a bigint calls, which the checker saw.
    let implicit = program
        .number_text
        .into_iter()
        .chain(program.number_integer_text)
        .chain(program.string_chars)
        .chain(
            program
                .number_from_string
                .filter(|_| program.number_of_bigint),
        )
        .chain(
            program
                .bigint_helpers
                .into_iter()
                .flat_map(typeudon_hir::BigIntHelpers::functions),
        );
    let written = program
        .functions
        .keys()
        .copied()
        .filter(|function| !helpers.contains(function));
    let initialized = initializer_calls(&index);
    let reached = calls.reachable_from(
        written
            .chain(implicit)
            .chain(initialized)
            .chain(metadata_roots(program)),
    );
    let called =
        |function: FunctionId| reached.contains(&function) || calls.entry_reachable(function);
    program
        .functions
        .retain(|function, _| !helpers.contains(function) || called(*function));
    // A reference to a helper that is gone would name no function.
    for link in [
        &mut program.number_fixed,
        &mut program.number_exponential,
        &mut program.number_precision,
        &mut program.number_radix,
        &mut program.bigint_radix,
        &mut program.number_parse,
        &mut program.number_from_string,
    ] {
        link.take_if(|function| !called(*function));
    }
}
