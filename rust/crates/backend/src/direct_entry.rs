use crate::hir::{flow::Index, *};

/// Whether nothing in the program calls or constructs the sole entry. Dormant definitions and
/// dead branches still require an outlined target. Ready objects' initialisers are not asked: the
/// walk this replaces never entered them.
pub(super) fn unreferenced(program: &Program, index: &Index) -> bool {
    let entry = program.sole_entry();
    !program
        .functions
        .keys()
        .any(|function| index.callees(*function).contains(&entry))
        && !index
            .module_calls()
            .iter()
            .chain(index.initialiser_calls())
            .any(|site| site.callee == entry)
}
