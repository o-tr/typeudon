use super::*;

/// The local bindings some assignment or update writes after their declaration. A `let` outside
/// this set is never written again, so it can be treated as a `const`.
pub(super) fn analyze(index: &hir::flow::Index<'_>) -> HashSet<BindingId> {
    index.locals_written_after_declaration().collect()
}
