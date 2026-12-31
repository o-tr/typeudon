//! The `finally` blocks of generators, each of which may throw, leave or run code of the project.

use super::*;

/// Records every `finally` block of a generator: the generator expansion asks about the cleanups it
/// copies. Why not prove any of them harmless here: no shared decision says yet whether a block can
/// throw, leave or run code.
pub(super) fn collect(nodes: &[P<Node>], source: &str, checked: &mut CheckedSource) {
    for block in nodes
        .iter()
        .filter(|node| node.kind() == Kind::TryStatement)
        .filter_map(|node| node.as_try_statement().finally_block())
    {
        if crate::check::value_flow::running_code(block).is_some_and(held_generators::is_generator)
            && let Some(site) = crate::site::Site::of_tsrs_node(source, block)
        {
            checked.host_calls.throwing_cleanups.insert(site);
        }
    }
}
