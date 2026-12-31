//! What the registration of the whole text decided of layouts and views, handed to the
//! registrations of its generic copies.
//!
//! A copy lays out the types of its own checker, so a layout or a view cannot be handed over as a
//! type. What can be is the place that gave it: the primary registration keeps one node for each
//! type it laid out, viewed, built or instantiated, and a copy asks its checker about those nodes and its own
//! instead of about the whole text. The layouts keep their numbers through `RecordSeed::keys`.
//! An answer that follows from many nodes at once is handed over itself.
use super::*;
use crate::hir::ViewId;
use std::borrow::Cow;
use tsrs_ast::{Kind, Node};
use tsrs_checker::Type;
use tsrs_core::P;

/// A node by position and kind, which every registration of one text shares.
pub(super) fn position(node: P<Node>) -> (u32, Kind) {
    use crate::files::GlobalPosition as _;
    (node.global_pos().unwrap_or(u32::MAX), node.kind())
}

/// The names of the properties that something in the text writes.
#[derive(Clone, Debug, Default)]
pub struct WrittenNames {
    pub(super) names: HashSet<String>,
    /// A store whose receiver has no declared type may reach any property.
    pub(super) any: bool,
}

impl WrittenNames {
    pub(super) fn holds(&self, name: &str) -> bool {
        self.any || self.names.contains(name)
    }
}

#[derive(Clone, Debug, Default)]
pub struct LayoutDecisions {
    nodes: HashSet<(u32, Kind)>,
    pub(super) written: WrittenNames,
    /// Whether a construction does not name its class (`Constructions::complete`).
    pub(super) unnamed_construction: bool,
    /// The views kept for a type that no constructed class implements.
    pub(super) unconstructed: HashSet<ViewId>,
    /// The type declarations that `views::classify` gave a view: a class instance or a behaviour's
    /// `this` is given to the type, or it declares methods that no constructed class implements.
    viewed: HashSet<(u32, Kind)>,
}

impl LayoutDecisions {
    pub(super) fn keep(&mut self, node: P<Node>) {
        self.nodes.insert(position(node));
    }

    pub(super) fn view(&mut self, declaration: P<Node>) {
        self.viewed.insert(position(declaration));
    }

    /// Whether values of the type that `declaration` declares are held through a view.
    pub fn is_viewed(&self, declaration: P<Node>) -> bool {
        self.viewed.contains(&position(declaration))
    }

    /// Runs `types` on each node, and keeps the first node that gives each type.
    pub(super) fn first_of_each(
        &mut self,
        nodes: &[P<Node>],
        mut types: impl FnMut(&[P<Node>]) -> Vec<P<Type>>,
    ) -> Vec<P<Type>> {
        let mut seen = HashSet::default();
        let mut all = Vec::new();
        for node in nodes {
            let given = types(std::slice::from_ref(node));
            if given.iter().filter(|&&ty| seen.insert(ty)).count() > 0 {
                self.keep(*node);
            }
            all.extend(given);
        }
        all
    }
}

/// The nodes that a registration asks about for its layouts and views: all of them, or for a copy
/// its own and those that decided one for the whole text.
pub(super) struct ReadNodes<'n> {
    pub(super) carried: Option<std::sync::Arc<LayoutDecisions>>,
    pub(super) nodes: Cow<'n, [P<Node>]>,
    pub(super) source_nodes: Cow<'n, [P<Node>]>,
    pub(super) record_nodes: Cow<'n, [P<Node>]>,
}

impl<'n> ReadNodes<'n> {
    pub(super) fn of(
        input: &'n source::SourceInventory<'_>,
        checked: &CheckedSource,
        instance: bool,
    ) -> Self {
        let seed = checked.object_facts.record_seed.as_ref();
        let carried = seed.filter(|_| instance).map(|seed| seed.decisions.clone());
        let own: HashSet<P<Node>> = input
            .registered_nodes
            .iter()
            .chain(&input.appended_records)
            .copied()
            .collect();
        // Why all of a slice: the node that was kept for a type may be one that the slice lacks,
        // and what it does hold is what the copy reaches.
        let whole = seed.is_some_and(|seed| seed.sliced);
        let read = |nodes: &'n [P<Node>]| match &carried {
            Some(carried) if !whole => nodes
                .iter()
                .copied()
                .filter(|node| own.contains(node) || carried.nodes.contains(&position(*node)))
                .collect(),
            _ => Cow::Borrowed(nodes),
        };
        let (nodes, source_nodes) = (read(&input.nodes), read(&input.source_nodes));
        let record_nodes = read(&input.record_nodes);
        Self {
            carried,
            nodes,
            source_nodes,
            record_nodes,
        }
    }
}
