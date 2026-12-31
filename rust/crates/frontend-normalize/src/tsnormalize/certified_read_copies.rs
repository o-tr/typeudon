//! Exact read-allocation lineage for semantic AST copies. The normalizer may opt in only
//! after establishing that evaluation and lexical meaning are preserved. A lineage is not
//! a value or a binding proof: the final tree must establish those independently.
use super::*;
use oxc_allocator::{Address, CloneIn, GetAddress, UnstableAddress};
use oxc_ast_visit::Visit;

#[derive(Default)]
pub(super) struct ReadCopies {
    edges: std::vec::Vec<Edge>,
}

/// An immutable function holder and its actual authored initializer allocation.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(super) struct HeldHome(Address, Address, Option<Address>, HeldKind);

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(super) enum HeldKind {
    Module,
    Local,
    HoistedModule,
}

impl HeldHome {
    pub(super) fn of(declaration: &VariableDeclarator<'_>, kind: HeldKind) -> Option<Self> {
        let (
            BindingPattern::BindingIdentifier(binding),
            Some(Expression::ArrowFunctionExpression(arrow)),
        ) = (&declaration.id, &declaration.init)
        else {
            return None;
        };
        Some(Self(binding.address(), arrow.address(), None, kind))
    }

    /// Exact authored module function declaration and body allocations, not its source spelling.
    pub(super) fn hoisted(function: &oxc_allocator::Box<'_, Function<'_>>) -> Option<Self> {
        let id = function.id.as_ref()?;
        let body = function.body.as_ref()?;
        function.is_declaration().then_some(Self(
            // The identifier is an inline field of this retained arena function box.
            id.unstable_address(),
            function.address(),
            Some(body.address()),
            HeldKind::HoistedModule,
        ))
    }
}

struct Edge {
    original: Address,
    copied: Address,
    home: Option<HeldHome>,
}

#[derive(Default)]
struct Reads(std::vec::Vec<Address>);

impl<'a> Visit<'a> for Reads {
    fn visit_identifier_reference(&mut self, read: &IdentifierReference<'a>) {
        self.0.push(read.unstable_address());
    }
}

impl ReadCopies {
    /// The pairing is produced by this very CloneIn operation, not by matching detached
    /// trees, source offsets, identifier names, or semantic IDs. The identical structural
    /// traversal is over the original and its unmodified deep copy in the same arena.
    pub(super) fn clone_body<'a>(
        &mut self,
        source: &oxc_allocator::Box<'a, FunctionBody<'a>>,
        allocator: &'a Allocator,
    ) -> oxc_allocator::Box<'a, FunctionBody<'a>> {
        self.clone_tree(source, allocator, None, |visitor, body| {
            visitor.visit_function_body(body)
        })
    }

    /// A template body copy of the actual held initializer. The original lexical home will
    /// be authenticated against the pre-normalization tree before any edge can carry a value.
    pub(super) fn clone_held_body<'a>(
        &mut self,
        declaration: &VariableDeclarator<'a>,
        kind: HeldKind,
        allocator: &'a Allocator,
    ) -> Option<ArrowFunctionBody<'a>> {
        let home = HeldHome::of(declaration, kind)?;
        let Some(Expression::ArrowFunctionExpression(arrow)) = &declaration.init else {
            return None;
        };
        Some(
            self.clone_tree(&arrow.body, allocator, Some(home), |visitor, body| {
                visitor.visit_arrow_function_body(body)
            }),
        )
    }

    pub(super) fn clone_hoisted_body<'a>(
        &mut self,
        function: &oxc_allocator::Box<'a, Function<'a>>,
        allocator: &'a Allocator,
    ) -> Option<oxc_allocator::Box<'a, FunctionBody<'a>>> {
        let home = HeldHome::hoisted(function)?;
        Some(self.clone_tree(
            function.body.as_ref()?,
            allocator,
            Some(home),
            |visitor, body| visitor.visit_function_body(body),
        ))
    }

    /// Copy a template selected by the rewrite's actual destination lexical proof. This
    /// cannot grant a value to a template whose earlier lineage was unproved.
    pub(super) fn clone_expression<'a>(
        &mut self,
        source: &Expression<'a>,
        allocator: &'a Allocator,
    ) -> Expression<'a> {
        self.clone_tree(source, allocator, None, |visitor, expression| {
            visitor.visit_expression(expression)
        })
    }

    fn clone_tree<'a, T: CloneIn<'a, Cloned = T>>(
        &mut self,
        source: &T,
        allocator: &'a Allocator,
        home: Option<HeldHome>,
        visit: impl Fn(&mut Reads, &T),
    ) -> T {
        let copy = source.clone_in(allocator);
        let mut original_reads = Reads::default();
        let mut copied_reads = Reads::default();
        visit(&mut original_reads, source);
        visit(&mut copied_reads, &copy);
        if original_reads.0.len() == copied_reads.0.len() {
            self.edges
                .extend(original_reads.0.into_iter().zip(copied_reads.0).map(
                    |(original, copied)| Edge {
                        original,
                        copied,
                        home,
                    },
                ));
        }
        copy
    }

    /// Transfer only original authenticated receipts along actual issued clone edges. An
    /// unproved original contributes nothing. Conflicting or self edges are fail-closed,
    /// including any downstream copies of those destinations.
    pub(super) fn extend<T: Clone>(
        &self,
        witnesses: &mut HashMap<Address, T>,
        homes: &HashSet<HeldHome>,
    ) {
        let mut destinations = HashSet::default();
        let mut invalid = HashSet::default();
        for edge in &self.edges {
            let (old, new) = (edge.original, edge.copied);
            if old == new
                || !destinations.insert(new)
                || witnesses.contains_key(&new)
                || edge.home.is_some_and(|home| !homes.contains(&home))
            {
                invalid.insert(new);
            }
        }
        for edge in &self.edges {
            let (old, new) = (edge.original, edge.copied);
            if invalid.contains(&new) || invalid.contains(&old) {
                invalid.insert(new);
            } else if let Some(witness) = witnesses.get(&old).cloned() {
                witnesses.insert(new, witness);
            }
        }
        for address in invalid {
            witnesses.remove(&address);
        }
    }
}
