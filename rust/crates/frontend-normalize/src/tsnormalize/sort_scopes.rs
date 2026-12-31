//! What the two sort passes share: the names a body that moves reads, and the scopes at the place
//! it moves to.
use super::lexical_identity::resolved_symbol;
use super::*;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::Visit;

/// Whether a body reads nothing that means something else where it moves to, and the names it
/// reads outside its own scope, each with the actual symbol it means (none for a global).
pub(super) struct Reads<'s> {
    scoping: &'s Scoping,
    pub(super) ok: bool,
    /// The function that moves, when it may be a nested one: a local read from outside it then
    /// stays behind.
    moving: Option<ScopeId>,
    scopes: std::vec::Vec<Option<ScopeId>>,
    captures: std::vec::Vec<Address>,
    names: std::vec::Vec<(String, Option<SymbolId>)>,
}

/// The free names and actual enclosing-local occurrences that need a move proof.
pub(super) struct FreeReads {
    pub(super) captures: std::vec::Vec<Address>,
    names: std::vec::Vec<(String, Option<SymbolId>)>,
}

impl<'s> Reads<'s> {
    pub(super) fn new(scoping: &'s Scoping) -> Self {
        Self {
            scoping,
            ok: true,
            moving: None,
            scopes: std::vec::Vec::new(),
            captures: std::vec::Vec::new(),
            names: std::vec::Vec::new(),
        }
    }

    pub(super) fn within(scoping: &'s Scoping, moving: ScopeId) -> Self {
        Self {
            moving: Some(moving),
            ..Self::new(scoping)
        }
    }

    pub(super) fn finish(self) -> FreeReads {
        FreeReads {
            names: self.names,
            captures: self.captures,
        }
    }
}

impl<'a> Visit<'a> for Reads<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.ok = false;
    }
    fn visit_super(&mut self, _: &Super) {
        self.ok = false;
    }
    fn visit_new_target(&mut self, _: &NewTarget) {
        self.ok = false;
    }
    fn visit_identifier_reference(&mut self, reference: &IdentifierReference<'a>) {
        if reference.name == "arguments" {
            self.ok = false;
        }
        let symbol = if self.moving.is_some() {
            let Some(symbol) = self.scopes.last().copied().flatten().and_then(|scope| {
                reference
                    .reference_id
                    .get()
                    .and_then(|id| resolved_symbol(reference, id, scope, self.scoping))
            }) else {
                self.ok = false;
                return;
            };
            symbol
        } else {
            reference
                .reference_id
                .get()
                .and_then(|id| self.scoping.get_reference(id).symbol_id())
        };
        if let Some(symbol) = symbol
            .filter(|symbol| self.scoping.symbol_scope_id(*symbol) != self.scoping.root_scope_id())
        {
            let Some(moving) = self.moving else {
                return;
            };
            if self
                .scoping
                .scope_ancestors(self.scoping.symbol_scope_id(symbol))
                .any(|scope| scope == moving)
            {
                return; // This declaration moves with its own function and nested scopes.
            }
            // A read of an enclosing lexical declaration is not a freely movable name. The
            // caller must prove this particular original scalar occurrence and initialization.
            self.captures.push(reference.unstable_address());
        }
        self.names.push((reference.name.to_string(), symbol));
    }
}

/// The scopes around the node a pass is visiting, innermost last.
#[derive(Default)]
pub(super) struct Scopes(std::vec::Vec<Option<ScopeId>>);

impl Scopes {
    pub(super) fn enter(&mut self, scope: &std::cell::Cell<Option<ScopeId>>) {
        // Why a push for a node with no scope: `leave` pops once for every `enter`, and a copy
        // the pass wrote has no scope.
        self.0.push(scope.get());
    }

    pub(super) fn leave(&mut self) {
        self.0.pop();
    }

    /// Whether each name of `reads` means, at the innermost scope, the symbol it means where the
    /// body is written.
    pub(super) fn same_meaning(&self, scoping: &Scoping, reads: &FreeReads) -> bool {
        let Some(destination) = self.0.iter().rev().find_map(|scope| *scope) else {
            return false;
        };
        reads.names.iter().all(|(name, symbol)| {
            scoping.find_binding(destination, name.as_str().into()) == *symbol
        })
    }
}
