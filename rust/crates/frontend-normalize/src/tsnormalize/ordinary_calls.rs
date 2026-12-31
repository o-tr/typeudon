//! Lexical evidence for ordinary project calls in the normalized Oxc tree.
//!
//! A checked Site supplies the selected target, not the binding of an AST node a pass
//! subsequently wrote. Keep the witnessed call and identifier in this allocator and validate
//! against the declaration that the lowerer actually catalogs.

use super::lexical_identity::{LexicalDeclaration, resolved_direct_call};
use crate::check::ProjectFunctionCall;
use crate::hir::FunctionId;
use oxc_allocator::{Address, GetAddress, UnstableAddress};
use oxc_ast::ast::{CallExpression, Expression, Function};
use oxc_semantic::{ScopeId, Scoping, SymbolId};
use oxc_syntax::{node::NodeId, reference::ReferenceId};
use typeudon_hir::HashMap;

/// A declaration observed in this Oxc arena. The arena cannot be dropped or reset and its
/// addresses reused while this evidence is used.
#[derive(Clone, Copy)]
pub struct OrdinaryDeclaration<'a> {
    binding: LexicalDeclaration,
    address: Address,
    arena: std::marker::PhantomData<&'a oxc_allocator::Allocator>,
}

#[derive(Clone, Copy)]
struct Site {
    call: Address,
    identifier: Address,
    scope: ScopeId,
    callee: LexicalDeclaration,
    target: FunctionId,
}

#[derive(Default)]
pub(super) struct OrdinaryCalls {
    sites: HashMap<ReferenceId, Option<Site>>,
    declarations: HashMap<SymbolId, Option<(Address, NodeId)>>,
}

impl OrdinaryCalls {
    pub(super) fn record_declaration(&mut self, function: &Function<'_>, scoping: &Scoping) {
        if let Some(declaration) = LexicalDeclaration::of_function(function, scoping) {
            // The traversal sees the AST node in its arena box. A new declaration can copy
            // both the symbol/node IDs, but not this retained allocation.
            self.declarations
                .entry(declaration.symbol)
                .and_modify(|entry| *entry = None)
                .or_insert(Some((function.unstable_address(), declaration.node)));
        }
    }

    pub(super) fn retained_declaration<'a>(
        &self,
        function: &Function<'a>,
        scoping: &Scoping,
    ) -> Option<OrdinaryDeclaration<'a>> {
        let binding = LexicalDeclaration::of_function(function, scoping)?;
        let &(address, node) = self.declarations.get(&binding.symbol)?.as_ref()?;
        (address == function.unstable_address() && node == binding.node).then_some(
            OrdinaryDeclaration {
                binding,
                address,
                arena: std::marker::PhantomData,
            },
        )
    }

    pub(super) fn record(
        &mut self,
        expression: &CallExpression<'_>,
        checked: ProjectFunctionCall,
        scope: ScopeId,
        scoping: &Scoping,
    ) {
        let Some(target) = checked.ordinary() else {
            return;
        };
        self.record_target(expression, target, scope, scoping);
    }

    /// The same lexical witness for a direct lift whose actual call allocation
    /// was issued by the complete checked local-function plan.
    pub(super) fn record_target(
        &mut self,
        expression: &CallExpression<'_>,
        target: FunctionId,
        scope: ScopeId,
        scoping: &Scoping,
    ) {
        let Expression::Identifier(callee) = &expression.callee else {
            return;
        };
        let Some(id) = callee.reference_id.get() else {
            return;
        };
        // An ID written by a pass can occur more than once. A receipt then cannot tell its uses
        // apart. Two valid source calls use different reference slots, even for one declaration.
        self.sites
            .entry(id)
            .and_modify(|site| *site = None)
            .or_insert_with(|| {
                let callee_binding = resolved_direct_call(expression, id, scope, scoping)?;
                // The observed CallExpression is boxed by Expression::CallExpression. Moving
                // the box does not move its value; a new arena node has another address.
                Some(Site {
                    call: expression.unstable_address(),
                    identifier: callee.address(),
                    scope,
                    callee: callee_binding,
                    target,
                })
            });
    }

    pub(super) fn resolve(
        &self,
        expression: &CallExpression<'_>,
        declaration: OrdinaryDeclaration<'_>,
        checked: ProjectFunctionCall,
        scoping: &Scoping,
    ) -> Option<FunctionId> {
        self.resolve_target(expression, declaration, checked.ordinary()?, scoping)
    }

    pub(super) fn resolve_target(
        &self,
        expression: &CallExpression<'_>,
        declaration: OrdinaryDeclaration<'_>,
        target: FunctionId,
        scoping: &Scoping,
    ) -> Option<FunctionId> {
        let declared = declaration.binding;
        if self.declarations.get(&declared.symbol).copied().flatten()
            != Some((declaration.address, declared.node))
        {
            // A declaration received from another normalization, even with equal numeric IDs,
            // is not an observation of this call's program.
            return None;
        }
        let Expression::Identifier(callee) = &expression.callee else {
            return None;
        };
        let id = callee.reference_id.get()?;
        let witness = self.sites.get(&id)?.as_ref()?;
        // Clones can deliberately retain semantic IDs. A receipt belongs to the actual two
        // arena allocations traversed above, not to every object with those IDs.
        if witness.call != expression.unstable_address()
            || witness.identifier != callee.address()
            || witness.target != target
            || witness.callee.symbol != declared.symbol
            || witness.callee.node != declared.node
        {
            return None;
        }
        let now = resolved_direct_call(expression, id, witness.scope, scoping)?;
        (now.symbol == declared.symbol && now.node == declared.node).then_some(target)
    }
}
