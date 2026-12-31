//! Where a value fulfils a Promise without being adopted. ECMAScript's resolve function calls the
//! `then` of a value it is given, which a stored value never does, so such a place is refused
//! where a value of the program could arrive there.

use super::super::promise_handler_returns::returned_value_expressions;
use super::*;
use crate::check::member_writes::receivers_of;
use crate::check::shared_writes::Holders;

/// What a value that could be a thenable reaches.
const REFUSAL: &str = "a value that could be a thenable fulfils a Promise here without its `then` being called; fulfil with a value whose type no object with a `then` can have";

/// What a `void` result that could be a Promise reaches.
const HIDDEN_PROMISE: &str = "a `void` function whose result is returned here could hand back a Promise or another object with a `then`, which its type does not show and which would be adopted; call it in a statement of its own";

impl Registration<'_> {
    /// The types of the program's objects that have a `then` or can be given one later: the
    /// program is the whole world, so no other value can be a thenable.
    pub(super) fn collect_thenables(&mut self) {
        let mut made: Vec<P<Type>> = self
            .project
            .source_shapes
            .iter()
            .map(|(_, ty, _)| *ty)
            .collect();
        for &node in &self.input.source_nodes {
            if node.kind() == Kind::ObjectLiteralExpression {
                let literal = self.checker.type_at(node);
                // Why widened: the result of a Promise has the widened type, which
                // `adopted_element` looks for here.
                made.push(self.checker.get_widened_type_exported(literal));
            }
        }
        made.retain(|ty| {
            self.checker
                .get_property_of_type_exported(*ty, "then")
                .is_some()
        });
        let nodes = &self.input.source_nodes;
        let receivers = receivers_of(self.checker, nodes, "then");
        if made.is_empty() && receivers.as_ref().is_some_and(Vec::is_empty) {
            return;
        }
        self.holders_of_thenables = Holders::of(self.checker, nodes);
        // Why `unknown` where the objects cannot be told: it is held as every type.
        let given = receivers
            .and_then(|receivers| {
                self.holders_of_thenables
                    .objects_held_as(self.checker, nodes, &receivers)
            })
            .unwrap_or_else(|| vec![self.checker.get_unknown_type()]);
        made.extend(given);
        self.thenables = made;
    }

    /// Whether a value of `ty` could be a thenable: `ty` is a Promise, declares a `then`, is not
    /// known, or is a type that one of the program's thenables can be held as.
    pub(super) fn may_have_then(&mut self, ty: P<Type>) -> bool {
        !super::calls::never_a_thenable(self.checker, ty)
            || !super::calls::never_an_array(ty)
                && self.holders_of_thenables.any_reaches(
                    self.checker,
                    &self.input.source_nodes,
                    &self.thenables,
                    ty,
                )
    }

    /// Whether a fulfilment with a value of `ty` could skip a `then`. A Promise is adopted.
    pub(super) fn may_skip_then(&mut self, ty: P<Type>) -> bool {
        if self.thenables.is_empty() {
            return false;
        }
        if ty.flags().contains(TypeFlags::Union) {
            return ty.types().iter().any(|member| self.may_skip_then(*member));
        }
        if self.project.records.builtin_type(self.checker, ty)
            == Some(ValueType::builtin(crate::hir::BuiltinKind::Promise))
            // Why `void`: every handler that only logs has it, and `may_hide_promise` answers
            // for what a `void` function hands back.
            || ty.flags().intersects(TypeFlags::Never | TypeFlags::Void)
        {
            return false;
        }
        self.may_have_then(ty)
    }

    pub(super) fn refuse_skipped_then(&mut self, ty: P<Type>) {
        if self.may_skip_then(ty) {
            self.metadata_error
                .get_or_insert_with(|| typeudon_hir::Unsupported::reject(REFUSAL));
        }
    }

    /// What an async function returns fulfils its Promise, and what is awaited becomes the value
    /// of the `await` without a Promise of its own.
    pub(super) fn reject_unadopted_value(&mut self, node: P<Node>) {
        if node.kind() == Kind::AwaitExpression {
            if let Some(operand) = node.expression() {
                let ty = self.checker.type_at(operand);
                self.refuse_skipped_then(ty);
            }
            return;
        }
        let (function, value) = if node.kind() == Kind::ReturnStatement {
            (
                crate::check::value_flow::enclosing_function(node),
                node.expression(),
            )
        } else if node.kind() == Kind::ArrowFunction
            && let Some(body) = node.body()
            && body.kind() != Kind::Block
        {
            (Some(node), Some(body))
        } else {
            return;
        };
        if let (Some(function), Some(value)) = (function, value)
            && tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async)
        {
            let ty = self.checker.type_at(value);
            self.refuse_skipped_then(ty);
            self.refuse_hidden_promise(value);
            self.reject_widened_return(function, ty);
        }
    }

    /// What a handler of `call` returns fulfils the derived Promise, and `finally` waits for it.
    pub(super) fn reject_unadopted_handler_results(&mut self, call: P<Node>) {
        for argument in call.arguments() {
            let handler = wrappers::skip_outer_expressions(*argument, wrappers::ANY);
            if handler.kind() == Kind::ArrowFunction {
                for value in returned_value_expressions(handler) {
                    self.refuse_hidden_promise(value);
                }
            }
            let callback = self.checker.type_at(*argument);
            for signature in self
                .checker
                .get_signatures_of_type_exported(callback, tsrs_checker::SignatureKind::Call)
                .to_vec()
            {
                let returned = self
                    .checker
                    .get_return_type_of_signature_exported(signature);
                self.refuse_skipped_then(returned);
            }
        }
    }

    fn refuse_hidden_promise(&mut self, value: P<Node>) {
        if self.may_hide_promise(value, &mut HashSet::default()) {
            self.metadata_error
                .get_or_insert_with(|| typeudon_hir::Unsupported::reject(HIDDEN_PROMISE));
        }
    }

    /// Whether `value`, where its type is `void`, could be a Promise when the program runs: a function
    /// that returns one is assignable to a function type or an overridden method that returns
    /// `void`. A type that names a Promise is the lowering's to judge.
    fn may_hide_promise(&mut self, value: P<Node>, visited: &mut HashSet<P<Node>>) -> bool {
        let value = wrappers::skip_outer_expressions(value, wrappers::ANY);
        let ty = self.checker.type_at(value);
        let void = ty.flags() == TypeFlags::Void
            || (ty.flags().contains(TypeFlags::Union)
                && ty.types().iter().any(|ty| ty.flags() == TypeFlags::Void));
        if !void {
            return false;
        }
        // What an `await` gives is not a Promise.
        if value.kind() == Kind::AwaitExpression {
            return false;
        }
        if value.kind() != Kind::CallExpression {
            return true;
        }
        let Some(declaration) = self
            .checker
            .get_resolved_signature_exported(value)
            .declaration()
        else {
            return true;
        };
        if !self.input.source_nodes.contains(&declaration) {
            return false;
        }
        let Some(body) = self.calls.of(self.checker, &self.input.source_nodes, value) else {
            return true;
        };
        if !visited.insert(body) {
            return false;
        }
        let signature = self.checker.get_signature_from_declaration_exported(body);
        let returned = self
            .checker
            .get_return_type_of_signature_exported(signature);
        returned.flags() != TypeFlags::Void
            || returned_value_expressions(body)
                .into_iter()
                .any(|value| self.may_hide_promise(value, visited))
    }
}
