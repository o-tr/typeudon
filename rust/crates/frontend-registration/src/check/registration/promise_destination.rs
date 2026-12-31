//! Where the Promise that a call gives goes. Why one answer: each use of a Promise asked this by
//! its own walk over the parents, and the walks disagreed about the same position.

use super::super::value_flow::{Sink, sink};
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PromiseDestination {
    /// The operand of `await`.
    Awaited,
    /// A name, a record, an array, a project function, a collection, an exception or the caller keeps it.
    Kept,
    /// The whole of an expression statement, alone or under `void`.
    Dropped,
    /// Anywhere else. Nothing starts a Promise there, so the lowering refuses an async call that
    /// is not the receiver of a `then`.
    Elsewhere,
}

impl Registration<'_> {
    /// Records the one fact the lowering reads about a call of an async function.
    pub(super) fn register_async_call(&mut self, node: P<Node>) {
        let signature = self.checker.get_resolved_signature_exported(node);
        if signature.declaration().is_none_or(|declaration| {
            tsrs_ast::get_function_flags(Some(declaration)) != tsrs_ast::FunctionFlags::Async
        }) {
            return;
        }
        let destination = self.promise_destination(node);
        let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node) else {
            return;
        };
        match destination {
            PromiseDestination::Dropped => {
                self.checked.host_calls.discarded_async_calls.insert(site);
            }
            PromiseDestination::Kept => {
                self.checked.host_calls.started_async_calls.insert(site);
            }
            PromiseDestination::Awaited | PromiseDestination::Elsewhere => {}
        }
    }

    /// Records what the lowering reads about the `Promise.all` or `Promise.race` call `node`,
    /// whose member name is at `member`. An awaited one is joined by the `await`. One that is kept
    /// starts its elements where it is written and is a cell that the first element to settle (or
    /// the last to fulfill, for `all`) settles.
    pub(super) fn register_combinator(
        &mut self,
        node: P<Node>,
        member: crate::site::Site<crate::site::MemberName>,
    ) {
        match self.promise_destination(node) {
            PromiseDestination::Kept => {
                if let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, node) {
                    self.checked.host_calls.started_async_calls.insert(site);
                }
            }
            PromiseDestination::Awaited => {
                // The only calls on the way to the `await` are the `Promise.resolve` calls that
                // `stored_operand` passed.
                let mut current = node.parent();
                while let Some(wrapper) = current
                    && wrapper.kind() != Kind::AwaitExpression
                {
                    if wrapper.kind() == Kind::CallExpression
                        && let Some(site) =
                            crate::site::Site::of_tsrs_call(self.input.text, wrapper)
                    {
                        self.checked.host_calls.erased_resolve_calls.insert(site);
                    }
                    current = wrapper.parent();
                }
                self.checked
                    .host_calls
                    .awaited_combinator_calls
                    .insert(member);
            }
            PromiseDestination::Dropped | PromiseDestination::Elsewhere => {}
        }
    }

    /// Where the Promise that `node` gives goes.
    pub(super) fn promise_destination(&mut self, node: P<Node>) -> PromiseDestination {
        use PromiseDestination::{Awaited, Dropped, Elsewhere, Kept};
        if crate::check::source::discards_expression_result(node) {
            return Dropped;
        }
        let (operand, parent) = self.stored_operand(node);
        let Some(parent) = parent else {
            return Elsewhere;
        };
        let kept = match sink(operand) {
            Sink::Awaited(_) => return Awaited,
            Sink::Initializes(declaration) => declaration.kind() == Kind::VariableDeclaration,
            Sink::Assigned { binary, .. } => {
                binary.as_binary_expression().operator_token().kind() == Kind::EqualsToken
            }
            // Returned from an async function, the call is the cell that `return cell` adopts,
            // as a returned held cell is. `map` keeps what its callback returns, an expression
            // body as a `return` does.
            Sink::Returned(function) => {
                parent.kind() == Kind::ReturnStatement
                    || function.is_some_and(|callback| self.is_map_callback(callback))
            }
            // A branch of a conditional whose Promise is kept or awaited is that Promise.
            Sink::Through(conditional) => {
                conditional.kind() == Kind::ConditionalExpression
                    && matches!(self.promise_destination(conditional), Awaited | Kept)
            }
            Sink::Property { .. } => parent.kind() == Kind::PropertyAssignment,
            // An element of an array literal is kept by the array. The literal that
            // `Promise.all` or `Promise.race` takes is not: they start its elements themselves.
            Sink::ArrayElement(literal) => !self.is_combined(literal),
            // An argument of a project function: the callee holds the Promise, whatever it does
            // with it, and `push`, `unshift`, `Map.set` and `Set.add` keep what they are given.
            // Another library function, `Promise.all` and `Promise.resolve` among them, may look
            // at the Promise itself.
            Sink::Argument(call) => {
                call.kind() == Kind::CallExpression && self.keeps_argument(call)
            }
            // A throw carries the evaluated cell itself. Only a later consumer of the
            // exception (such as a handler returning its reason) can adopt that cell.
            Sink::Thrown => true,
            Sink::Unused
            | Sink::Compared
            | Sink::Tag(_)
            | Sink::Member(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Spread(_)
            | Sink::ObjectSpread(_)
            | Sink::Iterated(_)
            | Sink::Yielded { .. }
            | Sink::Declares(_)
            | Sink::Default(_)
            | Sink::Unknown(_) => false,
        };
        if kept { Kept } else { Elsewhere }
    }

    fn keeps_argument(&mut self, call: P<Node>) -> bool {
        self.is_resolving_call(call)
            || self
                .checker
                .get_resolved_signature_exported(call)
                .declaration()
                .is_some_and(|declaration| {
                    let library = &self.host.library;
                    self.input.source_set().contains(&declaration)
                        || library.array_push == Some(declaration)
                        || library.array_unshift == Some(declaration)
                        || library.maps.is_insert(declaration)
                        || library.sets.is_insert(declaration)
                })
    }

    /// The outermost expression that holds `node` through erased wrappers and `Promise.resolve` of
    /// a Promise, which is that Promise itself, and the node that holds it.
    fn stored_operand(&mut self, node: P<Node>) -> (P<Node>, Option<P<Node>>) {
        let mut operand = node;
        let mut parent = node.parent();
        while let Some(wrapper) = parent {
            let erased = wrappers::is_outer_expression(wrapper, wrappers::ANY)
                || wrapper.kind() == Kind::CallExpression
                    && self.promise_resolve_operand(wrapper) == Some(operand);
            if !erased {
                break;
            }
            operand = wrapper;
            parent = wrapper.parent();
        }
        (operand, parent)
    }

    /// Whether `call` calls the resolving function of a `Promise` executor, which keeps its
    /// argument: one of the calls recorded for an executor around it.
    fn is_resolving_call(&self, call: P<Node>) -> bool {
        let Some(start) = call.global_pos() else {
            return false;
        };
        let offset = crate::site::InstancePosition::of_checker(tsrs_scanner::skip_trivia(
            self.input.text,
            start,
        ));
        std::iter::successors(call.parent(), |node| node.parent())
            .filter(|node| node.kind() == Kind::NewExpression)
            .filter_map(|new| crate::site::Site::of_tsrs_node(self.input.text, new))
            .filter_map(|site| self.checked.host_calls.promise_executors.get(&site))
            .any(|calls| {
                calls
                    .iter()
                    .flatten()
                    .any(|call| call.offset == offset && !call.rejected)
            })
    }

    /// Whether `callback` is what a call of the library's array `map` takes.
    fn is_map_callback(&mut self, callback: P<Node>) -> bool {
        let Some(call) = callback
            .parent()
            .filter(|call| call.kind() == Kind::CallExpression)
        else {
            return false;
        };
        self.checker
            .get_resolved_signature_exported(call)
            .declaration()
            .is_some_and(|declaration| {
                self.host
                    .library
                    .array_callbacks
                    .iter()
                    .any(|(member, method)| {
                        *member == declaration && *method == ArrayCallbackMethod::Map
                    })
            })
    }

    /// Whether `literal` is what a call of `Promise.all` or `Promise.race` takes.
    pub(super) fn is_combined(&mut self, literal: P<Node>) -> bool {
        let (operand, parent) = self.stored_operand(literal);
        parent.is_some_and(|call| {
            call.kind() == Kind::CallExpression
                && call.as_call_expression().expression() != operand
                && self
                    .checker
                    .get_resolved_signature_exported(call)
                    .declaration()
                    .is_some_and(|declaration| self.is_promise_combinator(call, declaration))
        })
    }
}
