//! Which `catch` and which rejection handler receive what a `throw` throws, on the checked tree.
//! After lowering `analysis::exception_flow` answers what a function raises.

use super::super::generics::Replacements;
use super::*;
use crate::check::value_flow::{called_by, is_generator};

/// What can receive a thrown value.
#[derive(Default)]
pub(super) struct Catchers {
    /// The names that `catch` clauses bind.
    pub caught: Vec<P<Node>>,
    /// The functions given to a function that hands them the reason of a rejection.
    pub handlers: Vec<P<Node>>,
}

/// Where an exception goes on.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Leaves {
    /// It is raised at this node.
    Raised(P<Node>),
    /// The promise that this expression answers is rejected with it.
    Rejected(P<Node>),
}

impl Flow<'_> {
    /// Only the unknown-entrance fallback can elide a handler whose exact
    /// library invocation supplies a copied direct reason or an outstanding
    /// exact source obligation requires its copied reason to be proved later. The precise
    /// `catchers` traversal still knows every actual handler occurrence.
    fn unknown_reason_handlers(&mut self) -> &[P<Node>] {
        if self.unknown_reason_handlers.is_none() {
            let handlers = self.index().handed_any.clone();
            let mut censuses = HashMap::default();
            self.unknown_reason_handlers = Some(
                handlers
                    .into_iter()
                    .filter(|&argument| {
                        let Some(host) = self.host else {
                            return true;
                        };
                        let Some(file) = tsrs_ast::get_source_file_of_node(argument) else {
                            return true;
                        };
                        let census = censuses.entry(file.as_node()).or_insert_with(|| {
                            crate::check::promise_handler_returns::ImmediateReasonCensus::new(
                                file.as_node(),
                            )
                        });
                        let immediate = census
                            .selected_type(host, self.checker, argument)
                            .is_some_and(widening::is_copied);
                        let arrow =
                            wrappers::skip_outer_expressions(argument, wrappers::PARENTHESES);
                        !immediate
                            && !self
                                .declared
                                .deferred_reasons
                                .get(&arrow)
                                .is_some_and(|&ty| {
                                    census.consumes_deferred(host, self.checker, arrow, ty)
                                })
                    })
                    .collect(),
            );
        }
        self.unknown_reason_handlers
            .as_deref()
            .expect("built above")
    }

    /// `value` can be raised at any place of the program, so that any `catch` and any rejection
    /// handler can receive it.
    pub(super) fn raised_anywhere(&mut self, value: &Value) -> Result<(), Refusal> {
        for name in self.index().caught.clone() {
            self.bound(name, value)?;
        }
        for handler in self.unknown_reason_handlers().to_vec() {
            self.runs(&handler, &[(0, value)])?;
        }
        Ok(())
    }

    /// Follows `value` where it is given to a call of `callee`, past the functions of the project.
    /// Why: a callee that no name here stands for can be a function that the library made, as the
    /// `reject` of a Promise or the `throw` of a generator, which raises what it is given.
    pub(super) fn given_to(&mut self, callee: P<Node>, value: &Value) -> Result<(), Refusal> {
        if self.named_targets(callee).is_some() {
            return Ok(());
        }
        self.raised_anywhere(value)
    }

    /// Follows what `call` gives to a callee that no name here stands for, from the type it is
    /// held as there. Why not only a value that is followed already: held as its own type again,
    /// the value is followed no further, though the library's function hands it on as any.
    pub(in super::super) fn follow_given(&mut self, call: P<Node>) -> Result<()> {
        if self.index().caught.is_empty() && self.unknown_reason_handlers().is_empty() {
            return Ok(());
        }
        let mut open = self.given_unnamed(call);
        while let Some(given) = open.pop() {
            let skipped = given
                .flags()
                .intersects(TypeFlags::Any | TypeFlags::Unknown)
                || widening::is_primitive(given)
                || !self.raised.insert(given);
            if skipped {
                continue;
            }
            // Why its instances: `T` or `R[Q]` says nothing of what a write can break. The record
            // has each argument, or [`Flow::instantiations_read`] refuses the program.
            // Why one parameter at a time: the others stand in each instance and are replaced there.
            let replacements = self.replacements();
            for (parameter, arguments) in &replacements.by {
                let mut instances = Vec::new();
                for &argument in arguments {
                    let mapper = tsrs_checker::mapper::new_simple_type_mapper(*parameter, argument);
                    let instance = self.checker.instantiate_type(given, Some(mapper));
                    if instance != given {
                        instances.push(instance);
                    }
                }
                if instances.is_empty() {
                    continue;
                }
                if replacements.endless.contains(parameter) {
                    return Err(refusal(call, "a generic gives itself ever larger types"));
                }
                open.extend(instances);
                break;
            }
            if let Err(reason) = self.raised_anywhere(&Value::of(given)) {
                return Err(refusal(call, &reason));
            }
            self.drain(call)?;
        }
        Ok(())
    }

    fn replacements(&mut self) -> Rc<Replacements> {
        if let Some(replacements) = &self.replacements {
            return replacements.clone();
        }
        let record = self.declared.record.as_ref();
        let replacements = Rc::new(record.map_or_else(Replacements::default, |record| {
            record.replacements(self.checker)
        }));
        self.replacements = Some(replacements.clone());
        replacements
    }

    /// The types of what `call` gives to a function that no name here stands for: the one it
    /// calls, one it calls by `call`, `apply` or `bind`, or one that the library then calls.
    fn given_unnamed(&mut self, call: P<Node>) -> Vec<P<Type>> {
        let mut given = Vec::new();
        let Some(callee) = call.expression() else {
            return given;
        };
        if callee.kind() == Kind::SuperKeyword {
            return given;
        }
        let signature = self.checker.get_resolved_signature_exported(call);
        let ours = signature
            .declaration()
            .is_none_or(|declaration| self.declared.contains(&declaration));
        let member = callee.kind() == Kind::PropertyAccessExpression;
        let through = (!ours && member)
            .then(|| callee.as_property_access_expression().expression())
            .filter(|&function| {
                let held = element_types::type_at(self.checker, function);
                self.signature(held).is_some()
            });
        // Why not by the signature alone: a variable of the program can hold `ok` or `no`, whose
        // signature the library declares.
        let run = if ours || !member && !self.is_host(callee) {
            Some(callee)
        } else {
            through
        };
        if let Some(function) = run
            && self.named_targets(function).is_none()
        {
            for &argument in call.arguments() {
                let spread = argument.kind() == Kind::SpreadElement;
                let written = if spread {
                    argument.as_spread_element().expression()
                } else {
                    argument
                };
                let held = element_types::type_at(self.checker, written);
                if spread || through.is_some() {
                    given.extend(self.element_type(held).ok().flatten());
                }
                if !spread {
                    given.push(held);
                }
            }
        }
        if ours {
            return given;
        }
        for (index, &argument) in call.arguments().iter().enumerate() {
            let held = element_types::type_at(self.checker, argument);
            if self.signature(held).is_none()
                || self.is_host(argument)
                || self.named_targets(argument).is_some()
            {
                continue;
            }
            for position in widening::argument_parameters(self.checker, call, index) {
                let taken = self
                    .checker
                    .get_type_at_position_exported(signature, position);
                let Some(callback) = self.signature(taken) else {
                    continue;
                };
                let count = crate::check::signature_positions::count(self.checker, callback);
                given.extend(
                    (0..count).map(|at| self.checker.get_type_at_position_exported(callback, at)),
                );
            }
        }
        given
    }

    /// What can receive `thrown`, the operand of a `throw`. `None` where a way it takes
    /// is not proven, as out of a function that something else than a plain call can run.
    pub(super) fn catchers(&mut self, thrown: P<Node>) -> Option<Catchers> {
        if self.index().namespaces {
            return None;
        }
        let mut found = Catchers::default();
        let mut open = vec![Leaves::Raised(thrown)];
        let mut seen = HashSet::default();
        while let Some(next) = open.pop() {
            if !seen.insert(next) {
                continue;
            }
            match next {
                Leaves::Raised(node) => self.raised(node, &mut found, &mut open)?,
                Leaves::Rejected(promise) => self.rejected(promise, &mut found, &mut open)?,
            }
        }
        Some(found)
    }

    fn raised(
        &mut self,
        mut node: P<Node>,
        found: &mut Catchers,
        open: &mut Vec<Leaves>,
    ) -> Option<()> {
        while let Some(parent) = node.parent() {
            // What a `catch` or a `finally` raises, its own `try` does not catch.
            if parent.kind() == Kind::TryStatement
                && parent.as_try_statement().try_block() == node
                && let Some(clause) = parent.as_try_statement().catch_clause()
            {
                found.caught.extend(
                    clause
                        .as_catch_clause()
                        .variable_declaration()
                        .and_then(|declaration| declaration.name()),
                );
                return Some(());
            }
            // Why not a member: a conversion, a `new`, an iteration or the host runs one without a
            // call that names it.
            if tsrs_ast::is_class_like(parent) {
                return None;
            }
            if tsrs_ast::is_function_like(Some(parent)) {
                let member = parent.parent().is_some_and(|holder| {
                    tsrs_ast::is_class_like(holder)
                        || holder.kind() == Kind::ObjectLiteralExpression
                });
                return if member {
                    None
                } else {
                    self.leaves(parent, open)
                };
            }
            node = parent;
        }
        // Nothing is around the code of a module.
        Some(())
    }

    /// The exception leaves `function`, for each of its calls.
    fn leaves(&mut self, function: P<Node>, open: &mut Vec<Leaves>) -> Option<()> {
        // Why not a named function expression: the uses of its own name are not among its calls.
        if is_generator(function)
            || function.kind() == Kind::FunctionExpression && function.name().is_some()
        {
            return None;
        }
        let rejects = tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async);
        let calls = self.calls_of(function)?;
        open.extend(calls.into_iter().map(|call| {
            if rejects {
                Leaves::Rejected(call)
            } else {
                Leaves::Raised(call)
            }
        }));
        Some(())
    }

    fn rejected(
        &mut self,
        promise: P<Node>,
        found: &mut Catchers,
        open: &mut Vec<Leaves>,
    ) -> Option<()> {
        match sink(promise) {
            Sink::Unused | Sink::Compared => {}
            Sink::Through(parent) => open.push(Leaves::Rejected(parent)),
            Sink::Awaited(parent) => open.push(Leaves::Raised(parent)),
            Sink::Member(access) => {
                let name = access.as_property_access_expression().name().text();
                let call = called_by(access)?;
                if !self.is_of_a_library(promise, name) {
                    return None;
                }
                let handed = &self.index().handed_any;
                let handlers = call
                    .arguments()
                    .iter()
                    .copied()
                    .filter(|argument| handed.contains(argument));
                found.handlers.extend(handlers);
                // Why also where a handler took it: `then` with one function and `finally` hand
                // the rejection on, and their names would have to be told apart from `catch`.
                open.push(Leaves::Rejected(call));
            }
            Sink::Thrown
            | Sink::Assigned { .. }
            | Sink::Initializes(_)
            | Sink::Element(_)
            | Sink::Callee(_)
            | Sink::Argument(_)
            | Sink::Returned(_)
            | Sink::ArrayElement(_)
            | Sink::Property { .. }
            | Sink::Spread(_)
            | Sink::ObjectSpread(_)
            | Sink::Iterated(_)
            | Sink::Yielded { .. }
            | Sink::Tag(_)
            | Sink::Declares(_)
            | Sink::Default(_)
            | Sink::Unknown(_) => return None,
        }
        Some(())
    }
}
