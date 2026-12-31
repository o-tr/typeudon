//! The local functions that may become functions of the module (`FunctionTagFacts::local_functions`):
//! a declaration, or a function expression held by a binding, inside another function.
use super::*;
use crate::check::value_flow::enclosing_function;
use crate::files::GlobalPosition as _;

impl Registration<'_> {
    /// Whether a signature holds the function `node` as a value, whatever else reads it.
    pub(super) fn held_as_value(&self, node: P<Node>) -> bool {
        let source = self.input.text;
        let (Some(start), Some(end)) = (node.global_pos(), node.global_end()) else {
            return false;
        };
        let span = SourceSpan {
            start: tsrs_scanner::skip_trivia(source, start),
            end,
        };
        self.checked.function_tags.functions.contains_key(&span)
            || self
                .checked
                .function_tags
                .closure_functions
                .contains_key(&crate::site::InstanceSpan::authored(span.start, span.end))
    }

    /// A lift requires plain parameters and authenticated captures. Inherited arguments of
    /// an ordinary function expression remain pending until its checked callback snapshot exists.
    /// The pass that moves the function has the scopes to check that every use is
    /// a call and the captures are initialized at each call.
    pub fn local_functions(&mut self) {
        let source = self.input.text;
        let assigned = self.input.assigned(self.checker);
        let mut found = HashMap::default();
        let mut pending =
            HashMap::<crate::site::InstanceSpan, Vec<ArgumentLocalFunction>>::default();
        let mut narrowed = Vec::new();
        let mut local_candidates = HashSet::default();
        for node in self.input.judged().1.iter().copied() {
            let function = match node.kind() {
                // A declaration of the module is a function of it already.
                Kind::FunctionDeclaration => {
                    if node.name().is_none() || enclosing_function(node).is_none() {
                        continue;
                    }
                    node
                }
                Kind::VariableDeclaration => {
                    let tags = &self.project.function_tags;
                    // A copy has no function of its own: the first name brings it.
                    if tags.first_name(node) != node {
                        continue;
                    }
                    // Why only a binding with no annotation: a function written where a type names
                    // a signature is held as a value of it.
                    let Some(function) = tags.named_function(node) else {
                        continue;
                    };
                    if node
                        .name()
                        .is_none_or(|name| name.kind() != Kind::Identifier)
                        || function.name().is_some()
                        || assigned.contains(&node)
                    {
                        continue;
                    }
                    function
                }
                _ => continue,
            };
            if function.body().is_none()
                || match function.kind() {
                    Kind::FunctionExpression => {
                        function.as_function_expression().asterisk_token().is_some()
                    }
                    Kind::FunctionDeclaration => function
                        .as_function_declaration()
                        .asterisk_token()
                        .is_some(),
                    _ => false,
                }
                || !function.type_parameters().is_empty()
                || function
                    .parameters()
                    .iter()
                    .any(|parameter| tsrs_ast::is_this_parameter(*parameter))
            {
                continue;
            }
            let (Some(start), Some(end)) = (function.global_pos(), function.global_end()) else {
                continue;
            };
            let span = SourceSpan {
                start: tsrs_scanner::skip_trivia(source, start),
                end,
            };
            if self.held_as_value(function) {
                continue;
            }
            let Ok(mut signature) = method_signature(
                self.checker,
                function,
                SignatureContext {
                    udon_int: self.host.core.udon_int,
                    array_targets: self.host.core.array_targets,
                    assigned,
                    source_shapes: &self.project.source_shapes,
                    records: &self.project.records,
                    return_carriers: self.returns,
                },
            ) else {
                continue;
            };
            // Why only a written `never`: an arrow that only throws is inferred to return it,
            // where the declaration it stands for returns `void`, and a `catch` cannot tell what
            // a call that returns `never` threw.
            if function.type_node().is_none() {
                signature.never = false;
            }
            let Some((plan, arguments)) = self.local_captures(function, span, assigned) else {
                continue;
            };
            if plan.owner.is_some() {
                continue;
            }
            let captures = plan.captures;
            let late_direct_cell = plan.late_direct_cell;
            // An async function is lifted only when it takes no captures: the parameters a
            // capture becomes are not proved to survive its suspensions.
            if (!captures.is_empty() || arguments.is_some())
                && function.modifier_flags().contains(ModifierFlags::Async)
            {
                continue;
            }
            let written_return = crate::check::type_projection::written_callable_return(
                self.checker,
                source,
                function,
                &signature,
                self.host.core.array_targets,
            );
            let local = LocalFunction {
                signature,
                written_return,
                module_initialized: super::super::module_evaluation::module_owned_declaration(node),
                requires_lift: late_direct_cell,
                captures,
            };
            let site = crate::site::InstanceSpan::authored(span.start, span.end);
            local_candidates.insert(function);
            if local.requires_lift {
                self.checked.function_tags.required_local_lifts.insert(site);
            }
            if let Some(arguments) = arguments {
                if !pending.contains_key(&arguments.owner_span) {
                    self.checked
                        .locals
                        .printable_parameters
                        .extend(arguments.parameter_projections(self.checker, source));
                }
                pending
                    .entry(arguments.owner_span)
                    .or_default()
                    .push(ArgumentLocalFunction {
                        span: site,
                        local,
                        arguments: arguments.reads,
                    });
            } else {
                narrowed.push(super::capture_projection::Candidate {
                    declaration: node,
                    function,
                    span: site,
                });
                found.insert(site, local);
            }
        }
        let code = &self.code;
        let library = &self.host.library;
        let array_targets = self.host.core.array_targets;
        let inert =
            |checker: &mut Checker, node| code.runs_none(checker, node, array_targets, library);
        self.checked.function_tags.narrowed_capture_projections =
            super::capture_projection::collect(
                self.checker,
                &self.project.function_tags,
                source,
                self.input.judged().1,
                &super::capture_projection::FlowAuthority {
                    assigned,
                    inert: &inert,
                },
                &narrowed,
                &found,
            );
        self.record_callable_entrances(&local_candidates);
        self.checked.function_tags.local_functions = found;
        self.checked.function_tags.argument_local_functions = pending;
    }

    /// Publish the existing closed local allocation's actual invocation
    /// census, not an assertion from a callable field's declared signature.
    fn record_callable_entrances(&mut self, local_candidates: &HashSet<P<Node>>) {
        use crate::check::value_flow::running_code;
        if local_candidates.is_empty() {
            return;
        }
        // The signature only nominates an actual potentially demanded caller.
        // The complete unchanged allocation proof below authenticates entries.
        let demanded: HashSet<_> = self
            .input
            .judged()
            .1
            .iter()
            .copied()
            .filter(|call| {
                call.kind() == Kind::CallExpression
                    && self
                        .checker
                        .get_resolved_signature_exported(*call)
                        .declaration()
                        .is_some_and(|function| local_candidates.contains(&function))
            })
            .filter_map(running_code)
            .collect();
        let mut records = HashSet::default();
        for &function in &demanded {
            if !self.held_as_value(function) || crate::check::source::is_in_generic(function) {
                continue;
            }
            if let Some(record) = Self::record_callable_holder(function) {
                records.insert(record);
            }
        }
        for (literal, declaration) in records {
            let Some(functions) = self.calls.record_callable_entrances(
                self.checker,
                self.input.judged().1,
                literal,
                declaration,
            ) else {
                continue;
            };
            for (function, calls) in functions {
                if !demanded.contains(&function) || !self.held_as_value(function) {
                    continue;
                }
                let _ = self.publish_record_callable_entries(function, calls);
            }
        }
    }

    pub(super) fn record_callable_holder(function: P<Node>) -> Option<(P<Node>, P<Node>)> {
        use crate::check::value_flow::{Sink, sink};
        let Sink::Property { literal, .. } = sink(function) else {
            return None;
        };
        let Sink::Initializes(declaration) = sink(literal) else {
            return None;
        };
        (declaration.kind() == Kind::VariableDeclaration
            && declaration.initializer().map(tsrs_ast::skip_parentheses) == Some(literal))
        .then_some((literal, declaration))
    }

    pub(super) fn publish_record_callable_entries(
        &mut self,
        function: P<Node>,
        calls: Vec<P<Node>>,
    ) -> Option<()> {
        let source = self.input.text;
        let span = |node| {
            let found = crate::check::mixed_reads::span(node, source)?;
            Some(crate::site::InstanceSpan::authored(found.start, found.end))
        };
        let body = span(function)?;
        let mut entries = calls
            .into_iter()
            .map(|call| Some((span(call)?, span(call.expression()?)?)))
            .collect::<Option<Vec<_>>>()?;
        entries.sort_by_key(|(call, _)| (call.start.offset, call.end));
        self.checked
            .function_tags
            .record_callable_entrances
            .insert(body, entries);
        Some(())
    }
}
