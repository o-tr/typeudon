//! Exact retained ordinary returned record routes within the same Records
//! layout and use census. The source receipt owns every return and call;
//! generated type spelling or one observed call cannot stand in for it.
use super::super::super::lexical_identity::{LexicalDeclaration, resolved_direct_call};
use super::super::receipts::{ReturnValues, ReturnedValue};
use super::*;
use oxc_allocator::CloneIn;
use oxc_ast_visit::Visit;
use oxc_span::ContentEq;

pub(super) struct ReturnedCall {
    target: SymbolId,
    address: Address,
    arguments: std::vec::Vec<(Address, ReferenceId)>,
}

pub(super) struct ReturnedFunction<'a> {
    values: std::vec::Vec<Option<ReturnedValue>>,
    annotation: Option<InstanceSpan>,
    parameters: HashMap<SymbolId, oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
}

impl<'a> Records<'_, 'a> {
    pub(super) fn observe_function(&mut self, function: &Function<'a>) {
        if self.return_reads.is_empty() {
            return;
        }
        let (Some(declaration), Some(body)) = (
            LexicalDeclaration::of_function(function, self.scoping),
            &function.body,
        ) else {
            return;
        };
        let mut values = ReturnValues::default();
        values.visit_function_body(body);
        if values
            .0
            .iter()
            .flatten()
            .any(|value| self.return_reads.contains(&value.span))
        {
            if values.0.iter().flatten().any(|value| {
                self.return_reads.contains(&value.span)
                    && !self.seen_return_reads.insert(value.span)
            }) {
                self.failed = true;
                return;
            }
            let parameters = function
                .params
                .items
                .iter()
                .filter_map(|parameter| {
                    let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
                        return None;
                    };
                    Some((
                        id.symbol_id.get()?,
                        parameter
                            .type_annotation
                            .as_ref()?
                            .clone_in(self.builder.allocator()),
                    ))
                })
                .collect();
            let annotation = function
                .return_type
                .as_ref()
                .and_then(|annotation| InstanceSpan::from_oxc(annotation.type_annotation.span()));
            self.returned_functions
                .entry(declaration.symbol)
                .and_modify(|old| *old = None)
                .or_insert(Some(ReturnedFunction {
                    values: values.0,
                    annotation,
                    parameters,
                }));
        }
    }

    fn returned_call(
        &self,
        call: &CallExpression<'a>,
        scope: Option<ScopeId>,
    ) -> Option<ReturnedCall> {
        let Expression::Identifier(callee) = &call.callee else {
            return None;
        };
        let target = resolved_direct_call(call, callee.reference_id.get()?, scope?, self.scoping)?;
        let arguments = call
            .arguments
            .iter()
            .filter_map(|argument| {
                let Expression::Identifier(read) = argument.as_expression()?.without_parentheses()
                else {
                    return None;
                };
                Some((read.unstable_address(), read.reference_id.get()?))
            })
            .collect();
        Some(ReturnedCall {
            target: target.symbol,
            address: call.unstable_address(),
            arguments,
        })
    }

    pub(super) fn observe_call(&mut self, call: &CallExpression<'a>, scope: Option<ScopeId>) {
        if let Some(span) = InstanceSpan::from_oxc(call.span)
            && self.return_calls.contains_key(&span)
        {
            let observed = self.returned_call(call, scope);
            let slot = self
                .return_calls
                .get_mut(&span)
                .expect("registered return call");
            if slot.is_some() {
                *slot = None;
                self.failed = true;
            } else {
                *slot = observed;
            }
        }
    }

    pub(super) fn verify_returns(
        &mut self,
        origins: &CaptureOrigins,
        captures: &RetainedEntries,
        sources: &HashMap<Address, SymbolId>,
    ) -> Option<()> {
        let receipts = &self.checked.function_tags.tagged_record_returns;
        let public_declarations: HashSet<_> = self
            .checked
            .function_tags
            .public_record_returns
            .values()
            .map(|receipt| receipt.declaration)
            .collect();
        let mut targets = HashMap::default();
        for (&function, receipt) in receipts {
            if public_declarations.contains(&function) {
                continue;
            }
            let target = self
                .return_calls
                .get(receipt.calls.first()?)?
                .as_ref()?
                .target;
            if receipt.calls.iter().any(|span| {
                self.return_calls
                    .get(span)
                    .and_then(Option::as_ref)
                    .is_none_or(|call| call.target != target)
            }) || self.scoping.get_resolved_reference_ids(target).len() != receipt.calls.len()
            {
                return None;
            }
            targets.insert(function, target);
        }
        for (function_span, receipt) in receipts {
            if public_declarations.contains(function_span) {
                continue;
            }
            let &source = match receipt.source_allocation {
                Some(literal) if literal.start == receipt.source => {
                    self.literal_sources.get(&receipt.source)?
                }
                Some(_) => return None,
                None => self.by_key.get(&receipt.source)?,
            };
            if self.candidates.get(&source)?.origin != receipt.holder {
                return None;
            }
            let target = targets[function_span];
            let function = self.returned_functions.get(&target)?.as_ref()?;
            if function.annotation != receipt.annotation {
                return None;
            }
            let candidate = self.candidates.get(&source)?;
            let site = self
                .checked
                .locals
                .ident_site_of_oxc_decl(self.scoping.symbol_span(source))?;
            let projection = self.checked.locals.printable_record_storage.get(&site)?;
            let expected = synthesized_functions::scope_free_annotation(
                projection,
                candidate.carrier,
                &self.builder,
            )?;
            let values = &function.values;
            if values
                .iter()
                .map(|value| value.map(|value| value.span))
                .ne(receipt.reads.iter().copied().map(Some))
            {
                return None;
            }
            let owner = crate::hir::FunctionId(self.scoping.symbol_span(target).start);
            if let Some(producers) = self.captured_producers.remove(function_span) {
                for (reference, producer) in producers {
                    let read = self.scoping.get_reference(reference);
                    let parameter = captures.parameters.get(&producer.symbol)?;
                    let &source = sources.get(&parameter.origin.declaration)?;
                    if read.is_write()
                        || read.symbol_id() != Some(producer.symbol)
                        || parameter.origin.function != owner
                        || InstancePosition::from_oxc(self.scoping.symbol_span(source).start)
                            != producer.binding
                    {
                        return None;
                    }
                }
            }
            // A forwarding function may pass the exact record capture on to
            // another retained result function without returning its own
            // parameter. Its actual prefix must still be authenticated.
            let mut captured = false;
            for (symbol, annotation) in &function.parameters {
                if receipt.source_allocation.is_none()
                    && let Some(parameter) = captures.parameters.get(symbol)
                    && sources.get(&parameter.origin.declaration) == Some(&source)
                {
                    if parameter.origin.function != owner
                        || !annotation
                            .type_annotation
                            .content_eq(&expected.type_annotation)
                    {
                        return None;
                    }
                    captured = true;
                }
            }
            for value in values.iter().flatten() {
                if let Some(callee) = receipt.forwarded.get(&value.span) {
                    let result = receipts.get(callee)?;
                    let call = self.return_calls.get(&value.span)?.as_ref()?;
                    if value.reference.is_some()
                        || result.holder != receipt.holder
                        || result.source != receipt.source
                        || result.source_allocation != receipt.source_allocation
                        || call.target != *targets.get(callee)?
                    {
                        return None;
                    }
                    continue;
                }
                if let Some(literal) = receipt.source_allocation {
                    if value.span != literal
                        || value.reference.is_some()
                        || self.literal_roots.get(&literal)?.is_none()
                    {
                        return None;
                    }
                    continue;
                }
                let reference = value.reference?;
                let read = self.scoping.get_reference(reference);
                if read.is_write() {
                    return None;
                }
                let symbol = read.symbol_id()?;
                if symbol == source {
                    self.alias_reads.insert(reference);
                } else {
                    let parameter = captures.parameters.get(&symbol)?;
                    if parameter.origin.function != owner
                        || sources.get(&parameter.origin.declaration) != Some(&source)
                        || function.parameters.get(&symbol).is_none_or(|actual| {
                            !actual.type_annotation.content_eq(&expected.type_annotation)
                        })
                    {
                        return None;
                    }
                    captured = true;
                }
            }
            if captured {
                for span in &receipt.calls {
                    let call = self.return_calls.get(span)?.as_ref()?;
                    if origins.calls.get(&call.address) != Some(&Some(owner)) {
                        return None;
                    }
                    for &(address, reference) in &call.arguments {
                        let actual = self.scoping.get_reference(reference);
                        if actual.symbol_id() == Some(source) {
                            let declaration = origins.arguments.get(&address).copied().flatten()?;
                            if sources.get(&declaration) != Some(&source) {
                                return None;
                            }
                            self.alias_reads.insert(reference);
                        }
                    }
                }
            }
            if receipt.annotation.is_some()
                && self.annotations.returns.insert(target, expected).is_some()
            {
                return None;
            }
        }
        self.captured_producers.is_empty().then_some(())
    }
}
