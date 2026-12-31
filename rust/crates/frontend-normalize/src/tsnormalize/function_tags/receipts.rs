//! Verify every receipt against the tree that will actually be printed.
//! A missing dependency invalidates both ends of a representation change.
use super::super::capture_transport::{CaptureOrigins, RetainedEntries};
use super::super::closed_results as returns;
use super::super::lexical_identity::resolved_read;
use super::*;
use crate::check::{
    TaggedFieldRole, TaggedInputOrigin, TaggedReceiver, TaggedResultOwner, TaggedValue,
};
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use oxc_syntax::scope::ScopeFlags;
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};

#[derive(Clone, Copy, PartialEq, Eq)]
enum RetainedValue {
    Leaf(usize, Option<InstancePosition>),
    RecordMember(usize, crate::check::TaggedRecordMember),
    Selection([InstanceSpan; 2]),
}

/// A source instance can authorize one actual retained occurrence only.
pub(super) fn record_unique<K: Eq + std::hash::Hash, V>(
    sites: &mut HashMap<K, Option<V>>,
    key: K,
    value: V,
) {
    sites
        .entry(key)
        .and_modify(|old| *old = None)
        .or_insert(Some(value));
}

struct Receipts<'s, 'a> {
    allocator: &'a Allocator,
    source: &'a str,
    checked: &'s CheckedSource,
    classes: std::vec::Vec<Option<SourceSpan>>,
    result_calls: HashMap<InstanceSpan, Option<InstancePosition>>,
    seen_calls: HashSet<InstanceSpan>,
    callable_calls: HashMap<SourceSpan, InstancePosition>,
    direct_calls: HashMap<SourceSpan, InstancePosition>,
    argument_values: HashSet<SourceSpan>,
    argument_reads: HashSet<InstancePosition>,
    seen_results: HashSet<InstancePosition>,
    fields: HashMap<SourceSpan, InstancePosition>,
    aliases: HashMap<SourceSpan, SourceSpan>,
    observed_aliases: HashMap<SourceSpan, Option<(SourceSpan, TaggedReceiver)>>,
    seen_fields: HashSet<SourceSpan>,
    roles: HashMap<SourceSpan, Option<TaggedFieldRole>>,
    facts: &'s FunctionTagFacts,
    records: super::record_receipts::Records<'s, 'a>,
    cells: super::cell_receipts::Cells<'s>,
    scoping: &'s Scoping,
    bindings: HashSet<InstancePosition>,
    ambiguous_bindings: HashSet<InstancePosition>,
    input_sites: HashSet<InstanceSpan>,
    value_sites: HashSet<InstanceSpan>,
    source_bindings: HashMap<Address, (InstancePosition, SymbolId)>,
    capture_reads: std::vec::Vec<(InstanceSpan, SymbolId)>,
    scopes: std::vec::Vec<Option<ScopeId>>,
    arguments: HashMap<InstanceSpan, Option<(InstanceSpan, usize)>>,
    defaults: HashMap<InstanceSpan, Option<InstancePosition>>,
    stores: HashMap<InstanceSpan, Option<InstancePosition>>,
    values: HashMap<InstanceSpan, Option<RetainedValue>>,
    array_reads: HashMap<InstanceSpan, InstancePosition>,
    array_callbacks: HashMap<InstancePosition, InstancePosition>,
}

impl Receipts<'_, '_> {
    fn direct_target(&self, call: &CallExpression<'_>) -> Option<InstancePosition> {
        let Expression::Identifier(id) = &call.callee else {
            return None;
        };
        let binding = super::super::lexical_identity::resolved_direct_call(
            call,
            id.reference_id.get()?,
            self.scopes.last().copied().flatten()?,
            self.scoping,
        )?;
        Some(InstancePosition::from_oxc(
            self.scoping.symbol_span(binding.symbol).start,
        ))
    }

    fn receiver(&self, value: &Expression<'_>, owner: SourceSpan) -> Option<TaggedReceiver> {
        let resolves = |id: &IdentifierReference<'_>| {
            let scope = self.scopes.last().copied().flatten()?;
            let binding = resolved_read(id, id.reference_id.get()?, scope, self.scoping)?;
            Some(span_of(self.scoping.symbol_span(binding.symbol)))
        };
        match value {
            Expression::Identifier(id) => Some(TaggedReceiver::Alias(resolves(id)?)),
            Expression::NewExpression(new) if matches!(new.callee.without_parentheses(), Expression::Identifier(id) if resolves(id)==Some(owner)) => {
                Some(TaggedReceiver::New)
            }
            Expression::ThisExpression(_)
                if self.classes.last().copied().flatten() == Some(owner) =>
            {
                Some(TaggedReceiver::This)
            }
            _ => None,
        }
    }

    fn binding(
        &mut self,
        id: &BindingIdentifier<'_>,
        position: Option<usize>,
        annotation: Option<SourceSpan>,
        init: Option<&Expression<'_>>,
    ) {
        let key = InstancePosition::from_oxc(id.span.start);
        let Some(proof) = self
            .facts
            .tagged_bindings
            .get(&key)
            .or_else(|| self.facts.callable_locals.get(&key))
        else {
            return;
        };
        let Some(symbol) = id.symbol_id.get() else {
            return;
        };
        if proof.field.is_some()
            || proof.array.is_some()
            || proof.result.is_some()
            || self.scoping.symbol_span(symbol) != id.span
            || proof.argument_position != position
            || proof.annotated != annotation.is_some()
            || proof
                .array_element_annotation
                .is_some_and(|expected| annotation != Some(expected.annotation))
        {
            return;
        }
        let writes = self
            .scoping
            .get_resolved_references(symbol)
            .filter(|reference| reference.is_write())
            .count();
        let expected_writes = if self.cells.formal(key) {
            0
        } else {
            proof
                .inputs
                .iter()
                .filter(|input| input.origin == TaggedInputOrigin::Assignment)
                .count()
        };
        if writes != expected_writes {
            return;
        }
        if position.is_some() {
            if let Some(value) = init {
                let Some(span) = InstanceSpan::from_oxc(value.without_parentheses().span()) else {
                    return;
                };
                if proof
                    .inputs
                    .iter()
                    .any(|input| input.origin == TaggedInputOrigin::Default && input.span == span)
                {
                    record_unique(&mut self.defaults, span, key);
                }
            }
        } else if writes + 1 != proof.inputs.len()
            || init.and_then(|value| InstanceSpan::from_oxc(value.without_parentheses().span()))
                != proof.inputs.first().map(|input| input.span)
        {
            return;
        }
        if !self.bindings.insert(key) {
            self.ambiguous_bindings.insert(key);
        }
        self.source_bindings
            .insert(id.unstable_address(), (key, symbol));
    }
}

impl<'a> Visit<'a> for Receipts<'_, 'a> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_ts_type_query(&mut self, query: &TSTypeQuery<'a>) {
        if let TSTypeQueryExprName::IdentifierReference(id) = &query.expr_name
            && let Some(reference) = id.reference_id.get()
            && InstanceSpan::from_oxc(id.span)
                .is_some_and(|operand| self.facts.storage_queries.contains_key(&operand))
        {
            self.records.query_read(reference);
        }
        walk::walk_ts_type_query(self, query);
    }
    fn visit_class(&mut self, class: &Class<'a>) {
        self.classes
            .push(class.id.as_ref().map(|id| span_of(id.span)));
        walk::walk_class(self, class);
        self.classes.pop();
    }

    fn visit_property_definition(&mut self, node: &PropertyDefinition<'a>) {
        if let PropertyKey::StaticIdentifier(name) = &node.key {
            let key = InstancePosition::from_oxc(name.span.start);
            if let Some(proof) = self.facts.tagged_bindings.get(&key)
                && let Some(field) = &proof.field
                && (key.instance != 0
                    || self.classes.last().copied().flatten() != Some(field.owner)
                    || field.name != name.name.as_str()
                    || node.computed
                    || node.r#static
                    || node.optional
                    || node.declare
                    || !node.decorators.is_empty()
                    || node
                        .type_annotation
                        .as_ref()
                        .map(|a| span_of(a.type_annotation.span()))
                        != field.annotation
                    || node
                        .value
                        .as_ref()
                        .and_then(|v| InstanceSpan::from_oxc(v.without_parentheses().span()))
                        != proof.inputs.first().map(|v| v.span)
                    || !self.bindings.insert(key))
            {
                self.ambiguous_bindings.insert(key);
            }
        }
        walk::walk_property_definition(self, node);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        if let Some(id) = &function.id {
            let key = InstancePosition::from_oxc(id.span.start);
            if let Some(proof) = self.facts.tagged_bindings.get(&key)
                && let Some(result) = &proof.result
                && let TaggedResultOwner::Function { calls } = &result.owner
            {
                let binding = super::super::lexical_identity::LexicalDeclaration::of_function(
                    function,
                    self.scoping,
                );
                let signature = self
                    .checked
                    .project_calls
                    .function_signatures
                    .get(&SourceOffset(key.offset));
                let valid = self.seen_results.insert(key)
                    && key.instance == 0
                    && span_of(function.span) == result.home
                    && binding.is_some_and(|binding| {
                        self.scoping.symbol_span(binding.symbol) == id.span
                            && self.scoping.get_resolved_references(binding.symbol).count()
                                == calls.len()
                    })
                    && signature.is_some_and(|signature| {
                        signature.parameters.len() == function.params.items.len()
                            && signature.return_kind
                                == ReturnKind::Value(typeudon_hir::ValueType::plain(
                                    typeudon_hir::ScalarKind::Number,
                                ))
                    })
                    && returns::annotation_matches(
                        self.allocator,
                        self.source,
                        None,
                        result.annotation,
                        function,
                    )
                    && ReturnValues::matches(function, proof);
                if valid {
                    self.bindings.insert(key);
                } else {
                    self.bindings.remove(&key);
                }
            }
        }
        self.records.function(function);
        walk::walk_function(self, function, flags);
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        self.records
            .observe_public_method(method, self.classes.last().copied().flatten());
        self.records
            .fresh
            .method(method, self.classes.last().copied().flatten());
        if let PropertyKey::StaticIdentifier(name) = &method.key {
            let key = InstancePosition::from_oxc(name.span.start);
            if let Some(proof) = self.facts.tagged_bindings.get(&key)
                && let Some(result) = &proof.result
                && let TaggedResultOwner::Method(receipt) = &result.owner
            {
                let valid = self.seen_results.insert(key)
                    && key.instance == 0
                    && returns::matches(
                        returns::Source {
                            allocator: self.allocator,
                            text: self.source,
                            copies: None,
                        },
                        method,
                        returns::Site {
                            class: self.classes.last().copied().flatten(),
                            declaration: span_of(name.span),
                            home: Some(result.home),
                            annotation: result.annotation,
                            proof: receipt,
                        },
                    )
                    && ReturnValues::matches(&method.value, proof);
                if valid {
                    self.bindings.insert(key);
                } else {
                    self.bindings.remove(&key);
                }
            }
        }
        walk::walk_method_definition(self, method);
    }

    fn visit_variable_declarator(&mut self, node: &VariableDeclarator<'a>) {
        self.records
            .declaration(node, self.scopes.last().copied().flatten());
        self.cells
            .declaration(node, self.scopes.last().copied().flatten());
        if let BindingPattern::BindingIdentifier(id) = &node.id {
            let site = span_of(id.span);
            if let Some(&owner) = self.aliases.get(&site)
                && let Some(init) = node.init.as_ref().map(|e| e.without_parentheses())
                && let Some(receiver) = self.receiver(init, owner)
                && let Some(symbol) = id.symbol_id.get()
                && self.scoping.symbol_span(symbol) == id.span
                && !self
                    .scoping
                    .get_resolved_references(symbol)
                    .any(|r| r.is_write())
            {
                record_unique(
                    &mut self.observed_aliases,
                    site,
                    (span_of(init.span()), receiver),
                );
            }
            self.binding(
                id,
                None,
                node.type_annotation
                    .as_ref()
                    .map(|ann| super::super::callable_arrays::span(ann.type_annotation.span())),
                node.init.as_ref(),
            );
        }
        walk::walk_variable_declarator(self, node);
    }

    fn visit_formal_parameters(&mut self, parameters: &FormalParameters<'a>) {
        for (position, node) in parameters.items.iter().enumerate() {
            if let BindingPattern::BindingIdentifier(id) = &node.pattern
                && !node.optional
                && node.decorators.is_empty()
            {
                let key = InstancePosition::from_oxc(id.span.start);
                let init = node.initializer.as_deref();
                if node.initializer.is_none() {
                    self.binding(
                        id,
                        Some(position),
                        node.type_annotation.as_ref().map(|ann| {
                            super::super::callable_arrays::span(ann.type_annotation.span())
                        }),
                        None,
                    );
                } else if self.facts.tagged_bindings.contains_key(&key) {
                    self.binding(
                        id,
                        Some(position),
                        node.type_annotation.as_ref().map(|ann| {
                            super::super::callable_arrays::span(ann.type_annotation.span())
                        }),
                        init,
                    );
                }
            }
        }
        walk::walk_formal_parameters(self, parameters);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let site = span_of(call.span);
        if let Some(&index) = self.facts.calls.get(&site)
            && !self.facts.signatures[index].callable_formals.is_empty()
            && let Some(binding) = self.direct_target(call)
        {
            self.direct_calls.insert(site, binding);
            if self.facts.signatures[index]
                .callable_formals
                .contains(&binding)
                || self
                    .facts
                    .callable_locals
                    .get(&binding)
                    .is_some_and(|proof| proof.signature == index)
            {
                self.callable_calls.insert(site, binding);
            }
        }
        if !call.optional
            && let Expression::StaticMemberExpression(member) = call.callee.without_parentheses()
            && self.fields.contains_key(&span_of(member.span))
        {
            record_unique(
                &mut self.roles,
                span_of(member.span),
                TaggedFieldRole::Dispatch(span_of(call.span)),
            );
        }
        self.records.fresh_call(
            self.scopes.last().copied().flatten(),
            call,
            self.classes.last().copied().flatten(),
            self.source,
        );
        self.records
            .call(call, self.scopes.last().copied().flatten());
        self.cells.call(call, self.scopes.last().copied().flatten());
        if let Some(span) = InstanceSpan::from_oxc(call.span)
            && let Some(Some(key)) = self.result_calls.get(&span).copied()
            && let Some(proof) = self.facts.tagged_bindings.get(&key)
            && let Some(result) = &proof.result
        {
            let selected = match &result.owner {
                TaggedResultOwner::Method(method) => returns::matches_call_target(
                    self.checked,
                    call,
                    key.offset,
                    method.static_method,
                ),
                TaggedResultOwner::Function { .. } => {
                    let site = typeudon_frontend_registration::site::Site::of_oxc_call(call);
                    let target = self
                        .checked
                        .project_calls
                        .function_calls
                        .get(&site)
                        .and_then(|call| call.ordinary());
                    target == Some(crate::hir::FunctionId(key.offset))
                        && self.direct_target(call) == Some(key)
                }
            };
            if selected && self.seen_calls.insert(span) {
                record_unique(
                    &mut self.values,
                    span,
                    RetainedValue::Leaf(proof.signature, Some(key)),
                );
            } else {
                self.result_calls.insert(span, None);
            }
        }
        for (position, argument) in call.arguments.iter().enumerate() {
            if let Some(value) = argument.as_expression().map(|e| e.without_parentheses())
                && let Some(site) = InstanceSpan::from_oxc(call.span)
                && let Some(input) = InstanceSpan::from_oxc(value.span())
                && self.facts.callable_arguments.get(&(site, position)) == Some(&input)
            {
                let span = span_of(value.span());
                if self.facts.functions.contains_key(&span) || self.facts.named.contains_key(&span)
                {
                    self.argument_values.insert(span);
                } else if let Expression::Identifier(id) = value
                    && let Some(reference) = id.reference_id.get()
                    && let Some(scope) = self.scopes.last().copied().flatten()
                    && let Some(binding) = resolved_read(id, reference, scope, self.scoping)
                {
                    self.argument_reads.insert(InstancePosition::from_oxc(
                        self.scoping.symbol_span(binding.symbol).start,
                    ));
                }
            }
            if let Some(value) = argument.as_expression()
                && let (Some(span), Some(call_span)) = (
                    InstanceSpan::from_oxc(value.without_parentheses().span()),
                    InstanceSpan::from_oxc(call.span),
                )
                && self.input_sites.contains(&span)
            {
                record_unique(&mut self.arguments, span, (call_span, position));
            }
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if let Some(&key) = self.fields.get(&span_of(member.span)) {
            let proof = &self.facts.tagged_bindings[&key];
            let field = proof.field.as_ref().unwrap();
            let access = field.accesses[&span_of(member.span)];
            let receiver = member.object.without_parentheses();
            if self.receiver(receiver, field.owner) != Some(access.binding)
                || member.optional
                || member.property.name.as_str() != field.name
                || span_of(member.property.span) != access.member
                || span_of(receiver.span()) != access.receiver
                || !self.seen_fields.insert(span_of(member.span))
            {
                self.ambiguous_bindings.insert(key);
            }
        }
        self.records.member(member);
        self.cells
            .member(member, self.scopes.last().copied().flatten());
        walk::walk_static_member_expression(self, member);
    }

    fn visit_simple_assignment_target(&mut self, target: &SimpleAssignmentTarget<'a>) {
        if let SimpleAssignmentTarget::StaticMemberExpression(member) = target {
            self.cells
                .write_target(member, self.scopes.last().copied().flatten());
        }
        walk::walk_simple_assignment_target(self, target);
    }

    fn visit_unary_expression(&mut self, unary: &UnaryExpression<'a>) {
        if unary.operator == UnaryOperator::Delete
            && let Expression::StaticMemberExpression(member) = unary.argument.without_parentheses()
        {
            self.cells
                .write_target(member, self.scopes.last().copied().flatten());
        }
        walk::walk_unary_expression(self, unary);
    }

    fn visit_assignment_expression(&mut self, assignment: &AssignmentExpression<'a>) {
        self.records
            .assignment(assignment, self.scopes.last().copied().flatten());
        self.cells
            .assignment(assignment, self.scopes.last().copied().flatten());
        if (!self.facts.tagged_bindings.is_empty() || !self.facts.callable_locals.is_empty())
            && assignment.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assignment.left
            && let Some(symbol) = id
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            && let Some(span) =
                InstanceSpan::from_oxc(assignment.right.without_parentheses().span())
            && self.input_sites.contains(&span)
        {
            record_unique(
                &mut self.stores,
                span,
                InstancePosition::from_oxc(self.scoping.symbol_span(symbol).start),
            );
        }
        if assignment.operator == AssignmentOperator::Assign
            && let AssignmentTarget::StaticMemberExpression(member) = &assignment.left
            && let Some(&key) = self.fields.get(&span_of(member.span))
            && let Some(span) =
                InstanceSpan::from_oxc(assignment.right.without_parentheses().span())
        {
            record_unique(&mut self.stores, span, key);
            record_unique(
                &mut self.roles,
                span_of(member.span),
                TaggedFieldRole::Store(span_of(assignment.right.without_parentheses().span())),
            );
        }
        walk::walk_assignment_expression(self, assignment);
    }

    fn visit_object_expression(&mut self, object: &ObjectExpression<'a>) {
        self.records
            .fresh_literal(object, self.scopes.last().copied().flatten(), self.source);
        self.records.public_return_literal(
            object,
            self.scopes.last().copied().flatten(),
            self.source,
        );
        walk::walk_object_expression(self, object);
    }
    fn visit_expression(&mut self, expression: &Expression<'a>) {
        if self.facts.tagged_bindings.is_empty() && self.facts.callable_locals.is_empty() {
            walk::walk_expression(self, expression);
            return;
        }
        let raw = expression.span();
        if let Some(span) = InstanceSpan::from_oxc(raw)
            && self.value_sites.contains(&span)
        {
            let legacy = span_of(raw);
            if let Expression::StaticMemberExpression(_) = expression
                && let Some(&key) = self.fields.get(&legacy)
            {
                record_unique(&mut self.roles, legacy, TaggedFieldRole::Transfer);
                record_unique(
                    &mut self.values,
                    span,
                    RetainedValue::Leaf(self.facts.tagged_bindings[&key].signature, Some(key)),
                );
            } else if let Some(&key) = self.array_reads.get(&span) {
                record_unique(
                    &mut self.values,
                    span,
                    RetainedValue::Leaf(self.facts.tagged_bindings[&key].signature, Some(key)),
                );
            } else if let Some(&(signature, _)) = self
                .facts
                .functions
                .get(&legacy)
                .or_else(|| self.facts.named.get(&legacy))
            {
                record_unique(&mut self.values, span, RetainedValue::Leaf(signature, None));
            } else if let Expression::StaticMemberExpression(member) = expression
                && let Some((signature, selected)) =
                    self.records
                        .selected_value(member, span, self.scopes.last().copied().flatten())
            {
                record_unique(
                    &mut self.values,
                    span,
                    RetainedValue::RecordMember(signature, selected),
                );
            } else if let Expression::ConditionalExpression(choice) = expression {
                if let (Some(yes), Some(no)) = (
                    InstanceSpan::from_oxc(choice.consequent.without_parentheses().span()),
                    InstanceSpan::from_oxc(choice.alternate.without_parentheses().span()),
                ) {
                    record_unique(&mut self.values, span, RetainedValue::Selection([yes, no]));
                }
            } else if let Expression::Identifier(read) = expression
                && let (Some(scope), Some(reference)) = (
                    self.scopes.last().copied().flatten(),
                    read.reference_id.get(),
                )
                && let Some(actual) = resolved_read(read, reference, scope, self.scoping)
            {
                let symbol = actual.symbol;
                let key = InstancePosition::from_oxc(self.scoping.symbol_span(symbol).start);
                let key = self.array_callbacks.get(&key).copied().unwrap_or(key);
                if let Some(proof) = self
                    .facts
                    .tagged_bindings
                    .get(&key)
                    .or_else(|| self.facts.callable_locals.get(&key))
                {
                    record_unique(
                        &mut self.values,
                        span,
                        RetainedValue::Leaf(proof.signature, Some(key)),
                    );
                } else {
                    self.capture_reads.push((span, symbol));
                }
            }
        }
        walk::walk_expression(self, expression);
    }
}

#[derive(Clone, Copy)]
pub(super) struct ReturnedValue {
    pub(super) object: Option<Address>,
    pub(super) call: Option<InstanceSpan>,
    pub(super) span: InstanceSpan,
    pub(super) reference: Option<oxc_syntax::reference::ReferenceId>,
}
#[derive(Default)]
pub(super) struct ReturnValues(pub(super) std::vec::Vec<Option<ReturnedValue>>);
impl ReturnValues {
    fn matches(function: &Function<'_>, proof: &crate::check::TaggedBindingProjection) -> bool {
        let Some(body) = &function.body else {
            return false;
        };
        let mut values = Self::default();
        values.visit_function_body(body);
        values
            .0
            .into_iter()
            .map(|value| value.map(|value| value.span))
            .eq(proof.inputs.iter().map(|input| Some(input.span)))
    }
}
impl<'a> Visit<'a> for ReturnValues {
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_syntax::scope::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        self.0
            .push(statement.argument.as_ref().and_then(|expression| {
                let value = expression.without_parentheses();
                Some(ReturnedValue {
                    object: match value {
                        Expression::ObjectExpression(obj) => Some(obj.as_ref().unstable_address()),
                        _ => None,
                    },
                    call: match value {
                        Expression::CallExpression(call) => InstanceSpan::from_oxc(call.span),
                        _ => None,
                    },
                    span: InstanceSpan::from_oxc(value.span())?,
                    reference: match value {
                        Expression::Identifier(read) => read.reference_id.get(),
                        _ => None,
                    },
                })
            }));
    }
}

/// A signature may be shared by closed storage and an open formal.
/// A verified binding owns only its own inputs, never every value
/// whose lowered signature happens to match.
#[derive(Default)]
pub(in crate::tsnormalize) struct Callable {
    pub(in crate::tsnormalize) calls: HashMap<SourceSpan, InstancePosition>,
    pub(in crate::tsnormalize) values: HashMap<SourceSpan, (SourceOffset, u32)>,
}

#[derive(Default)]
pub(super) struct Verified<'a> {
    pub(super) callable: Callable,
    pub(super) bindings: HashSet<InstancePosition>,
    pub(super) captures: HashSet<Address>,
    pub(super) records: super::record_receipts::RecordAnnotations<'a>,
    pub(super) cell_constructors: HashSet<Address>,
}

/// What a query types changes only together with the queried binding.
fn link_queries(
    facts: &FunctionTagFacts,
    neighbors: &mut HashMap<InstancePosition, std::vec::Vec<InstancePosition>>,
) {
    for query in facts.storage_queries.values() {
        for &(typed, _) in &query.typed {
            neighbors.entry(query.binding).or_default().push(typed);
            neighbors.entry(typed).or_default().push(query.binding);
        }
    }
}

pub(super) fn verified<'a>(
    allocator: &'a Allocator,
    program: &Program<'a>,
    scoping: &Scoping,
    checked: &CheckedSource,
    origins: &CaptureOrigins,
    cells: &super::super::closure_cells::RetainedEntryTypes,
) -> anyhow::Result<Verified<'a>> {
    let facts = &checked.function_tags;
    if facts.tagged_bindings.is_empty()
        && facts.functions.is_empty()
        && facts.named.is_empty()
        && facts.calls.is_empty()
    {
        return Ok(Verified::default());
    }
    let mut result_calls = HashMap::default();
    for (&key, proof) in &facts.tagged_bindings {
        if let Some(result) = &proof.result {
            for call in result.owner.calls() {
                result_calls
                    .entry(InstanceSpan::authored(call.start, call.end))
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(key));
            }
        }
    }

    let verified_arrays = super::super::callable_arrays::verified(
        program,
        scoping,
        facts
            .tagged_bindings
            .values()
            .filter_map(|proof| proof.array.as_ref().map(|array| (array, &[][..]))),
        None,
    );
    let mut array_bindings = HashSet::default();
    let mut array_reads = HashMap::default();
    let mut array_callbacks = HashMap::default();
    for (&key, proof) in &facts.tagged_bindings {
        if let Some(array) = &proof.array
            && verified_arrays.contains(&array.bindings[0].declaration)
        {
            array_bindings.insert(key);
            for read in &array.reads {
                array_reads.insert(InstanceSpan::authored(read.start, read.end), key);
            }
            for (parameter, _) in &array.callbacks {
                array_callbacks.insert(InstancePosition::authored(parameter.start), key);
            }
        }
    }
    let mut tree = Receipts {
        allocator,
        source: program.source_text,
        checked,
        classes: std::vec::Vec::new(),
        result_calls,
        seen_calls: HashSet::default(),
        callable_calls: HashMap::default(),
        direct_calls: HashMap::default(),
        argument_values: HashSet::default(),
        argument_reads: HashSet::default(),
        seen_results: HashSet::default(),
        fields: facts
            .tagged_bindings
            .iter()
            .filter_map(|(&key, p)| Some((key, p.field.as_ref()?)))
            .flat_map(|(key, field)| field.accesses.keys().map(move |&span| (span, key)))
            .collect(),
        aliases: facts
            .tagged_bindings
            .values()
            .filter_map(|p| p.field.as_ref())
            .flat_map(|field| field.aliases.keys().map(move |&key| (key, field.owner)))
            .collect(),
        observed_aliases: HashMap::default(),
        seen_fields: HashSet::default(),
        roles: HashMap::default(),
        facts,
        records: super::record_receipts::Records::new(allocator, scoping, checked),
        cells: super::cell_receipts::Cells::new(cells, checked, scoping, origins),
        scoping,
        bindings: array_bindings,
        ambiguous_bindings: HashSet::default(),
        input_sites: facts
            .tagged_bindings
            .values()
            .chain(facts.callable_locals.values())
            .flat_map(|proof| proof.inputs.iter().map(|input| input.span))
            .collect(),
        value_sites: facts
            .tagged_bindings
            .values()
            .chain(facts.callable_locals.values())
            .flat_map(|proof| {
                proof
                    .inputs
                    .iter()
                    .flat_map(|input| input.values.iter().map(|node| node.span))
            })
            .collect(),
        source_bindings: HashMap::default(),
        capture_reads: std::vec::Vec::new(),
        scopes: std::vec::Vec::new(),
        arguments: HashMap::default(),
        defaults: HashMap::default(),
        stores: HashMap::default(),
        values: HashMap::default(),
        array_reads,
        array_callbacks,
    };
    tree.records.observe_literal_origins(program);
    tree.visit_program(program);
    let sources = tree
        .source_bindings
        .iter()
        .chain(tree.cells.sources.iter())
        .chain(tree.records.sources.iter())
        .map(|(&address, &(_, symbol))| (address, symbol))
        .collect();
    let captures = RetainedEntries::prove(program, scoping, origins, &sources);
    for (span, symbol) in tree.capture_reads {
        if let Some(parameter) = captures.parameters.get(&symbol)
            && let Some(&(key, _)) = tree.source_bindings.get(&parameter.origin.declaration)
            && let Some(proof) = facts.tagged_bindings.get(&key)
        {
            record_unique(
                &mut tree.values,
                span,
                RetainedValue::Leaf(proof.signature, Some(key)),
            );
        }
    }
    let mut pending: std::vec::Vec<_> = captures
        .blocked
        .iter()
        .filter_map(|address| tree.source_bindings.get(address).map(|&(key, _)| key))
        .chain(tree.ambiguous_bindings.iter().copied())
        .collect();
    let verified_cells = tree.cells.verify(origins, &captures);
    pending.extend(verified_cells.blocked);
    for (span, key) in verified_cells.values {
        if tree.value_sites.contains(&span) {
            record_unique(
                &mut tree.values,
                span,
                RetainedValue::Leaf(facts.tagged_bindings[&key].signature, Some(key)),
            );
        }
    }
    for (span, key) in verified_cells.stores {
        record_unique(&mut tree.stores, span, key);
    }
    let mut neighbors: HashMap<_, std::vec::Vec<_>> = HashMap::default();
    for constructor in cells.tag_constructors.values() {
        let roots = &constructor.rewrite_roots;
        if let Some(&first) = roots.iter().next() {
            for &root in roots {
                neighbors.entry(first).or_default().push(root);
                neighbors.entry(root).or_default().push(first);
            }
        }
    }
    link_queries(facts, &mut neighbors);
    for (&key, proof) in facts.tagged_bindings.iter().chain(&facts.callable_locals) {
        if !tree.bindings.contains(&key)
            || proof.field.as_ref().is_some_and(|field| {
                field
                    .aliases
                    .iter()
                    .any(|(name, init)| tree.observed_aliases.get(name) != Some(&Some(*init)))
                    || field.accesses.iter().any(|(span, access)| {
                        tree.fields.get(span) != Some(&key)
                            || !tree.seen_fields.contains(span)
                            || tree.roles.get(span) != Some(&Some(access.role))
                    })
            })
            || proof.result.as_ref().is_some_and(|result| {
                result.owner.calls().iter().any(|call| {
                    let span = InstanceSpan::authored(call.start, call.end);
                    !tree.seen_calls.contains(&span)
                        || tree.result_calls.get(&span) != Some(&Some(key))
                })
            })
        {
            pending.push(key);
        }
        for (at, input) in proof.inputs.iter().enumerate() {
            let span = input.span;
            let linked = match (proof.argument_position, input.origin) {
                (Some(position), TaggedInputOrigin::Argument(call)) => {
                    tree.arguments.get(&span) == Some(&Some((call, position)))
                }
                (Some(_), TaggedInputOrigin::Default) => {
                    tree.defaults.get(&span) == Some(&Some(key))
                }
                (_, TaggedInputOrigin::Assignment) => tree.stores.get(&span) == Some(&Some(key)),
                (None, TaggedInputOrigin::Value) => {
                    proof.array.is_some() || proof.result.is_some() || at == 0
                }
                _ => false,
            };
            if !linked || input.values.first().map(|node| node.span) != Some(span) {
                pending.push(key);
            }
            for node in &input.values {
                if let Some(other) = node.value.dependency() {
                    neighbors.entry(key).or_default().push(other);
                    neighbors.entry(other).or_default().push(key);
                }
                let expected = match node.value {
                    TaggedValue::Leaf(alias) => RetainedValue::Leaf(proof.signature, alias),
                    TaggedValue::RecordMember(member) => {
                        RetainedValue::RecordMember(proof.signature, member)
                    }
                    TaggedValue::Selection(arms) => RetainedValue::Selection(arms),
                };
                if tree.values.get(&node.span) != Some(&Some(expected)) {
                    pending.push(key);
                }
            }
        }
    }
    while let Some(key) = pending.pop() {
        tree.bindings.remove(&key);
        if let Some(edges) = neighbors.remove(&key) {
            pending.extend(edges);
        }
    }
    // The same verified graph owns local aliases and later assignments.
    // Take only components actually reached from retained callable arguments.
    let mut pending: std::vec::Vec<_> = tree.argument_reads.into_iter().collect();
    let mut callable_locals = HashSet::default();
    while let Some(key) = pending.pop() {
        if tree.bindings.contains(&key)
            && let Some(proof) = facts.callable_locals.get(&key)
            && callable_locals.insert(key)
        {
            pending.extend(neighbors.remove(&key).into_iter().flatten());
            for node in proof.inputs.iter().flat_map(|input| &input.values) {
                if matches!(node.value, TaggedValue::Leaf(None)) {
                    tree.argument_values.insert(node.span.oxc_source_span());
                }
            }
        }
    }
    tree.callable_calls
        .retain(|_, key| !facts.callable_locals.contains_key(key) || callable_locals.contains(key));
    tree.bindings
        .retain(|key| !facts.callable_locals.contains_key(key));
    let retained_captures = captures
        .parameters
        .values()
        .filter(|parameter| {
            tree.source_bindings
                .get(&parameter.origin.declaration)
                .is_some_and(|&(key, _)| tree.bindings.contains(&key))
        })
        .map(|parameter| parameter.address)
        .collect();
    let selected_reads = facts
        .tagged_bindings
        .iter()
        .filter(|(key, _)| tree.bindings.contains(key))
        .flat_map(|(_, proof)| proof.inputs.iter().flat_map(|input| &input.values))
        .filter_map(|node| matches!(node.value, TaggedValue::RecordMember(_)).then_some(node.span))
        .collect();
    let records = tree.records.finish(
        &selected_reads,
        &tree.bindings,
        origins,
        &captures,
        &sources,
    )?;
    let callable = verified_callables(
        facts,
        tree.callable_calls,
        &tree.argument_values,
        &tree.direct_calls,
        &tree.bindings,
        &records,
    );
    Ok(Verified {
        callable,
        cell_constructors: cells
            .tag_constructors
            .values()
            .filter(|constructor| {
                !constructor.rewrite_roots.is_empty()
                    && constructor.rewrite_roots.is_subset(&tree.bindings)
            })
            .map(|constructor| constructor.parameter)
            .collect(),
        bindings: tree.bindings,
        captures: retained_captures,
        records,
    })
}

fn verified_callables(
    facts: &FunctionTagFacts,
    calls: HashMap<SourceSpan, InstancePosition>,
    argument_values: &HashSet<SourceSpan>,
    direct_calls: &HashMap<SourceSpan, InstancePosition>,
    bindings: &HashSet<InstancePosition>,
    records: &super::record_receipts::RecordAnnotations<'_>,
) -> Callable {
    let mut callable = Callable {
        calls,
        ..Default::default()
    };
    if !callable.calls.is_empty() {
        let mut open: HashSet<_> = callable
            .calls
            .keys()
            .map(|site| facts.calls[site])
            .collect();
        let mut numeric: HashSet<_> = bindings
            .iter()
            .filter_map(|key| facts.tagged_bindings.get(key))
            .flat_map(|proof| &proof.inputs)
            .flat_map(|input| &input.values)
            .map(|node| node.span.oxc_source_span())
            .collect();
        // Every remaining dispatch and target has to belong to an
        // independently verified numeric component. Otherwise a restored
        // call could still receive a tag, or pass a function to a dispatch.
        for (site, index) in &facts.calls {
            if !open.contains(index) || callable.calls.contains_key(site) {
                continue;
            }
            if let Some(key) = direct_calls.get(site)
                && bindings.contains(key)
                && facts
                    .tagged_bindings
                    .get(key)
                    .is_some_and(|proof| proof.signature == *index)
            {
                continue;
            }
            if let Some(span) = InstanceSpan::from_oxc(Span::new(site.start, site.end))
                && let Some(target) = records.direct_invocations.get(&span)
                && let Some((_, member)) = facts.direct_record_members.get(&span)
                && facts.registered_target(*index, member.producer.oxc_source_span())
                    == Some(*target)
            {
                numeric.insert(member.producer.oxc_source_span());
                continue;
            }
            open.remove(index);
        }
        for (span, (index, _)) in facts.functions.iter().chain(&facts.named) {
            if !numeric.contains(span) && !argument_values.contains(span) {
                open.remove(index);
            }
        }
        callable
            .calls
            .retain(|site, _| open.contains(&facts.calls[site]));
        for (&span, &(index, tag)) in facts.functions.iter().chain(&facts.named) {
            // A record member or a field can share the lowered signature
            // without being an input to the callable parameter.
            if !open.contains(&index) || numeric.contains(&span) || !argument_values.contains(&span)
            {
                continue;
            }
            let Some(registered) = facts.registered_target(index, span) else {
                continue;
            };
            let target = match registered {
                TagTarget::Expression(source) => SourceOffset(source.start),
                TagTarget::Declaration(offset) => offset,
            };
            callable.values.insert(span, (target, tag));
        }
    }
    callable
}
