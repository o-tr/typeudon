//! Optional direct targets. Only the retained invocation can consume a fresh
//! selection, and only a discardable selection may skip its evaluation.
use super::super::super::{closed_results, retained_source};
use super::super::receipts::{ReturnValues, record_unique};
use super::*;
use crate::check::FreshRecordCall;
use typeudon_semantics::property_name::property_name;

struct ResultSite {
    owner: SourceSpan,
    method: String,
    allocation: InstanceSpan,
    object: Address,
    discardable: bool,
}

struct Selection {
    method: String,
    field: String,
    bare: bool,
}

#[derive(Default)]
pub(in super::super) struct Fresh {
    instances: HashSet<ScopeId>,
    methods: HashSet<u32>,
    allocations: HashSet<InstanceSpan>,
    returns: HashMap<u32, Option<ResultSite>>,
    layouts: HashMap<InstanceSpan, Option<(Address, RecordLayout)>>,
    selections: HashMap<InstanceSpan, Option<Selection>>,
}

impl Fresh {
    pub(super) fn new(facts: &FunctionTagFacts) -> Self {
        let mut fresh = Self::default();
        for proof in facts.fresh_record_calls.values() {
            fresh.methods.insert(proof.method.0);
            fresh.allocations.insert(proof.allocation);
        }
        fresh
    }

    pub(in super::super) fn method(
        &mut self,
        method: &MethodDefinition<'_>,
        class: Option<SourceSpan>,
    ) {
        if !method.r#static
            && let Some(scope) = method.value.scope_id.get()
        {
            self.instances.insert(scope);
        }
        if !self.methods.contains(&method.key.span().start) {
            return;
        }
        let Some(class) = class else { return };
        let Some(body) = &method.value.body else {
            return;
        };
        let mut values = ReturnValues::default();
        values.visit_function_body(body);
        let [Some(value)] = values.0.as_slice() else {
            return;
        };
        if !method.r#static
            && !method.computed
            && !method.optional
            && method.decorators.is_empty()
            && method.kind == MethodDefinitionKind::Method
            && !method.value.r#async
            && !method.value.generator
        {
            let Some(name) = property_name(&method.key).map(std::borrow::Cow::into_owned) else {
                return;
            };
            let Some(object) = value.object else { return };
            record_unique(
                &mut self.returns,
                method.key.span().start,
                ResultSite {
                    owner: class,
                    method: name,
                    allocation: value.span,
                    object,
                    discardable: typeudon_frontend_registration::completions::discardable_return(
                        &method.value,
                    ),
                },
            );
        }
    }

    pub(super) fn finish(
        self,
        facts: &FunctionTagFacts,
        bindings: &HashSet<InstancePosition>,
        annotations: &mut RecordAnnotations<'_>,
    ) {
        for (site, name) in self.selections {
            let Some(selection) = name else { continue };
            let proof = &facts.fresh_record_calls[&site];
            let Some(Some(result)) = self.returns.get(&proof.method.0) else {
                continue;
            };
            if InstanceSpan::authored(result.owner.start, result.owner.end) != proof.owner
                || result.method != selection.method
                || result.allocation != proof.allocation
            {
                continue;
            }
            let Some(Some((address, layout))) = self.layouts.get(&result.allocation) else {
                continue;
            };
            let Some(tag) = layout.tags.get(&selection.field) else {
                continue;
            };
            let span = SourceSpan {
                start: site.start.offset,
                end: site.end,
            };
            if *address == result.object
                && tag.producer == proof.producer
                && tag.binding.is_none()
                && facts.calls.get(&span) == Some(&tag.signature)
                && facts.signatures[tag.signature]
                    .required_tag_bindings
                    .is_subset(bindings)
            {
                annotations.direct_invocations.insert(site, proof.target);
                if result.discardable
                    && selection.bare
                    && annotations.method_returns.contains_key(&proof.method.0)
                {
                    annotations.discardable_selections.insert(site);
                }
            }
        }
    }
}

fn selection<'a>(
    checked: &CheckedSource,
    call: &CallExpression<'a>,
    class: Option<SourceSpan>,
    allocator: &'a Allocator,
    source: &str,
    proof: &FreshRecordCall,
) -> Option<Selection> {
    let owner = class?;
    let callee = call.callee.without_parentheses();
    let field = callee.as_member_expression()?;
    let Expression::CallExpression(factory) = field.object().without_parentheses() else {
        return None;
    };
    if call.optional
        || factory.optional
        || field.optional()
        || InstanceSpan::authored(owner.start, owner.end) != proof.owner
        || InstanceSpan::from_oxc(callee.span())? != proof.selection
        || InstanceSpan::from_oxc(factory.span)? != proof.factory
        || !closed_results::matches_call_target(checked, factory, proof.method.0, false)
        || !retained_source::expression_matches(allocator, source, span_of(callee.span()), callee)
    {
        return None;
    }
    let member = factory
        .callee
        .without_parentheses()
        .as_member_expression()?;
    Some(Selection {
        method: member.static_property_name()?.as_str()?.to_owned(),
        field: field.static_property_name()?.as_str()?.to_owned(),
        bare: factory.arguments.is_empty() && !field.is_computed() && !member.is_computed(),
    })
}

impl<'a> Records<'_, 'a> {
    pub(in super::super) fn fresh_call(
        &mut self,
        scope: Option<ScopeId>,
        call: &CallExpression<'a>,
        class: Option<SourceSpan>,
        source: &str,
    ) {
        let Some(site) = InstanceSpan::from_oxc(call.span) else {
            return;
        };
        let Some(proof) = self.checked.function_tags.fresh_record_calls.get(&site) else {
            return;
        };
        if let Some(scope) = scope
            && self
                .scoping
                .scope_ancestors(scope)
                .find(|&s| self.scoping.scope_flags(s).is_function())
                .is_some_and(|s| self.fresh.instances.contains(&s))
            && let Some(name) = selection(
                self.checked,
                call,
                class,
                self.builder.allocator(),
                source,
                proof,
            )
        {
            record_unique(&mut self.fresh.selections, site, name);
        } else {
            self.fresh.selections.insert(site, None);
        }
    }

    pub(in super::super) fn fresh_literal(
        &mut self,
        object: &ObjectExpression<'a>,
        scope: Option<ScopeId>,
        source: &str,
    ) {
        let Some(site) = InstanceSpan::from_oxc(object.span) else {
            return;
        };
        if !self.fresh.allocations.contains(&site) {
            return;
        }
        let Some(mut layout) = self.record_layout(object, site, scope) else {
            self.fresh.layouts.insert(site, None);
            return;
        };
        for property in &object.properties {
            let ObjectPropertyKind::ObjectProperty(property) = property else {
                continue;
            };
            let Some(name) = property_name(&property.key).map(std::borrow::Cow::into_owned) else {
                continue;
            };
            let value = property.value.without_parentheses();
            if let Some(field) = layout.tags.get(&name)
                && !self.retained_producer(value, field, scope, source)
            {
                layout.tags.remove(&name);
            }
        }
        record_unique(
            &mut self.fresh.layouts,
            site,
            (object.unstable_address(), layout),
        );
    }

    pub(super) fn retained_producer(
        &self,
        value: &Expression<'a>,
        field: &TagField,
        scope: Option<ScopeId>,
        source: &str,
    ) -> bool {
        let span = span_of(value.span());
        let facts = &self.checked.function_tags;
        let Some(target) = facts.registered_target(field.signature, span) else {
            return false;
        };
        match (target, value) {
            (TagTarget::Expression(origin), Expression::ArrowFunctionExpression(_)) => {
                span == origin
                    && retained_source::expression_matches(
                        self.builder.allocator(),
                        source,
                        span,
                        value,
                    )
            }
            (TagTarget::Declaration(start), Expression::Identifier(read)) => {
                let Some((reference, scope)) = read.reference_id.get().zip(scope) else {
                    return false;
                };
                resolved_read(read, reference, scope, self.scoping).is_some_and(|actual| {
                    self.scoping.symbol_span(actual.symbol).start == start.0
                        && !self.scoping.symbol_is_mutated(actual.symbol)
                })
            }
            _ => false,
        }
    }
}
