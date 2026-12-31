//! A record annotation must describe the same numeric tags that its actual
//! authored field conversions store. Close the local holder's member-use
//! component before consuming the shared checked record layout projection.
use super::super::capture_transport::{CaptureOrigins, RetainedEntries};
use super::super::lexical_identity::resolved_read;
use super::receipts::ReturnValues;
use super::*;
use crate::check::{
    RecordTagAnnotation, TaggedRecordMember, TaggedValue, type_projection::PrintableType,
};
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::Visit;
use oxc_syntax::scope::ScopeId;
use oxc_syntax::{reference::ReferenceId, symbol::SymbolId};
use std::rc::Rc;
mod fresh;
mod returns;
use returns::{ReturnedCall, ReturnedFunction};
use typeudon_semantics::property_name::property_name;

#[derive(Clone, Copy, PartialEq, Eq)]
struct TagField {
    replacement: Option<InstanceSpan>,
    signature: usize,
    producer: InstanceSpan,
    binding: Option<InstancePosition>,
    producer_capture: Option<InstanceSpan>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct BoundProducer {
    signature: usize,
    binding: InstancePosition,
    capture: Option<InstanceSpan>,
}

#[derive(Clone, Copy)]
struct CapturedProducer {
    symbol: SymbolId,
    binding: InstancePosition,
}

#[derive(Clone)]
struct RecordLayout {
    fields: HashSet<String>,
    tags: HashMap<String, TagField>,
}

#[derive(Clone)]
struct Candidate {
    key: InstancePosition,
    origin: InstancePosition,
    carrier: crate::hir::ValueType,
    annotated: bool,
    layout: Rc<RecordLayout>,
}

struct CandidateProjection<'a> {
    symbol: SymbolId,
    candidate: Candidate,
    plan: Option<AnnotationPlan<'a>>,
}

pub(super) type FieldAnnotations<'a> = HashMap<String, TSSignature<'a>>;
pub(super) enum AnnotationPlan<'a> {
    Fields(FieldAnnotations<'a>),
    Whole(oxc_allocator::Box<'a, TSTypeAnnotation<'a>>),
}
#[derive(Default)]
pub(super) struct RecordAnnotations<'a> {
    pub(super) bindings: HashMap<InstancePosition, AnnotationPlan<'a>>,
    pub(super) returns: HashMap<SymbolId, oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    pub(super) method_returns: HashMap<u32, oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    pub(super) discardable_selections: HashSet<InstanceSpan>,
    pub(super) direct_invocations: HashMap<InstanceSpan, crate::check::TagTarget>,
}
impl RecordAnnotations<'_> {
    pub(super) fn is_empty(&self) -> bool {
        self.bindings.is_empty() && self.returns.is_empty() && self.method_returns.is_empty()
    }
}

struct PendingPublicReturn<'a> {
    projection: PrintableType,
    annotation: oxc_allocator::Box<'a, TSTypeAnnotation<'a>>,
    remaining: HashSet<InstanceSpan>,
    tags: std::vec::Vec<usize>,
    invalid: bool,
}

pub(super) struct Records<'s, 'a> {
    pub(super) fresh: fresh::Fresh,
    public_returns: HashMap<u32, PendingPublicReturn<'a>>,
    public_literals: HashMap<InstanceSpan, u32>,
    checked: &'s CheckedSource,
    scoping: &'s Scoping,
    builder: oxc_ast::builder::AstBuilder<'a>,
    candidates: HashMap<SymbolId, Candidate>,
    by_key: HashMap<InstancePosition, SymbolId>,
    pub(super) sources: HashMap<Address, (InstancePosition, SymbolId)>,
    literal_roots: HashMap<InstanceSpan, Option<Rc<RecordLayout>>>,
    literal_sources: HashMap<InstancePosition, SymbolId>,
    direct_calls: HashMap<InstanceSpan, (usize, TaggedRecordMember)>,
    alias_roots: HashSet<InstancePosition>,
    optimization_roots: HashSet<InstancePosition>,
    invalid_optimization_roots: HashSet<InstancePosition>,
    return_reads: HashSet<InstanceSpan>,
    seen_return_reads: HashSet<InstanceSpan>,
    return_calls: HashMap<InstanceSpan, Option<ReturnedCall>>,
    returned_functions: HashMap<SymbolId, Option<ReturnedFunction<'a>>>,
    annotations: RecordAnnotations<'a>,
    members: HashMap<ReferenceId, (String, InstanceSpan)>,
    calls: HashMap<ReferenceId, usize>,
    selected_reads: HashMap<ReferenceId, InstanceSpan>,
    alias_reads: HashSet<ReferenceId>,
    stores: HashSet<ReferenceId>,
    consumed: HashSet<InstanceSpan>,
    producer_bindings: HashMap<InstancePosition, HashMap<InstanceSpan, Option<BoundProducer>>>,
    captured_producers: HashMap<InstanceSpan, HashMap<ReferenceId, CapturedProducer>>,
    failed: bool,
}

impl<'a> Records<'_, 'a> {
    pub(super) fn observe_public_method(
        &mut self,
        method: &MethodDefinition<'a>,
        class: Option<SourceSpan>,
    ) {
        let key = method.key.span().start;
        let Some(fact) = self
            .checked
            .function_tags
            .public_record_returns
            .get(&key)
            .cloned()
        else {
            return;
        };
        if self.public_returns.contains_key(&key) {
            return;
        }
        let valid =
            !method.r#static
                && !method.computed
                && !method.optional
                && method.decorators.is_empty()
                && method.kind == MethodDefinitionKind::Method
                && !method.value.r#async
                && !method.value.generator
                && method.key.span().start == fact.site.start()
                && method.key.span().end == fact.site.end()
                && class.map(|span| InstanceSpan::authored(span.start, span.end))
                    == Some(fact.owner)
                && method.value.return_type.as_ref().and_then(|annotation| {
                    InstanceSpan::from_oxc(annotation.type_annotation.span())
                }) == Some(fact.annotation);
        if !valid {
            return;
        }
        let Some(projection) = self
            .checked
            .locals
            .printable_record_storage
            .get(&fact.site)
            .cloned()
        else {
            return;
        };
        let Some(carrier) = self
            .checked
            .project_calls
            .method_signatures
            .get(&SourceOffset(fact.site.start()))
            .and_then(|signature| match signature.return_kind {
                ReturnKind::Value(carrier) => Some(carrier),
                _ => None,
            })
        else {
            return;
        };
        let Some(annotation) =
            synthesized_functions::scope_free_annotation(&projection, carrier, &self.builder)
        else {
            return;
        };
        let Some(body) = &method.value.body else {
            return;
        };
        let mut values = ReturnValues::default();
        values.visit_function_body(body);
        if values.0.len() != fact.returns.len() {
            return;
        }
        let mut expected: HashMap<InstanceSpan, Option<u32>> = HashMap::default();
        if fact
            .returns
            .iter()
            .any(|site| expected.insert(site.span, site.forwarded).is_some())
        {
            return;
        }
        let mut remaining = HashSet::default();
        for value in &values.0 {
            let Some(value) = value else {
                return;
            };
            let Some(forwarded) = expected.remove(&value.span) else {
                return;
            };
            if let Some(target) = forwarded {
                let Some(call) = value.call else {
                    return;
                };
                if value.object.is_some()
                    || value.reference.is_some()
                    || call != value.span
                    || !self
                        .checked
                        .project_calls
                        .ordinary_method_target(
                            typeudon_frontend_registration::site::Site::of_oxc_call_span(
                                oxc_span::Span::new(value.span.start.offset, value.span.end),
                            ),
                            false,
                        )
                        .is_some_and(|target_id| target_id.0 == target)
                {
                    return;
                }
                let Some(target_fact) = self
                    .checked
                    .function_tags
                    .public_record_returns
                    .get(&target)
                else {
                    return;
                };
                if self
                    .checked
                    .locals
                    .printable_record_storage
                    .get(&target_fact.site)
                    != Some(&projection)
                {
                    return;
                }
                continue;
            }
            if value.object.is_none()
                || !remaining.insert(value.span)
                || self.public_literals.insert(value.span, key).is_some()
            {
                return;
            }
        }
        if !expected.is_empty() {
            return;
        }
        self.public_returns.insert(
            key,
            PendingPublicReturn {
                projection,
                annotation,
                remaining,
                tags: std::vec::Vec::new(),
                invalid: false,
            },
        );
    }

    pub(in super::super) fn public_return_literal(
        &mut self,
        object: &ObjectExpression<'a>,
        scope: Option<ScopeId>,
        source: &str,
    ) {
        let Some(site) = InstanceSpan::from_oxc(object.span) else {
            return;
        };
        let Some(&key) = self.public_literals.get(&site) else {
            return;
        };
        let Some(pending) = self.public_returns.get_mut(&key) else {
            return;
        };
        if !pending.remaining.remove(&site) {
            pending.invalid = true;
            return;
        }
        let projection = pending.projection.clone();
        let mut tags = std::vec::Vec::new();
        let valid = (|| -> Option<()> {
            let layout = self.record_layout(object, site, scope)?;
            let (fields, methods) = projection.registered_record_members()?;
            if !methods.is_empty() || layout.fields.len() != fields.len() {
                return None;
            }
            if fields
                .iter()
                .any(|field| !layout.fields.contains(&field.name))
            {
                return None;
            }
            let expected_tags: HashSet<_> = fields
                .iter()
                .filter(|field| matches!(field.ty, PrintableType::TaggedFunction(_)))
                .map(|field| field.name.as_str())
                .collect();
            if layout.tags.len() != expected_tags.len()
                || layout
                    .tags
                    .keys()
                    .any(|name| !expected_tags.contains(name.as_str()))
            {
                return None;
            }
            let mut properties = HashMap::default();
            for property in &object.properties {
                let ObjectPropertyKind::ObjectProperty(property) = property else {
                    return None;
                };
                let name = property_name(&property.key)?.into_owned();
                if properties.insert(name, property).is_some() {
                    return None;
                }
            }
            for field in fields {
                if !matches!(field.ty, PrintableType::TaggedFunction(_)) {
                    continue;
                }
                let tag = layout.tags.get(&field.name)?;
                if tag.binding.is_some() {
                    return None;
                }
                let property = properties.get(&field.name)?;
                let value = property.value.without_parentheses();
                if !self.retained_producer(value, tag, scope, source) {
                    return None;
                }
                tags.push(tag.signature);
            }
            Some(())
        })()
        .is_some();
        if let Some(pending) = self.public_returns.get_mut(&key) {
            if valid {
                pending.tags.extend(tags);
            } else {
                pending.invalid = true;
            }
        }
    }

    fn candidate(
        &mut self,
        id: &BindingIdentifier<'a>,
        annotation: Option<&TSTypeAnnotation<'a>>,
        tags: HashMap<String, TagField>,
    ) -> Option<()> {
        self.register_projection(id, self.candidate_projection(id, annotation, tags)?)
    }

    fn candidate_projection(
        &self,
        id: &BindingIdentifier<'a>,
        annotation: Option<&TSTypeAnnotation<'a>>,
        tags: HashMap<String, TagField>,
    ) -> Option<Option<CandidateProjection<'a>>> {
        let symbol = id.symbol_id.get()?;
        if self.scoping.symbol_span(symbol) != id.span {
            return None;
        }
        let site = self.checked.locals.ident_site_of_oxc_decl(id.span)?;
        let projection = self.checked.locals.printable_record_storage.get(&site)?;
        if let Some(annotation) = annotation {
            let receipt = *self.checked.locals.tagged_record_annotations.get(&site)?;
            let written = receipt.source();
            let actual_written = InstanceSpan::from_oxc(annotation.type_annotation.span())?;
            if actual_written.start.instance != site.instance()
                || actual_written.start.offset != written.start
                || actual_written.end != written.end
            {
                return None;
            }
            if matches!(receipt, RecordTagAnnotation::Opaque(_)) {
                return Some(None);
            }
        }
        let (fields, methods) = projection.registered_record_members()?;
        let actual_tags: HashSet<_> = fields
            .iter()
            .filter(|field| matches!(field.ty, PrintableType::TaggedFunction(_)))
            .map(|field| field.name.clone())
            .collect();
        let key = InstancePosition::from_oxc(id.span.start);
        let optional = self.checked.function_tags.optional_record_tags.get(&key);
        if !tags.keys().all(|name| actual_tags.contains(name)) {
            return None;
        }
        for field in fields
            .iter()
            .filter(|field| actual_tags.contains(&field.name))
        {
            let tag = tags.get(&field.name);
            if field.optional {
                let slot = optional?.fields.get(&field.name)?;
                let group = &self.checked.function_tags.signatures[slot.signature];
                if group.receiver.is_some()
                    || group.targets.is_empty()
                    || tag.map(|tag| (tag.signature, tag.producer))
                        != slot.producer.map(|producer| (slot.signature, producer))
                {
                    return None;
                }
            } else {
                tag?;
            }
        }
        let carrier = *self.checked.locals.local_types.get(&site)?;
        if !projection.compatible_with(carrier) {
            return None;
        }
        let plan = if let Some(annotation) = annotation {
            Some(
                if let TSType::TSTypeLiteral(written) = &annotation.type_annotation {
                    // Retain existing lexical scopes for non-tag members.
                    let mut owned = HashSet::default();
                    for member in &written.members {
                        if let Some(name) = signature_name(member)
                            && actual_tags.contains(&name)
                            && !owned.insert(name)
                        {
                            return None;
                        }
                    }
                    if owned != actual_tags {
                        return None;
                    }
                    let mut annotation = HashMap::default();
                    for field in fields {
                        if actual_tags.contains(&field.name) {
                            annotation.insert(
                                field.name.clone(),
                                synthesized_functions::exact_record_field(field, &self.builder)?,
                            );
                        }
                    }
                    AnnotationPlan::Fields(annotation)
                } else {
                    // The checked structural projection, not the name of its source
                    // alias, determines whether this replacement introduces scopes.
                    AnnotationPlan::Whole(synthesized_functions::scope_free_annotation(
                        projection,
                        carrier,
                        &self.builder,
                    )?)
                },
            )
        } else {
            None
        };
        let names = fields
            .iter()
            .map(|field| field.name.clone())
            .chain(methods.iter().map(|method| method.name.clone()))
            .collect();
        Some(Some(CandidateProjection {
            symbol,
            candidate: Candidate {
                key,
                origin: key,
                carrier,
                annotated: annotation.is_some(),
                layout: Rc::new(RecordLayout {
                    fields: names,
                    tags,
                }),
            },
            plan,
        }))
    }

    fn register_projection(
        &mut self,
        id: &BindingIdentifier<'a>,
        projection: Option<CandidateProjection<'a>>,
    ) -> Option<()> {
        let Some(CandidateProjection {
            symbol,
            candidate,
            plan,
        }) = projection
        else {
            return Some(());
        };
        if let Some(plan) = plan
            && self
                .annotations
                .bindings
                .insert(candidate.key, plan)
                .is_some()
        {
            return None;
        }
        self.register_candidate(id, symbol, candidate)
    }

    fn register_candidate(
        &mut self,
        id: &BindingIdentifier<'a>,
        symbol: SymbolId,
        candidate: Candidate,
    ) -> Option<()> {
        if self.by_key.insert(candidate.key, symbol).is_some() {
            return None;
        }
        if self
            .checked
            .function_tags
            .record_return_sources
            .contains(&candidate.key)
            && (self.scoping.symbol_is_mutated(symbol)
                || self
                    .sources
                    .insert(id.unstable_address(), (candidate.key, symbol))
                    .is_some())
        {
            return None;
        }
        self.candidates
            .insert(symbol, candidate)
            .is_none()
            .then_some(())
    }

    /// Retain the actual literal fields, independently of lexical declaration
    /// order. The checked allocation key is not a fabricated binding symbol.
    fn literal_origin(
        &mut self,
        object: &ObjectExpression<'a>,
        holder: InstanceSpan,
        scope: Option<ScopeId>,
    ) -> Option<()> {
        let layout = self.record_layout(object, holder, scope)?;
        let slot = self.literal_roots.get_mut(&holder)?;
        if slot.is_some() {
            return None;
        }
        *slot = Some(Rc::new(layout));
        Some(())
    }

    fn record_layout(
        &mut self,
        object: &ObjectExpression<'a>,
        holder: InstanceSpan,
        scope: Option<ScopeId>,
    ) -> Option<RecordLayout> {
        let tags = self.property_tags(object, Some(holder.start), scope)?;
        let mut fields = HashSet::default();
        for property in &object.properties {
            let ObjectPropertyKind::ObjectProperty(property) = property else {
                return None;
            };
            let name = property_name(&property.key)?.into_owned();
            if property.computed
                || property.kind != PropertyKind::Init
                || property.method
                || !fields.insert(name)
            {
                return None;
            }
        }
        (!tags.is_empty()).then_some(RecordLayout { fields, tags })
    }

    /// The consuming declaration supplies the existing registered physical
    /// projection. Its fields must agree with the observed allocation and
    /// every other consuming declaration of the same result.
    fn literal_alias(
        &mut self,
        node: &VariableDeclarator<'a>,
        id: &BindingIdentifier<'a>,
        literal: InstanceSpan,
        holder: InstancePosition,
    ) -> Option<()> {
        let layout = self.literal_roots.get(&literal)?.as_ref()?.clone();
        if literal.start != holder {
            return None;
        }
        let symbol = id.symbol_id.get()?;
        self.candidate(id, node.type_annotation.as_deref(), layout.tags.clone())?;
        let candidate = self.candidates.get_mut(&symbol)?;
        if candidate.layout.fields != layout.fields || candidate.layout.tags != layout.tags {
            return None;
        }
        candidate.origin = holder;
        candidate.layout = layout;
        let carrier = candidate.carrier;
        if let Some(source) = self.literal_sources.get(&holder) {
            if self.candidates.get(source)?.carrier != carrier {
                return None;
            }
        } else {
            self.literal_sources.insert(holder, symbol);
        }
        Some(())
    }

    /// Consume a checked direct alias edge of the same actual allocation.
    /// The retained initializer must still resolve to that exact source holder.
    fn alias(
        &mut self,
        node: &VariableDeclarator<'a>,
        id: &BindingIdentifier<'a>,
        scope: Option<ScopeId>,
    ) -> Option<()> {
        let key = InstancePosition::from_oxc(id.span.start);
        let receipt = *self.checked.function_tags.tagged_record_aliases.get(&key)?;
        let symbol = id.symbol_id.get()?;
        if self.scoping.symbol_span(symbol) != id.span {
            return None;
        }
        let init = node.init.as_ref()?.without_parentheses();
        if InstanceSpan::from_oxc(init.span()) != Some(receipt.initializer) {
            return None;
        }
        let (source, reference) = if let Some(function) = receipt.returned {
            let result = self
                .checked
                .function_tags
                .tagged_record_returns
                .get(&function)?;
            if result.holder != receipt.holder
                || result.source != receipt.source
                || !result.calls.contains(&receipt.initializer)
                || !matches!(init, Expression::CallExpression(_))
            {
                return None;
            }
            if let Some(literal) = result.source_allocation {
                return self.literal_alias(node, id, literal, receipt.holder);
            }
            (
                self.candidates
                    .get(self.by_key.get(&receipt.source)?)?
                    .clone(),
                None,
            )
        } else {
            let Expression::Identifier(read) = init else {
                return None;
            };
            let reference = read.reference_id.get()?;
            let actual = resolved_read(read, reference, scope?, self.scoping)?;
            (
                self.candidates.get(&actual.symbol)?.clone(),
                Some(reference),
            )
        };
        if source.key != receipt.source || source.origin != receipt.holder {
            return None;
        }
        let site = self.checked.locals.ident_site_of_oxc_decl(id.span)?;
        if self.checked.locals.local_types.get(&site) != Some(&source.carrier) {
            return None;
        }
        if let Some(annotation) = &node.type_annotation {
            self.candidate(id, Some(annotation), source.layout.tags.clone())?;
            let candidate = self.candidates.get_mut(&symbol)?;
            if candidate.layout.fields != source.layout.fields {
                return None;
            }
            candidate.origin = source.origin;
            candidate.layout = source.layout;
        } else {
            self.register_candidate(
                id,
                symbol,
                Candidate {
                    key,
                    origin: source.origin,
                    carrier: source.carrier,
                    annotated: false,
                    layout: source.layout,
                },
            )?;
        }
        if let Some(reference) = reference {
            self.alias_reads.insert(reference).then_some(())
        } else {
            Some(())
        }
    }

    fn field_tag(
        &mut self,
        value: &Expression<'a>,
        holder: Option<InstancePosition>,
        scope: Option<ScopeId>,
    ) -> Option<Option<TagField>> {
        let value = value.without_parentheses();
        let span = span_of(value.span());
        if let Some(&(signature, _)) = self
            .checked
            .function_tags
            .functions
            .get(&span)
            .or_else(|| self.checked.function_tags.named.get(&span))
        {
            return Some(Some(TagField {
                replacement: None,
                signature,
                producer: InstanceSpan::from_oxc(value.span())?,
                binding: None,
                producer_capture: None,
            }));
        }
        let Some((holder, producer)) = holder.zip(InstanceSpan::from_oxc(value.span())) else {
            return Some(None);
        };
        let Some(expected) = self
            .producer_bindings
            .get(&holder)
            .and_then(|fields| fields.get(&producer))
        else {
            return Some(None);
        };
        let BoundProducer {
            signature,
            binding,
            capture,
        } = (*expected)?;
        let proof = self.checked.function_tags.tagged_bindings.get(&binding)?;
        if proof.signature != signature {
            return None;
        }
        let actual = match value {
            Expression::Identifier(read) => {
                let reference = read.reference_id.get()?;
                let actual = resolved_read(read, reference, scope?, self.scoping)?;
                if let Some(function) = capture {
                    // Retained parameters receive their authority only after
                    // the complete actual call/argument census has run.
                    self.captured_producers
                        .entry(function)
                        .or_default()
                        .insert(
                            reference,
                            CapturedProducer {
                                symbol: actual.symbol,
                                binding,
                            },
                        )
                        .is_none()
                } else {
                    InstancePosition::from_oxc(self.scoping.symbol_span(actual.symbol).start)
                        == binding
                }
            }
            Expression::CallExpression(call) if capture.is_none() => {
                let result = proof.result.as_ref()?;
                let crate::check::TaggedResultOwner::Method(method) = &result.owner else {
                    return None;
                };
                method
                    .calls
                    .iter()
                    .any(|site| InstanceSpan::authored(site.start, site.end) == producer)
                    && super::super::closed_results::matches_call_target(
                        self.checked,
                        call,
                        binding.offset,
                        method.static_method,
                    )
            }
            _ => false,
        };
        if !actual {
            return None;
        }
        Some(Some(TagField {
            replacement: None,
            signature,
            producer,
            binding: Some(binding),
            producer_capture: capture,
        }))
    }

    fn property_tags(
        &mut self,
        object: &ObjectExpression<'a>,
        holder: Option<InstancePosition>,
        scope: Option<ScopeId>,
    ) -> Option<HashMap<String, TagField>> {
        let mut tags = HashMap::default();
        for property in &object.properties {
            let ObjectPropertyKind::ObjectProperty(property) = property else {
                continue;
            };
            if let Some(field) = self.field_tag(&property.value, holder, scope)? {
                let name = property_name(&property.key)?.into_owned();
                if property.computed || tags.insert(name, field).is_some() {
                    return None;
                }
            }
        }
        Some(tags)
    }
}

struct LiteralOrigins<'r, 's, 'a> {
    records: &'r mut Records<'s, 'a>,
    scopes: std::vec::Vec<Option<ScopeId>>,
}
impl<'a> oxc_ast_visit::Visit<'a> for LiteralOrigins<'_, '_, 'a> {
    fn enter_scope(
        &mut self,
        _: oxc_syntax::scope::ScopeFlags,
        scope: &std::cell::Cell<Option<ScopeId>>,
    ) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_object_expression(&mut self, object: &ObjectExpression<'a>) {
        if let Some(span) = InstanceSpan::from_oxc(object.span)
            && self.records.literal_roots.contains_key(&span)
        {
            self.records.failed |= self
                .records
                .literal_origin(object, span, self.scopes.last().copied().flatten())
                .is_none();
        }
        oxc_ast_visit::walk::walk_object_expression(self, object);
    }
}

fn signature_name(member: &TSSignature<'_>) -> Option<String> {
    let key = match member {
        TSSignature::TSPropertySignature(property) if !property.computed => &property.key,
        TSSignature::TSMethodSignature(method)
            if !method.computed && method.kind == TSMethodSignatureKind::Method =>
        {
            &method.key
        }
        _ => return None,
    };
    Some(property_name(key)?.into_owned())
}

pub(super) fn materialize<'a>(
    annotation: &mut Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
    plan: AnnotationPlan<'a>,
) -> bool {
    let Some(annotation) = annotation else {
        return false;
    };
    let mut fields = match plan {
        AnnotationPlan::Whole(projected) => {
            *annotation = projected;
            return true;
        }
        AnnotationPlan::Fields(fields) => fields,
    };
    let TSType::TSTypeLiteral(written) = &mut annotation.type_annotation else {
        return false;
    };
    for member in &mut written.members {
        if let Some(name) = signature_name(member)
            && let Some(field) = fields.remove(&name)
        {
            *member = field;
        }
    }
    fields.is_empty()
}

fn object_reference(member: &StaticMemberExpression<'_>) -> Option<ReferenceId> {
    let Expression::Identifier(id) = member.object.without_parentheses() else {
        return None;
    };
    id.reference_id.get()
}

impl<'s, 'a> Records<'s, 'a> {
    /// Collect literal origin observations before binding traversal, since
    /// a hoisted declaration can occur after its consumer in source order.
    pub(super) fn observe_literal_origins(&mut self, program: &Program<'a>) {
        if !self.literal_roots.is_empty() {
            LiteralOrigins {
                records: self,
                scopes: std::vec::Vec::new(),
            }
            .visit_program(program);
        }
    }

    pub(super) fn declaration(&mut self, node: &VariableDeclarator<'a>, scope: Option<ScopeId>) {
        if let BindingPattern::BindingIdentifier(id) = &node.id
            && self
                .checked
                .function_tags
                .tagged_record_aliases
                .contains_key(&InstancePosition::from_oxc(id.span.start))
        {
            self.failed |= self.alias(node, id, scope).is_none();
            return;
        }
        if let Some(Expression::ObjectExpression(object)) =
            node.init.as_ref().map(Expression::without_parentheses)
        {
            let holder = match &node.id {
                BindingPattern::BindingIdentifier(id) => {
                    Some(InstancePosition::from_oxc(id.span.start))
                }
                _ => None,
            };
            let required = holder.is_some_and(|holder| {
                self.producer_bindings.contains_key(&holder) || self.alias_roots.contains(&holder)
            });
            if node.type_annotation.is_none() && !required {
                // An inferred standalone holder has no representation
                // obligation from this optimization. Nominate it only
                // through the existing checked, exact printable layout.
                if let Some(holder) = holder
                    && self.optimization_roots.contains(&holder)
                    && let BindingPattern::BindingIdentifier(id) = &node.id
                    && let Some(tags) = self.property_tags(object, Some(holder), scope)
                    && !tags.is_empty()
                    && let Some(projection) = self.candidate_projection(id, None, tags)
                {
                    self.failed |= self.register_projection(id, projection).is_none();
                }
                return;
            }
            match self.property_tags(object, holder, scope) {
                Some(tags) if tags.is_empty() => {}
                Some(tags) => {
                    self.failed |= match &node.id {
                        BindingPattern::BindingIdentifier(id) => self
                            .candidate(id, node.type_annotation.as_deref(), tags)
                            .is_none(),
                        _ => true,
                    };
                }
                None => self.failed = true,
            }
        }
    }

    pub(super) fn assignment(
        &mut self,
        assignment: &AssignmentExpression<'a>,
        scope: Option<ScopeId>,
    ) {
        if let Some(target) = InstanceSpan::from_oxc(assignment.left.span())
            && let Some(store) = self.checked.function_tags.record_stores.get(&target)
        {
            self.failed |= self.apply_store(assignment, scope, target, store).is_none();
        }
    }

    fn apply_store(
        &mut self,
        assignment: &AssignmentExpression<'a>,
        scope: Option<ScopeId>,
        target: InstanceSpan,
        store: &crate::check::TaggedRecordStore,
    ) -> Option<()> {
        if assignment.operator != AssignmentOperator::Assign || !self.consumed.insert(target) {
            return None;
        }
        let (id, replacement) = match &assignment.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) => (&**id, true),
            AssignmentTarget::StaticMemberExpression(member)
                if member.property.name.as_str() == store.field =>
            {
                let Expression::Identifier(id) = member.object.without_parentheses() else {
                    return None;
                };
                (&**id, false)
            }
            _ => return None,
        };
        if replacement != store.after.replacement.is_some() {
            return None;
        }
        let reference = id.reference_id.get()?;
        let symbol = if replacement {
            if !self.scoping.get_reference(reference).is_write() {
                return None;
            }
            super::super::lexical_identity::resolved_symbol(id, reference, scope?, self.scoping)??
        } else {
            resolved_read(id, reference, scope?, self.scoping)?.symbol
        };
        let candidate = self.candidates.get(&symbol)?.clone();
        let actual = |field: &TagField| {
            (
                field.signature,
                TaggedRecordMember {
                    replacement: field.replacement,
                    holder: candidate.origin,
                    receiver: candidate.key,
                    producer: field.producer,
                    binding: field.binding,
                    producer_capture: field.producer_capture,
                },
            )
        };
        if actual(candidate.layout.tags.get(&store.field)?) != (store.signature, store.before) {
            return None;
        }
        let next = if replacement {
            let Expression::ObjectExpression(object) = assignment.right.without_parentheses()
            else {
                return None;
            };
            let mut tags = self.property_tags(object, Some(candidate.origin), scope)?;
            if tags.len() != 1 || candidate.layout.tags.len() != 1 {
                return None;
            }
            let mut field = tags.remove(&store.field)?;
            field.replacement = Some(InstanceSpan::from_oxc(object.span)?);
            field
        } else {
            self.field_tag(&assignment.right, Some(candidate.origin), scope)??
        };
        if actual(&next) != (store.signature, store.after) {
            return None;
        }
        // A slot write is visible through all names of this allocation.
        // Replacing a binding detaches only that name from the prior layout.
        let mut layout = (*candidate.layout).clone();
        layout.tags.insert(store.field.clone(), next);
        let layout = Rc::new(layout);
        for current in self.candidates.values_mut() {
            if current.key == candidate.key
                || !replacement && Rc::ptr_eq(&current.layout, &candidate.layout)
            {
                current.layout = layout.clone();
            }
        }
        self.stores.insert(reference).then_some(())
    }

    pub(super) fn member(&mut self, member: &StaticMemberExpression<'a>) {
        if let Some(reference) = self.local_reference(member)
            && let Some(span) = InstanceSpan::from_oxc(member.span)
        {
            self.members
                .insert(reference, (member.property.name.to_string(), span));
        }
    }

    pub(super) fn function(&mut self, function: &Function<'a>) {
        self.observe_function(function);
    }

    fn argument(
        &mut self,
        argument: &Argument<'a>,
        receipt: crate::check::TaggedRecordAlias,
        scope: Option<ScopeId>,
    ) -> Option<()> {
        let Expression::Identifier(read) = argument.as_expression()?.without_parentheses() else {
            return None;
        };
        let reference = read.reference_id.get()?;
        let actual = resolved_read(read, reference, scope?, self.scoping)?;
        let candidate = self.candidates.get(&actual.symbol)?;
        (receipt.returned.is_none()
            && InstanceSpan::from_oxc(read.span) == Some(receipt.initializer)
            && candidate.key == receipt.source
            && candidate.origin == receipt.holder
            && self.alias_reads.insert(reference))
        .then_some(())
    }

    pub(super) fn call(&mut self, call: &CallExpression<'a>, scope: Option<ScopeId>) {
        self.observe_call(call, scope);
        let arguments = &self.checked.function_tags.tagged_record_arguments;
        if !arguments.is_empty()
            && let Some(span) = InstanceSpan::from_oxc(call.span)
        {
            for (at, argument) in call.arguments.iter().enumerate() {
                if let Some(&receipt) = arguments.get(&(span, at)) {
                    self.failed |=
                        call.optional || self.argument(argument, receipt, scope).is_none();
                }
            }
        }
        if let Some(&signature) = self.checked.function_tags.calls.get(&span_of(call.span))
            && let Expression::StaticMemberExpression(member) = call.callee.without_parentheses()
            && let Some(reference) = self.local_reference(member)
        {
            if let Some(span) = InstanceSpan::from_oxc(member.span)
                && let Some(&expected) = self.checked.function_tags.direct_record_members.get(&span)
            {
                if expected.0 != signature
                    || self.selected_value(member, span, scope) != Some(expected)
                {
                    if self.optimization_roots.contains(&expected.1.holder) {
                        self.invalid_optimization_roots.insert(expected.1.holder);
                    } else {
                        self.failed = true;
                    }
                    return;
                }
                if !call.optional
                    && !member.optional
                    && let Some(call_span) = InstanceSpan::from_oxc(call.span)
                    && self.direct_calls.insert(call_span, expected).is_some()
                {
                    self.failed = true;
                    return;
                }
            }
            self.calls.insert(reference, signature);
        }
    }

    pub(super) fn selected_value(
        &mut self,
        member: &StaticMemberExpression<'a>,
        span: InstanceSpan,
        scope: Option<ScopeId>,
    ) -> Option<(usize, TaggedRecordMember)> {
        let Expression::Identifier(read) = member.object.without_parentheses() else {
            return None;
        };
        let reference = read.reference_id.get()?;
        let actual = resolved_read(read, reference, scope?, self.scoping)?;
        let candidate = self.candidates.get(&actual.symbol)?;
        let field = candidate.layout.tags.get(member.property.name.as_str())?;
        self.selected_reads.insert(reference, span);
        Some((
            field.signature,
            TaggedRecordMember {
                replacement: field.replacement,
                holder: candidate.origin,
                receiver: candidate.key,
                producer: field.producer,
                binding: field.binding,
                producer_capture: field.producer_capture,
            },
        ))
    }

    fn local_reference(&self, member: &StaticMemberExpression<'_>) -> Option<ReferenceId> {
        let reference = object_reference(member)?;
        self.candidates
            .contains_key(&self.scoping.get_reference(reference).symbol_id()?)
            .then_some(reference)
    }

    pub(super) fn new(
        allocator: &'a Allocator,
        scoping: &'s Scoping,
        checked: &'s CheckedSource,
    ) -> Self {
        let mut producer_bindings = HashMap::default();
        let fields = checked
            .function_tags
            .tagged_bindings
            .values()
            .flat_map(|proof| {
                proof
                    .inputs
                    .iter()
                    .flat_map(|input| &input.values)
                    .filter_map(move |value| {
                        if let TaggedValue::RecordMember(member) = value.value {
                            Some((proof.signature, member))
                        } else {
                            None
                        }
                    })
            })
            .chain(
                checked
                    .function_tags
                    .direct_record_members
                    .values()
                    .copied(),
            )
            .chain(
                checked
                    .function_tags
                    .record_stores
                    .values()
                    .flat_map(|store| {
                        [
                            (store.signature, store.before),
                            (store.signature, store.after),
                        ]
                    }),
            );
        for (signature, member) in fields {
            if let Some(binding) = member.binding {
                let producer = BoundProducer {
                    signature,
                    binding,
                    capture: member.producer_capture,
                };
                producer_bindings
                    .entry(member.holder)
                    .or_insert_with(HashMap::default)
                    .entry(member.producer)
                    .and_modify(|old| {
                        if *old != Some(producer) {
                            *old = None;
                        }
                    })
                    .or_insert(Some(producer));
            }
        }
        let return_reads = checked
            .function_tags
            .tagged_record_returns
            .values()
            .flat_map(|receipt| receipt.reads.iter().copied())
            .collect();
        let return_calls = checked
            .function_tags
            .tagged_record_returns
            .values()
            .flat_map(|receipt| receipt.calls.iter().copied())
            .map(|span| (span, None))
            .collect();
        let alias_roots: HashSet<_> = checked
            .function_tags
            .tagged_record_aliases
            .values()
            .map(|receipt| receipt.holder)
            .collect();
        let mut optimization_roots = checked.function_tags.complete_record_roots.clone();
        // A holder needed by another retained receipt cannot be optional.
        // The new direct-only nomination must never weaken mandatory proof.
        optimization_roots.retain(|holder| {
            !alias_roots.contains(holder)
                && !producer_bindings.contains_key(holder)
                && !checked.function_tags.record_return_sources.contains(holder)
        });
        for proof in checked.function_tags.tagged_bindings.values() {
            for value in proof.inputs.iter().flat_map(|input| &input.values) {
                if let TaggedValue::RecordMember(member) = value.value {
                    optimization_roots.remove(&member.holder);
                }
            }
        }
        for store in checked.function_tags.record_stores.values() {
            optimization_roots.remove(&store.before.holder);
            optimization_roots.remove(&store.after.holder);
        }
        Self {
            fresh: fresh::Fresh::new(&checked.function_tags),
            public_returns: HashMap::default(),
            public_literals: HashMap::default(),
            checked,
            scoping,
            builder: oxc_ast::builder::AstBuilder::new(allocator),
            candidates: HashMap::default(),
            by_key: HashMap::default(),
            sources: HashMap::default(),
            literal_roots: checked
                .function_tags
                .tagged_record_returns
                .values()
                .filter_map(|receipt| Some((receipt.source_allocation?, None)))
                .collect(),
            literal_sources: HashMap::default(),
            direct_calls: HashMap::default(),
            alias_roots,
            optimization_roots,
            invalid_optimization_roots: HashSet::default(),
            return_reads,
            seen_return_reads: HashSet::default(),
            return_calls,
            returned_functions: HashMap::default(),
            annotations: RecordAnnotations::default(),
            members: HashMap::default(),
            calls: HashMap::default(),
            selected_reads: HashMap::default(),
            alias_reads: HashSet::default(),
            stores: HashSet::default(),
            consumed: HashSet::default(),
            producer_bindings,
            captured_producers: HashMap::default(),
            failed: false,
        }
    }

    /// A type query reads no value: it follows the projection of its record.
    pub(super) fn query_read(&mut self, reference: ReferenceId) {
        self.alias_reads.insert(reference);
    }

    pub(super) fn finish(
        mut self,
        selected: &HashSet<InstanceSpan>,
        bindings: &HashSet<InstancePosition>,
        origins: &CaptureOrigins,
        captures: &RetainedEntries,
        sources: &HashMap<Address, SymbolId>,
    ) -> anyhow::Result<RecordAnnotations<'a>> {
        self.failed |= self.consumed.len() != self.checked.function_tags.record_stores.len();
        // A later write can hide the initial producer from the final
        // layout. Its binding still has to survive retained verification.
        self.failed |= self
            .checked
            .function_tags
            .record_stores
            .values()
            .any(|store| {
                [store.before.binding, store.after.binding]
                    .into_iter()
                    .flatten()
                    .any(|key| !bindings.contains(&key))
            });
        let mutable: HashSet<_> = self
            .checked
            .function_tags
            .record_stores
            .values()
            .map(|store| (store.before.holder, store.field.as_str()))
            .collect();
        self.failed |= self.verify_returns(origins, captures, sources).is_none()
            || self.literal_roots.iter().any(|(literal, layout)| {
                layout.is_none() || !self.literal_sources.contains_key(&literal.start)
            });
        for (&symbol, candidate) in &self.candidates {
            let closed = self
                .scoping
                .get_resolved_reference_ids(symbol)
                .iter()
                .all(|reference| {
                    self.stores.contains(reference)
                        || !self.scoping.get_reference(*reference).is_write()
                            && (self.alias_reads.contains(reference)
                                || self.members.get(reference).is_some_and(|(name, span)| {
                                    if !candidate.layout.fields.contains(name) {
                                        return false;
                                    }
                                    if let Some(proof) = self
                                        .checked
                                        .function_tags
                                        .optional_record_tags
                                        .get(&candidate.origin)
                                        && let Some(slot) = proof.fields.get(name)
                                    {
                                        return proof.tests.contains(span)
                                            || self.calls.get(reference) == Some(&slot.signature);
                                    }
                                    candidate.layout.tags.get(name).is_none_or(|field| {
                                        // A call signature cannot identify the reaching store.
                                        (self.calls.get(reference) == Some(&field.signature)
                                            && (!mutable
                                                .contains(&(candidate.origin, name.as_str()))
                                                || self
                                                    .checked
                                                    .function_tags
                                                    .direct_record_members
                                                    .contains_key(span)))
                                            || self
                                                .selected_reads
                                                .get(reference)
                                                .is_some_and(|span| selected.contains(span))
                                    })
                                }))
                });
            let valid = closed
                && (!candidate.annotated || self.annotations.bindings.contains_key(&candidate.key))
                && candidate
                    .layout
                    .tags
                    .values()
                    .all(|field| field.binding.is_none_or(|key| bindings.contains(&key)));
            if !valid {
                if self.optimization_roots.contains(&candidate.key) {
                    self.invalid_optimization_roots.insert(candidate.key);
                } else {
                    self.failed = true;
                }
            }
        }
        for (key, pending) in std::mem::take(&mut self.public_returns) {
            if pending.invalid
                || !pending.remaining.is_empty()
                || pending.tags.iter().any(|signature| {
                    !self.checked.function_tags.signatures[*signature]
                        .required_tag_bindings
                        .is_subset(bindings)
                })
            {
                continue;
            }
            let _ = self
                .annotations
                .method_returns
                .insert(key, pending.annotation);
            let _ = pending.projection;
        }
        if self.failed {
            typeudon_hir::bail_unsupported!(
                "annotated record function tags require a checked local member-use and storage projection"
            );
        }
        let mutable_holders: HashSet<_> = mutable.iter().map(|(holder, _)| *holder).collect();
        let mut targets = HashMap::default();
        self.annotations.direct_invocations = self
            .direct_calls
            .into_iter()
            .filter_map(|(call, (signature, member))| {
                if self.invalid_optimization_roots.contains(&member.holder) {
                    return None;
                }
                let key = (
                    signature,
                    member.holder,
                    member.producer,
                    member.binding,
                    member.replacement,
                );
                let target = *targets.entry(key).or_insert_with(|| {
                    self.checked.function_tags.immutable_tag_target(
                        signature,
                        member,
                        bindings,
                        &mutable_holders,
                    )
                });
                Some((call, target?))
            })
            .collect();
        self.fresh
            .finish(&self.checked.function_tags, bindings, &mut self.annotations);
        Ok(self.annotations)
    }
}
