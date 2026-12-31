//! The checked call signatures of function values and their storage as tags or objects.
pub mod assignments;
mod bound;
mod flows;
mod generics;
mod uses;
use super::held_as::{function_holder, takes_call};
use super::host_registry::LibraryDeclarations;
use super::layout_decisions::position;
use super::regexp_constant::pattern_of_call;
use super::registration::SymbolAt;
use super::shared_writes::flow::library::{Method, StoredAs};
use super::value_flow::{Sink, sink};
use super::*;
use crate::files::GlobalPosition as _;
use crate::hir::{PayloadKind, ValueType};
use crate::wrappers;
pub use assignments::proved_uses;
/// How the body's signature may differ from the one it is called with.
#[derive(Clone, Copy)]
pub enum Difference<'a> {
    /// The two are one signature.
    Nothing,
    /// A helper converts each argument and the result for the body.
    Converted,
    /// The body reads the call's variables as they are, so only an absent argument may differ.
    /// A default gives the parameter the type of its value and stands for an optional one.
    Carried {
        call_defaulted: &'a [bool],
        body_defaulted: &'a [bool],
    },
}

impl FunctionTagFacts {
    pub fn registered_target(&self, signature: usize, span: SourceSpan) -> Option<TagTarget> {
        let &(actual, tag) = self
            .functions
            .get(&span)
            .or_else(|| self.named.get(&span))?;
        let group = self.signatures.get(signature)?;
        if actual != signature || group.receiver.is_some() {
            return None;
        }
        group.targets.get(tag.checked_sub(1)? as usize).copied()
    }

    /// A retained value can name a direct target only when every actual
    /// producer leaf is that same target. The caller supplies the bindings
    /// whose retained declaration/use census survived normalization.
    pub fn immutable_tag_target(
        &self,
        signature: usize,
        member: TaggedRecordMember,
        consumed: &HashSet<InstancePosition>,
        mutable_holders: &HashSet<InstancePosition>,
    ) -> Option<TagTarget> {
        enum Work {
            Value(InstanceSpan, Option<InstancePosition>),
            Exit(InstancePosition),
        }
        let group = self.signatures.get(signature)?;
        if group.receiver.is_some() || !group.required_tag_bindings.is_subset(consumed) {
            return None;
        }
        let stable = |member: TaggedRecordMember| {
            member.replacement.is_none()
                && !mutable_holders.contains(&member.holder)
                && !self.optional_record_tags.contains_key(&member.holder)
        };
        if !stable(member) {
            return None;
        }
        let mut pending = vec![Work::Value(member.producer, member.binding)];
        let mut active = HashSet::default();
        let mut completed = HashSet::default();
        let mut target = None;
        while let Some(work) = pending.pop() {
            let (span, binding) = match work {
                Work::Value(span, binding) => (span, binding),
                Work::Exit(binding) => {
                    active.remove(&binding);
                    completed.insert(binding);
                    continue;
                }
            };
            if let Some(binding) = binding {
                if completed.contains(&binding) {
                    continue;
                }
                if !active.insert(binding) || !consumed.contains(&binding) {
                    return None;
                }
                let proof = self.tagged_bindings.get(&binding)?;
                let [input] = proof.inputs.as_slice() else {
                    return None;
                };
                if proof.signature != signature
                    || proof.field.is_some()
                    || proof.array.is_some()
                    || proof.result.is_some()
                    || proof.argument_position.is_some()
                    || input.origin != TaggedInputOrigin::Value
                {
                    return None;
                }
                pending.push(Work::Exit(binding));
                for node in &input.values {
                    match node.value {
                        TaggedValue::Leaf(binding) => pending.push(Work::Value(node.span, binding)),
                        TaggedValue::RecordMember(member) if stable(member) => {
                            pending.push(Work::Value(member.producer, member.binding));
                        }
                        TaggedValue::Selection(_) => {}
                        _ => return None,
                    }
                }
                continue;
            }
            let legacy = SourceSpan {
                start: span.start.oxc_offset(),
                end: InstancePosition::authored(span.end)
                    .in_instance(span.start.instance)
                    .oxc_offset(),
            };
            let actual_target = self.registered_target(signature, legacy)?;
            if target
                .replace(actual_target)
                .is_some_and(|old| old != actual_target)
            {
                return None;
            }
        }
        target
    }
}

fn copy_record_member(
    mut member: TaggedRecordMember,
    instance: u32,
    body: (u32, u32),
) -> TaggedRecordMember {
    member.holder = member
        .holder
        .copied(instance, body)
        .unwrap_or(member.holder);
    member.receiver = member
        .receiver
        .copied(instance, body)
        .unwrap_or(member.receiver);
    member.replacement = member
        .replacement
        .map(|site| site.copied(instance, body).unwrap_or(site));
    member.producer = member
        .producer
        .copied(instance, body)
        .unwrap_or(member.producer);
    member.binding = member
        .binding
        .map(|key| key.copied(instance, body).unwrap_or(key));
    member.producer_capture = member
        .producer_capture
        .map(|span| span.copied(instance, body).unwrap_or(span));
    member
}

/// Whether a body with these parameter and result types serves a call made with those. A body
/// may leave out trailing parameters, except under `Nothing`.
pub fn serves(
    call_parameters: impl ExactSizeIterator<Item = ValueType>,
    call_result: ReturnKind,
    body_parameters: impl ExactSizeIterator<Item = ValueType>,
    body_result: ReturnKind,
    difference: Difference<'_>,
) -> bool {
    let results = match difference {
        Difference::Nothing => {
            call_result == body_result && call_parameters.len() == body_parameters.len()
        }
        Difference::Carried { .. } => call_result == body_result,
        Difference::Converted => match (call_result, body_result) {
            (ReturnKind::Value(call), ReturnKind::Value(body)) => {
                call.accepts(body)
                    // The helper converts a member's view to the view of the union.
                    || matches!(
                        (call.payload, body.payload),
                        (Some(PayloadKind::View(_)), Some(PayloadKind::View(_)))
                    ) && (!body.null || call.null)
                        && (!body.undefined || call.undefined)
            }
            (call, body) => call == body,
        },
    };
    results
        && call_parameters
            .zip(body_parameters)
            .enumerate()
            .all(|(position, (call, body))| match difference {
                Difference::Nothing => call == body,
                Difference::Converted => body.accepts(call),
                Difference::Carried {
                    call_defaulted,
                    body_defaulted,
                } => {
                    let call_optional =
                        call.undefined || call_defaulted.get(position) == Some(&true);
                    // Why `get`: a rest parameter has no entry. It is judged as one with no
                    // default, so a rest that takes a root's position must be carried as it is.
                    let defaulted = body_defaulted.get(position) == Some(&true);
                    let body_optional = body.undefined || defaulted;
                    call.payload == body.payload
                        && call.null == body.null
                        && call_optional == body_optional
                        && (body.undefined || !call.undefined || defaulted)
                }
            })
}

/// Whether two recorded signatures describe the same call. Why ignore the parameter's
/// `stable_reference`: an instance's written function type and a concrete type synthesized in
/// the primary program can record the same call with different evidence about the caller's
/// array storage, and they are one signature of the view the closure conversion emits.
fn same_call(left: &MethodSignature, right: &MethodSignature) -> bool {
    left.never == right.never
        && left
            .parameters
            .iter()
            .zip(&right.parameters)
            .all(|(left, right)| left.never == right.never)
        && serves(
            left.parameters.iter().map(|parameter| parameter.ty),
            left.return_kind,
            right.parameters.iter().map(|parameter| parameter.ty),
            right.return_kind,
            Difference::Nothing,
        )
}

/// Equal runtime carriers need not have the same source domain. A missing
/// proof stays missing even when a later instance matches the first.
pub fn intersect_parameters(
    existing: &mut [Option<type_projection::PrintableType>],
    incoming: &[Option<type_projection::PrintableType>],
) {
    for (position, printable) in existing.iter_mut().enumerate() {
        if printable.as_ref() != incoming.get(position).and_then(Option::as_ref) {
            *printable = None;
        }
    }
}

impl CheckedSource {
    /// Each instance registers its own vector of signatures. A local inferred
    /// signature may be absent from the outer program, and two instances can
    /// infer different signatures at the same source position.
    pub(super) fn import_closure_signatures(&mut self, from: &Self) -> Vec<usize> {
        if from.function_tags.closures.is_empty() {
            return Vec::new();
        }
        let tags = &mut self.function_tags;
        let mut indices = Vec::with_capacity(from.function_tags.closures.len());
        for signature in &from.function_tags.closures {
            let index = tags
                .closures
                .iter()
                .position(|existing| existing.view == signature.view)
                .or_else(|| {
                    tags.closures
                        .iter()
                        .position(|existing| same_call(&existing.signature, &signature.signature))
                });
            if let Some(index) = index {
                intersect_parameters(
                    &mut tags.closures[index].exact_parameters,
                    &signature.exact_parameters,
                );
                indices.push(index);
                continue;
            }
            // The dispatch helper was numbered among this instance's helpers.
            // Give it a fresh identity in the program that will emit it.
            let mut view = from.view_facts.views[&signature.view].clone();
            let Some(crate::hir::ViewMember::Method { function, .. }) =
                view.members.get_mut(&signature.member)
            else {
                unreachable!("a function view has one call method")
            };
            *function = crate::hir::FunctionId(self.view_facts.next_synthetic);
            self.view_facts.next_synthetic += 1;
            self.view_facts.views.insert(signature.view, view);
            self.view_facts
                .function_members
                .insert(signature.view, signature.member);
            indices.push(tags.closures.len());
            tags.closures.push(signature.clone());
        }
        if !from.function_tags.closure_supers.is_empty() {
            tags.closure_supers.extend(
                from.function_tags
                    .closure_supers
                    .iter()
                    .map(|&(a, b)| (indices[a], indices[b])),
            );
            tags.closure_supers.sort_unstable();
            tags.closure_supers.dedup();
        }
        indices
    }

    /// Imports the tagged function signatures of a scope instance whose body is `body` under
    /// `instance`: each function expression or read inside the body gets the canonical signature
    /// whose dispatch handles it, with its target added to that signature under a fresh tag when
    /// the copy is a distinct function value. Facts copied by `SiteFacts::merge_instance` keep the
    /// registration's signature index and tag, which belong to the primary program; this rewrites
    /// them for the copy.
    pub(super) fn import_tagged_signatures(
        &mut self,
        from: &FunctionTagFacts,
        instance: u32,
        body: (u32, u32),
    ) {
        if from.signatures.is_empty() {
            return;
        }
        let shifted_span = |span: SourceSpan| SourceSpan {
            start: crate::site::shift_offset(span.start, instance),
            end: crate::site::shift_offset(span.end, instance),
        };
        let shifted_target = |target: TagTarget| match target {
            TagTarget::Expression(span) if super::in_body(body, span.start, span.end) => {
                TagTarget::Expression(shifted_span(span))
            }
            TagTarget::Declaration(offset) if super::in_body(body, offset.0, offset.0 + 1) => {
                TagTarget::Declaration(SourceOffset(crate::site::shift_offset(offset.0, instance)))
            }
            other => other,
        };
        let mut mapped = vec![None; from.signatures.len()];
        let mut canonical = |this: &mut Self, index: usize| -> usize {
            if let Some(found) = mapped[index] {
                return found;
            }
            let source = &from.signatures[index];
            let name = if super::in_body(body, source.name.0, source.name.0 + 1) {
                SourceOffset(crate::site::shift_offset(source.name.0, instance))
            } else {
                source.name
            };
            let found = this.function_tags.signatures.iter().position(|existing| {
                existing.receiver == source.receiver
                    && same_call(&existing.signature, &source.signature)
                    && crate::site::text_offset(existing.name.0)
                        == crate::site::text_offset(source.name.0)
            });
            let found = match found {
                Some(found) => {
                    // The same runtime signature may gain targets from distinct checked
                    // instances. A printable carrier must be valid for every one of them.
                    let existing = &mut this.function_tags.signatures[found];
                    existing.projectable_tag &= source.projectable_tag;
                    existing.callable_formals.extend(
                        source
                            .callable_formals
                            .iter()
                            .map(|binding| binding.copied(instance, body).unwrap_or(*binding)),
                    );
                    existing.required_tag_bindings.extend(
                        source
                            .required_tag_bindings
                            .iter()
                            .map(|binding| binding.copied(instance, body).unwrap_or(*binding)),
                    );
                    for (printable, incoming) in existing.projectable_parameters.iter_mut().zip(
                        source
                            .projectable_parameters
                            .iter()
                            .copied()
                            .chain(std::iter::repeat(false)),
                    ) {
                        *printable &= incoming;
                    }
                    intersect_parameters(&mut existing.exact_parameters, &source.exact_parameters);
                    found
                }
                None => {
                    let mut clone = source.clone();
                    clone.name = name;
                    clone.callable_formals = clone
                        .callable_formals
                        .into_iter()
                        .map(|binding| binding.copied(instance, body).unwrap_or(binding))
                        .collect();
                    clone.required_tag_bindings = clone
                        .required_tag_bindings
                        .into_iter()
                        .map(|binding| binding.copied(instance, body).unwrap_or(binding))
                        .collect();
                    clone.targets = clone.targets.into_iter().map(shifted_target).collect();
                    this.function_tags.signatures.push(clone);
                    this.function_tags.signatures.len() - 1
                }
            };
            mapped[index] = Some(found);
            found
        };
        let target_tag = |this: &mut Self, signature: usize, target: TagTarget| -> u32 {
            let targets = &mut this.function_tags.signatures[signature].targets;
            if let Some(index) = targets.iter().position(|existing| *existing == target) {
                return index as u32 + 1;
            }
            targets.push(target);
            targets.len() as u32
        };
        // Functions first, then reads and calls; all of them work from the instance's own facts.
        let functions: Vec<(SourceSpan, (usize, u32))> = from
            .functions
            .iter()
            .filter(|(span, _)| super::in_body(body, span.start, span.end))
            .map(|(span, value)| (*span, *value))
            .collect();
        for (span, (index, _)) in functions {
            let signature = canonical(self, index);
            let target = TagTarget::Expression(shifted_span(span));
            let tag = target_tag(self, signature, target);
            self.function_tags
                .functions
                .insert(shifted_span(span), (signature, tag));
            let site = InstanceSpan::authored(span.start, span.end);
            if let Some(key) = site.copied(instance, body)
                && let Some(parameters) = from.exact_own_parameters.get(&site)
            {
                self.function_tags
                    .exact_own_parameters
                    .insert(key, parameters.clone());
            }
        }
        let named: Vec<(SourceSpan, (usize, u32))> = from
            .named
            .iter()
            .filter(|(span, _)| super::in_body(body, span.start, span.end))
            .map(|(span, value)| (*span, *value))
            .collect();
        for (span, (index, old_tag)) in named {
            let signature = canonical(self, index);
            let target = from.signatures[index]
                .targets
                .get(old_tag.saturating_sub(1) as usize)
                .copied()
                .map(shifted_target);
            let tag = match target {
                Some(target) => target_tag(self, signature, target),
                None => old_tag,
            };
            self.function_tags
                .named
                .insert(shifted_span(span), (signature, tag));
        }
        let calls: Vec<(SourceSpan, usize)> = from
            .calls
            .iter()
            .filter(|(span, _)| super::in_body(body, span.start, span.end))
            .map(|(span, value)| (*span, *value))
            .collect();
        for (span, index) in calls {
            let signature = canonical(self, index);
            let copied = shifted_span(span);
            self.function_tags.calls.insert(copied, signature);
            if from.record_calls_without_stored_value.contains(&span) {
                self.function_tags
                    .record_calls_without_stored_value
                    .insert(copied);
            }
        }
        self.function_tags.observed_result_bindings.extend(
            from.observed_result_bindings
                .iter()
                .filter_map(|binding| binding.copied(instance, body)),
        );
        for (&binding, proof) in from.tagged_bindings.iter().chain(&from.callable_locals) {
            let Some(key) = binding.copied(instance, body) else {
                continue;
            };
            let mut proof = proof.clone();
            proof.signature = canonical(self, proof.signature);
            for input in &mut proof.inputs {
                input.span = input.span.copied(instance, body).unwrap_or(input.span);
                for node in &mut input.values {
                    node.span = node.span.copied(instance, body).unwrap_or(node.span);
                    match &mut node.value {
                        TaggedValue::Leaf(alias) => {
                            *alias = alias.map(|key| key.copied(instance, body).unwrap_or(key));
                        }
                        TaggedValue::RecordMember(member) => {
                            *member = copy_record_member(*member, instance, body);
                        }
                        TaggedValue::Selection(arms) => {
                            for arm in arms {
                                *arm = arm.copied(instance, body).unwrap_or(*arm);
                            }
                        }
                    }
                }
                if let TaggedInputOrigin::Argument(call) = &mut input.origin {
                    *call = call.copied(instance, body).unwrap_or(*call);
                }
            }
            if from.callable_locals.contains_key(&binding) {
                self.function_tags.callable_locals.insert(key, proof);
            } else {
                self.function_tags.tagged_bindings.insert(key, proof);
            }
        }
        for &holder in &from.complete_record_roots {
            if let Some(holder) = holder.copied(instance, body) {
                self.function_tags.complete_record_roots.insert(holder);
            }
        }
        for (&site, &(signature, member)) in &from.direct_record_members {
            let Some(site) = site.copied(instance, body) else {
                continue;
            };
            let signature = canonical(self, signature);
            self.function_tags.direct_record_members.insert(
                site,
                (signature, copy_record_member(member, instance, body)),
            );
        }
        for (&target, store) in &from.record_stores {
            if let Some(target) = target.copied(instance, body) {
                let signature = canonical(self, store.signature);
                self.function_tags.record_stores.insert(
                    target,
                    TaggedRecordStore {
                        signature,
                        field: store.field.clone(),
                        before: copy_record_member(store.before, instance, body),
                        after: copy_record_member(store.after, instance, body),
                    },
                );
            }
        }
        self.function_tags.import_queries(from, instance, body);
        for (&holder, receipt) in &from.optional_record_tags {
            let Some(key) = holder.copied(instance, body) else {
                continue;
            };
            let mut proof = receipt.clone();
            for slot in proof.fields.values_mut() {
                slot.signature = canonical(self, slot.signature);
                slot.producer = slot
                    .producer
                    .map(|span| span.copied(instance, body).unwrap_or(span));
            }
            proof.tests = receipt
                .tests
                .iter()
                .filter_map(|span| span.copied(instance, body))
                .collect();
            self.function_tags.optional_record_tags.insert(key, proof);
        }
        let copy_edge = |receipt: TaggedRecordAlias| TaggedRecordAlias {
            holder: receipt
                .holder
                .copied(instance, body)
                .unwrap_or(receipt.holder),
            source: receipt
                .source
                .copied(instance, body)
                .unwrap_or(receipt.source),
            initializer: receipt
                .initializer
                .copied(instance, body)
                .unwrap_or(receipt.initializer),
            returned: None,
        };
        for (&(call, at), &value) in &from.callable_arguments {
            if let Some(call) = call.copied(instance, body) {
                self.function_tags
                    .callable_arguments
                    .insert((call, at), value.copied(instance, body).unwrap_or(value));
            }
        }
        for (&(call, at), &receipt) in &from.tagged_record_arguments {
            if receipt.returned.is_none()
                && let Some(call) = call.copied(instance, body)
            {
                self.function_tags
                    .tagged_record_arguments
                    .insert((call, at), copy_edge(receipt));
            }
        }
        for (&alias, &receipt) in &from.tagged_record_aliases {
            if receipt.returned.is_some() {
                continue;
            }
            let Some(key) = alias.copied(instance, body) else {
                continue;
            };
            self.function_tags
                .tagged_record_aliases
                .insert(key, copy_edge(receipt));
        }
    }
}

fn type_owner(node: P<Node>) -> Option<P<Node>> {
    std::iter::successors(node.parent(), |parent| parent.parent())
        .find(|parent| super::lexical_type_homes::declares_only_a_type(*parent))
}

/// Whether `node` is inside a generic type alias declaration, whose own function type is a
/// template no value holds; each instantiated use is registered from its concrete type instead.
fn inside_generic_alias(node: P<Node>) -> bool {
    std::iter::successors(Some(node), |node| node.parent()).any(|ancestor| {
        ancestor.kind() == Kind::TypeAliasDeclaration && !ancestor.type_parameters().is_empty()
    })
}

/// The signature that holds the function at `node`, where this registration does not judge the
/// declaration that writes it, as of a generic declaration: the copy of that declaration calls the function by that
/// signature, which can have more parameters than the function's own.
fn unjudged_holder(
    checker: &mut Checker,
    node: P<Node>,
    judged: &HashSet<P<Node>>,
    program: &HashSet<P<Node>>,
) -> Option<P<Type>> {
    let holder = function_holder(checker, node).filter(|holder| !holder.checks_only)?;
    let ty = checker.get_non_nullable_type(holder.ty);
    if !is_function_value_type(checker, ty) {
        return None;
    }
    let [written] = ty.symbol()?.declarations() else {
        return None;
    };
    // Why the whole body of a generic alias only: no copy is made of an alias, so of those only a
    // function type alias names a signature here (`register_generic_alias_types`).
    let alias_body = written.parent().is_some_and(|alias| {
        alias.kind() == Kind::TypeAliasDeclaration && !alias.type_parameters().is_empty()
    });
    let unjudged = program.contains(written) && (alias_body || !judged.contains(written));
    unjudged.then_some(ty)
}

/// A callback in an erased declaration needs no dispatch. In particular, making a view for
/// it would require a runtime representation of every type in its signature. Follow references
/// from outside the declarations so a cycle of unused aliases cannot keep itself alive.
fn referenced_types(checker: &mut Checker, nodes: &[P<Node>]) -> HashSet<P<Node>> {
    let mut through: HashMap<P<Node>, Vec<P<Node>>> = HashMap::default();
    let mut pending = Vec::new();
    for &node in nodes {
        let name = match node.kind() {
            Kind::TypeReference => node.as_type_reference_node().type_name(),
            Kind::ExpressionWithTypeArguments => {
                node.as_expression_with_type_arguments().expression()
            }
            _ => continue,
        };
        let Some(symbol) = checker.symbol_at(name) else {
            continue;
        };
        for &target in symbol.declarations() {
            if !super::lexical_type_homes::declares_only_a_type(target) {
                continue;
            }
            if let Some(owner) = type_owner(node) {
                through.entry(owner).or_default().push(target);
            } else {
                pending.push(target);
            }
        }
    }
    let mut kept = HashSet::default();
    while let Some(target) = pending.pop() {
        if kept.insert(target)
            && let Some(references) = through.remove(&target)
        {
            pending.extend(references);
        }
    }
    kept
}

/// The nodes that gave a program its signatures, by position and kind.
#[derive(Clone, Debug, Default)]
pub struct CarriedSignatures {
    /// The function types and function values that named or share a signature.
    registered: HashSet<(u32, Kind)>,
    /// The nodes whose type holds a further identity of a signature.
    shaped: HashSet<(u32, Kind)>,
    /// Whether every signature is held as a view.
    viewed: bool,
}

#[derive(Default)]
pub struct Tags {
    /// Closed direct calls keyed by the implementation, never a signature-only declaration.
    pub overload_calls: HashMap<P<Node>, Vec<P<Node>>>,
    /// The ordered result normally has the source argument type. A projected
    /// argument instead carries the checked type of its first read.
    pub sequenced_arguments: HashMap<P<Node>, Option<P<Type>>>,
    /// Actual operands retained before a later discarded receiver.
    pub ordered_invocation_operands: HashSet<P<Node>>,
    /// Effective target and arity for an invocation through Function.prototype.
    pub(super) invocations: HashMap<P<Node>, (P<Node>, usize)>,
    pub types: HashMap<P<Type>, usize>,
    /// The `Map`, `ReadonlyMap` and `WeakMap` of the default library.
    pub map_targets: [Option<P<Type>>; 3],
    /// The collections of the default library that tell their keys apart by identity.
    pub keyed_targets: [Option<P<Type>>; 5],
    /// Local declarations read as values whose uses all follow the declaration.
    pub locals: HashSet<P<Node>>,
    /// Only closed call-only copies may defer their representation to the
    /// actual checked local function that the normalizer must lift.
    direct_copies: HashMap<P<Node>, P<Node>>,
    /// The declaration that names the dispatch, unless its values need a view.
    pub declarations: Vec<Option<FunctionViewSource>>,
    pub views: HashMap<P<Type>, usize>,
    pub view_declarations: Vec<(FunctionViewSource, SourceOffset)>,
    /// Narrow and wide signatures as indices of `view_declarations`.
    pub supers: Vec<(usize, usize)>,
    /// The expected helper callback type of each value-pattern replace callback, by its start.
    pub value_replace_callbacks: HashMap<u32, P<Type>>,
    value_patterns: HashSet<P<Node>>,
    /// Whether a function value can reach generic code (`generics`). Every signature is then
    /// held as a view, in the primary program and in every instance.
    generic: bool,
    /// The signatures a method or a function is read as a value of, held as views.
    read_signatures: std::collections::BTreeSet<usize>,
    /// The types an instance's type parameters have. A function held by one of them has a type
    /// identity of the instance's checker, which no node of the program has.
    bound: Vec<P<Type>>,
    /// What this registration judged of its signatures. The primary program's is carried to each
    /// instance, which registers those nodes beside its own.
    pub judged: CarriedSignatures,
}

impl Tags {
    #[allow(clippy::too_many_arguments)]
    pub fn resolve(
        checker: &mut Checker,
        nodes: &[P<Node>],
        source_nodes: &[P<Node>],
        program: &[P<Node>],
        source: &str,
        library: &LibraryDeclarations,
        typed_regexp: bool,
        value_replace_fn: Option<&str>,
        value_replace_all_fn: Option<&str>,
        interface_views: &HashMap<P<Type>, crate::hir::ViewId>,
        generic_functions_left_out: bool,
        instance_kind: Option<super::InstanceKind>,
        behaviour: Option<P<Node>>,
        seed: Option<&super::records::RecordSeed>,
        bound: &[P<Type>],
    ) -> Self {
        let mut tags = Self {
            bound: bound.to_vec(),
            ..Self::default()
        };
        if typed_regexp {
            tags.collect_value_patterns(checker, source, library, program);
            tags.collect_value_replace_callbacks(
                checker,
                source,
                source_nodes,
                value_replace_fn,
                value_replace_all_fn,
            );
        }
        tags.register(
            checker,
            nodes,
            source_nodes,
            program,
            interface_views,
            generic_functions_left_out,
            instance_kind,
            behaviour,
            // Why not for a scope instance: it judges the whole program.
            instance_kind.and(seed).map(|seed| &seed.signatures),
        );
        tags
    }

    /// The patterns of `replace` and `replaceAll` that run as RegExp values: those that cannot
    /// act as one literal. One that can is matched as its literal, and its replacer is a
    /// callback of the call.
    fn collect_value_patterns(
        &mut self,
        checker: &mut Checker,
        source: &str,
        library: &LibraryDeclarations,
        program: &[P<Node>],
    ) {
        for node in program {
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() != Kind::PropertyAccessExpression {
                continue;
            }
            let name = callee.as_property_access_expression().name();
            if name.kind() != Kind::Identifier
                || !(crate::check::regexp_patterns::is_replace_member(name.text())
                    || crate::check::regexp_patterns::is_replace_all_member(name.text()))
            {
                continue;
            }
            let arguments = call.arguments().nodes();
            if arguments.len() != 2 {
                continue;
            }
            let ty = checker.type_at(arguments[0]);
            if checker.get_non_nullable_type(ty) == checker.global_reg_exp_type
                && pattern_of_call(checker, source, library, program, *node, arguments[0])
                    .is_none_or(|constant| !constant.acts_as_literal)
            {
                self.value_patterns.insert(arguments[0]);
            }
        }
    }

    fn collect_value_replace_callbacks(
        &mut self,
        checker: &mut Checker,
        source: &str,
        source_nodes: &[P<Node>],
        value_replace_fn: Option<&str>,
        value_replace_all_fn: Option<&str>,
    ) {
        let mut expected = None;
        for node in source_nodes {
            if node.kind() != Kind::FunctionDeclaration {
                continue;
            }
            let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
                continue;
            };
            if Some(name.text()) != value_replace_fn && Some(name.text()) != value_replace_all_fn {
                continue;
            }
            let parameters = node.parameters();
            let Some(replacer) = parameters.get(2) else {
                continue;
            };
            let Some(annotation) = replacer.type_node() else {
                continue;
            };
            expected = Some(checker.type_at(annotation));
            break;
        }
        let Some(expected) = expected else {
            return;
        };
        for node in source_nodes {
            if node.kind() != Kind::CallExpression {
                continue;
            }
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() != Kind::PropertyAccessExpression {
                continue;
            }
            let member = callee.as_property_access_expression();
            let name = member.name();
            if name.kind() != Kind::Identifier
                || !(crate::check::regexp_patterns::is_replace_member(name.text())
                    || crate::check::regexp_patterns::is_replace_all_member(name.text()))
            {
                continue;
            }
            let arguments = call.arguments().nodes();
            if arguments.len() != 2
                || !self.value_patterns.contains(&arguments[0])
                || !matches!(
                    arguments[1].kind(),
                    Kind::ArrowFunction | Kind::FunctionExpression
                )
            {
                continue;
            }
            let Some(start) = arguments[1].global_pos() else {
                continue;
            };
            let start = tsrs_scanner::skip_trivia(source, start);
            self.value_replace_callbacks.insert(start, expected);
        }
    }

    /// Holds a signature as objects of a view where its values cannot be tags: a function of it
    /// reads a variable or the `this` of an enclosing function, is used as `demote_by_uses`
    /// says, or one can reach generic code.
    pub fn demote(
        &mut self,
        checker: &mut Checker,
        source_nodes: &[P<Node>],
        source: &str,
        library: &LibraryDeclarations,
        promise: Option<P<tsrs_ast::Symbol>>,
    ) -> Result<()> {
        if self.types.is_empty() && self.views.is_empty() {
            return Ok(());
        }
        let mut demoted: HashSet<usize> = HashSet::default();
        demoted.extend(self.read_signatures.iter().copied());
        // Why these always views: they come from a concrete function type of an instantiation,
        // which no dispatch declaration of the source is named for.
        for (index, declaration) in self.declarations.iter().enumerate() {
            if matches!(declaration, Some(FunctionViewSource::Type(_))) {
                demoted.insert(index);
            }
        }
        // A tag names a function within one signature. A widening must preserve
        // the same object when it is called through either view.
        let written: Vec<_> = self
            .declarations
            .iter()
            .flatten()
            .filter_map(|declaration| match declaration {
                FunctionViewSource::Node(node) if node.kind() == Kind::FunctionType => {
                    Some(crate::check::element_types::type_at(checker, *node))
                }
                _ => None,
            })
            .collect();
        let pairs = widenings(checker, &written);
        if self.generic {
            demoted.extend(self.types.values().copied());
        } else {
            for &(from, to) in &pairs {
                for ty in [written[from], written[to]] {
                    if let Some(index) = self.types.get(&ty) {
                        demoted.insert(*index);
                    }
                }
            }
            self.demote_by_uses(
                checker,
                source_nodes,
                source,
                library,
                promise,
                &mut demoted,
            );
        }
        // A value used under another signature than its own is called through both.
        let (flows, boxed) = flows::flows(self, checker, library, source_nodes)?;
        demoted.extend(flows.iter().flat_map(|&(from, to)| [from, to]));
        demoted.extend(boxed);
        // The closure ABI has no independent receiver slot.
        for (&ty, index) in &self.types {
            if demoted.contains(index)
                && shape_of(checker, ty).is_some_and(|(domain, _)| domain.receiver.is_some())
            {
                typeudon_hir::bail_unsupported!(
                    "a held explicit receiver requires a closed tag dispatch"
                );
            }
        }
        let mut viewed = HashMap::default();
        let mut demoted: Vec<usize> = demoted.into_iter().collect();
        demoted.sort_unstable();
        let mut synthetic = 0u64;
        for index in demoted {
            let Some(written) = self.declarations[index].take() else {
                continue;
            };
            let start = match written {
                FunctionViewSource::Node(node) => {
                    let start = declaration_offset(node).expect("registered source signature");
                    let start = tsrs_scanner::skip_trivia(source, start);
                    SourceOffset(crate::site::checker_offset(start))
                }
                FunctionViewSource::Type(_) => {
                    let base = u64::try_from(source.len())
                        .ok()
                        .and_then(|len| len.checked_add(1 + synthetic))
                        .and_then(|offset| u32::try_from(offset).ok())
                        .and_then(crate::site::synthetic_view_offset)
                        .context("a generic function view needs an offset past the source text")?;
                    synthetic += 1;
                    SourceOffset(base)
                }
            };
            let view = self.view_declarations.len();
            self.view_declarations.push((written, start));
            viewed.insert(index, view);
            let moved: Vec<P<Type>> = self
                .types
                .iter()
                .filter(|(_, held)| **held == index)
                .map(|(ty, _)| *ty)
                .collect();
            for ty in moved {
                self.types.remove(&ty);
                self.views.insert(ty, view);
            }
        }
        self.supers = pairs
            .into_iter()
            .filter_map(|(from, to)| {
                let from = *self.views.get(&written[from])?;
                let to = *self.views.get(&written[to])?;
                (from != to).then_some((from, to))
            })
            .chain(
                flows
                    .iter()
                    .filter_map(|(from, to)| Some((*viewed.get(from)?, *viewed.get(to)?))),
            )
            .collect();
        close(&mut self.supers);
        Ok(())
    }

    /// Adds the signatures that a use rules out as tags: a function of one reads a variable or
    /// the `this` of an enclosing function, one is called through `?.`, one is the default of an
    /// array parameter, or a function value has a use that can tell it from another of the same
    /// site (`use_of`).
    fn demote_by_uses(
        &self,
        checker: &mut Checker,
        source_nodes: &[P<Node>],
        source: &str,
        library: &LibraryDeclarations,
        promise: Option<P<tsrs_ast::Symbol>>,
        demoted: &mut HashSet<usize>,
    ) {
        use super::registration::SymbolAt;
        let mut all = false;
        let written: HashSet<P<Node>> = source_nodes.iter().copied().collect();
        for node in source_nodes.iter().copied() {
            // Why a view: each evaluation of a function makes a value of its own, and a use that
            // is not known to keep two of one site apart needs their identity, which a tag has not.
            if is_value(node) && may_hold_function(checker, node) {
                match use_of(checker, node, &written, library) {
                    Use::Keeps => {}
                    Use::Compares => match self.of(checker.type_at(node)) {
                        Some((index, _)) => {
                            demoted.insert(index);
                        }
                        // What it holds is not told by its type.
                        None => all = true,
                    },
                    // Why not `all`: what an `any` or `unknown` holds was demoted where it was
                    // stored there (`flows`).
                    Use::Receives => demoted.extend(
                        union_members(checker.type_at(node))
                            .into_iter()
                            .filter_map(|member| self.of(member))
                            .map(|(index, _)| index),
                    ),
                }
            }
            match node.kind() {
                Kind::TypeOfExpression => {
                    demoted.extend(self.typeof_signatures(checker, node));
                }
                // Why a view: a call through a union of two signatures dispatches on the member
                // the value is, which a tag of one signature does not name.
                Kind::UnionType => {
                    let ty = crate::check::element_types::type_at(checker, node);
                    if ty.flags() == TypeFlags::Union {
                        let held: HashSet<usize> = ty
                            .types()
                            .iter()
                            .filter_map(|member| self.types.get(member).copied())
                            .collect();
                        // A box tells a function from a primitive by its object.
                        if held.len() >= 2
                            || super::types::function_or_primitive(checker, ty).is_some()
                        {
                            demoted.extend(held);
                        }
                    }
                }
                Kind::CallExpression => {
                    let call = node.as_call_expression();
                    let callee = call.expression();
                    if super::registration::in_optional_chain(node)
                        && let Some((index, _)) = self.of(checker.type_at(callee))
                    {
                        demoted.insert(index);
                    }
                }
                Kind::ArrowFunction
                | Kind::FunctionExpression
                | Kind::FunctionDeclaration
                | Kind::MethodDeclaration => {
                    if node.kind() == Kind::FunctionDeclaration && !self.locals.contains(&node)
                        || node.kind() == Kind::MethodDeclaration
                            && !super::value_methods::is_value_method(checker, node)
                    {
                        continue;
                    }
                    let own = checker.type_at(node);
                    let found = self.of(own).or_else(|| {
                        if node.kind() == Kind::FunctionDeclaration {
                            return None;
                        }
                        function_holder(checker, node).and_then(|holder| self.of(holder.ty))
                    });
                    if let Some((index, _)) = found
                        && !demoted.contains(&index)
                        && (super::registration::closure_views::holds_state(checker, node, source)
                            || super::registration::function_tags::takes_apart(node))
                    {
                        demoted.insert(index);
                    }
                }
                // Why a view: the value of a resolving function is an object made for it, not
                // a function the module binds, and a tag does not stand for a function that
                // destructures a parameter.
                Kind::Identifier => {
                    use super::registration::closure_views::{reads_as_value, resolver_parameter};
                    if reads_as_value(node)
                        && let Some(declaration) = super::registration::use_symbol(checker, node)
                            .and_then(|symbol| symbol.value_declaration())
                        && (resolver_parameter(checker, declaration, promise).is_some()
                            || declaration.kind() == Kind::FunctionDeclaration
                                && super::registration::function_tags::takes_apart(declaration))
                        && let Some(context) = super::method_values::read_context(checker, node)
                        && let Some((index, _)) = self.of(context)
                    {
                        demoted.insert(index);
                    }
                }
                // Why a view: each evaluation of a function makes a value of its own, which a
                // collection keeps apart by identity and a tag does not.
                Kind::NewExpression => {
                    // Why the context too: `new Map()` without type arguments has `any` keys of
                    // its own, and the declaration it initializes names them.
                    let context = checker
                        .get_contextual_type_exported(node, tsrs_checker::ContextFlags::None);
                    for held in [Some(checker.type_at(node)), context].into_iter().flatten() {
                        for ty in union_members(held) {
                            if ty.flags().intersects(TypeFlags::Object)
                                && ty.target().is_some()
                                && self.keyed_targets.contains(&ty.target())
                                && let Some(&key) = crate::type_arguments(checker, ty).first()
                            {
                                demoted.extend(
                                    union_members(key)
                                        .into_iter()
                                        .filter_map(|member| self.of(member))
                                        .map(|(index, _)| index),
                                );
                            }
                        }
                    }
                }
                // Why not a tag: the default is an array literal the lowering holds no proof
                // about without the optimizer, which a tag array then needs for every element
                // it reads.
                Kind::Parameter
                    if node.initializer().is_some_and(|initializer| {
                        initializer.kind() == Kind::ArrayLiteralExpression
                    }) =>
                {
                    let ty = checker.type_at(node);
                    if let [element] = crate::type_arguments(checker, ty)
                        && let Some((index, _)) = self.of(*element)
                    {
                        demoted.insert(index);
                    }
                }
                _ => {}
            }
        }
        if all {
            demoted.extend(self.types.values().copied());
        }
    }

    /// Written signatures take precedence over the inferred types of function expressions.
    /// An expression only used as a callee is handled by the local function pass. Library
    /// callbacks use the representation of their method.
    #[allow(clippy::too_many_arguments)]
    fn register(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        source_nodes: &[P<Node>],
        program: &[P<Node>],
        interface_views: &HashMap<P<Type>, crate::hir::ViewId>,
        generic_functions_left_out: bool,
        instance_kind: Option<super::InstanceKind>,
        behaviour: Option<P<Node>>,
        carried: Option<&CarriedSignatures>,
    ) {
        let is_carried =
            |node: P<Node>| carried.is_some_and(|c| c.registered.contains(&position(node)));
        let template_instance = matches!(
            instance_kind,
            Some(
                super::InstanceKind::Class
                    | super::InstanceKind::Interface
                    | super::InstanceKind::Method
            )
        );
        // A method signature of an interface view belongs to the view; only a type literal that
        // no class implements is a record whose method signature is a function-valued field.
        let view_methods: HashSet<P<Node>> = nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::MethodSignature)
            .filter(|node| {
                let Some(owner) = type_owner(*node) else {
                    return false;
                };
                let Some(name) = owner.name() else {
                    return false;
                };
                let Some(symbol) = checker.symbol_at(name) else {
                    return false;
                };
                let ty = checker.get_declared_type_of_symbol_exported(symbol);
                interface_views.contains_key(&ty)
            })
            .collect();
        let value_methods: HashSet<P<Node>> = source_nodes
            .iter()
            .copied()
            .filter(|node| super::value_methods::is_value_method(checker, *node))
            .collect();
        let inside: HashSet<P<Node>> = program.iter().copied().collect();
        // Reads that supply their own signature, without a separate function type.
        let reads: Vec<P<Node>> = source_nodes
            .iter()
            .copied()
            .filter(|&node| {
                super::method_values::method_read(checker, node, |d| inside.contains(&d), behaviour)
                    .is_some()
                    || super::method_values::own_signature_read(checker, node, |d| {
                        inside.contains(&d)
                    })
            })
            .collect();
        if carried.is_none_or(|c| c.registered.is_empty())
            && !source_nodes.iter().any(|node| {
                matches!(
                    node.kind(),
                    Kind::FunctionType | Kind::ArrowFunction | Kind::FunctionExpression
                ) || value_methods.contains(node)
                    || (node.kind() == Kind::MethodSignature
                        && node
                            .parent()
                            .is_some_and(|parent| parent.kind() == Kind::TypeLiteral)
                        && !view_methods.contains(node))
                    || (node.kind() == Kind::FunctionDeclaration
                        && crate::check::value_flow::enclosing_function(*node).is_some())
            })
            && reads.is_empty()
        {
            return;
        }
        let mut uses = HashMap::<_, Vec<_>>::default();
        let mut hoisted = HashSet::default();
        for node in source_nodes {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(parent) = node.parent() else {
                continue;
            };
            // The call-only lift can replace a plain callee. An optional
            // call must retain its callable value for the presence test.
            let callee = super::value_flow::called_by(*node)
                .is_some_and(|call| call.question_dot_token().is_none());
            if matches!(
                parent.kind(),
                Kind::VariableDeclaration | Kind::FunctionDeclaration
            ) && parent.name() == Some(*node)
            {
                continue;
            }
            let Some(symbol) = super::registration::use_symbol(checker, *node) else {
                continue;
            };
            uses.entry(symbol).or_default().push((*node, callee));
            // A declaration can become a binding initialized at its statement only
            // when neither a recursive read nor an earlier reference needs hoisting.
            if let Some(declaration) = symbol.value_declaration()
                && declaration.kind() == Kind::FunctionDeclaration
                && (node.global_pos() < declaration.global_end() || crate::check::is_written(*node))
            {
                hoisted.insert(declaration);
            }
        }
        for &node in source_nodes {
            if node.kind() == Kind::FunctionDeclaration
                && node.body().is_some()
                && node.type_parameters().is_empty()
                && !hoisted.contains(&node)
                && let Some(block) = node.parent().filter(|block| block.kind() == Kind::Block)
                && crate::check::value_flow::enclosing_function(node)
                    .and_then(|parent| parent.body())
                    == Some(block)
                && let Some(symbol) = node.name().and_then(|name| checker.symbol_at(name))
                && symbol.declarations() == [node]
                && has_value_use(&uses, symbol)
            {
                self.locals.insert(node);
            }
        }
        let mut kept = None;
        let mut candidates =
            self.candidates(nodes, program, &view_methods, &value_methods, carried);
        if template_instance {
            // A class, interface or method copy's own signature names the view of the instance;
            // an expression outside it is typed under this instance's bound parameters for
            // another copy's body or the primary program.
            candidates.sort_by_key(|node| {
                !declaration_offset(*node).is_some_and(|at| crate::site::checker_offset(at) != at)
            });
        } else {
            // A copy can add a signature, but it cannot rename a signature already
            // used outside the generic function. Keep the shared declarations first.
            candidates.sort_by_key(|node| {
                declaration_offset(*node).is_some_and(|at| crate::site::checker_offset(at) != at)
            });
        }
        // The nodes this registration judges (`unjudged_holder`).
        let judged_nodes: HashSet<P<Node>> = nodes.iter().copied().collect();
        let mut shapes: HashMap<Shape, usize> = HashMap::default();
        let active = crate::site::active_instance_number().is_some();
        if active {
            // A generic alias written in the copied declaration names its concrete function view
            // before expressions outside the body, whose types this instance's bound parameters
            // may give another copy's signature.
            let mut ordered = nodes.to_vec();
            ordered.sort_by_key(|node| {
                node.global_pos()
                    .is_some_and(|start| crate::site::outside_instance_body(start, start))
            });
            self.register_generic_alias_types(checker, &ordered, &mut shapes);
        }
        // Why the program's answer as well: an instance holds the signatures the program did.
        self.generic = carried.is_some_and(|carried| carried.viewed)
            || generics::functions_reach_generics(checker, source_nodes);
        self.judged.viewed = self.generic;
        let declares_generics = source_nodes
            .iter()
            .any(|node| node.kind() == Kind::TypeParameter);
        for node in candidates {
            if inside_generic_alias(node) {
                continue;
            }
            if !matches!(
                node.kind(),
                Kind::FunctionType | Kind::FunctionDeclaration | Kind::MethodSignature
            ) {
                if !is_carried(node)
                    && (library_callback(checker, node, &inside, &self.value_patterns)
                        || (!super::registration::closure_views::captures_owner(node)
                            && only_called(checker, node, &uses, self)))
                {
                    continue;
                }
                // Why ahead of the test below, and without its mapping: an unjudged signature is
                // registered after this loop, and the function's own type must not name another
                // signature of its shape.
                // Why only where the two differ: the value of an assignment has the function's
                // own type, which the signature below names when it is the holder's too.
                if let Some(holder) = unjudged_holder(checker, node, &judged_nodes, &inside)
                    && {
                        let own = checker.type_at(node);
                        shape_of(checker, own) != shape_of(checker, holder)
                    }
                {
                    // Why still carried: a copy of the declaration judges the function too.
                    if self.generic {
                        self.judged.registered.insert(position(node));
                    }
                    continue;
                }
                if self.contextually_held(checker, node, &shapes) {
                    // Where functions reach generic code every signature is held as a view.
                    // An expression the expression pass skipped because a declaration already
                    // holds its signature must still name that view at its own and contextual
                    // types, so the closure registration converts it at either identity.
                    if self.generic {
                        self.judged.registered.insert(position(node));
                        let ty = checker.type_at(node);
                        self.map_contextual_types(checker, node, ty, &shapes);
                    }
                    continue;
                }
            }
            let ty = if node.kind() == Kind::FunctionType {
                if !is_carried(node)
                    && let Some(owner) = type_owner(node)
                    && !kept
                        .get_or_insert_with(|| referenced_types(checker, source_nodes))
                        .contains(&owner)
                {
                    continue;
                }
                let ty = crate::check::element_types::type_at(checker, node);
                if type_operand(checker, node, ty)
                    || declares_generics && only_checks(checker, node, ty)
                {
                    continue;
                }
                ty
            } else if node.kind() == Kind::MethodSignature {
                use super::registration::SymbolAt;
                let Some(name) = node.name() else {
                    continue;
                };
                let Some(symbol) = checker.symbol_at(name) else {
                    continue;
                };
                crate::check::element_types::symbol_type(checker, symbol)
            } else {
                checker.type_at(node)
            };
            let Some(shape) = shape_of(checker, ty) else {
                continue;
            };
            if declaration_offset(node).is_none() {
                continue;
            }
            self.judged.registered.insert(position(node));
            // Expressions held as values have individual types even when
            // they implement the same signature. Keep every such identity.
            if let Some(&index) = shapes.get(&shape) {
                self.types.entry(ty).or_insert(index);
                continue;
            }
            let index = self.declarations.len();
            shapes.insert(shape, index);
            self.declarations.push(Some(FunctionViewSource::Node(node)));
            self.types.entry(ty).or_insert(index);
        }
        self.register_unjudged_holders(checker, nodes, &judged_nodes, &inside, &mut shapes);
        for node in reads {
            let ty = checker.type_at(node);
            let index = match self.of(ty) {
                Some((index, _)) => index,
                None => {
                    let Some(shape) = read_shape(checker, ty) else {
                        continue;
                    };
                    let index = *shapes.entry(shape).or_insert_with(|| {
                        self.declarations.push(Some(FunctionViewSource::Type(ty)));
                        self.declarations.len() - 1
                    });
                    self.types.insert(ty, index);
                    index
                }
            };
            // Why a view: a tag names a function the module binds, which a method is not.
            self.read_signatures.insert(index);
        }
        self.collect_shapes(checker, nodes, program, carried, &shapes);
        if !active {
            self.register_generic_alias_types(checker, nodes, &mut shapes);
        }
        if generic_functions_left_out {
            self.register_missing_types(checker, nodes, &mut shapes);
        }
    }

    /// Registers each signature that a function value is passed on as and that only a generic
    /// declaration writes, after the written ones so that theirs name a shape they share.
    fn register_unjudged_holders(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        judged: &HashSet<P<Node>>,
        program: &HashSet<P<Node>>,
        shapes: &mut HashMap<Shape, usize>,
    ) {
        for &node in nodes {
            let own = checker.type_at(node);
            if !takes_call(checker, own) {
                continue;
            }
            let Some(ty) = unjudged_holder(checker, node, judged, program) else {
                continue;
            };
            let Some(shape) = shape_of(checker, ty) else {
                continue;
            };
            let index = *shapes.entry(shape).or_insert_with(|| {
                self.declarations.push(Some(FunctionViewSource::Type(ty)));
                self.declarations.len() - 1
            });
            self.types.entry(ty).or_insert(index);
        }
    }

    /// The nodes that may give a signature: the written function types first, so that they name
    /// it, then the function values. An instance judges its own `nodes`, and takes the others of
    /// the program from the primary.
    fn candidates(
        &self,
        nodes: &[P<Node>],
        program: &[P<Node>],
        view_methods: &HashSet<P<Node>>,
        value_methods: &HashSet<P<Node>>,
        carried: Option<&CarriedSignatures>,
    ) -> Vec<P<Node>> {
        let is_carried =
            |node: P<Node>| carried.is_some_and(|c| c.registered.contains(&position(node)));
        let is_written =
            |node: &P<Node>| is_written_signature(*node) && !view_methods.contains(node);
        let is_expression = |node: &P<Node>| {
            self.locals.contains(node)
                || (matches!(node.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
                    && node.name().is_none())
                || value_methods.contains(node)
        };
        let own: HashSet<P<Node>> = carried
            .map(|_| nodes.iter().copied().collect())
            .unwrap_or_default();
        let scope = carried.map_or(nodes, |_| program);
        let judged = |node: &P<Node>| carried.is_none() || own.contains(node);
        let written = scope.iter().copied().filter(|node| {
            matches!(node.kind(), Kind::FunctionType | Kind::MethodSignature)
                && (is_carried(*node) || judged(node) && is_written(node))
        });
        let expressions = scope.iter().copied().filter(|node| {
            is_carried(*node) && !matches!(node.kind(), Kind::FunctionType | Kind::MethodSignature)
                || judged(node) && is_expression(node)
        });
        written.chain(expressions).collect()
    }

    /// Generic function-type aliases are instantiated at their concrete type arguments; the alias
    /// declaration itself names no value, so its view is the concrete type's.
    fn register_generic_alias_types(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        shapes: &mut HashMap<Shape, usize>,
    ) {
        for &node in nodes {
            if node.kind() != Kind::TypeReference || inside_generic_alias(node) {
                continue;
            }
            let ty = checker.get_type_from_type_node_exported(node);
            let generic_alias = ty
                .alias()
                .and_then(|alias| alias.symbol())
                .is_some_and(|symbol| {
                    matches!(
                        symbol.declarations(),
                        [declaration]
                            if declaration.kind() == Kind::TypeAliasDeclaration
                                && !declaration.type_parameters().is_empty()
                    )
                });
            if !generic_alias || !is_function_value_type(checker, ty) {
                continue;
            }
            if type_operand(checker, node, ty) {
                continue;
            }
            let Some(shape) = shape_of(checker, ty) else {
                continue;
            };
            if let Some(&index) = shapes.get(&shape) {
                self.types.entry(ty).or_insert(index);
                continue;
            }
            let index = self.declarations.len();
            shapes.insert(shape, index);
            self.declarations.push(Some(FunctionViewSource::Type(ty)));
            self.types.entry(ty).or_insert(index);
        }
    }

    /// Registers the concrete function value types that the primary program has only as the type
    /// of an expression or a contextual use, because the generic declaration that spells the
    /// signature was left out of it. Each gets a view named past the source text; an existing
    /// signature of the same shape is shared instead of duplicated.
    fn register_missing_types(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        shapes: &mut HashMap<Shape, usize>,
    ) {
        let mut candidates = Vec::new();
        let mut seen = HashSet::default();
        for &node in nodes {
            if inside_generic_alias(node) {
                continue;
            }
            let own = crate::check::element_types::type_at(checker, node);
            if node.kind() == Kind::FunctionType && only_checks(checker, node, own) {
                continue;
            }
            discover_function_types(checker, own, &mut seen, &mut candidates);
            if matches!(
                node.kind(),
                Kind::Identifier | Kind::PropertyAccessExpression
            ) && let Some(context) =
                checker.get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
            {
                discover_function_types(checker, context, &mut seen, &mut candidates);
            }
        }
        for ty in candidates {
            if self.types.contains_key(&ty) {
                continue;
            }
            let Some(shape) = shape_of(checker, ty) else {
                continue;
            };
            if let Some(&index) = shapes.get(&shape) {
                self.types.insert(ty, index);
                continue;
            }
            let index = self.declarations.len();
            shapes.insert(shape, index);
            self.declarations.push(Some(FunctionViewSource::Type(ty)));
            self.types.insert(ty, index);
        }
    }

    /// Associates an expression with the signature already collected for its shape, at both its
    /// own type and its contextual type, so the view registration finds it at either identity.
    fn map_contextual_types(
        &mut self,
        checker: &mut Checker,
        node: P<Node>,
        ty: P<Type>,
        shapes: &HashMap<Shape, usize>,
    ) {
        let holder = function_holder(checker, node).map(|holder| holder.ty);
        for candidate in std::iter::once(ty).chain(holder) {
            if let Some((index, _)) = self.of(candidate) {
                self.types.entry(candidate).or_insert(index);
            } else if let Some(shape) = shape_of(checker, candidate)
                && let Some(&index) = shapes.get(&shape)
            {
                self.types.entry(candidate).or_insert(index);
            }
        }
    }

    /// Whether a function expression is typed by a signature that is already registered, as the
    /// initializer of a field or an argument of a parameter of such a function type is: the
    /// signature of its holder holds it, and its own type (which a body that never returns
    /// narrows) is no signature of its own.
    fn contextually_held(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        shapes: &HashMap<Shape, usize>,
    ) -> bool {
        let Some(holder) = function_holder(checker, node) else {
            return false;
        };
        // A type that only checks the function does not hold it where its own type is a
        // signature. One that is no signature (a body that never returns, `[]` as the result) is
        // still held by it.
        if holder.checks_only {
            let own = checker.type_at(node);
            let own = shape_of(checker, own).filter(|own| shapes.contains_key(own));
            if own.is_some() && own != shape_of(checker, holder.ty) {
                return false;
            }
        }
        self.of(holder.ty).is_some()
            || (holder.ty != checker.type_at(node)
                && shape_of(checker, holder.ty).is_some_and(|shape| shapes.contains_key(&shape)))
    }

    /// A written type nested inside an array, another signature or a union has a
    /// distinct identity even if it has the same storage as an existing signature.
    fn collect_shapes(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        program: &[P<Node>],
        carried: Option<&CarriedSignatures>,
        shapes: &HashMap<Shape, usize>,
    ) {
        if shapes.is_empty() {
            return;
        }
        // Why the carried nodes too: a value of another declaration can have an identity of its
        // own that no registered signature's node has.
        let carrying: Vec<P<Node>>;
        let nodes = match carried {
            None => nodes,
            Some(carried) => {
                let own: HashSet<P<Node>> = nodes.iter().copied().collect();
                carrying = program
                    .iter()
                    .copied()
                    .filter(|node| own.contains(node) || carried.shaped.contains(&position(*node)))
                    .collect();
                &carrying
            }
        };
        let mut seen = HashSet::default();
        let mut found = Vec::new();
        let held: HashSet<_> = self.types.keys().filter_map(|ty| ty.symbol()).collect();
        for node in nodes {
            let ty = crate::check::element_types::type_at(checker, *node);
            let before = found.len();
            visit_shapes(checker, ty, shapes, &held, false, &mut seen, &mut found);
            if found.len() > before {
                self.judged.shaped.insert(position(*node));
            }
        }
        // Why a fresh `seen`: a type that a node has was visited without its members.
        let mut seen = HashSet::default();
        for &ty in &self.bound {
            visit_shapes(checker, ty, shapes, &held, true, &mut seen, &mut found);
        }
        for (ty, index) in found {
            self.types.entry(ty).or_insert(index);
        }
    }

    /// The constant that an only called copy was made of, and any other binding itself.
    pub fn first_name(&self, binding: P<Node>) -> P<Node> {
        self.direct_copies.get(&binding).copied().unwrap_or(binding)
    }

    /// The function that a binding with no written type names: the one its initializer writes, or
    /// for an only called copy of such a constant the one the constant was made of. The binding
    /// must not be assigned to, which the caller knows.
    pub fn named_function(&self, binding: P<Node>) -> Option<P<Node>> {
        let binding = self.first_name(binding);
        if binding.kind() != Kind::VariableDeclaration || binding.type_node().is_some() {
            return None;
        }
        super::called_body::function_written_for(binding)
    }

    /// Whether `read` only gives a function another name: the initializer of an only called copy.
    pub fn names_copy(&self, read: P<Node>) -> bool {
        matches!(super::value_flow::sink(read), Sink::Initializes(copy)
            if self.direct_copies.contains_key(&copy))
    }

    pub fn invocation(&self, call: P<Node>) -> (P<Node>, usize) {
        let written = call.as_call_expression();
        self.invocations
            .get(&call)
            .copied()
            .unwrap_or_else(|| (written.expression(), written.arguments().nodes().len()))
    }

    /// The signature a value of `ty` has, and whether it may also be `undefined` or `null`.
    pub fn of(&self, ty: P<Type>) -> Option<(usize, bool)> {
        Self::lookup(&self.types, ty)
    }

    /// `of`, for the signatures held as objects of a view.
    pub fn view_of(&self, ty: P<Type>) -> Option<(usize, bool)> {
        Self::lookup(&self.views, ty)
    }

    fn lookup(types: &HashMap<P<Type>, usize>, ty: P<Type>) -> Option<(usize, bool)> {
        if let Some(index) = types.get(&ty) {
            return Some((*index, false));
        }
        if ty.flags() != TypeFlags::Union {
            return None;
        }
        let mut found = None;
        for member in ty.types().iter() {
            if nullability::is_nullish(*member) {
                continue;
            }
            let index = *types.get(member)?;
            if found.replace(index).is_some_and(|before| before != index) {
                return None;
            }
        }
        found.map(|index| (index, true))
    }
}

/// Collects each function value type reachable from `ty` that has a call signature the closure
/// conversion can carry. Nested function types of arrays, references and other signatures are
/// visited as well, in first-seen order.
fn discover_function_types(
    checker: &mut Checker,
    ty: P<Type>,
    seen: &mut HashSet<P<Type>>,
    found: &mut Vec<P<Type>>,
) {
    if !seen.insert(ty) {
        return;
    }
    if matches!(ty.flags(), TypeFlags::Union | TypeFlags::Intersection) {
        for member in ty.types().iter() {
            discover_function_types(checker, *member, seen, found);
        }
        return;
    }
    if shape_of(checker, ty).is_some() {
        // An arrow or function declaration owns its signature through the expression pass, which
        // skips callbacks of library methods and call-only functions. A synthetic view here would
        // take those expressions back out of the callback and local-function lowerings.
        let owned_by_expression = ty.symbol().is_some_and(|symbol| {
            matches!(
                symbol.declarations(),
                [declaration]
                    if declaration.kind() == Kind::FunctionDeclaration
                        || super::value_methods::is_function_expression(checker, *declaration)
            )
        });
        if !owned_by_expression {
            found.push(ty);
        }
        let signatures = checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .to_vec();
        for signature in signatures {
            for position in 0..crate::check::signature_positions::count(checker, signature) {
                let parameter = checker.get_type_at_position_exported(signature, position);
                discover_function_types(checker, parameter, seen, found);
            }
            let returned = checker.get_return_type_of_signature_exported(signature);
            discover_function_types(checker, returned, seen, found);
        }
        return;
    }
    if ty.flags() == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference) {
        for argument in crate::type_arguments(checker, ty).to_vec() {
            discover_function_types(checker, argument, seen, found);
        }
    }
}

/// Adds what follows from two widenings, and sorts.
fn close(supers: &mut Vec<(usize, usize)>) {
    let mut known: HashSet<(usize, usize)> = supers.iter().copied().collect();
    let mut at = 0;
    while at < supers.len() {
        let (from, to) = supers[at];
        at += 1;
        let next: Vec<_> = supers
            .iter()
            .filter(|(start, end)| *start == to && *end != from)
            .map(|&(_, end)| (from, end))
            .collect();
        for pair in next {
            if known.insert(pair) {
                supers.push(pair);
            }
        }
    }
    supers.sort_unstable();
    supers.dedup();
}

/// Whether a value of the expression's type may be a function: a type that holds any value, or
/// one with a call signature.
/// What the node around a function value does with its identity.
enum Use {
    /// Calls it, stores it, passes it to the project's own code or to a parameter a declaration
    /// types as a function (which calls it), reads a member of it, or
    /// only tests whether there is one. What receives it is asked about its own uses.
    Keeps,
    /// Passes it to a declaration outside the project, which may compare or key by it.
    Receives,
    /// Anything else: it may be compared with another function.
    Compares,
}

fn use_of(
    checker: &mut Checker,
    node: P<Node>,
    written: &HashSet<P<Node>>,
    library: &LibraryDeclarations,
) -> Use {
    match sink(node) {
        Sink::Through(_)
        | Sink::Assigned { .. }
        | Sink::Initializes(_)
        | Sink::Member(_)
        | Sink::Element(_)
        | Sink::Callee(_)
        | Sink::Returned(_)
        | Sink::ArrayElement(_)
        | Sink::Property { .. }
        | Sink::Spread(_)
        | Sink::ObjectSpread(_)
        | Sink::Iterated(_)
        | Sink::Awaited(_)
        | Sink::Yielded { .. }
        | Sink::Declares(_) => Use::Keeps,
        Sink::Argument(call) => {
            let declaration = checker.get_resolved_signature_exported(call).declaration();
            if declaration.is_some_and(|declaration| {
                written.contains(&declaration)
                    || calls(checker, declaration, call, node)
                    || stored_as_element(library, declaration, call, node)
            }) {
                Use::Keeps
            } else {
                Use::Receives
            }
        }
        Sink::Unused | Sink::Compared | Sink::Thrown => {
            if crate::check::tested::only_tested(checker, node) {
                Use::Keeps
            } else {
                Use::Compares
            }
        }
        Sink::Tag(_) | Sink::Default(_) | Sink::Unknown(_) => Use::Compares,
    }
}

/// Whether `argument` of `call` only becomes an element of the array, or a value of the `Map`,
/// that the library method is called on or answers, which compares nothing; what takes it out again
/// is asked about its own uses. Why not a `Set`, or the key of a `Map`: those are compared.
fn stored_as_element(
    library: &LibraryDeclarations,
    declaration: P<Node>,
    call: P<Node>,
    argument: P<Node>,
) -> bool {
    let Some(position) = call.arguments().iter().position(|&one| one == argument) else {
        return false;
    };
    if library.maps.is_insert(declaration) || library.weak_maps.is_insert(declaration) {
        return position == 1;
    }
    library
        .array_concat
        .iter()
        .any(|signatures| signatures.contains(&declaration))
        || library.array_of_signatures.contains(&declaration)
        || declaration
            .parent()
            .is_some_and(|owner| library.array_declarations.contains(&owner))
            && declaration
                .name()
                .and_then(|name| Method::of(name.text())?.slot(position))
                == Some(StoredAs::Element)
}

/// Whether `node` is an expression with a value, and not the name that a declaration or a
/// property access is written with.
fn is_value(node: P<Node>) -> bool {
    tsrs_ast::is_expression_node(node)
        && node.parent().is_none_or(|parent| {
            parent.name() != Some(node) || parent.kind() == Kind::ShorthandPropertyAssignment
        })
}

/// Whether the parameter of `declaration` that takes `argument` of `call` is typed as a
/// function, as a callback of the default library is.
fn calls(checker: &mut Checker, declaration: P<Node>, call: P<Node>, argument: P<Node>) -> bool {
    let Some(name) = call
        .arguments()
        .iter()
        .position(|&one| one == argument)
        .and_then(|position| declaration.parameters().get(position))
        .and_then(|parameter| parameter.name())
    else {
        return false;
    };
    let ty = checker.type_at(name);
    let ty = checker.get_non_nullable_type(ty);
    !checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .is_empty()
}

fn may_hold_function(checker: &mut Checker, expression: P<Node>) -> bool {
    use super::registration::SymbolAt;
    let ty = checker.type_at(expression);
    let parts = if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    parts.into_iter().any(|part| {
        part.flags().intersects(
            TypeFlags::Any
                | TypeFlags::Unknown
                | TypeFlags::NonPrimitive
                | TypeFlags::InstantiableNonPrimitive,
        ) || !checker
            .get_signatures_of_type_exported(part, SignatureKind::Call)
            .is_empty()
    })
}

/// A type of a function's shape: by identity, except an object type written in place, whose
/// identity is its own written node, by its properties.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Part {
    Type(P<Type>),
    Written(Vec<(String, bool, Part)>),
    Function(Box<Shape>),
    /// A union by its members: one written as an alias is a type of its own.
    Union(Vec<Part>),
    /// A reference to a generic type by its target and arguments: an array written through an
    /// alias is a type of its own.
    Reference(P<Type>, Vec<Part>),
}

/// An optional argument has the same storage as one whose type includes
/// `undefined`. The dispatch passes `undefined` for an omitted argument.
type Shape = (CallDomain, Part);

#[derive(Clone, PartialEq, Eq, Hash)]
struct CallDomain {
    receiver: Option<P<Type>>,
    arguments: Vec<Part>,
}

pub fn receiver_type(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
) -> Option<P<Type>> {
    signature
        .this_parameter()
        .map(|symbol| super::element_types::symbol_type(checker, symbol))
}

fn part(checker: &mut Checker, ty: P<Type>, depth: u32) -> Part {
    // Why identity at the cut: a recursive alias nests without end, and two types told apart
    // only below the cut must not be taken as one.
    if depth < 4
        && let Some(shape) = shape_at(checker, ty, depth + 1)
    {
        return Part::Function(Box::new(shape));
    }
    if depth < 4 && ty.flags() == TypeFlags::Union {
        // Why sorted: the checker orders the members by the identity of their types, which
        // the order of resolving them decides, so equal unions list equal members differently.
        // `void` already admits `undefined` and `never` adds no values.
        let mut members = ty.types().to_vec();
        if members
            .iter()
            .any(|member| member.flags() == TypeFlags::Void)
        {
            members.retain(|member| member.flags() != TypeFlags::Undefined);
        }
        if members.len() > 1 {
            members.retain(|member| member.flags() != TypeFlags::Never);
        }
        let mut parts: Vec<Part> = members
            .into_iter()
            .map(|member| part(checker, member, depth + 1))
            .collect();
        parts.sort_by_cached_key(|part| {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            part.hash(&mut hasher);
            hasher.finish()
        });
        return match <[Part; 1]>::try_from(parts) {
            Ok([only]) => only,
            Err(parts) => Part::Union(parts),
        };
    }
    if depth < 4
        && ty.flags() == TypeFlags::Object
        && ty.object_flags().intersects(ObjectFlags::Reference)
        && let Some(target) = ty.target()
    {
        let arguments = crate::type_arguments(checker, ty).to_vec();
        return Part::Reference(
            target,
            arguments
                .into_iter()
                .map(|argument| part(checker, argument, depth + 1))
                .collect(),
        );
    }
    let written = depth < 4 && written_structural_type(checker, ty);
    if !written {
        return Part::Type(ty);
    }
    let mut properties = Vec::new();
    for property in checker.get_properties_of_type_exported(ty).to_vec() {
        let property_type = crate::check::element_types::symbol_type(checker, property);
        properties.push((
            property.name().to_string(),
            property.flags().intersects(SymbolFlags::Optional),
            part(checker, property_type, depth + 1),
        ));
    }
    properties.sort_by(|a, b| a.0.cmp(&b.0));
    Part::Written(properties)
}

/// A written structural object with no callable or index-signature authority.
pub(super) fn written_structural_type(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Object)
        && checker.get_index_infos_of_type_exported(ty).is_empty()
        && [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .all(|kind| checker.get_signatures_of_type_exported(ty, kind).is_empty())
        && ty.symbol().is_some_and(|symbol| {
            matches!(
                symbol.declarations(),
                [declaration] if matches!(
                    declaration.kind(),
                    Kind::TypeLiteral | Kind::ObjectLiteralExpression
                )
            )
        })
}

fn union_members(ty: P<Type>) -> Vec<P<Type>> {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    }
}

/// Whether `ty` is the type of a function type written in place or of a function expression or
/// value method: any other method, a declared function or a class constructor is not a function value.
pub(super) fn is_function_value_type(checker: &mut Checker, ty: P<Type>) -> bool {
    if let Some(alias) = ty.alias()
        && let Some(symbol) = alias.symbol()
        && let [declaration] = symbol.declarations()
        && declaration.kind() == Kind::TypeAliasDeclaration
        && !declaration.type_parameters().is_empty()
        && let Some(mut annotation) = declaration.type_node()
    {
        while annotation.kind() == Kind::ParenthesizedType {
            annotation = annotation.as_parenthesized_type_node().type_();
        }
        if annotation.kind() == Kind::FunctionType {
            return true;
        }
    }
    ty.symbol().is_some_and(|symbol| {
        let [declaration] = symbol.declarations() else {
            return false;
        };
        match declaration.kind() {
            Kind::FunctionType | Kind::ArrowFunction | Kind::FunctionExpression => true,
            // A method signature of an object type literal is a function-valued record member:
            // its values are the function expressions stored in that member.
            Kind::MethodSignature => declaration
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::TypeLiteral),
            Kind::FunctionDeclaration => {
                crate::check::value_flow::enclosing_function(*declaration).is_some()
            }
            _ => super::value_methods::is_value_method(checker, *declaration),
        }
    })
}

fn shape_of(checker: &mut Checker, ty: P<Type>) -> Option<Shape> {
    shape_at(checker, ty, 0)
}

/// Whether two types are called the same way.
pub fn same_signature(checker: &mut Checker, left: P<Type>, right: P<Type>) -> bool {
    // Why `read_shape`: the type of a declared function is no function value type.
    let left = checker.get_non_nullable_type(left);
    let right = checker.get_non_nullable_type(right);
    let left = read_shape(checker, left);
    left.is_some() && left == read_shape(checker, right)
}

/// The shape of the type of a method or function that is read as a value.
fn read_shape(checker: &mut Checker, ty: P<Type>) -> Option<Shape> {
    let (parameters, returns) = callable_parts(checker, ty, 0)?;
    Some((parameters, part(checker, returns, 0)))
}

fn shape_at(checker: &mut Checker, ty: P<Type>, depth: u32) -> Option<Shape> {
    let (parameters, returns) = signature_parts(checker, ty, depth)?;
    Some((parameters, part(checker, returns, depth)))
}

fn signature_parts(
    checker: &mut Checker,
    ty: P<Type>,
    depth: u32,
) -> Option<(CallDomain, P<Type>)> {
    if !is_function_value_type(checker, ty) {
        return None;
    }
    callable_parts(checker, ty, depth)
}

fn callable_parts(checker: &mut Checker, ty: P<Type>, depth: u32) -> Option<(CallDomain, P<Type>)> {
    let [signature] = checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
        .to_vec()
        .try_into()
        .ok()?;
    let signature: P<tsrs_checker::Signature> = signature;
    // Rest parameters read as their element type, which loses the list contract.
    if !signature.type_parameters().is_empty() || signature.has_rest_parameter() {
        return None;
    }
    let parameters = (0..crate::check::signature_positions::count(checker, signature))
        .map(|position| {
            let ty = checker.get_type_at_position_exported(signature, position);
            part(checker, ty, depth)
        })
        .collect();
    Some((
        CallDomain {
            receiver: receiver_type(checker, signature),
            arguments: parameters,
        },
        checker.get_return_type_of_signature_exported(signature),
    ))
}

/// The forwarding method passes its arguments through unchanged. Checker
/// assignability alone also accepts fewer parameters, dropping a result, and
/// structural record conversions that would need a different field layout.
/// A result may gain members, including through another returned function.
fn wider_result(checker: &mut Checker, mut from: P<Type>, mut to: P<Type>) -> bool {
    // Follow the returned signatures by identity. A recursive type can return
    // itself and a chain of factories can exceed the depth of a shape key.
    let mut seen = HashSet::default();
    while from != to {
        if to.flags() == TypeFlags::Union {
            // Why refused although the union names `void`: a function held as `() => void` may
            // return any value, which is none that a reader of the union expects.
            if types::returns_void(from) && !nullability::declares_no_value(to) {
                return false;
            }
            return match (part(checker, from, 0), part(checker, to, 0)) {
                (Part::Union(a), Part::Union(b)) => {
                    a.len() < b.len() && a.iter().all(|item| b.contains(item))
                }
                (item, Part::Union(b)) => b.contains(&item),
                _ => false,
            };
        }
        if !is_function_value_type(checker, to) || !seen.insert((from, to)) {
            return false;
        }
        let Some((b, next_to)) = signature_parts(checker, to, 0) else {
            return false;
        };
        let Some((a, next_from)) = signature_parts(checker, from, 0) else {
            return false;
        };
        if a != b {
            return false;
        }
        (from, to) = (next_from, next_to);
    }
    false
}

/// Which member holds a function in a union. Different written types can
/// have the same storage. An exact match takes precedence over widening,
/// then the smallest number of arguments covering the implementation.
/// A tie gives no representation.
pub fn union_member(
    checker: &mut Checker,
    own: P<Type>,
    arity: usize,
    context: P<Type>,
    signatures: &HashMap<P<Type>, usize>,
) -> Option<usize> {
    if context.flags() != TypeFlags::Union {
        return None;
    }
    let members: Vec<_> = context
        .types()
        .iter()
        .copied()
        .filter(|member| !nullability::is_nullish(*member))
        .collect();
    if !members.iter().all(|member| signatures.contains_key(member)) {
        return None;
    }
    let fits = match union_arms(checker, own, context, &members) {
        UnionArms::Alone(fits) => fits,
        UnionArms::Whole | UnionArms::Nowhere => return None,
    };
    let mut candidates: Vec<(usize, P<Type>)> = Vec::new();
    for member in fits {
        let index = *signatures.get(&member)?;
        if !candidates.iter().any(|(other, _)| *other == index) {
            candidates.push((index, member));
        }
    }
    if let [(index, _)] = &candidates[..] {
        return Some(*index);
    }
    let mut equivalent = candidates
        .iter()
        .filter(|(_, member)| checker.is_type_assignable_to_exported(*member, own));
    if let Some(&(index, _)) = equivalent.next()
        && equivalent.next().is_none()
    {
        return Some(index);
    }
    let mut counts = Vec::new();
    for (index, member) in candidates {
        let [signature] = checker.get_signatures_of_type_exported(member, SignatureKind::Call)
        else {
            return None;
        };
        let count = signature.parameters().len();
        if count >= arity {
            counts.push((count, index));
        }
    }
    counts.sort_unstable();
    let &(count, index) = counts.first()?;
    counts
        .get(1)
        .is_none_or(|other| other.0 != count)
        .then_some(index)
}

/// Groups signatures by the parameters a forwarding method passes. Only
/// the checker can establish assignability, including under strict variance.
fn widenings(checker: &mut Checker, types: &[P<Type>]) -> Vec<(usize, usize)> {
    type Candidate = (usize, P<Type>, P<Type>);
    let mut groups: HashMap<CallDomain, Vec<Candidate>> = HashMap::default();
    let mut result = Vec::new();
    for (i, &ty) in types.iter().enumerate() {
        let Some((parameters, returns)) = signature_parts(checker, ty, 0) else {
            continue;
        };
        let group = groups.entry(parameters).or_default();
        for &(j, other, other_returns) in group.iter() {
            if wider_result(checker, returns, other_returns)
                && checker.is_type_assignable_to_exported(ty, other)
            {
                result.push((i, j));
            } else if wider_result(checker, other_returns, returns)
                && checker.is_type_assignable_to_exported(other, ty)
            {
                result.push((j, i));
            }
        }
        group.push((i, ty, returns));
    }
    result.sort_unstable();
    result
}

/// Whether `node` writes a signature that a value is held by: a function type, or the method of a
/// type literal.
fn is_written_signature(node: P<Node>) -> bool {
    node.kind() == Kind::FunctionType
        || node.kind() == Kind::MethodSignature
            && node
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::TypeLiteral)
}

/// Whether `node` is the written type of a property or a method of a type.
fn is_property_type(node: P<Node>) -> bool {
    node.kind() == Kind::MethodSignature
        || node
            .parent()
            .is_some_and(|parent| parent.kind() == Kind::PropertySignature)
}

fn visit_shapes(
    checker: &mut Checker,
    ty: P<Type>,
    shapes: &HashMap<Shape, usize>,
    held: &HashSet<P<tsrs_ast::Symbol>>,
    // Whether to follow the properties of records written as literals. A node's walk does not:
    // each property is written by a node of its own, which a bound type argument has not.
    members: bool,
    seen: &mut HashSet<P<Type>>,
    found: &mut Vec<(P<Type>, usize)>,
) {
    if !seen.insert(ty) || crate::check::expanding_types::contains(ty) {
        return;
    }
    if matches!(ty.flags(), TypeFlags::Union | TypeFlags::Intersection) {
        for member in ty.types().iter() {
            visit_shapes(checker, *member, shapes, held, members, seen, found);
        }
        return;
    }
    if !ty.flags().intersects(TypeFlags::Object) {
        return;
    }
    if let Some(shape) = shape_of(checker, ty) {
        // Inferred function expressions can also be call-only. Only registration
        // at the expression site establishes that such a value is held.
        if let Some(index) = shapes.get(&shape)
            && ty.symbol().is_some_and(|symbol| {
                held.contains(&symbol)
                    || matches!(
                        symbol.declarations(),
                        [declaration] if is_written_signature(*declaration)
                            && (members || !is_property_type(*declaration))
                    )
            })
        {
            found.push((ty, *index));
        }
        let signature: P<tsrs_checker::Signature> = checker
            .get_signatures_of_type_exported(ty, SignatureKind::Call)
            .to_vec()[0];
        let mut inner: Vec<P<Type>> =
            (0..crate::check::signature_positions::count(checker, signature))
                .map(|position| checker.get_type_at_position_exported(signature, position))
                .collect();
        inner.push(checker.get_return_type_of_signature_exported(signature));
        for ty in inner {
            visit_shapes(checker, ty, shapes, held, members, seen, found);
        }
        return;
    }
    if ty.object_flags().intersects(ObjectFlags::Reference) {
        for argument in crate::type_arguments(checker, ty).to_vec() {
            visit_shapes(checker, argument, shapes, held, members, seen, found);
        }
    }
    if members
        && ty.symbol().is_some_and(|symbol| {
            symbol
                .flags()
                .intersects(SymbolFlags::TypeLiteral | SymbolFlags::ObjectLiteral)
        })
    {
        for property in checker.get_properties_of_type_exported(ty).to_vec() {
            let ty = checker.get_type_of_symbol_exported(property);
            visit_shapes(checker, ty, shapes, held, members, seen, found);
        }
    }
}

/// A conditional type tests its two operands without storing either one.
/// A type alias that extracts a signature's result keeps only that result.
/// In particular, registering a dispatch for the argument would require a
/// representation for values that only the type computation can see.
fn type_operand(checker: &mut Checker, mut node: P<Node>, ty: P<Type>) -> bool {
    while let Some(parent) = node.parent() {
        match parent.kind() {
            Kind::ParenthesizedType => node = parent,
            Kind::ConditionalType => {
                let test = parent.as_conditional_type_node();
                return test.check_type() == node || test.extends_type() == node;
            }
            Kind::TypeReference => {
                let result = crate::check::element_types::type_at(checker, parent);
                let [signature] = checker.get_signatures_of_type_exported(ty, SignatureKind::Call)
                else {
                    return false;
                };
                return result != ty
                    && checker.get_return_type_of_signature_exported(*signature) == result;
            }
            _ => return false,
        }
    }
    false
}

/// Whether the written function type is what `satisfies` checks a function against and no value
/// can have it: it answers `unknown` or `any`, which has no carrier where the signature is held
/// as a view, and the function keeps its own signature. Why not a body that
/// never returns: its own type says nothing of the result, so the checked signature is what holds
/// it. Why not every written type: the functions of a conditional or an array are held as one
/// value only under the signature they are all checked against.
fn only_checks(checker: &mut Checker, mut node: P<Node>, written: P<Type>) -> bool {
    let answers = |checker: &mut Checker, ty: P<Type>| match checker
        .get_signatures_of_type_exported(ty, SignatureKind::Call)
    {
        [signature] => {
            let signature = *signature;
            Some(checker.get_return_type_of_signature_exported(signature))
        }
        _ => None,
    };
    while let Some(parent) = node.parent() {
        match parent.kind() {
            Kind::ParenthesizedType => node = parent,
            Kind::SatisfiesExpression => {
                let Some(operand) = parent.expression() else {
                    return false;
                };
                let own = checker.type_at(operand);
                return answers(checker, written).is_some_and(|result| {
                    result
                        .flags()
                        .intersects(TypeFlags::Unknown | TypeFlags::Any)
                }) && answers(checker, own)
                    .is_some_and(|result| !result.flags().intersects(TypeFlags::Never));
            }
            _ => return false,
        }
    }
    false
}

/// Whether the function is an argument of a call to a declaration outside the source.
fn library_callback(
    checker: &mut Checker,
    node: P<Node>,
    inside: &HashSet<P<Node>>,
    value_patterns: &HashSet<P<Node>>,
) -> bool {
    let mut node = node;
    node = wrappers::outer(node, wrappers::TYPED);
    let Some(parent) = node.parent() else {
        return false;
    };
    if parent.kind() == Kind::CallExpression && parent.as_call_expression().expression() == node {
        return true;
    }
    let callee = match parent.kind() {
        Kind::CallExpression => parent.as_call_expression().expression(),
        Kind::NewExpression => parent.as_new_expression().expression(),
        Kind::ParenthesizedExpression => return false,
        _ => return false,
    };
    let target = match callee.kind() {
        Kind::PropertyAccessExpression => callee.as_property_access_expression().name(),
        // `xs["map"](f)` is the call of the method its key names.
        Kind::ElementAccessExpression => callee.as_element_access_expression().argument_expression,
        _ => callee,
    };
    if parent.kind() == Kind::CallExpression
        && parent
            .as_call_expression()
            .arguments()
            .nodes()
            .first()
            .is_some_and(|pattern| value_patterns.contains(pattern))
    {
        return false;
    }
    let Some(symbol) = checker.symbol_at(target) else {
        return false;
    };
    let declarations = symbol.declarations();
    !declarations.is_empty()
        && declarations
            .iter()
            .all(|declaration| !inside.contains(declaration))
}

type FunctionUses = HashMap<P<tsrs_ast::Symbol>, Vec<(P<Node>, bool)>>;

fn has_value_use(uses: &FunctionUses, symbol: P<tsrs_ast::Symbol>) -> bool {
    uses.get(&symbol)
        .is_some_and(|reads| reads.iter().any(|(_, callee)| !callee))
}

/// Whether the function initializes a constant that is only ever called.
fn only_called(checker: &mut Checker, node: P<Node>, uses: &FunctionUses, tags: &mut Tags) -> bool {
    let Some(parent) = node.parent() else {
        return false;
    };
    if parent.kind() != Kind::VariableDeclaration {
        return false;
    }
    let Some(name) = parent.name().filter(|name| name.kind() == Kind::Identifier) else {
        return false;
    };
    let Some(symbol) = checker.symbol_at(name) else {
        return false;
    };
    if !has_value_use(uses, symbol) {
        return true;
    }
    let Some(aliases) = called_through_copies(checker, symbol, uses) else {
        return false;
    };
    tags.direct_copies
        .extend(aliases.into_iter().map(|alias| (alias, parent)));
    true
}

/// A closed family of local const copies does not need a runtime function
/// value. The lift census independently resolves the actual retained copies
/// and checks initialization at every invocation before removing them.
fn called_through_copies(
    checker: &mut Checker,
    root: P<tsrs_ast::Symbol>,
    uses: &FunctionUses,
) -> Option<Vec<P<Node>>> {
    let mut copies = Vec::new();
    use super::value_flow::running_code;
    let mut pending = vec![root];
    let mut seen = HashSet::default();
    while let Some(symbol) = pending.pop() {
        if !seen.insert(symbol) {
            return None;
        }
        let declaration = symbol.value_declaration()?;
        if declaration.kind() != Kind::VariableDeclaration
            || !tsrs_ast::is_var_const(declaration)
            || declaration.type_node().is_some()
            || symbol.declarations() != [declaration]
            || declaration
                .parent()?
                .as_variable_declaration_list()
                .declarations()
                .nodes()
                != [declaration]
            || !tsrs_ast::is_function_like_declaration(running_code(declaration)?)
        {
            return None;
        }
        for &(read, callee) in uses.get(&symbol)? {
            if !callee {
                if running_code(read) != running_code(declaration)
                    || super::held_literal::constant_at(checker, read)?.0 != declaration
                {
                    return None;
                }
                let Sink::Initializes(copy) = sink(read) else {
                    return None;
                };
                let name = copy.name().filter(|name| name.kind() == Kind::Identifier)?;
                let alias = checker.symbol_at(name)?;
                if alias.value_declaration() != Some(copy) {
                    return None;
                }
                copies.push(copy);
                pending.push(alias);
            }
        }
    }
    Some(copies)
}

/// The offset that names the declaration of a signature: the start of a written function type.
/// Why not the start of a function expression: the lowering identifies a function by the start
/// of its name, and the module function made of the expression starts there. The end of its
/// parameters is a position no name starts at.
pub fn declaration_offset(node: P<Node>) -> Option<u32> {
    if node.kind() == Kind::FunctionType {
        node.global_pos()
    } else {
        node.global(node.parameter_list()?.end())
    }
}
