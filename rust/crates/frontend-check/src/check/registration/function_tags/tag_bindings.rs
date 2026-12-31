//! A tag changes the representation of an entire connected set of stores
//! and reads. A checked function type alone does not supply a tag.
use super::*;
use crate::check::shared_writes::flow::whole;
use crate::check::storage_queries;
use crate::check::value_flow::{RecordRoot, SelectedRecordMember, Sink, sink, write_of};

#[derive(Default)]
struct Component {
    field_reads: HashMap<P<Node>, InstancePosition>,
    bindings: HashMap<P<Node>, InstancePosition>,
    results: HashMap<P<Node>, InstancePosition>,
    factories: HashSet<P<Node>>,
    result_inputs: HashSet<InstancePosition>,
    callbacks: HashMap<P<Node>, InstancePosition>,
    proofs: HashMap<InstancePosition, TaggedBindingProjection>,
    edges: HashMap<InstancePosition, Vec<InstancePosition>>,
    reads: HashSet<P<Node>>,
    blocked: HashSet<InstancePosition>,
    held: crate::check::value_flow::HeldObjects,
    record_stores: HashMap<InstanceSpan, TaggedRecordStore>,
    record_parameters: HashMap<P<Node>, (InstancePosition, P<Node>)>,
    record_aliases: HashMap<InstancePosition, RecordAliasProjection>,
    complete_record_roots: HashSet<InstancePosition>,
    record_returns: HashMap<InstanceSpan, TaggedRecordReturn>,
    /// The queries of a declaration, or none when one of them is not closed.
    queries: HashMap<P<Node>, Option<Vec<storage_queries::Proof>>>,
}

/// The same checked edge supplies both retained syntax identity and the
/// literal AST owner used by the ordinary printable record projection.
struct RecordAliasProjection {
    receipt: TaggedRecordAlias,
    declaration: P<Node>,
    literal: P<Node>,
}

impl TaggedField {
    fn receiver(
        &mut self,
        accesses: &whole::FieldAccesses,
        mut value: P<Node>,
        source: &str,
    ) -> Option<TaggedReceiver> {
        let span = |n| crate::check::mixed_reads::span(n, source);
        let mut first = None;
        let mut previous = None;
        loop {
            let (receiver, alias) = if let Some(declaration) = *accesses.receivers.get(&value)? {
                let name = span(declaration.name()?)?;
                (TaggedReceiver::Alias(name), Some((name, declaration)))
            } else if tsrs_ast::is_new_expression(value) {
                (TaggedReceiver::New, None)
            } else {
                (TaggedReceiver::This, None)
            };
            first.get_or_insert(receiver);
            if let Some(key) = previous {
                self.aliases.insert(key, (span(value)?, receiver));
            }
            let Some((key, declaration)) = alias else {
                break;
            };
            if self.aliases.contains_key(&key) {
                break;
            }
            previous = Some(key);
            value = tsrs_ast::skip_parentheses(declaration.initializer()?);
        }
        first
    }
}

impl Component {
    fn input(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        facts: &FunctionTagFacts,
        key: InstancePosition,
        declaration: P<Node>,
        expression: P<Node>,
    ) -> Option<()> {
        let source = input.text;
        let span_of = |checker: &mut Checker, node| {
            let (_, written) = crate::check::value_methods::function_span(checker, source, node)?;
            Some((written, InstanceSpan::authored(written.start, written.end)))
        };
        let unwrapped = |node| wrappers::skip_outer_expressions(node, wrappers::PARENTHESES);
        let (_, span) = span_of(checker, unwrapped(expression))?;
        let signature = self.proofs[&key].signature;
        let mut pending = vec![expression];
        let mut values = Vec::new();
        while let Some(value) = pending.pop() {
            let value = unwrapped(value);
            let (written, span) = span_of(checker, value)?;
            let result =
                if let Some((left, right)) = crate::check::value_flow::conditional_arms(value) {
                    let (_, left_span) = span_of(checker, unwrapped(left))?;
                    let (_, right_span) = span_of(checker, unwrapped(right))?;
                    pending.extend([right, left]);
                    TaggedValue::Selection([left_span, right_span])
                } else if let Some(&(actual, _)) = facts
                    .functions
                    .get(&written)
                    .or_else(|| facts.named.get(&written))
                {
                    if actual != signature {
                        return None;
                    }
                    TaggedValue::Leaf(None)
                } else if declaration.kind() == Kind::VariableDeclaration
                    && let Some(member) = self.record_member(checker, input, facts, value, key)
                {
                    TaggedValue::RecordMember(member)
                } else {
                    TaggedValue::Leaf(Some(self.link_binding(checker, key, value)?))
                };
            values.push(TaggedValueNode {
                span,
                value: result,
            });
        }
        let proof = self.proofs.get_mut(&key)?;
        let origin = if proof.array.is_some() || proof.result.is_some() {
            TaggedInputOrigin::Value
        } else {
            match (proof.argument_position, sink(expression)) {
                (Some(_), Sink::Argument(call)) => {
                    TaggedInputOrigin::Argument(span_of(checker, call)?.1)
                }
                (Some(_), _) if declaration.initializer() == Some(expression) => {
                    TaggedInputOrigin::Default
                }
                (_, Sink::Assigned { .. }) => TaggedInputOrigin::Assignment,
                (None, _) => TaggedInputOrigin::Value,
                _ => return None,
            }
        };
        proof.inputs.push(TaggedInput {
            span,
            values,
            origin,
        });
        Some(())
    }

    fn record_member(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        facts: &FunctionTagFacts,
        value: P<Node>,
        key: InstancePosition,
    ) -> Option<TaggedRecordMember> {
        let signature = self.proofs[&key].signature;
        let (member, producer) =
            self.record_member_source(checker, input, facts, signature, value)?;
        for binding in self
            .store_bindings(member.holder, signature)
            .collect::<Vec<_>>()
        {
            self.connect_binding(key, binding, producer);
        }
        if let Some(binding) = member.binding {
            self.connect_binding(key, binding, producer);
        }
        Some(member)
    }

    /// The same selected member receipt supplies scalar input edges and
    /// direct call demand. A declared callable type is not a producer.
    fn record_member_source(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        facts: &FunctionTagFacts,
        signature: usize,
        value: P<Node>,
    ) -> Option<(TaggedRecordMember, P<Node>)> {
        if facts.signatures[signature].receiver.is_some() {
            return None;
        }
        let (selected, stores) = if let Some(stable) =
            self.held
                .selected_record_member(checker, &input.nodes, value)
        {
            (stable, Vec::new())
        } else {
            self.held
                .ordered_record_member(checker, &input.nodes, value)?
        };
        let (holder, receiver) =
            self.record_alias_projection(input, &selected, !stores.is_empty())?;
        let mut bindings = Vec::new();
        let mut project = |producer, receiver| {
            let producer = tsrs_ast::skip_parentheses(producer);
            let mut member = self.record_producer(
                checker,
                input,
                facts,
                signature,
                producer,
                (holder, receiver),
            )?;
            if let Some(binding) = member.binding {
                if !selected.returns.is_empty() && producer.kind() == Kind::Identifier {
                    let declaration = read_symbol(checker, producer)?.value_declaration()?;
                    let execution = crate::check::value_flow::running_code(producer)?;
                    if crate::check::value_flow::running_code(declaration) != Some(execution) {
                        // The allocation's actual closed result owner nominates
                        // a capture; retained entries must still authenticate it.
                        if crate::check::value_flow::running_code(selected.root.node())
                            != Some(execution)
                            || !selected
                                .returns
                                .iter()
                                .any(|result| result.function == execution)
                        {
                            return None;
                        }
                        let span = crate::check::mixed_reads::span(execution, input.text)?;
                        member.producer_capture =
                            Some(InstanceSpan::authored(span.start, span.end));
                    }
                }
                bindings.push((binding, producer));
            }
            Some(member)
        };
        let mut member = project(selected.producer, receiver)?;
        let mut allocation = None;
        let mut receipts = Vec::new();
        for store in stores {
            let receiver = crate::check::mixed_reads::span(store.receiver.name()?, input.text)?;
            let receiver = InstancePosition::authored(receiver.start);
            let target = crate::check::mixed_reads::span(store.target, input.text)?;
            let target = InstanceSpan::authored(target.start, target.end);
            let mut before = project(store.previous, receiver)?;
            before.replacement = allocation;
            if let Some(literal) = store.replacement {
                let site = crate::check::mixed_reads::span(literal, input.text)?;
                allocation = Some(InstanceSpan::authored(site.start, site.end));
            }
            let mut after = project(store.producer, receiver)?;
            after.replacement = allocation;
            if member.producer == after.producer && member.receiver == receiver {
                member.replacement = allocation;
            }
            let receipt = TaggedRecordStore {
                signature,
                field: value.name()?.text().to_owned(),
                before,
                after,
            };
            if self
                .record_stores
                .get(&target)
                .is_some_and(|old| old != &receipt)
            {
                return None;
            }
            receipts.push((target, receipt));
        }
        if !receipts.is_empty() {
            // A retained result has a separate transport contract. Mutating
            // a local slot cannot establish it for an unproved producer.
            if bindings
                .iter()
                .any(|(_, read)| !tsrs_ast::is_identifier(*read))
            {
                return None;
            }
            if let Some(&(first, _)) = bindings.first() {
                for (key, read) in bindings {
                    self.reads.insert(read);
                    if key != first {
                        self.connect_binding(first, key, read);
                    }
                }
            }
            self.record_stores.extend(receipts);
        }
        Some((member, tsrs_ast::skip_parentheses(selected.producer)))
    }

    fn record_producer(
        &self,
        checker: &mut Checker,
        input: &SourceInventory,
        facts: &FunctionTagFacts,
        signature: usize,
        producer: P<Node>,
        (holder, receiver): (InstancePosition, InstancePosition),
    ) -> Option<TaggedRecordMember> {
        let (_, span) = crate::check::value_methods::function_span(checker, input.text, producer)?;
        let binding = if let Some(&(actual, _)) = facts
            .functions
            .get(&span)
            .or_else(|| facts.named.get(&span))
        {
            if actual != signature {
                return None;
            }
            None
        } else {
            let binding = self.value_binding(checker, producer)?;
            if self.proofs[&binding].signature != signature {
                return None;
            }
            Some(binding)
        };
        Some(TaggedRecordMember {
            replacement: None,
            producer_capture: None,
            holder,
            receiver,
            producer: InstanceSpan::authored(span.start, span.end),
            binding,
        })
    }

    fn store_bindings(
        &self,
        holder: InstancePosition,
        signature: usize,
    ) -> impl Iterator<Item = InstancePosition> + '_ {
        self.record_stores
            .values()
            .filter(move |store| store.before.holder == holder && store.signature == signature)
            .flat_map(|store| [store.before.binding, store.after.binding])
            .flatten()
    }

    /// The single actual allocation edge projection, shared by selected
    /// scalar reads and ordinary tagged invocations of an own field.
    fn record_alias_projection(
        &mut self,
        input: &SourceInventory,
        selected: &SelectedRecordMember,
        ordered: bool,
    ) -> Option<(InstancePosition, InstancePosition)> {
        let position = |declaration: P<Node>| {
            let offset = declaration.name()?.global_pos()?;
            Some(InstancePosition::authored(tsrs_scanner::skip_trivia(
                input.text, offset,
            )))
        };
        let span_of = |node| {
            let span = crate::check::mixed_reads::span(node, input.text)?;
            Some(InstanceSpan::authored(span.start, span.end))
        };
        if !selected.returns.is_empty()
            && (crate::site::active_instance_number().is_some()
                || selected
                    .returns
                    .iter()
                    .any(|result| crate::check::source::is_in_generic(result.function)))
        {
            return None;
        }
        // A returned or mutated record changes its physical projection.
        // Keep the old behavior for stable local aliases. For new transports
        // require any dependent type query to have a corresponding projection.
        let names: Vec<_> = selected
            .root
            .binding()
            .into_iter()
            .chain(selected.aliases.iter().map(|alias| alias.declaration))
            .collect();
        let queried = names.iter().any(|name| {
            self.queries.get(name).is_some_and(|proofs| {
                proofs.as_ref().is_none_or(|proofs| {
                    proofs
                        .iter()
                        .flat_map(|proof| &proof.bindings)
                        .any(|typed| !names.contains(typed))
                })
            })
        });
        if (ordered || !selected.returns.is_empty()) && queried {
            return None;
        }
        let source_position = |root: RecordRoot| match root {
            RecordRoot::Binding(declaration) => position(declaration),
            RecordRoot::Allocation(node) => Some(span_of(node)?.start),
        };
        let holder = source_position(selected.root)?;
        let receiver = position(selected.receiver)?;
        if selected
            .root
            .binding()
            .is_some_and(|declaration| declaration.type_node().is_none())
        {
            if ordered
                || !selected.returns.is_empty()
                || !selected.parameters.is_empty()
                || !selected.closed_member_observations
                || queried
            {
                return (holder == receiver && selected.returns.is_empty())
                    .then_some((holder, receiver));
            }
            self.complete_record_roots.insert(holder);
        }
        let literal = selected.root.allocation()?;
        let mut aliases = Vec::new();
        let mut returns = Vec::new();
        for alias in &selected.aliases {
            let key = position(alias.declaration)?;
            let source = source_position(alias.source)?;
            let span = crate::check::mixed_reads::span(alias.read, input.text)?;
            let receipt = TaggedRecordAlias {
                holder,
                source,
                initializer: InstanceSpan::authored(span.start, span.end),
                returned: match alias.returned {
                    Some(function) => Some(span_of(function)?),
                    None => None,
                },
            };
            if self
                .record_aliases
                .get(&key)
                .is_some_and(|old| old.receipt != receipt || old.literal != literal)
            {
                return None;
            }
            aliases.push((
                key,
                RecordAliasProjection {
                    receipt,
                    declaration: alias.declaration,
                    literal,
                },
            ));
        }
        for result in &selected.returns {
            let function = span_of(result.function)?;
            let mut reads = result
                .values
                .iter()
                .map(|&read| span_of(read))
                .collect::<Option<Vec<_>>>()?;
            let mut calls = result
                .calls
                .iter()
                .map(|&call| span_of(call))
                .collect::<Option<Vec<_>>>()?;
            reads.sort_by_key(|span| span.start.offset);
            calls.sort_by_key(|span| span.start.offset);
            let receipt = TaggedRecordReturn {
                holder,
                source: source_position(result.source)?,
                source_allocation: match result.source {
                    RecordRoot::Allocation(node) => Some(span_of(node)?),
                    RecordRoot::Binding(_) => None,
                },
                annotation: match result.function.type_node() {
                    Some(annotation) => Some(span_of(annotation)?),
                    None => None,
                },
                reads,
                calls,
                forwarded: result
                    .forwarded
                    .iter()
                    .map(|(&call, &function)| Some((span_of(call)?, span_of(function)?)))
                    .collect::<Option<_>>()?,
            };
            if self
                .record_returns
                .get(&function)
                .is_some_and(|old| *old != receipt)
            {
                return None;
            }
            returns.push((function, receipt));
        }
        if selected.parameters.iter().any(|parameter| {
            self.record_parameters
                .get(parameter)
                .is_some_and(|old| *old != (holder, literal))
        }) {
            return None;
        }
        self.record_parameters.extend(
            selected
                .parameters
                .iter()
                .map(|&parameter| (parameter, (holder, literal))),
        );
        self.record_aliases.extend(aliases);
        self.record_returns.extend(returns);
        Some((holder, receiver))
    }

    fn optional_record_tags(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        tags: &crate::check::function_tags::Tags,
        indices: &HashMap<usize, usize>,
        node: P<Node>,
        ty: P<Type>,
    ) -> Option<(InstancePosition, OptionalRecordTags)> {
        node.type_node()?;
        let literal = crate::check::type_projection::PrintableType::object_literal_initializer(
            node.initializer()?,
        )?;
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        let mut proof = OptionalRecordTags::default();
        for property in properties {
            if property.flags().intersects(tsrs_ast::SymbolFlags::Optional) {
                let read = crate::check::element_types::symbol_type(checker, property);
                let (index, _) = tags.of(read)?;
                proof.fields.insert(
                    property.name().to_owned(),
                    OptionalTagSlot {
                        signature: *indices.get(&index)?,
                        producer: None,
                    },
                );
            }
        }
        if proof.fields.is_empty() {
            return None;
        }
        for (name, value) in crate::check::member_writes::plain_properties(literal)? {
            if let Some(slot) = proof.fields.get_mut(&name) {
                let value = tsrs_ast::skip_parentheses(value);
                let span = crate::check::mixed_reads::span(value, input.text)?;
                slot.producer = Some(InstanceSpan::authored(span.start, span.end));
            }
        }
        let observations =
            self.held
                .stable_record_observations(checker, &input.nodes, literal, node, |name| {
                    proof
                        .fields
                        .get(name)
                        .is_some_and(|slot| slot.producer.is_none())
                        && !crate::check::records::OBJECT_PROTOTYPE_MEMBERS.contains(&name)
                })?;
        for &access in observations {
            if crate::check::tested::only_presence_is_read(checker, access) {
                let span = crate::check::mixed_reads::span(access, input.text)?;
                proof
                    .tests
                    .insert(InstanceSpan::authored(span.start, span.end));
            }
        }
        let name = crate::check::mixed_reads::span(node.name()?, input.text)?;
        Some((InstancePosition::authored(name.start), proof))
    }

    fn bind_record_methods(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        calls: &CallTargets<'_>,
    ) {
        for &(_, _, callee) in &calls.calls {
            let callee = tsrs_ast::skip_parentheses(callee);
            if tsrs_ast::is_access_expression(callee)
                && let Some(receiver) = callee.expression().map(tsrs_ast::skip_parentheses)
                && receiver.kind() == Kind::Identifier
                && let Some(parameter) = checker
                    .get_symbol_at_location_exported(receiver)
                    .and_then(|s| s.value_declaration())
                && parameter.kind() == Kind::Parameter
                && let Some(method) = parameter.parent()
                && method.kind() == Kind::MethodDeclaration
                && method.modifier_flags().contains(ModifierFlags::Private)
            {
                self.held.bind_record_method(checker, &input.nodes, method);
            }
        }
    }

    fn direct_record_call(
        &mut self,
        checker: &mut Checker,
        input: &SourceInventory,
        facts: &FunctionTagFacts,
        signature: usize,
        callee: P<Node>,
    ) -> Option<TaggedRecordMember> {
        if !tsrs_ast::is_access_expression(callee) {
            return None;
        }
        let (member, producer) =
            self.record_member_source(checker, input, facts, signature, callee)?;
        // This is a demand on the existing producer binding, not a new
        // scalar holder. It must count before closing that binding's uses.
        if member.binding.is_some() {
            self.reads.insert(producer);
        }
        Some(member)
    }

    fn connect_binding(&mut self, key: InstancePosition, other: InstancePosition, value: P<Node>) {
        self.edges.entry(key).or_default().push(other);
        self.edges.entry(other).or_default().push(key);
        self.reads.insert(value);
    }

    fn link_binding(
        &mut self,
        checker: &mut Checker,
        key: InstancePosition,
        value: P<Node>,
    ) -> Option<InstancePosition> {
        // A selected result still needs a storage proof when the producer
        // escapes and consequently has no entry in the closed result map.
        if tsrs_ast::is_call_expression(value)
            && checker
                .get_resolved_signature_exported(value)
                .declaration()
                .is_some_and(|producer| self.factories.contains(&producer))
        {
            self.result_inputs.insert(key);
        }
        let other = self.value_binding(checker, value)?;
        if self.proofs[&other].signature != self.proofs[&key].signature {
            return None;
        }
        self.connect_binding(key, other, value);
        Some(other)
    }

    fn value_binding(&self, checker: &mut Checker, value: P<Node>) -> Option<InstancePosition> {
        if let Some(&key) = self
            .results
            .get(&value)
            .or_else(|| self.field_reads.get(&value))
        {
            return Some(key);
        }
        if value.kind() != Kind::Identifier {
            return None;
        }
        let declaration = read_symbol(checker, value)?.value_declaration()?;
        self.bindings
            .get(&declaration)
            .or_else(|| self.callbacks.get(&declaration))
            .copied()
    }

    fn register_fields(
        &mut self,
        checker: &mut Checker,
        context: &BindingContext,
        local_uses: &crate::check::source::LocalBindingUses,
        facts: &FunctionTagFacts,
        inputs: &mut Vec<(InstancePosition, P<Node>, P<Node>)>,
        uses: &mut Vec<(InstancePosition, P<Node>, P<Node>)>,
    ) {
        // Use the complete written inventory here, independent of the runtime
        // prefix used by ordinary local bindings.
        if crate::site::active_instance_number().is_some() {
            return;
        }
        let source = context.input.text;
        let mut field_names = whole::Names::default();
        let fields = local_uses.by_field(checker);
        for &(node, start) in &context.input.all_fields {
            // The shared inventory also includes assigned MethodDeclaration
            // slots. Their initial value is the method itself, not an authored
            // property initializer, and has a different storage authority.
            if node.kind() != Kind::PropertyDeclaration {
                continue;
            }
            let Some(references) = fields.get(&node) else {
                continue;
            };
            if crate::check::source::is_in_generic(node)
                || references
                    .iter()
                    .copied()
                    .any(crate::check::source::is_in_generic)
            {
                continue;
            }
            let Some(init) = node.initializer() else {
                continue;
            };
            let Some(name) = node.name().filter(|n| n.kind() == Kind::Identifier) else {
                continue;
            };
            let Some(symbol) = checker.symbol_at(name) else {
                continue;
            };
            let ty = crate::check::element_types::symbol_type(checker, symbol);
            let Some((index, false)) = context.tags.of(ty) else {
                continue;
            };
            let Some(&signature) = context.indices.get(&index) else {
                continue;
            };
            if facts.signatures[signature].receiver.is_some() {
                continue;
            }
            let span = |n| crate::check::mixed_reads::span(n, source);
            let key = InstancePosition::authored(start);
            let Some(accesses) = field_names.closed_field_accesses(
                checker,
                local_uses.source_nodes(),
                node,
                references,
            ) else {
                continue;
            };
            let Some(owner) = node.parent().and_then(|class| class.name()).and_then(span) else {
                continue;
            };
            let mut field = TaggedField {
                name: name.text().to_string(),
                aliases: HashMap::default(),
                owner,
                annotation: node.type_node().and_then(span),
                accesses: HashMap::default(),
            };
            inputs.push((key, node, init));
            for &access in &accesses.members {
                let outer = wrappers::outer(access, wrappers::PARENTHESES);
                let receipt = (|| {
                    let receiver = tsrs_ast::skip_parentheses(access.expression()?);
                    let binding = field.receiver(&accesses, receiver, source)?;
                    let role = if let Some(write) = write_of(access) {
                        let value = write.value?;
                        if !write.is_direct()
                            || write.reads
                            || !matches!(sink(value), Sink::Assigned {target,..} if target == outer)
                            || write.node.parent()?.kind() != Kind::ExpressionStatement
                        {
                            return None;
                        }
                        inputs.push((key, node, value));
                        TaggedFieldRole::Store(span(tsrs_ast::skip_parentheses(value))?)
                    } else {
                        self.field_reads.insert(access, key);
                        if let Sink::Callee(call) = sink(outer) {
                            let site = span(call)?;
                            if call.question_dot_token().is_some()
                                || facts.calls.get(&site) != Some(&signature)
                            {
                                return None;
                            }
                            TaggedFieldRole::Dispatch(site)
                        } else {
                            uses.push((key, access, outer));
                            TaggedFieldRole::Transfer
                        }
                    };
                    field.accesses.insert(
                        span(access)?,
                        TaggedFieldAccess {
                            member: span(access.as_property_access_expression().name())?,
                            receiver: span(receiver)?,
                            binding,
                            role,
                        },
                    );
                    Some(())
                })();
                if receipt.is_none() {
                    self.blocked.insert(key);
                }
            }
            self.proofs.insert(
                key,
                TaggedBindingProjection {
                    field: Some(field),
                    array: None,
                    result: None,
                    inputs: Vec::new(),
                    argument_position: None,
                    signature,
                    annotated: node.type_node().is_some(),
                    array_element_annotation: None,
                },
            );
        }
    }

    fn register_arrays(
        &mut self,
        checker: &mut Checker,
        source: &str,
        facts: &FunctionTagFacts,
        arrays: &[super::super::callable_arrays::Candidate],
        inputs: &mut Vec<(InstancePosition, P<Node>, P<Node>)>,
    ) {
        for component in arrays {
            let mut signatures = component.origins.iter().map(|&origin| {
                let (_, span) =
                    crate::check::value_methods::function_span(checker, source, origin)?;
                facts.functions.get(&span).map(|&(signature, _)| signature)
            });
            let Some(Some(signature)) = signatures.next() else {
                continue;
            };
            if signatures.any(|other| other != Some(signature)) {
                continue;
            }
            let key = InstancePosition::authored(component.proof.bindings[0].declaration.start);
            self.results
                .extend(component.reads.iter().copied().map(|node| (node, key)));
            self.callbacks
                .extend(component.callbacks.iter().copied().map(|node| (node, key)));
            inputs.extend(
                component
                    .inputs
                    .iter()
                    .copied()
                    .map(|node| (key, node, node)),
            );
            self.proofs.insert(
                key,
                TaggedBindingProjection {
                    field: None,
                    array: Some(component.proof.clone()),
                    result: None,
                    inputs: Vec::new(),
                    argument_position: None,
                    signature,
                    annotated: false,
                    array_element_annotation: None,
                },
            );
        }
    }

    /// A direct array element or its inferred first scalar holder can retain
    /// a written nullish presence comparison. No other scalar use is admitted.
    fn array_element(&self, key: InstancePosition) -> bool {
        let proof = &self.proofs[&key];
        proof.array.is_some()
            || (!proof.annotated || proof.array_element_annotation.is_some())
                && proof
                    .inputs
                    .iter()
                    .flat_map(|input| &input.values)
                    .any(|value| {
                        value.value.dependency().is_some_and(|other| {
                            self.proofs
                                .get(&other)
                                .is_some_and(|proof| proof.array.is_some())
                        })
                    })
    }

    // Observe the checked operand before removing blocked proofs. A
    // signature declaration does not identify the storage being invoked.
    fn observe_result_calls(
        &mut self,
        checker: &mut Checker,
        calls: &CallTargets<'_>,
        facts: &mut FunctionTagFacts,
    ) {
        if self.result_inputs.is_empty() {
            return;
        }
        let roots = std::mem::take(&mut self.result_inputs);
        let component = self.connected_to(roots);
        for &(signature, _, callee) in &calls.calls {
            let operand = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
            if let Some(key) = self.value_binding(checker, operand)
                && component.contains(&key)
            {
                if self.proofs[&key].signature != signature {
                    self.blocked.insert(key);
                }
                facts.observed_result_bindings.insert(key);
            }
        }
    }

    /// A queried binding and the declarations typed by the query hold one
    /// representation, so either all of them take the tag or none does.
    fn link_queries(&mut self) {
        let mut edges = Vec::new();
        for (declaration, proofs) in &self.queries {
            let (Some(&key), Some(proofs)) = (self.bindings.get(declaration), proofs) else {
                continue;
            };
            for proof in proofs {
                let typed: Option<Vec<_>> = proof
                    .bindings
                    .iter()
                    .map(|typed| self.bindings.get(typed).copied())
                    .collect();
                if let Some(typed) = typed.filter(|typed| {
                    typed
                        .iter()
                        .all(|other| self.proofs[other].signature == self.proofs[&key].signature)
                }) {
                    edges.push((key, proof.site, typed));
                }
            }
        }
        for (key, operand, typed) in edges {
            self.reads.insert(operand);
            for other in typed {
                self.connect_binding(key, other, operand);
            }
        }
    }

    fn close(&mut self) -> HashMap<InstancePosition, TaggedBindingProjection> {
        // Establish every initializer/entry from an actual registered
        // replacement before considering later stores. A store can change a
        // binding's value, not establish its representation. All store edges
        // still participate in the final blocked-component propagation.
        let mut waiting = HashMap::default();
        let mut readers: HashMap<_, Vec<_>> = HashMap::default();
        let mut ready = Vec::new();
        for (&key, proof) in &self.proofs {
            let mut count = 0usize;
            let mut entered = false;
            for input in &proof.inputs {
                if input.origin == TaggedInputOrigin::Assignment {
                    continue;
                }
                entered = true;
                for value in &input.values {
                    if let Some(other) = value.value.dependency() {
                        readers.entry(other).or_default().push(key);
                        count += 1;
                    }
                }
            }
            if count == 0 && entered {
                ready.push(key);
            }
            waiting.insert(key, count);
        }
        while let Some(key) = ready.pop() {
            waiting.remove(&key);
            for &other in readers.get(&key).into_iter().flatten() {
                if let Some(left) = waiting.get_mut(&other) {
                    *left -= 1;
                    if *left == 0 {
                        ready.push(other);
                    }
                }
            }
        }
        self.blocked.extend(waiting.into_keys());
        let blocked = std::mem::take(&mut self.blocked);
        self.blocked = self.connected_to(blocked);
        self.blocked
            .iter()
            .filter_map(|key| self.proofs.remove(key).map(|proof| (*key, proof)))
            .collect()
    }

    fn connected_to(&self, mut reached: HashSet<InstancePosition>) -> HashSet<InstancePosition> {
        let mut pending: Vec<_> = reached.iter().copied().collect();
        while let Some(key) = pending.pop() {
            for &other in self.edges.get(&key).into_iter().flatten() {
                if reached.insert(other) {
                    pending.push(other);
                }
            }
        }
        reached
    }
}

/// The queries of each queried local, proved by the census that callable
/// storage uses. A record and its names are matched where its allocation is.
fn closed_queries(
    checker: &mut Checker,
    source: &str,
    local_uses: &crate::check::source::LocalBindingUses<'_>,
) -> HashMap<P<Node>, Option<Vec<storage_queries::Proof>>> {
    let span = |node| crate::check::mixed_reads::span(node, source);
    let type_aliases = local_uses.type_aliases(checker);
    let mut closed = HashMap::default();
    for (&declaration, uses) in local_uses.by_declaration(checker) {
        let operands: Vec<_> = uses
            .iter()
            .copied()
            .filter(|&node| crate::check::lexical_type_homes::enclosing_query(node).is_some())
            .collect();
        if operands.is_empty() {
            continue;
        }
        let proofs = (|| {
            let home = crate::check::value_flow::enclosing_function(declaration)?;
            let queried = storage_queries::Queried {
                source,
                type_aliases,
                declaration,
                name: span(declaration.name()?)?,
                home,
            };
            operands
                .into_iter()
                .map(|operand| {
                    storage_queries::prove(checker, &queried, operand, |typed| {
                        (typed.kind() == Kind::VariableDeclaration
                            && crate::check::value_flow::enclosing_function(typed) == Some(home))
                        .then(|| span(typed.type_node()?))?
                    })
                    // An argument reaches its consumer through a type that
                    // this component does not follow.
                    .filter(|proof| proof.footprint.argument_uses.is_empty())
                })
                .collect()
        })();
        closed.insert(declaration, proofs);
    }
    closed
}

fn registered_local_value(
    checker: &mut Checker,
    source: &str,
    facts: &FunctionTagFacts,
    node: P<Node>,
) -> bool {
    node.kind() == Kind::FunctionDeclaration
        && crate::check::value_methods::function_span(checker, source, node).is_some_and(
            |(_, span)| {
                facts.functions.contains_key(&span)
                    && facts
                        .local_values
                        .contains_key(&InstanceSpan::authored(span.start, span.end))
            },
        )
}

/// A source signature declaration can be distinct from every implementation
/// (contextual arrows, named aliases). Prove actual callee bindings instead of
/// concluding that its old function type survives the tag conversion.
pub struct CallTargets<'a> {
    pub local_uses: &'a crate::check::source::LocalBindingUses<'a>,
    pub declarations: &'a HashSet<(usize, P<Node>)>,
    pub calls: Vec<(usize, P<Node>, P<Node>)>,
}

pub fn register(
    checker: &mut Checker,
    input: &SourceInventory,
    tags: &super::super::super::function_tags::Tags,
    indices: &HashMap<usize, usize>,
    arrays: &[super::super::callable_arrays::Candidate],
    calls: CallTargets<'_>,
    facts: &mut FunctionTagFacts,
) -> HashMap<P<Node>, P<Node>> {
    let source = input.text;
    let (_, source_order) = input.judged();
    let mut graph = Component {
        queries: closed_queries(checker, source, calls.local_uses),
        ..Component::default()
    };
    let mut names = whole::Names::default();
    let mut inputs = Vec::new();
    graph.register_arrays(checker, source, facts, arrays, &mut inputs);
    let returns = BindingContext {
        input,
        tags,
        indices,
    };
    // The ordinary result census includes written (not runtime-pruned) nodes.
    // The same established all-call identity also owns selected producer origins.
    let mut result_names = whole::Names::default();
    for &declaration in source_order {
        if !super::super::closed_results::is_result(declaration) {
            continue;
        }
        let Some(result) = returns.ordinary_result(
            checker,
            &mut result_names,
            declaration,
            &mut graph.factories,
        ) else {
            continue;
        };
        graph
            .results
            .extend(result.calls.into_iter().map(|call| (call, result.key)));
        inputs.extend(
            result
                .values
                .into_iter()
                .map(|value| (result.key, declaration, value)),
        );
        graph.proofs.insert(result.key, result.proof);
    }
    graph.held = crate::check::value_flow::HeldObjects::with_result_names(result_names);
    graph.bind_record_methods(checker, input, &calls);
    for &node in source_order {
        let parameter = node.kind() == Kind::Parameter;
        let local_function = registered_local_value(checker, source, facts, node);
        if !(parameter
            || local_function
            || node.kind() == Kind::VariableDeclaration
                && (tsrs_ast::is_var_const(node) || tsrs_ast::is_var_let(node)))
        {
            continue;
        }
        let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
            continue;
        };
        let Some(symbol) = checker
            .symbol_at(name)
            .filter(|symbol| symbol.value_declaration() == Some(node))
        else {
            continue;
        };
        let ty = crate::check::element_types::symbol_type(checker, symbol);
        let Some((index, absent)) = tags.of(ty) else {
            if !parameter
                && !local_function
                && let Some((key, proof)) =
                    graph.optional_record_tags(checker, input, tags, indices, node, ty)
            {
                facts.optional_record_tags.insert(key, proof);
            }
            continue;
        };
        if absent
            && (parameter
                || !tsrs_ast::is_var_const(node)
                || !node.initializer().is_some_and(|init| {
                    graph
                        .results
                        .get(&init)
                        .is_some_and(|key| graph.proofs[key].array.is_some())
                }))
        {
            continue;
        }
        if graph.callbacks.contains_key(&node) {
            continue;
        }
        let array_element_annotation = if absent && let Some(annotation) = node.type_node() {
            let Some(annotation) = crate::check::mixed_reads::span(annotation, source) else {
                continue;
            };
            let null = crate::check::nullability::may_be_null(ty);
            let undefined = crate::check::nullability::states_undefined(ty);
            if !null && !undefined {
                continue;
            }
            Some(crate::check::type_projection::CallableElementAnnotation {
                annotation,
                null,
                undefined,
            })
        } else {
            None
        };
        let Some(&signature) = indices.get(&index) else {
            continue;
        };
        let Some(pos) = name.global_pos() else {
            continue;
        };
        let key = InstancePosition::authored(tsrs_scanner::skip_trivia(source, pos));
        let (argument_position, incoming) = if parameter {
            let Some((position, arguments)) =
                whole::closed_callable_arguments(checker, source_order, &mut names, node)
            else {
                continue;
            };
            (Some(position), arguments)
        } else if local_function {
            // The registered local declaration is retained as an immutable
            // binding initialized with this same function span. It is a root
            // of the ordinary tag component, not a source of an opaque
            // callable representation.
            (None, vec![node])
        } else {
            let Some(init) = node.initializer() else {
                continue;
            };
            if crate::check::module_evaluation::module_owned_declaration(node)
                && (!tsrs_ast::is_var_const(node)
                    || !whole::private_binding(checker, source_order, &mut names, symbol))
            {
                continue;
            }
            (None, vec![init])
        };
        inputs.extend(incoming.into_iter().map(|input| (key, node, input)));
        graph.bindings.insert(node, key);
        graph.proofs.insert(
            key,
            TaggedBindingProjection {
                field: None,
                array: None,
                result: None,
                inputs: Vec::new(),
                argument_position,
                signature,
                annotated: !local_function && node.type_node().is_some(),
                array_element_annotation,
            },
        );
    }
    let mut uses = Vec::new();
    graph.register_fields(
        checker,
        &returns,
        calls.local_uses,
        facts,
        &mut inputs,
        &mut uses,
    );
    for &node in input.source_set() {
        if node.kind() != Kind::Identifier {
            continue;
        }
        let Some(declaration) =
            read_symbol(checker, node).and_then(|symbol| symbol.value_declaration())
        else {
            continue;
        };
        let Some(&key) = graph
            .bindings
            .get(&declaration)
            .or_else(|| graph.callbacks.get(&declaration))
        else {
            continue;
        };
        if declaration.name() == Some(node) {
            continue;
        }
        let outer = wrappers::outer(node, wrappers::PARENTHESES);
        if let Some(write) = write_of(node) {
            if (tsrs_ast::is_var_let(declaration) || declaration.kind() == Kind::Parameter)
                && write.is_direct()
                && !write.reads
                && let Some(value) = write.value
                && matches!(sink(value), Sink::Assigned { target, .. } if target == outer)
                && write
                    .node
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
            {
                inputs.push((key, declaration, value));
            } else {
                graph.blocked.insert(key);
            }
        } else {
            uses.push((key, node, outer));
        }
    }
    for (key, declaration, value) in inputs {
        if graph
            .input(checker, input, facts, key, declaration, value)
            .is_none()
        {
            graph.blocked.insert(key);
        }
    }
    let direct_records: HashMap<_, _> = calls
        .calls
        .iter()
        .filter_map(|&(signature, _, callee)| {
            let callee = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
            let member = graph.direct_record_call(checker, input, facts, signature, callee)?;
            Some((callee, member))
        })
        .collect();
    let operations: HashSet<_> = tags
        .invocations
        .iter()
        .filter_map(|(&call, &(operand, _))| {
            let (_, span) = crate::check::value_methods::function_span(checker, source, call)?;
            Some((operand, *facts.calls.get(&span)?))
        })
        .collect();
    graph.link_queries();
    for (key, node, outer) in uses {
        if graph.field_reads.contains_key(&node) && !graph.reads.contains(&node) {
            // Direct field dispatches already have an exact call receipt.
            // Remaining reads must feed another checked storage input.
            graph.blocked.insert(key);
            continue;
        }
        if operations.contains(&(node, graph.proofs[&key].signature)) {
            continue;
        }
        if graph.reads.contains(&node) {
            continue;
        }
        if graph.array_element(key)
            && crate::check::value_flow::compared_with(outer)
                .is_some_and(|other| crate::check::held_literal::written_nullish(checker, other))
        {
            continue;
        }
        if let Sink::Callee(call) = sink(outer)
            && let Some((_, span)) =
                crate::check::value_methods::function_span(checker, source, call)
            && facts.calls.get(&span) == Some(&graph.proofs[&key].signature)
        {
            continue;
        }
        // Includes authored type queries, returns and unproved stores.
        graph.blocked.insert(key);
    }
    for (&call, &key) in &graph.results {
        let outer = wrappers::outer(call, wrappers::PARENTHESES);
        if graph.reads.contains(&call)
            || graph.proofs[&key].array.is_some()
                && crate::check::value_flow::compared_with(outer).is_some_and(|other| {
                    crate::check::held_literal::written_nullish(checker, other)
                })
            || operations.contains(&(call, graph.proofs[&key].signature))
            || matches!(sink(outer), Sink::Callee(invocation)
                if crate::check::value_methods::function_span(checker, source, invocation)
                    .is_some_and(|(_, span)| facts.calls.get(&span) == Some(&graph.proofs[&key].signature)))
            || outer
                .parent()
                .is_some_and(|p| p.kind() == Kind::ExpressionStatement)
        {
            continue;
        }
        graph.blocked.insert(key);
    }
    graph.observe_result_calls(checker, &calls, facts);
    let blocked = graph.close();
    let record_roots = publish_call_demands(&graph, checker, input, calls, direct_records, facts);
    publish_callable_inputs(checker, &returns, facts, &graph, blocked);
    publish_bindings(graph, record_roots, facts, source)
}

fn publish_callable_inputs(
    checker: &mut Checker,
    context: &BindingContext,
    facts: &mut FunctionTagFacts,
    graph: &Component,
    mut blocked: HashMap<InstancePosition, TaggedBindingProjection>,
) {
    let roots = publish_callable_arguments(checker, context, facts, graph);
    for key in graph.connected_to(roots) {
        if let Some(proof) = blocked.remove(&key)
            && proof.field.is_none()
            && proof.result.is_none()
            && proof.array.is_none()
            && proof.argument_position.is_none()
        {
            facts.callable_locals.insert(key, proof);
        }
    }
}

/// Interface and implementation formals can be distinct declarations.
/// Preserve each actual argument under its own checked call contract.
fn publish_callable_arguments(
    checker: &mut Checker,
    context: &BindingContext,
    facts: &mut FunctionTagFacts,
    graph: &Component,
) -> HashSet<InstancePosition> {
    let mut roots = HashSet::default();
    if facts
        .signatures
        .iter()
        .all(|group| group.callable_formals.is_empty())
    {
        return roots;
    }
    let source = context.input.text;
    let span = |node| {
        crate::check::mixed_reads::span(node, source)
            .map(|s| InstanceSpan::authored(s.start, s.end))
    };
    for &call in context.input.judged().1 {
        if call.kind() != Kind::CallExpression {
            continue;
        }
        let Some(owner) = checker.get_resolved_signature_exported(call).declaration() else {
            continue;
        };
        let Some(site) = span(call) else { continue };
        for (position, (&parameter, &argument)) in owner
            .parameters()
            .iter()
            .zip(call.as_call_expression().arguments().nodes())
            .enumerate()
        {
            let Some(name) = parameter
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
            else {
                continue;
            };
            let Some(symbol) = checker.symbol_at(name) else {
                continue;
            };
            let ty = crate::check::element_types::symbol_type(checker, symbol);
            let Some((index, false)) = context.tags.of(ty) else {
                continue;
            };
            let Some(&index) = context.indices.get(&index) else {
                continue;
            };
            let group = &facts.signatures[index];
            if group.callable_formals.is_empty()
                || !(owner.kind() == Kind::MethodSignature
                    || span(name).is_some_and(|name| group.callable_formals.contains(&name.start)))
            {
                continue;
            }
            if let Some(value) = span(wrappers::skip_outer_expressions(
                argument,
                wrappers::PARENTHESES,
            )) {
                facts.callable_arguments.insert((site, position), value);
                if let Some(binding) = graph.value_binding(
                    checker,
                    wrappers::skip_outer_expressions(argument, wrappers::PARENTHESES),
                ) {
                    roots.insert(binding);
                }
            }
        }
    }
    roots
}

fn require_binding(graph: &Component, group: &mut TagSignature, key: InstancePosition) {
    let mut pending = vec![key];
    while let Some(key) = pending.pop() {
        if group.required_tag_bindings.insert(key)
            && let Some(edges) = graph.edges.get(&key)
        {
            pending.extend(edges);
        }
    }
}

fn publish_call_demands(
    graph: &Component,
    checker: &mut Checker,
    input: &SourceInventory,
    calls: CallTargets<'_>,
    direct_records: HashMap<P<Node>, TaggedRecordMember>,
    facts: &mut FunctionTagFacts,
) -> HashSet<InstancePosition> {
    let mut record_roots = HashSet::default();
    for (signature, origin, callee) in calls.calls {
        let callee = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
        let direct = direct_records.get(&callee).copied().filter(|member| {
            member
                .binding
                .into_iter()
                .chain(graph.store_bindings(member.holder, signature))
                .all(|binding| {
                    graph
                        .proofs
                        .get(&binding)
                        .is_some_and(|proof| proof.signature == signature)
                })
        });
        let group = &mut facts.signatures[signature];
        if let Some(member) = direct
            && let Some((_, span)) =
                crate::check::value_methods::function_span(checker, input.text, callee)
        {
            record_roots.insert(member.holder);
            facts.direct_record_members.insert(
                InstanceSpan::authored(span.start, span.end),
                (signature, member),
            );
            for binding in member
                .binding
                .into_iter()
                .chain(graph.store_bindings(member.holder, signature))
            {
                require_binding(graph, group, binding);
            }
        }
        if calls.declarations.contains(&(signature, origin)) {
            continue;
        }
        let key = direct
            .and_then(|member| {
                member
                    .binding
                    .or_else(|| graph.store_bindings(member.holder, signature).next())
            })
            .or_else(|| graph.value_binding(checker, callee))
            .filter(|key| {
                graph
                    .proofs
                    .get(key)
                    .is_some_and(|proof| proof.signature == signature)
            });
        let Some(key) = key else {
            group.projectable_tag = false;
            // A formal with an open caller set keeps its callable contract, even if
            // every known implementation has a numeric representation in HIR.
            if callee.kind() == Kind::Identifier
                && let Some(formal) =
                    read_symbol(checker, callee).and_then(|symbol| symbol.value_declaration())
                && formal.kind() == Kind::Parameter
                && let Some(name) = formal.name()
                && name.kind() == Kind::Identifier
                && let Some(pos) = name.global_pos()
            {
                group.callable_formals.insert(InstancePosition::authored(
                    tsrs_scanner::skip_trivia(input.text, pos),
                ));
            }
            continue;
        };
        require_binding(graph, group, key);
    }
    record_roots
}

fn publish_bindings(
    graph: Component,
    mut record_roots: HashSet<InstancePosition>,
    facts: &mut FunctionTagFacts,
    source: &str,
) -> HashMap<P<Node>, P<Node>> {
    record_roots.extend(
        graph
            .proofs
            .values()
            .flat_map(|proof| &proof.inputs)
            .flat_map(|input| &input.values)
            .filter_map(|node| match node.value {
                TaggedValue::RecordMember(member) => Some(member.holder),
                TaggedValue::Leaf(_) | TaggedValue::Selection(_) => None,
            }),
    );
    facts.record_stores = graph
        .record_stores
        .into_iter()
        .filter(|(_, store)| record_roots.contains(&store.before.holder))
        .collect();
    let mut record_origins: HashMap<_, _> = graph
        .record_parameters
        .into_iter()
        .filter(|(_, (holder, _))| record_roots.contains(holder))
        .map(|(parameter, (_, literal))| (parameter, literal))
        .collect();
    facts.tagged_record_aliases = graph
        .record_aliases
        .into_iter()
        .filter(|(_, alias)| record_roots.contains(&alias.receipt.holder))
        .map(|(key, alias)| {
            record_origins.insert(alias.declaration, alias.literal);
            (key, alias.receipt)
        })
        .collect();
    facts.complete_record_roots = graph
        .complete_record_roots
        .into_iter()
        .filter(|holder| record_roots.contains(holder))
        .collect();
    facts.tagged_record_returns = graph
        .record_returns
        .into_iter()
        .filter(|(_, receipt)| record_roots.contains(&receipt.holder))
        .collect();
    facts.record_return_sources = facts
        .tagged_record_returns
        .values()
        .filter(|receipt| receipt.source_allocation.is_none())
        .map(|receipt| receipt.source)
        .collect();
    facts.tagged_bindings = graph.proofs;
    for (declaration, proofs) in graph.queries {
        for proof in proofs.into_iter().flatten() {
            if let Some(query) = facts.storage_query(&record_roots, source, declaration, &proof) {
                let operand = proof.footprint.operand;
                facts
                    .storage_queries
                    .insert(InstanceSpan::authored(operand.start, operand.end), query);
            }
        }
    }
    record_origins
}

impl FunctionTagFacts {
    /// A query of a published binding, whose component already holds what the
    /// query types, or of one published record together with other names of it.
    fn storage_query(
        &self,
        record_roots: &HashSet<InstancePosition>,
        source: &str,
        declaration: P<Node>,
        proof: &storage_queries::Proof,
    ) -> Option<TaggedStorageQuery> {
        let position = |node: P<Node>| {
            let name = crate::check::mixed_reads::span(node.name()?, source)?;
            Some(InstancePosition::authored(name.start))
        };
        let holder = |name: InstancePosition| {
            self.tagged_record_aliases
                .get(&name)
                .map(|alias| alias.holder)
                .or_else(|| record_roots.contains(&name).then_some(name))
        };
        let binding = position(declaration)?;
        let typed = proof
            .bindings
            .iter()
            .map(|&node| {
                let annotation = crate::check::mixed_reads::span(node.type_node()?, source)?;
                Some((
                    position(node)?,
                    InstanceSpan::authored(annotation.start, annotation.end),
                ))
            })
            .collect::<Option<Vec<_>>>()?;
        let record = holder(binding);
        (self.tagged_bindings.contains_key(&binding)
            || record.is_some() && typed.iter().all(|&(name, _)| holder(name) == record))
        .then_some(TaggedStorageQuery {
            binding,
            prints_storage: record.is_some() || declaration.type_node().is_some(),
            typed,
        })
    }
}

/// A result uses the same checked declaration & complete entrance census as a
/// generated closure object. Its actual returned values join the existing tag
/// component instead of treating the declared callable type as a tag.
struct BindingContext<'a> {
    input: &'a SourceInventory<'a>,
    tags: &'a super::super::super::function_tags::Tags,
    indices: &'a HashMap<usize, usize>,
}
struct OrdinaryResult {
    key: InstancePosition,
    proof: TaggedBindingProjection,
    calls: Vec<P<Node>>,
    values: Vec<P<Node>>,
}
impl BindingContext<'_> {
    fn ordinary_result(
        &self,
        checker: &mut Checker,
        names: &mut whole::Names,
        declaration: P<Node>,
        factories: &mut HashSet<P<Node>>,
    ) -> Option<OrdinaryResult> {
        // Result homes and entrances currently use authored source identities.
        // Do not borrow the primary receipt for an independently instantiated copy.
        if crate::site::active_instance_number().is_some()
            || crate::check::source::is_in_generic(declaration)
        {
            return None;
        }
        let signature = checker.get_signature_from_declaration_exported(declaration);
        let ty = checker.get_return_type_of_signature_exported(signature);
        let (index, false) = self.tags.of(ty)? else {
            return None;
        };
        let signature = *self.indices.get(&index)?;
        let name = declaration.name()?.global_pos()?;
        let key = InstancePosition::authored(tsrs_scanner::skip_trivia(self.input.text, name));
        let span = |node| crate::check::mixed_reads::span(node, self.input.text);
        let values = self
            .input
            .return_inventory()
            .sites(checker, declaration)?
            .into_iter()
            .map(|site| site.expression())
            .collect::<Option<Vec<_>>>()?;
        let named = declaration.kind() == Kind::FunctionDeclaration;
        let nodes = &self.input.written_nodes;
        let calls = if named {
            if !declaration.type_parameters().is_empty()
                || checker.symbol_at(declaration.name()?)?.declarations() != [declaration]
            {
                return None;
            }
            // Selection identifies a demand, never permission to project.
            factories.insert(declaration);
            names.direct_result_calls(checker, nodes, declaration)?
        } else {
            super::super::closed_results::method_calls(checker, nodes, names, declaration, |_| {
                true
            })?
        };
        if calls
            .iter()
            .copied()
            .any(crate::check::source::is_in_generic)
        {
            return None;
        }
        let owner = if named {
            TaggedResultOwner::Function {
                calls: calls
                    .iter()
                    .map(|&call| span(call))
                    .collect::<Option<_>>()?,
            }
        } else {
            TaggedResultOwner::Method(super::super::closed_results::receipt(
                self.input.text,
                declaration,
                &calls,
            )?)
        };
        let annotation = match declaration.type_node() {
            Some(node) => Some(span(node)?),
            None => None,
        };
        Some(OrdinaryResult {
            key,
            proof: TaggedBindingProjection {
                field: None,
                array: None,
                result: Some(TaggedResult {
                    owner,
                    home: span(declaration)?,
                    annotation,
                }),
                inputs: Vec::new(),
                argument_position: None,
                signature,
                annotated: annotation.is_some(),
                array_element_annotation: None,
            },
            calls,
            values,
        })
    }
}
