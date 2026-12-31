//! Exact array storage shared by both callable representations. The original
//! checked allocation, aliases, stores and observations have one whole-object
//! owner; this is only a projection of that proof, not another write analysis.
use super::*;
use crate::check::{
    arrays, element_types, mixed_reads,
    shared_writes::flow::{
        library::{CollectionCall, Method, StoredAs},
        whole,
    },
    source::LocalBindingUses,
    type_projection::{
        CallableArrayBinding, CallableArrayStorage, CallableArrayStore, CallableElementAnnotation,
        CallableElementBinding,
    },
    value_flow::{self, Accessed, HeldObjects, Object, Sink, sink, write_of},
};
pub(crate) use typeudon_frontend_check::check::registration::callable_arrays::Candidate;

pub(super) fn candidates(
    checker: &mut Checker,
    input: &SourceInventory,
    targets: arrays::Targets,
) -> Vec<Candidate> {
    if crate::site::active_instance_number().is_some() {
        return Vec::new();
    }
    let nodes = &input.written_nodes;
    let context = Context {
        source: input.text,
        targets,
        nodes,
        uses: LocalBindingUses::new(nodes),
    };
    let mut held = HeldObjects::default();
    let mut names = whole::Names::default();
    let mut consumed = HashSet::default();
    let mut result = Vec::new();
    for node in input.body_nodes().iter().copied() {
        if node.kind() != Kind::ArrayLiteralExpression
            || consumed.contains(&node)
            || crate::check::source::is_in_generic(node)
        {
            continue;
        }
        let ty = checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .unwrap_or_else(|| element_types::type_at(checker, node));
        let Some(item) = targets
            .reference_readonly(ty)
            .and_then(|_| arrays::array_item_type(checker, ty))
        else {
            continue;
        };
        if checker
            .get_signatures_of_type_exported(item, SignatureKind::Call)
            .is_empty()
        {
            continue;
        }
        let Some(owner) = value_flow::running_code(node) else {
            continue;
        };
        let Some((component, elements)) = held.connected_array_elements(checker, nodes, node, None)
        else {
            continue;
        };
        if !component.within_execution(owner) || elements.is_empty() {
            continue;
        }
        let allocations: Vec<_> = component.allocations().collect();
        let Some(bindings) = component.local_bindings() else {
            continue;
        };
        if bindings.is_empty()
            || allocations
                .iter()
                .any(|allocation| allocation.kind() != Kind::ArrayLiteralExpression)
        {
            continue;
        }
        let Some(candidate) = context.project(checker, &mut names, &component, &bindings, elements)
        else {
            continue;
        };
        consumed.extend(allocations);
        result.push(candidate);
    }
    result
}

struct Context<'a> {
    source: &'a str,
    targets: arrays::Targets,
    nodes: &'a [P<Node>],
    uses: LocalBindingUses<'a>,
}
impl Context<'_> {
    fn binding(
        &self,
        checker: &mut Checker,
        declaration: P<Node>,
        bindings: &[P<Node>],
    ) -> Option<CallableArrayBinding> {
        let name = declaration.name()?;
        let symbol = checker.symbol_at(name)?;
        let ty = element_types::symbol_type(checker, symbol);
        let readonly = self.targets.reference_readonly(ty)?;
        let references = self.uses.by_declaration(checker).get(&declaration)?;
        let span = |node| mixed_reads::span(node, self.source);
        let mut rebinds = Vec::new();
        for &read in references {
            if crate::check::lexical_type_homes::enclosing_query(read).is_some() {
                return None;
            }
            let outer = crate::wrappers::outer(read, crate::wrappers::PARENTHESES);
            if let Some(write) = write_of(read) {
                // The whole connected component already joins every incoming value.
                // Only retain writes with an exact direct lexical assignment receipt.
                if !tsrs_ast::is_var_let(declaration)
                    || !write.is_direct()
                    || write.reads
                    || write.deletes
                    || value_flow::running_code(read) != value_flow::running_code(declaration)
                    || !write
                        .node
                        .parent()
                        .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
                {
                    return None;
                }
                let value = write.value?;
                if !matches!(sink(value), Sink::Assigned { target, .. } if target == outer) {
                    return None;
                }
                rebinds.push((span(read)?, span(value)?));
                continue;
            }
            match sink(outer) {
                Sink::Initializes(alias) if bindings.contains(&alias) => {}
                Sink::Assigned { target, binary }
                    if target.kind() == Kind::Identifier
                        && binary
                            .parent()
                            .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
                        && checker
                            .symbol_at(target)
                            .and_then(|symbol| symbol.value_declaration())
                            .is_some_and(|declaration| bindings.contains(&declaration)) => {}
                Sink::Element(_) | Sink::Member(_) => {}
                _ => return None,
            }
        }
        rebinds.sort_unstable();
        let mut references = references
            .iter()
            .map(|&read| span(read))
            .collect::<Option<Vec<_>>>()?;
        references.sort_unstable();
        Some(CallableArrayBinding {
            declaration: span(name)?,
            annotation: match declaration.type_node() {
                Some(node) => Some(span(node)?),
                None => None,
            },
            initializer: span(declaration.initializer()?)?,
            readonly,
            references,
            rebinds,
        })
    }
    fn store(&self, checker: &mut Checker, value: P<Node>) -> Option<CallableArrayStore> {
        let span = |node| mixed_reads::span(node, self.source);
        let outer = crate::wrappers::outer(value, crate::wrappers::PARENTHESES);
        let (destination, argument) = match sink(outer) {
            Sink::ArrayElement(array) => (array, None),
            Sink::Assigned { target, .. }
                if matches!(
                    value_flow::accessed_names(checker, target),
                    Accessed::Element(_)
                ) =>
            {
                (target, None)
            }
            Sink::Argument(call) => {
                let collection = CollectionCall::of(checker, call)?;
                if collection.slot_of(outer) != Some(StoredAs::Element) {
                    return None;
                }
                let at = call
                    .as_call_expression()
                    .arguments()
                    .nodes()
                    .iter()
                    .position(|&node| node == outer)?;
                (call, Some(at))
            }
            _ => return None,
        };
        Some(CallableArrayStore {
            value: span(value)?,
            destination: span(destination)?,
            argument,
        })
    }
    fn observations(
        &self,
        checker: &mut Checker,
        names: &mut whole::Names,
        component: &value_flow::ArrayComponent,
    ) -> Option<Observations> {
        let mut found = Observations::default();
        for access in component.observations() {
            if access.kind() == Kind::ElementAccessExpression
                && matches!(
                    value_flow::accessed_names(checker, access),
                    Accessed::Element(_)
                )
                && write_of(access).is_none()
            {
                found.reads.push(access);
            } else if let Some(call) = CollectionCall::of_access(checker, access) {
                if call.method.passes_receiver_element() {
                    // Element-returning callbacks need their own actual result receipt.
                    if call.method.answers_an_element() || call.method.answers_own_elements() {
                        return None;
                    }
                    let callback =
                        whole::ordinary_element_callback(checker, self.nodes, names, &call)?;
                    let first = *callback.parameters().first()?;
                    if first.type_node().is_some()
                        || whole::visited_by(checker, self.nodes, names, first) != Some(call.call)
                    {
                        return None;
                    }
                    found.callbacks.push((first, call.call));
                } else if !matches!(
                    call.method,
                    Method::Stores {
                        answers_receiver: false,
                        ..
                    }
                ) {
                    return None;
                }
            }
        }
        Some(found)
    }
    fn project(
        &self,
        checker: &mut Checker,
        names: &mut whole::Names,
        component: &value_flow::ArrayComponent,
        bindings: &[P<Node>],
        elements: Vec<(P<Node>, Object)>,
    ) -> Option<Candidate> {
        let mut projected = bindings
            .iter()
            .map(|&declaration| self.binding(checker, declaration, bindings))
            .collect::<Option<Vec<_>>>()?;
        let mut stores = Vec::new();
        let mut inputs = HashSet::default();
        let mut origins = HashSet::default();
        let span = |node| mixed_reads::span(node, self.source);
        for (value, origin) in elements {
            let Object::Function(origin) = origin else {
                return None;
            };
            origins.insert(origin);
            if inputs.insert(value) {
                stores.push(self.store(checker, value)?);
            }
        }
        let Observations { reads, callbacks } = self.observations(checker, names, component)?;
        let mut allocation_spans = component
            .allocations()
            .map(span)
            .collect::<Option<Vec<_>>>()?;
        let mut origin_spans = origins
            .iter()
            .copied()
            .map(span)
            .collect::<Option<Vec<_>>>()?;
        let mut read_spans = reads
            .iter()
            .copied()
            .map(span)
            .collect::<Option<Vec<_>>>()?;
        let mut callback_spans = callbacks
            .iter()
            .map(|&(node, call)| Some((span(node.name()?)?, span(call)?)))
            .collect::<Option<Vec<_>>>()?;
        allocation_spans.sort_unstable();
        origin_spans.sort_unstable();
        read_spans.sort_unstable();
        callback_spans.sort_unstable();
        projected.sort_unstable_by_key(|b| b.declaration);
        stores.sort_unstable();
        Some(Candidate {
            proof: CallableArrayStorage {
                bindings: projected,
                allocations: allocation_spans,
                stores,
                reads: read_spans,
                callbacks: callback_spans,
                origins: origin_spans,
                element_bindings: Vec::new(),
            },
            inputs: {
                let mut values: Vec<_> = inputs.into_iter().collect();
                values.sort_unstable_by_key(|node| span(*node));
                values
            },
            reads,
            callbacks: callbacks.into_iter().map(|(node, _)| node).collect(),
            origins: origins.into_iter().collect(),
        })
    }
}
#[derive(Default)]
struct Observations {
    reads: Vec<P<Node>>,
    callbacks: Vec<(P<Node>, P<Node>)>,
}

/// A generated closure array may infer the element at a local read or
/// an inline callback entry. Every actual use must retain the checked call
/// or a written absence test; an authored scalar type is a separate receipt.
fn closure_consumers(
    registration: &mut Registration<'_>,
    component: &mut Candidate,
    signature: usize,
) -> bool {
    let checker = &mut *registration.checker;
    let source = registration.input.text;
    let facts = &registration.checked.function_tags;
    let valid = |checker: &mut Checker, node: P<Node>| {
        let outer = crate::wrappers::outer(node, crate::wrappers::PARENTHESES);
        if let Sink::Callee(call) = sink(outer) {
            return mixed_reads::span(call, source).is_some_and(|span| {
                facts
                    .closure_calls
                    .get(&crate::site::InstanceSpan::authored(span.start, span.end))
                    == Some(&signature)
            });
        }
        value_flow::compared_with(outer)
            .is_some_and(|other| crate::check::held_literal::written_nullish(checker, other))
    };
    for &read in &component.reads {
        if valid(checker, read) {
            continue;
        }
        let outer = crate::wrappers::outer(read, crate::wrappers::PARENTHESES);
        let Sink::Initializes(declaration) = sink(outer) else {
            return false;
        };
        if !tsrs_ast::is_var_const(declaration) {
            return false;
        }
        let Some(uses) = registration
            .local_uses
            .by_declaration(checker)
            .get(&declaration)
        else {
            return false;
        };
        if !uses.iter().all(|&read| valid(checker, read)) {
            return false;
        }
        if let Some(annotation) = declaration.type_node() {
            let Some(binding) = (|| {
                let name = declaration.name()?;
                // Use the same declared closure storage carrier resolved by scalar storage.
                let ty = super::closure_storage::binding_storage_type(
                    checker,
                    registration.checked,
                    source,
                    name,
                    &registration.project.function_tags,
                )?;
                let view = facts.closures.get(signature)?.view;
                if ty.payload != Some(crate::hir::PayloadKind::View(view)) || !ty.undefined {
                    return None;
                }
                let span = |node| mixed_reads::span(node, source);
                let mut references = uses.iter().copied().map(span).collect::<Option<Vec<_>>>()?;
                references.sort_unstable();
                Some(CallableElementBinding {
                    declaration: span(name)?,
                    annotation: CallableElementAnnotation {
                        annotation: span(annotation)?,
                        null: ty.null,
                        undefined: ty.undefined,
                    },
                    initializer: span(read)?,
                    references,
                })
            })() else {
                return false;
            };
            component.proof.element_bindings.push(binding);
        }
    }
    component.callbacks.iter().all(|parameter| {
        registration
            .local_uses
            .by_parameter(checker)
            .get(parameter)
            .is_some_and(|uses| uses.iter().all(|&read| valid(checker, read)))
    })
}

/// Stores of scalar reads stay provisional until their entire scalar
/// component proves the same origin and every input of the array.
#[derive(Default)]
pub(super) struct ScalarStores {
    pub inputs: HashMap<P<Node>, usize>,
    pub arrays: Vec<crate::check::type_projection::ClosureArrayStorage>,
}

pub(super) fn register_closures(registration: &mut Registration<'_>) -> ScalarStores {
    let mut pending = ScalarStores::default();
    for mut component in std::mem::take(&mut registration.pending_callable_arrays) {
        let mut signatures = component.proof.origins.iter().map(|origin| {
            registration
                .checked
                .function_tags
                .closure_functions
                .get(&crate::site::InstanceSpan::authored(
                    origin.start,
                    origin.end,
                ))
                .map(|closure| closure.signature)
        });
        let Some(Some(signature)) = signatures.next() else {
            continue;
        };
        if signatures.any(|other| other != Some(signature)) {
            continue;
        }
        if !closure_consumers(registration, &mut component, signature) {
            continue;
        }
        let array = crate::check::type_projection::ClosureArrayStorage {
            signature,
            storage: component.proof,
        };
        if component
            .inputs
            .iter()
            .all(|input| component.origins.contains(input))
        {
            registration
                .checked
                .function_tags
                .closure_array_storage
                .push(array);
        } else if component.origins.len() == 1
            && array
                .storage
                .bindings
                .iter()
                .all(|binding| binding.rebinds.is_empty())
        {
            for input in component.inputs {
                pending.inputs.insert(input, pending.arrays.len());
            }
            pending.arrays.push(array);
        }
    }
    pending
}
