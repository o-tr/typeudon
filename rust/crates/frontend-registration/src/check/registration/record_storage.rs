//! Physical record layout follows the complete proven holder component,
//! not every occurrence of its declared TypeScript type.
use super::*;
use crate::check::shared_writes::flow::{
    Holder, Step,
    library::{CallbackResultHolders, CollectionCall},
    whole,
};
use crate::check::type_projection::CallableRecordProjection;
use crate::check::value_flow::{HeldObjects, RecordComponent, Sink, sink, unwrapped};
use crate::site::{Expr, Ident, MemberName, Site};

#[derive(Default)]
struct Projection {
    expressions: HashMap<Site<Expr>, ValueType>,
    conditions: HashMap<Site<Expr>, ValueType>,
    spills: HashMap<SourceSpan, ValueType>,
    locals: HashMap<Site<Ident>, ValueType>,
    arrays: HashMap<Site<Expr>, ArrayElementKind>,
    receivers: HashMap<Site<MemberName>, (ValueType, ValueType)>,
    results: HashMap<Site<MemberName>, ValueType>,
    fields: HashMap<InstancePosition, ObjectFieldTarget>,
}

fn array(kind: ArrayElementKind, shape: ShapeId) -> Option<ArrayElementKind> {
    match kind {
        ArrayElementKind::Object(_) => Some(ArrayElementKind::Object(shape)),
        ArrayElementKind::NullableObject(_) => Some(ArrayElementKind::NullableObject(shape)),
        ArrayElementKind::UndefinedObject(_) => Some(ArrayElementKind::UndefinedObject(shape)),
        ArrayElementKind::NullableUndefinedObject(_) => {
            Some(ArrayElementKind::NullableUndefinedObject(shape))
        }
        _ => None,
    }
}

fn project(value: ValueType, path: &[Step], shape: ShapeId) -> Option<ValueType> {
    let payload = match (value.payload?, path) {
        (PayloadKind::Object(_), []) => PayloadKind::Object(shape),
        (PayloadKind::Array(kind), [Step::Element]) => PayloadKind::Array(array(kind, shape)?),
        _ => return None,
    };
    Some(ValueType {
        payload: Some(payload),
        ..value
    })
}

fn call_site(source: &str, found: &CollectionCall) -> Option<Site<MemberName>> {
    let member = tsrs_ast::skip_parentheses(found.call.expression()?);
    Site::of_tsrs(source, member.as_property_access_expression().name())
}

// All projected sites must be ordinary locals, direct reads/stores, or a
// checked collection callback boundary. Other carriers need their own complete
// descriptor receipt; an exact allocation does not by itself certify them.
fn sink_supported(registration: &mut Registration, node: P<Node>, path: &[Step]) -> Option<()> {
    match sink(unwrapped(node)) {
        Sink::Unused
        | Sink::Compared
        | Sink::Through(_)
        | Sink::Assigned { .. }
        | Sink::Initializes(_)
        | Sink::ArrayElement(_)
        | Sink::Member(_)
        | Sink::Element(_) => Some(()),
        Sink::Returned(Some(function)) if path.is_empty() => {
            let Sink::Argument(call) = sink(unwrapped(function)) else {
                return None;
            };
            let found = CollectionCall::of(registration.checker, call)?;
            (whole::callback_result(
                registration.checker,
                &registration.input.nodes,
                &mut registration.invocation_names,
                &found,
            ) == Some(CallbackResultHolders::CallbackElements))
            .then_some(())
        }
        _ => None,
    }
}

impl Projection {
    fn of(
        registration: &mut Registration,
        component: &RecordComponent,
        shape: ShapeId,
    ) -> Option<Self> {
        let mut plan = Self::default();
        for (holder, path) in &component.holders {
            match *holder {
                Holder::Binding(symbol) => plan.binding(registration, symbol, path, shape)?,
                Holder::Expression(node) => plan.expression(registration, node, path, shape)?,
            }
        }
        for access in component.accesses() {
            plan.field(registration, access, shape)?;
        }
        Some(plan)
    }

    fn binding(
        &mut self,
        registration: &Registration,
        symbol: P<tsrs_ast::Symbol>,
        path: &[Step],
        shape: ShapeId,
    ) -> Option<()> {
        let declaration = symbol.value_declaration()?;
        if !tsrs_ast::is_variable_declaration(declaration) && declaration.kind() != Kind::Parameter
        {
            return None;
        }
        let site = Site::of_tsrs_ident(registration.input.text, declaration.name()?)?;
        if let Some(&value) = registration.checked.locals.local_types.get(&site) {
            if let Some(value) = project(value, path, shape) {
                self.locals.insert(site, value);
            } else if value != ValueType::UNKNOWN {
                return None;
            }
        }
        Some(())
    }

    fn expression(
        &mut self,
        registration: &mut Registration,
        node: P<Node>,
        path: &[Step],
        shape: ShapeId,
    ) -> Option<()> {
        if !tsrs_ast::is_expression_node(node) {
            return Some(());
        }
        sink_supported(registration, node, path)?;
        self.expression_storage(registration, node, path, shape)
    }

    fn expression_storage(
        &mut self,
        registration: &mut Registration,
        node: P<Node>,
        path: &[Step],
        shape: ShapeId,
    ) -> Option<()> {
        let source = registration.input.text;
        let checked = &*registration.checked;
        let site = Site::of_tsrs_expr(source, node)?;
        let span = SourceSpan {
            start: tsrs_scanner::skip_trivia(source, node.global_pos()?),
            end: node.global_end()?,
        };
        if let Some(&value) = checked.locals.condition_types.get(&site) {
            self.conditions.insert(site, project(value, path, shape)?);
        }
        if let Some(&value) = checked.erased.spilled_operands.get(&span) {
            self.spills.insert(span, project(value, path, shape)?);
        }
        if let Some(&value) = checked.locals.expression_types.get(&site) {
            self.expressions.insert(site, project(value, path, shape)?);
        }
        if let Some(&kind) = checked.arrays.array_types.get(&site) {
            if path != [Step::Element] {
                return None;
            }
            self.arrays.insert(site, array(kind, shape)?);
        }
        if path == [Step::Element] {
            self.array_calls(registration, node, path, shape)?;
        }
        Some(())
    }

    fn array_calls(
        &mut self,
        registration: &mut Registration,
        node: P<Node>,
        path: &[Step],
        shape: ShapeId,
    ) -> Option<()> {
        let source = registration.input.text;
        let checked = &*registration.checked;
        let checker = &mut *registration.checker;
        if let Some(found) = CollectionCall::of(checker, node) {
            let at = call_site(source, &found)?;
            let fact = checked.host_calls.array_callback_calls.get(&at)?;
            if let Some(result) = fact.result {
                self.results.insert(at, project(result, path, shape)?);
            }
        }
        if let Sink::Member(access) = sink(unwrapped(node)) {
            let found = CollectionCall::of_access(checker, access)?;
            let at = call_site(source, &found)?;
            let fact = checked.host_calls.array_callback_calls.get(&at)?;
            self.receivers.insert(
                at,
                (
                    project(fact.array, path, shape)?,
                    project(fact.element, &[], shape)?,
                ),
            );
        }
        Some(())
    }

    fn field(
        &mut self,
        registration: &mut Registration,
        access: P<Node>,
        shape: ShapeId,
    ) -> Option<()> {
        let checked = &*registration.checked;
        let records = &registration.project.records;
        let source = registration.input.text;
        let member = MemberAccess::checked(access, registration.checker)?;
        let at = InstancePosition::authored(tsrs_scanner::skip_trivia(
            source,
            member.name().global_pos()?,
        ));
        let old = checked.object_facts.object_field_references.get(&at)?;
        let name = member.name_text();
        let previous = records.field(old.shape, &name)?;
        let field = records.field(shape, &name)?;
        if previous.identity != old.field
            || previous.ty != field.ty
            || previous.optional != field.optional
            || previous.mutable != field.mutable
        {
            return None;
        }
        self.fields.insert(
            at,
            ObjectFieldTarget {
                shape,
                field: field.identity,
            },
        );
        Some(())
    }

    fn publish(self, checked: &mut CheckedSource, literal: Site<Expr>, shape: ShapeId) {
        checked.object_facts.record_literals.insert(literal, shape);
        checked.locals.expression_types.extend(self.expressions);
        checked.locals.condition_types.extend(self.conditions);
        checked.erased.spilled_operands.extend(self.spills);
        checked.locals.local_types.extend(self.locals);
        checked.arrays.array_types.extend(self.arrays);
        for (site, (array, element)) in self.receivers {
            let fact = checked
                .host_calls
                .array_callback_calls
                .get_mut(&site)
                .expect("proved receiver");
            fact.array = array;
            fact.element = element;
        }
        for (site, result) in self.results {
            checked
                .host_calls
                .array_callback_calls
                .get_mut(&site)
                .expect("proved result")
                .result = Some(result);
        }
        checked
            .object_facts
            .object_field_references
            .extend(self.fields);
    }
}

fn parameter_admits_record_projection(
    registration: &mut Registration,
    parameter: P<Node>,
    returns_input: bool,
) -> bool {
    let mut names = whole::Names::default();
    whole::closed_record_parameter(
        registration.checker,
        &registration.input.nodes,
        &mut names,
        parameter,
        returns_input,
    )
}

fn record_argument(
    registration: &mut Registration,
    argument: P<Node>,
    at: usize,
) -> Option<((InstanceSpan, usize), TaggedRecordAlias)> {
    let source = registration.input.text;
    let Sink::Argument(call) = sink(argument) else {
        return None;
    };
    if whole::position_of(call, argument)? != at {
        return None;
    }
    let read = tsrs_ast::skip_parentheses(argument);
    let declaration = registration
        .checker
        .get_symbol_at_location_exported(read)?
        .value_declaration()?;
    let binding = Site::of_tsrs_ident(source, declaration.name()?)?.position();
    let alias = registration
        .checked
        .function_tags
        .tagged_record_aliases
        .get(&binding);
    if alias.is_some_and(|alias| alias.returned.is_some()) {
        return None;
    }
    let holder = alias.map_or(binding, |alias| alias.holder);
    Some((
        (crate::check::mixed_reads::read_span(call, source)?, at),
        TaggedRecordAlias {
            source: binding,
            holder,
            initializer: crate::check::mixed_reads::read_span(read, source)?,
            returned: None,
        },
    ))
}

use crate::check::type_projection::{PrintableType, RecordEntry};

/// A result may carry the same object or one selected field. Require all
/// reachable returns to agree on the actual parameter binding.
fn returned_storage(
    registration: &mut Registration,
    parameter: P<Node>,
    projection: &PrintableType,
) -> Option<PrintableType> {
    let checker = &mut *registration.checker;
    let symbol = checker.get_symbol_at_location_exported(parameter.name()?)?;
    let mut result = None;
    for site in registration
        .input
        .return_inventory()
        .sites(checker, parameter.parent()?)?
    {
        let value = tsrs_ast::skip_parentheses(site.expression()?);
        let (receiver, ty) = if value.kind() == Kind::Identifier {
            (value, projection.clone())
        } else {
            let (fields, _) = projection.registered_record_members()?;
            let key = if value.kind() == Kind::ElementAccessExpression {
                let key = value.as_element_access_expression().argument_expression();
                let site = Site::of_tsrs_expr(registration.input.text, key)?;
                let UnionKeyFields::Present { targets, .. } = registration
                    .checked
                    .object_facts
                    .union_key_reads
                    .get(&site)?
                else {
                    return None;
                };
                let [(_, target)] = targets.as_slice() else {
                    return None;
                };
                if !projection.compatible_with(ValueType::object(target.shape)) {
                    return None;
                }
                registration
                    .project
                    .records
                    .shapes
                    .get(&target.shape)?
                    .fields
                    .iter()
                    .find(|slot| slot.identity == target.field)?
                    .name
                    .clone()
            } else {
                let Step::Member(key) = crate::check::value_flow::accessed_part(checker, value)?
                else {
                    return None;
                };
                key
            };
            (
                tsrs_ast::skip_parentheses(value.expression()?),
                fields.iter().find(|field| field.name == key)?.ty.clone(),
            )
        };
        if receiver.kind() != Kind::Identifier
            || checker.get_symbol_at_location_exported(receiver)? != symbol
            || result.as_ref().is_some_and(|previous| previous != &ty)
        {
            return None;
        }
        result = Some(ty);
    }
    result
}

fn copied_inputs(
    registration: &Registration,
    function: P<Node>,
    ordinal: usize,
) -> Option<Vec<(P<Node>, P<Node>)>> {
    let source = registration.input.text;
    let owner = crate::check::mixed_reads::span(function.name()?, source)?.start;
    let instance = InstancePosition::of_checker(owner).instance;
    let selected = registration.environment.function_inputs.get(&instance)?;
    let mut calls = Vec::new();
    for &call in &registration.input.registered_nodes {
        if call.kind() != Kind::CallExpression {
            continue;
        }
        let site = Site::of_tsrs_call(source, call)?;
        if site.instance() != 0 || !selected.contains(&SourceOffset(site.start())) {
            continue;
        }
        if registration
            .checked
            .project_calls
            .function_calls
            .get(&site)?
            .target()
            .0
            != owner
        {
            return None;
        }
        let arg = *call.arguments().get(ordinal)?;
        if whole::position_of(call, arg) != Some(ordinal) {
            return None;
        }
        calls.push((call, arg));
    }
    (calls.len() == selected.len()).then_some(calls)
}

pub(super) fn register_parameter_record_projections(registration: &mut Registration) {
    let source = registration.input.text;
    // A closed local callable may not yet have a published root signature.
    // Its already checked retained receiver occurrences and final allocated
    // literal supply a physical candidate, not a printable type by themselves.
    let mut retained_carriers = HashMap::default();
    for pending in &registration.pending_retained_calls {
        if pending.existing_layout
            || registration
                .checked
                .project_calls
                .object_method_calls
                .contains_key(&pending.site)
        {
            continue;
        }
        let Some(receiver) = pending.storage[1] else {
            continue;
        };
        let shape = pending.target.shape;
        if registration
            .checked
            .object_facts
            .record_literals
            .get(&pending.literal)
            != Some(&shape)
        {
            continue;
        }
        let carrier = Some(ValueType::object(shape));
        retained_carriers
            .entry(receiver)
            .and_modify(|old| {
                if *old != carrier {
                    *old = None;
                }
            })
            .or_insert(carrier);
    }
    for &node in &registration.input.registered_nodes {
        if node.kind() != Kind::Parameter
            || tsrs_ast::is_this_parameter(node)
            || node
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
            || node.question_token().is_some()
            || node.as_parameter_declaration().initializer().is_some()
            || node.type_node().is_none()
        {
            continue;
        }
        let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
            continue;
        };
        let Some(function) = node.parent() else {
            continue;
        };
        if function.modifier_flags().contains(ModifierFlags::Export) {
            continue;
        }
        let Some(site) = Site::of_tsrs_ident(source, name) else {
            continue;
        };
        let Some(at) = function
            .parameters()
            .iter()
            .position(|&parameter| parameter == node)
        else {
            continue;
        };
        let origin = registration.pending_record_aliases.get(&node).copied();
        let carrier = super::ordinary_function_signature(registration.checked, source, function)
            .or_else(|| {
                origin?;
                let name = Site::of_tsrs_ident(source, function.name()?)?;
                registration
                    .checked
                    .project_calls
                    .method_signatures
                    .get(&SourceOffset(name.start()))
            })
            .and_then(|signature| signature.parameters.get(at))
            .map(|parameter| parameter.ty)
            .or_else(|| retained_carriers.get(&site).copied().flatten());
        let Some(carrier) = carrier else {
            continue;
        };
        if !matches!(carrier.payload, Some(PayloadKind::Object(_))) {
            continue;
        }
        let selected = copied_inputs(registration, function, at);
        if selected.is_none() && !parameter_admits_record_projection(registration, node, false) {
            continue;
        }
        let arguments = match selected
            .as_ref()
            .map(|calls| calls.iter().map(|(_, arg)| *arg).collect())
            .or_else(|| {
                whole::incoming_record_arguments(
                    registration.checker,
                    &registration.input.nodes,
                    &mut whole::Names::default(),
                    node,
                )
            }) {
            Some(arguments) if !arguments.is_empty() => arguments,
            _ => continue,
        };
        let Some(symbol) = registration.checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let declared_ty = super::super::element_types::symbol_type(registration.checker, symbol);
        let edges = if origin.is_some() {
            let Some(edges) = arguments
                .iter()
                .map(|&arg| record_argument(registration, arg, at))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            edges
        } else {
            Vec::new()
        };
        let context = super::super::type_projection::CallableRecordProjection {
            closure_fields: selected.is_some(),
            records: &registration.project.records,
            arrays: registration.host.core.array_targets,
            udon_int: registration.host.core.udon_int,
            source,
            accessors: &registration.checked.accessors,
            source_shapes: &registration.project.source_shapes,
        };
        let mut projection = None;
        let mut literals = Vec::new();
        for argument in arguments {
            let incoming =
                super::super::type_projection::PrintableType::record_storage_projection_for_argument(
                    registration.checker,
                    origin.unwrap_or(argument),
                    declared_ty,
                    carrier,
                    &context,
                    &registration.input.nodes,
                );
            match (&projection, incoming) {
                (None, Some((found, literal))) => {
                    projection = Some(found);
                    literals.push(literal);
                }
                (Some(existing), Some((found, literal))) if *existing == found => {
                    literals.push(literal);
                }
                _ => {
                    projection = None;
                    break;
                }
            }
        }
        let Some(projection) = projection else {
            continue;
        };
        if let Some(calls) = selected {
            let result = returned_storage(registration, node, &projection);
            if !parameter_admits_record_projection(
                registration,
                node,
                result.as_ref() == Some(&projection),
            ) {
                continue;
            }
            let Some(arguments) = calls
                .iter()
                .zip(&literals)
                .map(|(&(call, arg), &literal)| {
                    let binding = literal
                        .parent()
                        .filter(|p| {
                            p.kind() == Kind::VariableDeclaration && p.type_node().is_some()
                        })
                        .and_then(|p| p.name())
                        .and_then(|name| crate::check::mixed_reads::span(name, source));
                    Some(crate::check::type_projection::RecordInput {
                        call: crate::check::mixed_reads::span(call, source)?,
                        argument: crate::check::mixed_reads::span(arg, source)?,
                        binding,
                    })
                })
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let Some(owner) = function
                .name()
                .and_then(|name| crate::check::mixed_reads::span(name, source))
            else {
                continue;
            };
            registration.checked.locals.record_entries.insert(
                site,
                RecordEntry {
                    owner: InstancePosition::of_checker(owner.start),
                    ordinal: at,
                    arguments,
                    result,
                },
            );
        }
        if projection.carries_record_tags() {
            registration
                .checked
                .function_tags
                .tagged_record_arguments
                .extend(edges);
        }
        if let Some(PayloadKind::Object(shape)) = carrier.payload {
            for literal in literals {
                if let Some(literal) = Site::of_tsrs_expr(source, literal) {
                    super::super::literal_methods::project_registered_storage(
                        registration.checked,
                        literal,
                        shape,
                        &projection,
                    );
                }
            }
        }
        registration
            .checked
            .locals
            .local_types
            .insert(site, carrier);
        registration
            .checked
            .locals
            .printable_record_storage
            .insert(site, projection);
    }
}

fn plain_public_method(method: P<Node>) -> bool {
    method.kind() == Kind::MethodDeclaration
        && !method.modifier_flags().intersects(
            ModifierFlags::Private
                | ModifierFlags::Protected
                | ModifierFlags::Static
                | ModifierFlags::Async
                | ModifierFlags::Abstract
                | ModifierFlags::Ambient,
        )
        && method.decorators().is_empty()
        && method.type_parameters().is_empty()
        && method.question_token().is_none()
        && method.body().is_some()
        && !crate::check::value_flow::is_generator(method)
}

fn callable_record_return(
    checker: &mut Checker,
    method: P<Node>,
    arrays: crate::check::arrays::Targets,
) -> Option<PrintableType> {
    let signature = checker.get_signature_from_declaration_exported(method);
    if signature.declaration() != Some(method) {
        return None;
    }
    let ty = checker.get_return_type_of_signature_exported(signature);
    let projection = PrintableType::checked_with_arrays(checker, ty, arrays)?;
    fn carries_tags(projection: &PrintableType) -> bool {
        match projection {
            PrintableType::Record(fields) => fields
                .iter()
                .any(|field| matches!(field.ty, PrintableType::TaggedFunction(_))),
            PrintableType::Union(parts) => parts.iter().any(carries_tags),
            _ => false,
        }
    }
    carries_tags(&projection).then_some(projection)
}

/// The callable fields of a public method's checked return that an actual
/// plain literal must produce from registered callable producers. A literal
/// field published from a parameter or a foreign method cannot take the
/// public method's numeric-slot annotation.
fn callable_record_fields(projection: &PrintableType, names: &mut Vec<String>) {
    match projection {
        PrintableType::Record(fields) => {
            for field in fields {
                if matches!(field.ty, PrintableType::TaggedFunction(_)) {
                    names.push(field.name.clone());
                }
            }
        }
        PrintableType::RegisteredRecord(record) => {
            callable_record_fields(record.source(), names);
        }
        PrintableType::RegisteredCallableRecord(record) => {
            for field in record.fields() {
                if matches!(field.ty, PrintableType::TaggedFunction(_)) {
                    names.push(field.name.clone());
                }
            }
        }
        PrintableType::Union(parts) => {
            for part in parts {
                callable_record_fields(part, names);
            }
        }
        _ => {}
    }
}

fn public_method_unproven_producer(
    registration: &mut Registration,
    method: P<Node>,
    projection: &PrintableType,
) -> bool {
    let mut fields = Vec::new();
    callable_record_fields(projection, &mut fields);
    fields.sort();
    fields.dedup();
    if fields.is_empty() {
        return false;
    }
    let checker = &mut *registration.checker;
    let Some(sites) = registration.input.return_inventory().sites(checker, method) else {
        return false;
    };
    for site in sites {
        let Some(expression) = site.expression() else {
            continue;
        };
        let value = tsrs_ast::skip_parentheses(expression);
        if value.kind() != Kind::ObjectLiteralExpression
            || crate::check::value_flow::running_code(value) != Some(method)
        {
            continue;
        }
        let Some(properties) = whole::plain_container_properties(checker, value) else {
            continue;
        };
        let actual: HashMap<String, P<Node>> = properties.into_iter().collect();
        for name in &fields {
            let Some(&producer) = actual.get(name) else {
                return true;
            };
            if !whole::receiverless_value(
                checker,
                &registration.input.source_nodes,
                &mut registration.invocation_names,
                producer,
            ) {
                return true;
            }
        }
    }
    false
}

/// Authenticate the complete returned record layout of a public Behaviour
/// method whose actual returns are fresh plain record literals or direct
/// forwarding calls of another authenticated public method. The checked
/// printable storage describes the numeric tag layout the normalized method
/// prints; one missing layout proof or foreign property withholds the receipt
/// rather than widening one selected invocation, and an unproven literal
/// producer refuses.
pub(super) fn register_public_method_record_returns(registration: &mut Registration) {
    if crate::site::active_instance_number().is_some() {
        return;
    }
    let source = registration.input.text;
    let behaviours = registration.host.host.written_behaviours(
        registration.checker,
        &registration.input.source_nodes,
        source,
    );
    if behaviours.is_empty() {
        return;
    }
    let methods: Vec<(P<Node>, P<Node>)> = registration
        .input
        .source_nodes
        .iter()
        .copied()
        .filter(|node| node.kind() == Kind::MethodDeclaration)
        .filter_map(|method| {
            if crate::check::source::is_in_generic(method) {
                return None;
            }
            let class = method
                .parent()
                .filter(|parent| parent.kind() == Kind::ClassDeclaration)?;
            if !class.type_parameters().is_empty() {
                return None;
            }
            let class_name = class.name()?;
            let pos = class_name.global_pos()?;
            behaviours
                .contains_key(&SourceOffset(tsrs_scanner::skip_trivia(source, pos)))
                .then_some((method, class_name))
        })
        .collect();
    for &(method, class_name) in &methods {
        let _ = register_public_method_return(registration, method, class_name, false);
    }
    loop {
        let mut changed = false;
        for &(method, class_name) in &methods {
            if method_name_start(source, method).is_some_and(|key| {
                registration
                    .checked
                    .function_tags
                    .public_record_returns
                    .contains_key(&key)
            }) {
                continue;
            }
            if register_public_method_return(registration, method, class_name, true).is_some() {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (method, _) in methods {
        if !plain_public_method(method)
            || method.type_node().is_none()
            || method_name_start(source, method).is_some_and(|key| {
                registration
                    .checked
                    .function_tags
                    .public_record_returns
                    .contains_key(&key)
            })
        {
            continue;
        }
        let Some(projection) = callable_record_return(
            registration.checker,
            method,
            registration.host.core.array_targets,
        ) else {
            continue;
        };
        if public_method_unproven_producer(registration, method, &projection) {
            registration.metadata_error.get_or_insert_with(|| {
                crate::files::at_node(
                    typeudon_hir::Unsupported::reject(
                        "annotated record function tags require a checked local member-use and storage projection",
                    ),
                    method,
                )
            });
            break;
        }
    }
}

fn method_name_start(source: &str, method: P<Node>) -> Option<u32> {
    let name = method
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    let pos = name.global_pos()?;
    Some(tsrs_scanner::skip_trivia(source, pos))
}

fn register_public_method_return(
    registration: &mut Registration,
    method: P<Node>,
    class_name: P<Node>,
    allow_forwarded: bool,
) -> Option<()> {
    let source = registration.input.text;
    let name = method
        .name()
        .filter(|name| name.kind() == Kind::Identifier)?;
    let site = Site::of_tsrs_ident(source, name)?;
    if registration
        .checked
        .function_tags
        .public_record_returns
        .contains_key(&site.start())
    {
        return None;
    }
    if !plain_public_method(method) {
        return None;
    }
    let annotation = crate::check::mixed_reads::span(method.type_node()?, source)?;
    let annotation = InstanceSpan::authored(annotation.start, annotation.end);
    let declaration = crate::check::mixed_reads::span(method, source)?;
    let declaration = InstanceSpan::authored(declaration.start, declaration.end);
    let owner = crate::check::mixed_reads::span(class_name, source)?;
    let owner = InstanceSpan::authored(owner.start, owner.end);
    let method_site = SourceOffset(site.start());
    let carrier = match registration
        .checked
        .project_calls
        .method_signatures
        .get(&method_site)?
        .return_kind
    {
        ReturnKind::Value(carrier) => carrier,
        ReturnKind::Void | ReturnKind::Async(_) => return None,
    };
    if carrier.nullable() || carrier.undefined {
        return None;
    }
    let Some(crate::hir::PayloadKind::Object(shape)) = carrier.payload else {
        return None;
    };
    let checker = &mut *registration.checker;
    let signature = checker.get_signature_from_declaration_exported(method);
    if signature.declaration() != Some(method) {
        return None;
    }
    let declared_ty = checker.get_return_type_of_signature_exported(signature);
    let sites = registration
        .input
        .return_inventory()
        .sites(checker, method)?;
    if sites.is_empty() {
        return None;
    }
    let nodes = &registration.input.source_nodes;
    let context = CallableRecordProjection {
        closure_fields: false,
        records: &registration.project.records,
        arrays: registration.host.core.array_targets,
        udon_int: registration.host.core.udon_int,
        source,
        accessors: &registration.checked.accessors,
        source_shapes: &registration.project.source_shapes,
    };
    let mut projected: Option<PrintableType> = None;
    let mut returns = Vec::with_capacity(sites.len());
    for site_node in sites {
        let value = tsrs_ast::skip_parentheses(site_node.expression()?);
        let span = crate::check::mixed_reads::span(value, source)?;
        let span = InstanceSpan::authored(span.start, span.end);
        if value.kind() == Kind::ObjectLiteralExpression {
            if crate::check::value_flow::running_code(value) != Some(method) {
                return None;
            }
            let literal_site = Site::of_tsrs_expr(source, value)?;
            if registration
                .checked
                .object_facts
                .record_literals
                .get(&literal_site)
                != Some(&shape)
            {
                return None;
            }
            let projection = PrintableType::registered_callable_record(
                checker,
                declared_ty,
                &context,
                carrier,
                Some(value),
            )?;
            let (fields, methods) = projection.registered_record_members()?;
            if !methods.is_empty() {
                return None;
            }
            let properties = whole::plain_container_properties(checker, value)?;
            if properties.len() != fields.len() {
                return None;
            }
            let mut actual: HashMap<String, P<Node>> = HashMap::default();
            for (name, producer) in properties {
                if actual.insert(name, producer).is_some() {
                    return None;
                }
            }
            if !fields.iter().all(|field| actual.contains_key(&field.name)) {
                return None;
            }
            for field in fields {
                if !matches!(field.ty, PrintableType::TaggedFunction(_)) {
                    continue;
                }
                let producer = *actual.get(&field.name)?;
                if !whole::receiverless_value(
                    checker,
                    nodes,
                    &mut registration.invocation_names,
                    producer,
                ) {
                    return None;
                }
                let (_, origin) =
                    crate::check::value_methods::function_span(checker, source, producer)?;
                let facts = &registration.checked.function_tags;
                let &(actual_signature, _) = facts
                    .functions
                    .get(&origin)
                    .or_else(|| facts.named.get(&origin))?;
                facts.registered_target(actual_signature, origin)?;
            }
            if projected
                .as_ref()
                .is_some_and(|previous| previous != &projection)
            {
                return None;
            }
            projected = Some(projection);
            returns.push(PublicRecordReturnSite {
                span,
                forwarded: None,
            });
            continue;
        }
        if !allow_forwarded || value.kind() != Kind::CallExpression {
            return None;
        }
        let target = crate::check::nominal_behaviours::resolved_public_method_call(checker, value)?;
        let target_key = method_name_start(source, target)?;
        let target_fact = registration
            .checked
            .function_tags
            .public_record_returns
            .get(&target_key)?;
        let target_projection = registration
            .checked
            .locals
            .printable_record_storage
            .get(&target_fact.site)?
            .clone();
        let target_literal = target_fact.returns.iter().find_map(|site| {
            if site.forwarded.is_some() {
                return None;
            }
            nodes.iter().copied().find(|node| {
                node.kind() == Kind::ObjectLiteralExpression
                    && crate::check::mixed_reads::span(*node, source).is_some_and(|span| {
                        InstanceSpan::authored(span.start, span.end) == site.span
                    })
            })
        })?;
        let expected = PrintableType::registered_callable_record(
            checker,
            declared_ty,
            &context,
            carrier,
            Some(target_literal),
        )?;
        if expected != target_projection {
            return None;
        }
        if projected
            .as_ref()
            .is_some_and(|previous| previous != &expected)
        {
            return None;
        }
        projected = Some(expected);
        returns.push(PublicRecordReturnSite {
            span,
            forwarded: Some(target_key),
        });
    }
    let projection = projected?;
    if !projection.compatible_with(carrier) {
        return None;
    }
    returns.sort_by_key(|site| site.span.start);
    registration
        .checked
        .locals
        .printable_record_storage
        .insert(site, projection);
    registration
        .checked
        .function_tags
        .public_record_returns
        .insert(
            site.start(),
            PublicRecordReturn {
                site,
                declaration,
                owner,
                annotation,
                returns,
            },
        );
    Some(())
}

/// Keep a public method return projection only when every internal invocation
/// is consumed where the shared record-authority facts already account for
/// it: a selected fresh call, a closed returned record receipt, a forwarded
/// return, or a direct own-member tag call on this layout. Any other consumer
/// withdraws the projection and its forwarding dependants.
pub(super) fn authenticate_public_method_record_returns(registration: &mut Registration) {
    let source = registration.input.text;
    if registration
        .checked
        .function_tags
        .public_record_returns
        .is_empty()
    {
        return;
    }
    let mut methods: HashMap<u32, P<Node>> = HashMap::default();
    for &node in &registration.input.source_nodes {
        if node.kind() == Kind::MethodDeclaration
            && let Some(key) = method_name_start(source, node)
        {
            methods.entry(key).or_insert(node);
        }
    }
    let mut allowed: HashSet<InstanceSpan> = registration
        .checked
        .function_tags
        .fresh_record_calls
        .values()
        .map(|proof| proof.factory)
        .collect();
    allowed.extend(
        registration
            .checked
            .function_tags
            .tagged_record_returns
            .values()
            .flat_map(|receipt| receipt.calls.iter().copied()),
    );
    allowed.extend(
        registration
            .checked
            .function_tags
            .public_record_returns
            .values()
            .flat_map(|fact| {
                fact.returns
                    .iter()
                    .filter(|site| site.forwarded.is_some())
                    .map(|site| site.span)
            }),
    );
    let keys: Vec<u32> = registration
        .checked
        .function_tags
        .public_record_returns
        .keys()
        .copied()
        .collect();
    for key in keys {
        let Some(fact) = registration
            .checked
            .function_tags
            .public_record_returns
            .get(&key)
            .cloned()
        else {
            continue;
        };
        let Some(&method) = methods.get(&key) else {
            continue;
        };
        let projection = registration
            .checked
            .locals
            .printable_record_storage
            .get(&fact.site)
            .cloned();
        let calls: Vec<P<Node>> = registration
            .input
            .source_nodes
            .iter()
            .copied()
            .filter(|&node| node.kind() == Kind::CallExpression)
            .filter(|&node| {
                registration
                    .checker
                    .get_resolved_signature_exported(node)
                    .declaration()
                    == Some(method)
            })
            .collect();
        let authenticated = calls.into_iter().all(|call| {
            let Some(span) = crate::check::mixed_reads::span(call, source)
                .map(|span| InstanceSpan::authored(span.start, span.end))
            else {
                return false;
            };
            if allowed.contains(&span) {
                return true;
            }
            let Some(projection) = projection.as_ref() else {
                return false;
            };
            selected_field_expression(call, projection, registration.checked, source)
                || local_selected_result(
                    call,
                    &mut *registration.checker,
                    registration.checked,
                    &registration.input.source_nodes,
                    projection,
                    source,
                )
        });
        if authenticated {
            continue;
        }
        let mut removed = vec![key];
        let mut index = 0;
        while index < removed.len() {
            let target = removed[index];
            index += 1;
            let dependants: Vec<u32> = registration
                .checked
                .function_tags
                .public_record_returns
                .iter()
                .filter(|(candidate, fact)| {
                    !removed.contains(candidate)
                        && fact
                            .returns
                            .iter()
                            .any(|site| site.forwarded == Some(target))
                })
                .map(|(candidate, _)| *candidate)
                .collect();
            removed.extend(dependants);
        }
        for key in removed {
            if let Some(fact) = registration
                .checked
                .function_tags
                .public_record_returns
                .remove(&key)
            {
                registration
                    .checked
                    .locals
                    .printable_record_storage
                    .remove(&fact.site);
            }
        }
    }
}

fn selected_field_expression(
    value: P<Node>,
    projection: &PrintableType,
    checked: &CheckedSource,
    source: &str,
) -> bool {
    let Some((fields, _)) = projection.registered_record_members() else {
        return false;
    };
    let mut current = value;
    while let crate::check::value_flow::Sink::Through(parent) =
        crate::check::value_flow::sink(current)
    {
        current = parent;
    }
    let crate::check::value_flow::Sink::Member(access) = crate::check::value_flow::sink(current)
    else {
        return false;
    };
    let access = tsrs_ast::skip_parentheses(access);
    if access.kind() != Kind::PropertyAccessExpression {
        return false;
    }
    let member = access.as_property_access_expression();
    if member.question_dot_token().is_some() {
        return false;
    }
    let name = member.name().text();
    let Some(field) = fields.iter().find(|field| field.name == name) else {
        return false;
    };
    if !matches!(field.ty, PrintableType::TaggedFunction(_)) {
        return crate::check::value_flow::write_of(access).is_none();
    }
    let crate::check::value_flow::Sink::Callee(outer) = crate::check::value_flow::sink(access)
    else {
        return false;
    };
    outer.kind() == Kind::CallExpression
        && outer.as_call_expression().expression() == access
        && crate::check::mixed_reads::span(outer, source)
            .is_some_and(|span| checked.function_tags.calls.contains_key(&span))
}

fn local_selected_result(
    call: P<Node>,
    checker: &mut Checker,
    checked: &CheckedSource,
    nodes: &[P<Node>],
    projection: &PrintableType,
    source: &str,
) -> bool {
    let crate::check::value_flow::Sink::Initializes(declaration) =
        crate::check::value_flow::sink(call)
    else {
        return false;
    };
    if declaration.kind() != Kind::VariableDeclaration || !tsrs_ast::is_var_const(declaration) {
        return false;
    }
    let Some(name) = declaration.name() else {
        return false;
    };
    if name.kind() != Kind::Identifier {
        return false;
    }
    let Some(symbol) = checker.symbol_at(name) else {
        return false;
    };
    let mut used = false;
    for &node in nodes {
        if node.kind() != Kind::Identifier
            || (node != name && checker.symbol_at(node) != Some(symbol))
        {
            continue;
        }
        if node == name {
            continue;
        }
        if crate::check::value_flow::write_of(node).is_some()
            || !selected_field_expression(node, projection, checked, source)
        {
            return false;
        }
        used = true;
    }
    used
}

/// Commit the physical layout only after every completed value, alias and
/// selected call has the same source-owned receiver.
fn retained_completion(
    registration: &mut Registration,
    literal: P<Node>,
    site: Site<Expr>,
) -> Option<()> {
    use crate::check::type_projection::{CallableRecordProjection, PrintableType};
    use crate::check::value_flow::called_by;
    use crate::files::GlobalPosition as _;
    let source = registration.input.text;
    let nodes = &registration.input.nodes;
    let (declarations, allocation) = whole::retained_allocation(
        registration.checker,
        nodes,
        &mut registration.invocation_names,
        literal,
    )?;
    let holders =
        HeldObjects::completion_holders(registration.checker, nodes, literal, &allocation)?;
    // A local annotation can select a different registered physical layout
    // than the standalone literal. Use the actual authored method's carrier.
    let shapes = &registration.checked.accessors.literal_methods;
    let mut selected = declarations.values().copied().filter_map(|declaration| {
        let offset = tsrs_scanner::skip_trivia(source, declaration.name()?.global_pos()?);
        shapes.get(&SourceOffset(offset)).copied()
    });
    let shape = selected.next()?;
    if selected.any(|other| other != shape) {
        return None;
    }
    let carrier = ValueType::object(shape);
    let arrays = registration.host.core.array_targets;
    let ty = crate::check::element_types::type_at(registration.checker, literal);
    let projection = PrintableType::registered_callable_record(
        registration.checker,
        ty,
        &CallableRecordProjection {
            closure_fields: false,
            records: &registration.project.records,
            arrays,
            udon_int: registration.host.core.udon_int,
            source,
            accessors: &registration.checked.accessors,
            source_shapes: &registration.project.source_shapes,
        },
        carrier,
        Some(literal),
    )?;
    let (_, methods) = projection.registered_record_members()?;
    let mut plan = Projection::default();
    let mut results = Vec::new();
    for (holder, view) in holders {
        if !matches!(holder, Holder::Expression(node) if node == literal)
            && !projection.matches_retained_view(&PrintableType::checked_with_arrays(
                registration.checker,
                view,
                arrays,
            )?)
        {
            return None;
        }
        match holder {
            Holder::Binding(symbol) => {
                let decl = symbol.value_declaration()?;
                if !tsrs_ast::is_variable_declaration(decl) {
                    return None;
                }
                plan.binding(registration, symbol, &[], shape)?;
            }
            Holder::Expression(node) => {
                if allocation.completions.contains_key(&node) {
                    let at = InstancePosition::authored(tsrs_scanner::skip_trivia(
                        source,
                        node.global_pos()?,
                    ));
                    let receipt = registration
                        .checked
                        .project_calls
                        .generator_results
                        .get(&at)?;
                    if !projection.matches_retained_view(receipt.source.as_ref()?) {
                        return None;
                    }
                    results.push(at);
                }
                match sink(unwrapped(node)) {
                    Sink::Returned(Some(function))
                        if allocation
                            .completions
                            .values()
                            .any(|&owner| owner == function) => {}
                    _ => sink_supported(registration, node, &[])?,
                }
                plan.expression_storage(registration, node, &[], shape)?;
            }
        }
    }
    for store in &allocation.writes.stored {
        plan.field(registration, store.target?, shape)?;
    }
    let mut calls = Vec::new();
    for &access in &allocation.observations {
        let member = MemberAccess::checked(access, registration.checker)?;
        let name = member.name_text();
        if let Some(method) = methods.iter().find(|method| method.name == name) {
            let selected = declarations.get(&name)?;
            let identity = tsrs_scanner::skip_trivia(source, selected.name()?.global_pos()?);
            if !projection.retains_ordinary_method(shape, SourceOffset(identity))
                || method.authored.0 != identity
                || registration
                    .checked
                    .accessors
                    .literal_methods
                    .get(&method.authored)
                    != Some(&shape)
                || super::in_optional_chain(access)
            {
                return None;
            }
            calls.push((called_by(unwrapped(access))?, member, identity));
        } else {
            plan.field(registration, access, shape)?;
        }
    }
    if results.is_empty() {
        return None;
    }
    for &local in plan.locals.keys() {
        registration
            .checked
            .locals
            .printable_record_storage
            .insert(local, projection.clone());
    }
    for at in results {
        registration.checked.project_calls.generator_results.insert(
            at,
            crate::check::GeneratorResult {
                carrier,
                source: Some(projection.clone()),
            },
        );
    }
    for (call, member, identity) in calls {
        registration.record_literal_target(
            call,
            &member,
            shape,
            (SourceOffset(identity), site, [None, None]),
        );
    }
    plan.publish(registration.checked, site, shape);
    Some(())
}

/// A direct write changes a present slot, never the set of slots. The
/// allocation walk owns the actual target and RHS; the checked own layout
/// owns the physical slot and its scalar kind.
fn closed_index_accesses(
    checker: &mut Checker,
    records: &crate::check::records::Records,
    udon_int: Option<P<Type>>,
    component: &RecordComponent,
    shape: ShapeId,
) -> Option<()> {
    let mut stores = HashSet::default();
    for store in &component.stores {
        let target = store.target?;
        let Step::Member(name) = &store.part else {
            return None;
        };
        let field = records.field(shape, name)?;
        let write = value_flow::write_of(target)?;
        if !field.mutable
            || !component.members.contains(name)
            || !write.is_direct()
            || write.reads
            || write.deletes
            || write.value != Some(store.value)
            || value_flow::accessed_part(checker, target).as_ref() != Some(&store.part)
        {
            return None;
        }
        let value = crate::check::element_types::type_at(checker, store.value);
        let kind = crate::check::types::scalar_kind(value, udon_int).ok()?;
        if field.ty.payload != Some(PayloadKind::Scalar(kind)) {
            return None;
        }
        stores.insert(target);
    }
    component
        .accesses()
        .all(|access| {
            if access.question_dot_token().is_some()
                || value_flow::write_of(access).is_some() && !stores.contains(&access)
            {
                return false;
            }
            if access.kind() == Kind::ElementAccessExpression
                && access
                    .as_element_access_expression()
                    .argument_expression()
                    .kind()
                    != Kind::StringLiteral
            {
                return false;
            }
            matches!(value_flow::accessed_part(checker, access), Some(Step::Member(name))
            if component.members.contains(&name))
        })
        .then_some(())
}

/// An open index is not an enumerable layout. Only the complete actual local
/// allocation component can establish a finite physical record at its uses.
pub(super) fn prepare_closed_indexes(registration: &mut Registration) {
    let records = &registration.project.records;
    let udon_int = registration.host.core.udon_int;
    let checker = &mut *registration.checker;
    for &literal in &registration.input.registered_nodes {
        if literal.kind() != Kind::ObjectLiteralExpression {
            continue;
        }
        let Some(context) = checker.get_contextual_type_exported(literal, ContextFlags::None)
        else {
            continue;
        };
        if checker.get_index_infos_of_type_exported(context).is_empty() {
            continue;
        }
        let Some(component) =
            registration
                .held_records
                .record_component(checker, &registration.input.nodes, literal)
        else {
            continue;
        };
        let Some(shape) = records.closed_index_component_shape(
            checker,
            udon_int,
            literal,
            &component.views,
            &component.members,
        ) else {
            continue;
        };
        let owner = value_flow::running_code(literal);
        if owner.is_none()
            || !component.holders.iter().all(|(holder, path)| {
                path.is_empty()
                    && whole::holder_execution(*holder) == owner
                    && match holder {
                        Holder::Binding(symbol) => {
                            symbol.value_declaration().is_some_and(|declaration| {
                                declaration.kind() == Kind::VariableDeclaration
                                    && tsrs_ast::is_var_const(declaration)
                                    && !registration
                                        .input
                                        .module_declarations
                                        .contains(&declaration)
                            })
                        }
                        Holder::Expression(node) => matches!(
                            sink(unwrapped(*node)),
                            Sink::Through(_)
                                | Sink::Initializes(_)
                                | Sink::Member(_)
                                | Sink::Element(_)
                        ),
                    }
            })
            || closed_index_accesses(checker, records, udon_int, &component, shape).is_none()
        {
            continue;
        }
        registration.closed_index_records.insert(literal, shape);
        for (holder, _) in component.holders {
            match holder {
                Holder::Binding(symbol) => {
                    if let Some(declaration) = symbol.value_declaration() {
                        registration.closed_index_records.insert(declaration, shape);
                    }
                }
                Holder::Expression(node) => {
                    registration.closed_index_records.insert(node, shape);
                }
            }
        }
    }
}

pub(super) fn register(registration: &mut Registration) {
    let mut held = HeldObjects::default();
    for &literal in &registration.input.registered_nodes {
        if !tsrs_ast::is_object_literal_expression(literal) {
            continue;
        }
        let Some(site) = Site::of_tsrs_expr(registration.input.text, literal) else {
            continue;
        };
        let Some(&old) = registration.checked.object_facts.record_literals.get(&site) else {
            continue;
        };
        if !registration
            .checked
            .project_calls
            .generator_results
            .is_empty()
            && !registration.checked.accessors.literal_methods.is_empty()
            && retained_completion(registration, literal, site).is_some()
        {
            continue;
        }
        if !registration.project.records.widened.contains(&old) {
            continue;
        }
        let Some(component) =
            held.record_component(registration.checker, &registration.input.nodes, literal)
        else {
            continue;
        };
        let Some(shape) = registration.project.records.component_shape(
            registration.checker,
            registration.host.core.udon_int,
            component.literal,
            &component.views,
            &component.members,
        ) else {
            continue;
        };
        if old == shape {
            continue;
        }
        if let Some(plan) = Projection::of(registration, &component, shape) {
            plan.publish(registration.checked, site, shape);
        }
    }
}
