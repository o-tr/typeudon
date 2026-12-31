use super::super::lexical_type_homes::sole_value_declaration;
use super::*;
use crate::check::held_as;
use crate::check::initialized::initialized_before;
use crate::check::records::FieldRole;
use crate::check::shared_writes;
use crate::check::value_flow;
use crate::files::GlobalPosition as _;
use crate::wrappers;
pub(crate) use typeudon_frontend_check::check::registration::expressions::{
    is_record_string_key, source_field,
};

fn ordinary_scalar_receipts(
    checker: &mut Checker,
    checked: &mut CheckedSource,
    source: &str,
    node: P<Node>,
    records: &crate::check::records::Records,
    udon_int: Option<P<Type>>,
) {
    if tsrs_ast::is_expression_node(node)
        && let Some((declaration, initializer)) =
            super::super::held_literal::constant_at(checker, node)
        && let Some(name) = declaration.name()
        && let (Some(reference), Some(binding)) = (
            crate::site::Site::of_tsrs_ident(source, node),
            crate::site::Site::of_tsrs_ident(source, name),
        )
    {
        use super::super::held_literal::{ordinary_held_literal, ordinary_scalar_domain};
        let value = if let Some(literal) = ordinary_held_literal(checker, node, records, udon_int) {
            OrdinaryScalarSource::Held(literal)
        } else if ordinary_scalar_domain(checker, node, records, udon_int)
            && ordinary_scalar_domain(checker, initializer, records, udon_int)
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, initializer)
        {
            OrdinaryScalarSource::ClosedInitializer(site)
        } else {
            return;
        };
        // Keep field policy separate from the shared proof of the read's value.
        // Decorated, inherited serialized and static defaults have their own admission.
        let ordinary_field = value_flow::running_code(node).is_some_and(|owner| {
            owner.kind() == Kind::PropertyDeclaration
                && owner.decorators().is_empty()
                && !owner.modifier_flags().contains(ModifierFlags::Static)
                && owner.name().is_some_and(|name| {
                    name.kind() == Kind::Identifier
                        && super::fields::inherited_serialized_field(checker, owner, name.text())
                            .is_none()
                })
                && owner.initializer().is_some_and(|initializer| {
                    std::iter::successors(Some(node), |node| node.parent())
                        .any(|ancestor| ancestor == initializer)
                })
        });
        checked.literals.ordinary_scalar_reads.insert(
            reference,
            OrdinaryScalarRead {
                declaration: binding,
                value,
                ordinary_field,
            },
        );
    }
}

/// The object and key of a member that the statement stores into are
/// operands too. Use the same actual ancestor walk for both authorities.
pub(in crate::check) fn ordered_target_operands(
    node: P<Node>,
    frontier: Option<&mut HashSet<P<Node>>>,
    mut record: impl FnMut(P<Node>),
) {
    super::super::operand_types::ordered_ancestors(node, frontier, |node| {
        if node.kind() == Kind::BinaryExpression
            && let target = node.as_binary_expression().left()
            && matches!(
                target.kind(),
                Kind::PropertyAccessExpression | Kind::ElementAccessExpression
            )
            && let Some(object) = target.expression()
        {
            record(object);
        }
        true
    });
}

/// Records the field selected by this exact checked occurrence. A primitive declaration
/// cannot name a generator method, even when a held function can have a numeric carrier.
/// Why mint or clear the additional proof here: a field registration that did not resolve
/// must not reuse an earlier occurrence's target, and the record and class paths may both
/// register the same occurrence.
fn register_object_field_reference(
    checker: &mut Checker,
    checked: &mut CheckedSource,
    symbol: P<tsrs_ast::Symbol>,
    at: InstancePosition,
    target: ObjectFieldTarget,
) {
    let fields = &mut checked.object_facts;
    fields.object_field_references.insert(at, target);
    if matches!(symbol.declarations(), [declaration] if declaration.kind() == Kind::PropertyDeclaration)
        && super::super::primitive_aliases::Primitive::of_type(
            super::super::element_types::symbol_type(checker, symbol),
        )
        .is_some()
    {
        fields.primitive_field_references.insert(at, target);
    } else {
        fields.primitive_field_references.remove(&at);
    }
}

/// A local function uses the checked signature, not a run-time function-valued variable.
/// Pending callback argument locals likewise defer the representation; normalization must
/// discharge every pending receipt before a lift is possible.
fn defers_local_function_representation(
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    tags: &crate::check::function_tags::Tags,
) -> bool {
    if node.kind() != Kind::VariableDeclaration {
        return false;
    }
    let root = tags.first_name(node);
    let Some(initializer) = root.initializer() else {
        return false;
    };
    let (Some(from), Some(end)) = (initializer.global_pos(), initializer.global_end()) else {
        return false;
    };
    let start = tsrs_scanner::skip_trivia(source, from);
    let span = crate::site::InstanceSpan::authored(start, end);
    let facts = &mut checked.function_tags;
    if root != node && facts.local_functions.contains_key(&span) {
        facts.required_local_lifts.insert(span);
        return true;
    }
    facts.local_functions.contains_key(&span)
        || !facts.argument_local_functions.is_empty()
            && super::closure_views::ArgumentCaptures::of_arrow(initializer, source)
                .and_then(|owner| facts.argument_local_functions.get(&owner.owner_span))
                .is_some_and(|functions| functions.iter().any(|function| function.span == span))
}

/// The element of a loop over an array, the one walk that can lack an element, and whether a
/// use may log it. An array supplies its actual element kind, which also distinguishes nullable
/// storage from ordinary scalar storage.
fn array_element(
    checker: &mut Checker,
    iterable: P<Node>,
    binding: ValueType,
    generated: &super::super::GeneratedNames,
    classify: impl FnOnce(&mut Checker, P<Type>) -> Option<ValueType>,
) -> Option<(ArrayElementKind, bool)> {
    let source_type = checker.type_at(iterable);
    let array = classify(checker, source_type)?;
    let Some(PayloadKind::Array(element)) = array.payload else {
        return None;
    };
    // The physical element carrier deliberately omits the null/undefined
    // tags. Match the checked logical element, not just that untagged payload.
    let logical = ValueType {
        null: element.null_payload() || element.null_holes(),
        undefined: element.stores_undefined(),
        ..element.value_type()
    };
    let source = crate::wrappers::skip_outer_expressions(iterable, crate::wrappers::PARENTHESES);
    let mixed = source.kind() == Kind::PropertyAccessExpression
        && source.expression().is_some_and(|receiver| {
            checker.type_at(receiver).symbol().is_some_and(|symbol| {
                symbol.declarations().iter().any(|declaration| {
                    declaration.kind() == Kind::ClassDeclaration
                        && declaration.name().is_some_and(|name| {
                            generated.mixed_iterable_carriers.contains(name.text())
                        })
                })
            })
        });
    (array == ValueType::array(element) && logical == binding).then_some((
        element,
        checker.is_array_type_exported(source_type) && !mixed,
    ))
}

/// Records whether the `const` variable of a `for...of` walks an array and what its uses can
/// take, and answers whether the variable itself has to hold a missing element.
fn register_walk(
    checker: &mut Checker,
    (node, site, iterable, ty): (
        P<Node>,
        crate::site::Site<crate::site::Ident>,
        P<Node>,
        ValueType,
    ),
    (uses, host, authority): (
        &source::LocalBindingUses<'_>,
        &host_registry::HostRegistry,
        &super::flow_conditions::FlowAuthority<'_>,
    ),
    source: &str,
    classify: impl FnOnce(&mut Checker, P<Type>) -> Option<ValueType>,
    checked: &mut CheckedSource,
) -> bool {
    if ty.admits_undefined()
        || !matches!(
            ty.payload,
            Some(
                PayloadKind::Object(_)
                    | PayloadKind::Scalar(_)
                    | PayloadKind::Native(NativeKind::External(_))
            )
        )
    {
        return false;
    }
    let walked = array_element(checker, iterable, ty, &checked.generated, classify);
    if walked.is_some() {
        checked.locals.array_walks.insert(site);
    }
    // What a generator walks is known only where its loops are written out, so its consumer
    // records what its uses can take and keeps the yielded type (`Bindings::observed_elements`).
    let looped = &checked.held_iterators.looped;
    let element = walked.or_else(|| match ty.payload {
        Some(PayloadKind::Scalar(kind))
            if !ty.nullable()
                && destructure::iterates_generator(checker, iterable, source, looped) =>
        {
            Some((ArrayElementKind::Scalar(kind), true))
        }
        _ => None,
    });
    let Some(observation) = element.and_then(|element| {
        super::super::tested::observes_iteration_binding(
            checker, uses, node, element, host, authority,
        )
    }) else {
        return false;
    };
    checked.locals.observed_iterations.insert(site, observation);
    walked.is_some()
}

/// Whether `node` is the loop variable declaration of a `for...of` whose iterable is a call of a
/// generator, or the variable that stands for such a call. A pattern variable would need each field
/// typed separately, so only a plain binding defers its type to the copy the expansion makes.
/// The printed consumer local keeps the exact source domain of the checked generator
/// iteration binding, independently of the erased storage carrier.
fn register_checked_local(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    (declared, carrier, literal_owner): (P<Type>, ValueType, Option<P<Node>>),
    (project, arrays, udon_int): (
        &super::super::project_types::ProjectTypes,
        arrays::Targets,
        Option<P<Type>>,
    ),
    (calls, nodes): (&mut crate::check::called_body::CalledBodies, &[P<Node>]),
    checked: &mut CheckedSource,
) {
    let Some(site) = node
        .name()
        .and_then(|name| crate::site::Site::of_tsrs_ident(source, name))
    else {
        return;
    };
    let records = &project.records;
    checked.locals.local_types.insert(site, carrier);
    let exact_local_evaluation = if let Some(initializer) = node.initializer()
        && let (Some(start), Some(end)) = (initializer.global_pos(), initializer.global_end())
        && checked
            .generated
            .local_evaluation_initializers
            .contains(&(tsrs_scanner::skip_trivia(source, start), end))
    {
        checked.locals.local_evaluation_environments.insert(
            site,
            SourceSpan {
                start: tsrs_scanner::skip_trivia(source, start),
                end,
            },
        );
        true
    } else {
        false
    };
    let context = super::super::type_projection::CallableRecordProjection {
        closure_fields: false,
        records,
        arrays,
        udon_int,
        source,
        accessors: &checked.accessors,
        source_shapes: &project.source_shapes,
    };
    if let Some(projection) =
        super::super::type_projection::PrintableType::record_storage_projection(
            checker,
            (node, literal_owner),
            declared,
            carrier,
            &context,
            exact_local_evaluation,
            checked,
        )
        .or_else(|| {
            if literal_owner.is_some() || !matches!(carrier.payload, Some(PayloadKind::Object(_))) {
                return None;
            }
            let literal = calls.retained_literal_alias(checker, nodes, node)?;
            super::super::type_projection::PrintableType::ordinary_retained_alias(
                checker, declared, carrier, &context, literal, checked,
            )
        })
        .or_else(|| {
            // A held local may own its class independently of every record member.
            // Only its declared type can authenticate that root, never its initializer.
            if !matches!(carrier.payload, Some(PayloadKind::Object(_))) {
                return None;
            }
            let owner =
                value_flow::running_code(node).filter(|owner| value_flow::is_generator(*owner))?;
            let generator = InstancePosition::authored(offset_of(owner.name()?, source)?);
            if !checked
                .held_iterators
                .calls
                .values()
                .any(|held| held.generator == generator)
            {
                return None;
            }
            super::super::type_projection::PrintableType::checked_root_class(
                checker,
                source,
                declared,
                carrier,
                &project.source_shapes,
            )
        })
    {
        let opaque = declared.flags() == TypeFlags::Unknown
            && node
                .initializer()
                .and_then(super::super::type_projection::PrintableType::object_literal_initializer)
                .is_some();
        if (projection.carries_record_tags() || opaque)
            && let Some(written) = node.type_node()
            && let (Some(start), Some(end)) = (written.global_pos(), written.global_end())
        {
            let span = SourceSpan {
                start: tsrs_scanner::skip_trivia(source, start),
                end,
            };
            let annotation = if opaque {
                RecordTagAnnotation::Opaque(span)
            } else {
                RecordTagAnnotation::Projected(span)
            };
            checked
                .locals
                .tagged_record_annotations
                .insert(site, annotation);
        }
        checked
            .locals
            .printable_record_storage
            .insert(site, projection);
    }
    if let Some(crate::hir::PayloadKind::Object(shape)) = carrier.payload
        && let Some(initializer) = node.initializer()
        && initializer.kind() == Kind::ObjectLiteralExpression
    {
        initializer.for_each_child(&mut |child| {
            if records::retained_callable_kind(checker, child).is_some()
                && let Some(start) = child.name().and_then(|name| name.global_pos())
            {
                let authored = SourceOffset(tsrs_scanner::skip_trivia(source, start));
                checked.accessors.literal_methods.insert(authored, shape);
            }
            false
        });
    }
    if carrier.is_primitive()
        && generator_loop_binding(checker, node, source, &checked.held_iterators.looped)
        && let Some(projection) =
            crate::check::type_projection::PrintableType::checked(checker, declared)
                .filter(|projection| projection.compatible_with(carrier))
    {
        checked
            .locals
            .generator_iteration_sources
            .insert(site, projection);
    }
}

fn generator_loop_binding(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    looped: &HashSet<InstancePosition>,
) -> bool {
    if node.kind() != Kind::VariableDeclaration
        || node
            .name()
            .is_none_or(|name| name.kind() != Kind::Identifier)
    {
        return false;
    }
    if node
        .name()
        .is_some_and(|name| destructure::stands_for_call(name, source, looped))
    {
        return true;
    }
    let mut current = Some(node);
    while let Some(ancestor) = current {
        if ancestor.kind() == Kind::VariableDeclarationList {
            let Some(loop_node) = ancestor
                .parent()
                .filter(|parent| parent.kind() == Kind::ForOfStatement)
            else {
                return false;
            };
            let loop_node = loop_node.as_for_in_or_of_statement();
            let iterated = loop_node.expression();
            return loop_node.await_modifier().is_none()
                && destructure::iterates_generator(checker, iterated, source, looped);
        }
        if matches!(
            ancestor.kind(),
            Kind::FunctionDeclaration | Kind::Block | Kind::SourceFile
        ) {
            return false;
        }
        current = ancestor.parent();
    }
    false
}

/// Immutable receipt for the actual storage and operation projections of one
/// complete tuple component. Registration is published only after agreement.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct TupleSignatureSlot {
    owner: SourceOffset,
    parameter: Option<usize>,
}

struct PreparedDirectTuple {
    keep_array: bool,
    shape: ShapeId,
    layout: ArrayElementKind,
    literals: Vec<crate::site::Site<crate::site::Expr>>,
    locals: Vec<crate::site::Site<crate::site::Ident>>,
    views: Vec<crate::site::Site<crate::site::Ident>>,
    keys: Vec<(
        InstancePosition,
        Option<crate::site::Site<crate::site::Expr>>,
    )>,
    lengths: Vec<crate::site::Site<crate::site::MemberName>>,
    accesses: Vec<(InstancePosition, ObjectFieldTarget)>,
    signatures: Vec<TupleSignatureSlot>,
}

fn prepare_direct_tuple(
    checked: &CheckedSource,
    records: &records::Records,
    source: &str,
    direct: value_flow::DirectTuple,
    shape: ShapeId,
    length: usize,
    layout: ArrayElementKind,
) -> Option<PreparedDirectTuple> {
    let record = ValueType::object(shape);
    let literals = direct
        .literals
        .into_iter()
        .map(|literal| {
            let elements = literal.as_array_literal_expression().elements().nodes();
            if elements.len() != length
                || elements.iter().any(|item| {
                    tsrs_ast::is_spread_element(*item) || tsrs_ast::is_omitted_expression(*item)
                })
            {
                return None;
            }
            let site = crate::site::Site::of_tsrs_expr(source, literal)?;
            (checked.arrays.array_types.get(&site) == Some(&layout)).then_some(site)
        })
        .collect::<Option<Vec<_>>>()?;
    let locals = direct
        .locals
        .into_iter()
        .map(|name| crate::site::Site::of_tsrs_ident(source, name))
        .collect::<Option<Vec<_>>>()?;
    let offset = |key: P<Node>| {
        Some(SourceOffset(tsrs_scanner::skip_trivia(
            source,
            key.global_pos()?,
        )))
    };
    let signatures = direct
        .signature_views
        .into_iter()
        .map(|declaration| {
            let (method, parameter) = if declaration.kind() == Kind::Parameter {
                let method = declaration.parent()?;
                (
                    method,
                    Some(method.parameters().iter().position(|p| *p == declaration)?),
                )
            } else {
                (declaration, None)
            };
            let owner = offset(method.name()?)?;
            let signature = checked.project_calls.method_signatures.get(&owner)?;
            let value = match parameter {
                Some(index) => signature.parameters.get(index)?.ty,
                None => match signature.return_kind {
                    crate::check::ReturnKind::Value(value) => value,
                    crate::check::ReturnKind::Void | crate::check::ReturnKind::Async(_) => {
                        return None;
                    }
                },
            };
            (direct.keep_array && value == record)
                .then_some(TupleSignatureSlot { owner, parameter })
        })
        .collect::<Option<Vec<_>>>()?;
    if let Some(name) = direct.record_field
        && checked.object_facts.field_types.get(&offset(name)?) != Some(&record)
    {
        return None;
    }
    let mut views = Vec::new();
    for name in direct.record_locals {
        let site = crate::site::Site::of_tsrs_ident(source, name)?;
        if checked.locals.local_types.get(&site) != Some(&record) {
            return None;
        }
        views.push(site);
    }
    let mut keys = Vec::new();
    let mut lengths = Vec::new();
    for key in direct.record_keys {
        let position = InstancePosition::authored(offset(key)?.0);
        if direct.keep_array {
            let field = records.field(shape, key.text())?;
            let index = match field.role {
                FieldRole::TupleLength => {
                    lengths.push(crate::site::Site::of_tsrs(source, key)?);
                    None
                }
                FieldRole::Declared if field.ty == layout.value_type() => {
                    Some(crate::site::Site::of_tsrs_expr(source, key)?)
                }
                _ => return None,
            };
            keys.push((position, index));
        }
        if checked
            .object_facts
            .object_field_references
            .get(&position)?
            .shape
            != shape
        {
            return None;
        }
    }
    let accesses = direct
        .positions
        .into_iter()
        .map(|key| {
            let field = records.field(shape, key.text())?;
            if field.role != FieldRole::Declared || field.ty != layout.value_type() {
                return None;
            }
            let offset = InstancePosition::authored(offset(key)?.0);
            Some((
                offset,
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(PreparedDirectTuple {
        keep_array: direct.keep_array,
        shape,
        layout,
        literals,
        locals,
        views,
        keys,
        lengths,
        accesses,
        signatures,
    })
}

impl PreparedDirectTuple {
    fn apply(self, checked: &mut CheckedSource) {
        if self.keep_array {
            for slot in self.signatures {
                let signature = checked
                    .project_calls
                    .method_signatures
                    .get_mut(&slot.owner)
                    .expect("prepared tuple signature");
                let value = ValueType::array(self.layout);
                match slot.parameter {
                    Some(index) => signature.parameters[index].ty = value,
                    None => signature.return_kind = crate::check::ReturnKind::Value(value),
                }
            }
            // A record key is normalized to a named property. The same key on
            // the selected array must remain an element access through lowering.
            checked.locals.local_types.extend(
                self.views
                    .into_iter()
                    .map(|site| (site, ValueType::array(self.layout))),
            );
            for (key, site) in self.keys {
                checked.object_facts.object_field_references.remove(&key);
                if let Some(site) = site {
                    checked.object_facts.integer_key_accesses.remove(&site);
                }
            }
            checked.arrays.array_lengths.extend(self.lengths);
            return;
        }
        for literal in self.literals {
            checked.arrays.array_types.remove(&literal);
            checked
                .object_facts
                .record_literals
                .insert(literal, self.shape);
        }
        checked.locals.local_types.extend(
            self.locals
                .into_iter()
                .map(|site| (site, ValueType::object(self.shape))),
        );
        checked
            .object_facts
            .object_field_references
            .extend(self.accesses);
    }
}

struct TupleCandidate {
    node: P<Node>,
    symbol: Option<P<tsrs_ast::Symbol>>,
    shape: ShapeId,
    context: P<Type>,
    wrapped: bool,
    length: usize,
}

enum TuplePlan {
    Transfer(crate::site::Site<crate::site::Expr>, TupleConversion),
    Direct(PreparedDirectTuple),
}

struct TupleSelection<'a> {
    input: &'a SourceInventory<'a>,
    nodes: &'a [P<Node>],
    source: &'a str,
    checked: &'a CheckedSource,
    host: &'a HostRegistry,
    project: &'a ProjectTypes,
}

impl TupleSelection<'_> {
    fn layout(
        &self,
        checker: &mut Checker,
        component: &value_flow::ArrayComponent,
        tuple_view: Option<ShapeId>,
    ) -> Option<ArrayElementKind> {
        super::array_storage::checked_component_layout_in_domain(
            checker,
            component,
            self.source,
            self.checked,
            self.host,
            &self.project.source_shapes,
            value_flow::ArrayLayoutDomain {
                records: &self.project.records,
                tuple_view,
            },
        )
    }

    fn demands(
        &self,
        checker: &mut Checker,
        component: &value_flow::ArrayComponent,
        group: &[&TupleCandidate],
        layout: ArrayElementKind,
    ) -> Option<Vec<value_flow::TupleDemand>> {
        if !matches!(layout, ArrayElementKind::Scalar(_)) {
            return None;
        }
        group
            .iter()
            .map(|candidate| {
                let outer = wrappers::outer(candidate.node, wrappers::ANY);
                let destination = component.tuple_destination(outer)?;
                let source = checker.type_at(candidate.node);
                if !component.contains_reference(candidate.node)
                    || candidate.context.target()?.as_tuple_type().min_length() != candidate.length
                    || !crate::type_arguments(checker, candidate.context)
                        .starts_with(crate::type_arguments(checker, source))
                {
                    return None;
                }
                Some(value_flow::TupleDemand {
                    reference: candidate.node,
                    destination,
                    source,
                    target: candidate.context,
                })
            })
            .collect()
    }

    fn plan(
        &self,
        checker: &mut Checker,
        objects: &mut value_flow::HeldObjects,
        candidates: &[TupleCandidate],
    ) -> Option<Vec<TuplePlan>> {
        let by_reference: HashMap<_, _> = candidates
            .iter()
            .enumerate()
            .map(|(index, candidate)| (candidate.node, index))
            .collect();
        let mut selected = HashSet::default();
        let mut selected_allocations = HashSet::default();
        let mut observers = module_evaluation::Observers::new(self.input, self.checked, self.host);
        let mut selected_signatures = HashSet::default();
        let mut plans = Vec::new();
        for candidate in candidates {
            if selected.contains(&candidate.node) {
                continue;
            }
            let field = {
                let outer = wrappers::outer(candidate.node, wrappers::ANY);
                matches!(value_flow::sink(outer), value_flow::Sink::Initializes(destination) if destination.kind() == Kind::PropertyDeclaration)
            };
            let bounded = if field || !candidate.wrapped && candidate.symbol.is_some() {
                objects.connected_arrays(checker, self.nodes, candidate.node, Some(candidate.node))
            } else {
                None
            };
            if !candidate.wrapped
                && let Some(component) = &bounded
                && candidate
                    .symbol
                    .and_then(|symbol| component.transferred(symbol, candidate.node))
                    .is_some()
                && self.layout(checker, component, None).is_some()
            {
                if component
                    .allocations()
                    .any(|site| !selected_allocations.insert(site))
                {
                    return None;
                }
                let site = crate::site::Site::of_tsrs_expr(self.source, candidate.node)?;
                plans.push(TuplePlan::Transfer(
                    site,
                    TupleConversion {
                        shape: candidate.shape,
                        length: candidate.length,
                    },
                ));
                selected.insert(candidate.node);
                continue;
            }
            let complete = objects.connected_arrays(checker, self.nodes, candidate.node, None)?;
            // Closed components must not compete for the same physical allocation.
            // Reject an inconsistent census before publishing any prepared facts.
            if complete
                .allocations()
                .any(|site| !selected_allocations.insert(site))
            {
                return None;
            }
            let mut indices: Vec<_> = complete
                .references()
                .filter_map(|reference| by_reference.get(&reference).copied())
                .collect();
            indices.sort_unstable();
            let group: Vec<_> = indices
                .into_iter()
                .map(|index| &candidates[index])
                .collect();
            if group.is_empty()
                || group.iter().any(|demand| {
                    selected.contains(&demand.node)
                        || demand.shape != candidate.shape
                        || demand.length != candidate.length
                })
            {
                return None;
            }
            let (layout, direct) = if field {
                // A class field initializer retains its separately established
                // module allocation/receiver proof. It cannot authorize a second demand.
                if group.len() != 1 {
                    return None;
                }
                let bounded = bounded?;
                let layout = self.layout(checker, &bounded, None)?;
                let demands = self.demands(checker, &complete, &group, layout)?;
                let demand = demands.first()?;
                let direct = bounded.field_tuple(
                    checker,
                    &complete,
                    demand.reference,
                    demand.destination,
                    demand.target,
                )?;
                (layout, direct)
            } else {
                let layout = self.layout(checker, &complete, Some(candidate.shape))?;
                let demands = self.demands(checker, &complete, &group, layout)?;
                let lifetime = complete.module_lifetime(checker, &mut observers)?;
                (
                    layout,
                    complete.preselected_tuple(checker, &demands, lifetime)?,
                )
            };
            let plan = prepare_direct_tuple(
                self.checked,
                &self.project.records,
                self.source,
                direct,
                candidate.shape,
                candidate.length,
                layout,
            )?;
            if plan
                .signatures
                .iter()
                .any(|slot| !selected_signatures.insert(*slot))
            {
                return None;
            }
            plans.push(TuplePlan::Direct(plan));
            selected.extend(group.iter().map(|candidate| candidate.node));
        }
        Some(plans)
    }
}

impl Registration<'_> {
    pub(super) fn register_optional_receiver(&mut self, node: P<Node>) {
        let maps = &self.host.library.maps;
        let sets = &self.host.library.sets;
        let weak_maps = &self.host.library.weak_maps;
        let library = &self.host.library;
        let records = &self.project.records;
        let views = &self.project.views;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let code = self.code.clone();
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        views.check_node(
            checker,
            node,
            records,
            source,
            &self.listings,
            checked,
            self.metadata_error,
        );
        maps.check_node(checker, node, records, source, checked);
        sets.check_node(checker, node, records, source, checked);
        weak_maps.check_node(checker, node, records, source, checked);
        number_tables::check_node(checker, node, records, source, checked, self.metadata_error);
        destructure::check_node(
            checker,
            node,
            records,
            udon_int,
            array_targets,
            source_shapes,
            self.project,
            &self.input.fields,
            source,
            checked,
        );
        if node.kind() == Kind::CallExpression
            && let Some(span) = mixed_reads::span(node, source)
        {
            checked.written_calls.insert(span);
        }
        mixed_reads::check_node(checker, node, udon_int, source, checked);
        literal_reads::check_node(
            checker,
            node,
            &self.host.native.native_types,
            source,
            strict_reads::Elements {
                strict: &self.strict_presence,
                native: self.project.native_array_targets,
            },
            checked,
            self.metadata_error,
        );
        unity_storage::record_read(checker, node, source, checked);
        class_instanceof::check_node(checker, node, source, checked);
        if node.kind() == Kind::BinaryExpression
            && let binary = node.as_binary_expression()
            && binary.operator_token().kind() == Kind::InstanceOfKeyword
            && let Some(symbol) = self.host.core.regexp_constructor_symbol
            && tsrs_ast::skip_parentheses(binary.right()).kind() == Kind::Identifier
            && checker.symbol_at(tsrs_ast::skip_parentheses(binary.right())) == Some(symbol)
        {
            let left = super::super::element_types::type_at(checker, binary.left());
            let present = checker.get_non_nullable_type(left);
            if records.is_regexp_value(present)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            {
                checked.references.class_instanceof.insert(site, true);
            }
        }
        array_length_clear::check_node(checker, node, array_targets, library, source, checked);
        array_append::check_node(
            checker,
            node,
            array_targets,
            library,
            &code,
            source,
            checked,
        );
        for_in::check_node(
            checker,
            node,
            source,
            (array_targets, udon_int, source_shapes, records),
            (&mut self.listings, &self.input.source_nodes),
            checked,
        );
        in_operator::check_node(
            checker,
            node,
            source,
            checked,
            self.metadata_error,
            (
                records,
                udon_int,
                &mut self.listings,
                &self.input.source_nodes,
            ),
            &self.input.installed_private_fields,
        );
        delete_optional::check_node(
            checker,
            node,
            self.input,
            checked,
            self.project,
            &mut self.listings,
            udon_int,
        );
        // The tag of a union of more than two records that is read from a receiver that is no
        // variable: the normalization reads the receiver into a constant, which needs the types of
        // the receiver and of what the read stands in.
        if node.kind() == Kind::PropertyAccessExpression
            && let Some(receiver) = node.expression()
            && receiver.kind() != Kind::Identifier
            && let Some(site) =
                crate::site::Site::of_tsrs(source, node.as_property_access_expression().name())
            && checked
                .view_facts
                .variant_tag_values
                .get(&site)
                .is_some_and(|read| read.requires_stable_receiver())
        {
            operand_types::record_operands(
                checker,
                node,
                udon_int,
                array_targets,
                source_shapes,
                records,
                source,
                checked,
            );
            // Why the declared type of a field and not the type flow narrows it to: the constant
            // holds what the field holds, which a test earlier in the branch does not make the
            // one arm it narrowed to (a write through another reference may have replaced it).
            let mut declared = receiver;
            declared = wrappers::skip_outer_expressions(declared, wrappers::PARENTHESES);
            let ty = if declared.kind() == Kind::PropertyAccessExpression
                && let Some(symbol) = super::super::called_body::declared_symbol(checker, declared)
            {
                super::super::element_types::symbol_type(checker, symbol)
            } else {
                checker.type_at(receiver)
            };
            if let Ok(ty) = stored_type(
                checker,
                ty,
                Position::Signature,
                udon_int,
                array_targets,
                source_shapes,
                records,
            ) && let (Some(start), Some(end)) = (receiver.global_pos(), receiver.global_end())
            {
                checked.erased.spilled_operands.insert(
                    SourceSpan {
                        start: tsrs_scanner::skip_trivia(source, start),
                        end,
                    },
                    ty,
                );
            }
        }
        if matches!(
            node.kind(),
            Kind::PropertyAccessExpression | Kind::ElementAccessExpression
        ) && node.question_dot_token().is_some()
            && let Some(receiver) = node.expression()
            && let (Some(start), Some(end)) = (node.global_pos(), node.global_end())
        {
            let ty = checker.type_at(receiver);
            // Why the view beside the type: an optional read of a proven parameter holds a
            // typed array, whose written type has no carrier of its own.
            let ty = records
                .array_like_expression(checker, receiver)
                .map_or_else(
                    || {
                        stored_type(
                            checker,
                            ty,
                            Position::Signature,
                            udon_int,
                            array_targets,
                            source_shapes,
                            records,
                        )
                    },
                    Ok,
                );
            if let Ok(ty) = ty {
                checked.erased.optional_receivers.insert(
                    SourceSpan {
                        start: tsrs_scanner::skip_trivia(source, start),
                        end,
                    },
                    ty,
                );
            }
        }
    }
    /// An `await` of a Promise that no job stands for, whose value is read from its cell.
    /// Whether `operand` is a Promise held in a heap cell: its type is the library Promise and it is
    /// not a call or a settled const that stands for a Promise the call gives where it is used.
    pub(super) fn is_stored_cell(&mut self, operand: P<Node>) -> bool {
        let operand_type = self.checker.type_at(operand);
        // A cell that may be absent is still a cell where it is there.
        let present = nullability::beside_undefined(operand_type);
        let records = &self.project.records;
        let promise = Some(ValueType::builtin(crate::hir::BuiltinKind::Promise));
        if present.is_empty()
            || !present
                .into_iter()
                .all(|member| records.builtin_type(self.checker, member) == promise)
        {
            return false;
        }
        let mut inner = operand;
        loop {
            if wrappers::is_outer_expression(inner, wrappers::ANY)
                && let Some(next) = inner.expression()
            {
                inner = next;
            } else if let Some(argument) = self.promise_identity_argument(inner) {
                inner = argument;
            } else {
                break;
            }
        }
        // `Promise.resolve` of a thenable makes a new Promise, which is a cell like any other.
        if self.thenable_resolve(inner).is_some() {
            return true;
        }
        if inner.kind() == Kind::CallExpression {
            let declaration = self
                .checker
                .get_resolved_signature_exported(inner)
                .declaration();
            let callee = inner.as_call_expression().expression();
            // A method of the library's Promise (`then`, `catch`, `finally`, whatever the spelling of
            // the call) gives a Promise that settles later, not a settled cell; a project method of
            // the same name is an ordinary call.
            if declaration.is_some_and(|declaration| {
                declaration
                    .parent()
                    .is_some_and(|owner| self.host.library.promise_declarations.contains(&owner))
            }) {
                return false;
            }
            if declaration.is_some_and(|declaration| {
                declaration.modifier_flags().contains(ModifierFlags::Async)
                    || self.host.library.promise_statics.contains(&declaration)
            }) || self.is_promise_reject(declaration, callee)
                || self.is_promise_resolve(callee)
            {
                return false;
            }
        }
        true
    }

    /// The value type a Promise cell is read as, from the type that the Promise settles with.
    pub(super) fn cell_value_type(&mut self, awaited: P<Type>) -> Option<ValueType> {
        // The Promise of `Promise.all` settles with a tuple of its elements' values, which a cell
        // does not hold: only an await that drops it reads such a cell.
        if arrays::is_tuple(awaited) {
            return None;
        }
        // A Promise of `never` is only ever rejected, so nothing reads its value.
        if nullability::declares_no_value(awaited) {
            return Some(ValueType::UNDEFINED);
        }
        stored_type(
            self.checker,
            awaited,
            Position::Signature,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        )
        .ok()
    }

    /// Retain the strict inferred scalar presence at the checked expression.
    pub(super) fn strict_scalar_presence(
        &self,
        node: P<Node>,
        promise: bool,
        mut value: ValueType,
    ) -> ValueType {
        if !value.null
            && !value.undefined
            && typeudon_hir::flow::ordinary_entry_carrier(value)
            && let Some(PayloadKind::Scalar(scalar)) = value.payload
            && self
                .strict_presence
                .get_or_init(|| shared_writes::flow::Unchecked::of(node))
                .as_ref()
                .is_some_and(|strict| strict.adds_undefined(node, promise, scalar))
        {
            value.undefined = true;
        }
        value
    }

    pub(super) fn settled_cell_type_at(&mut self, node: P<Node>) -> Option<ValueType> {
        let ty = self.checker.type_at(node);
        let value = self.settled_cell_type(ty)?;
        Some(self.strict_scalar_presence(node, true, value))
    }

    /// The value type a cell of this Promise type is read as. A conditional over two Promises has
    /// a union type, which has one only if every member settles with the same value type.
    pub(super) fn settled_cell_type(&mut self, promise: P<Type>) -> Option<ValueType> {
        // A cell that may be absent is read as a cell where it is there.
        let members = nullability::beside_undefined(promise);
        let mut settled = None;
        for member in members {
            if !member.object_flags().intersects(ObjectFlags::Reference) {
                return None;
            }
            let [element] = crate::type_arguments(self.checker, member) else {
                return None;
            };
            let element = *element;
            // Promise<T> can name a thenable T even though the cell holds
            // the value its resolving function received. Await already reads
            // the checker's unwrapped type.
            let settled_element = self.adopted_element(element).unwrap_or(element);
            let value = self.cell_value_type(settled_element)?;
            if settled.replace(value).is_some_and(|other| other != value) {
                return None;
            }
        }
        settled
    }

    /// The array that a stored `Promise.all` settles with, when it is read: a fixed tuple (or an
    /// array annotation) of one plain number, boolean or string type or record, which the
    /// cell holds as the array the combinator built.
    /// A tuple of other element types has no one array representation and stays refused.
    fn collected_cell_type(&mut self, awaited: P<Type>) -> Option<ValueType> {
        // A conditional over two Promises settles with a union, whose members each hold elements.
        let members = if awaited.flags() == TypeFlags::Union {
            awaited.types().to_vec()
        } else {
            vec![awaited]
        };
        if members.iter().any(|member| {
            !member.object_flags().intersects(ObjectFlags::Reference)
                || (arrays::is_tuple(*member) && !arrays::is_fixed_tuple(*member))
        }) {
            return None;
        }
        let value = stored_type(
            self.checker,
            awaited,
            Position::Signature,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        )
        .ok()?;
        let Some(PayloadKind::Array(
            kind @ (ArrayElementKind::Scalar(_)
            | ArrayElementKind::Object(_)
            | ArrayElementKind::Array(_)),
        )) = value.payload
        else {
            return None;
        };
        // The array carrier is the same for `number` and `number | undefined`.
        if value != ValueType::array(kind) {
            return None;
        }
        for member in members {
            let elements = crate::type_arguments(self.checker, member).to_vec();
            if !elements
                .iter()
                .all(|element| self.cell_value_type(*element) == Some(kind.value_type()))
            {
                return None;
            }
        }
        Some(value)
    }

    /// The type checker rejects an `await` operand with a callable `then`, but an `unknown` or
    /// `object` operand says nothing about its runtime value, which may be a thenable the language
    /// adopts; the compiler hands such a value over instead.
    pub(super) fn reject_awaited_unknown(&mut self, node: P<Node>) {
        if node.kind() != Kind::AwaitExpression {
            return;
        }
        let Some(operand) = node.expression() else {
            return;
        };
        let ty = self.checker.type_at(operand);
        let opaque = |ty: P<Type>| {
            ty.flags()
                .intersects(TypeFlags::Unknown | TypeFlags::Any | TypeFlags::NonPrimitive)
        };
        if opaque(ty)
            || (ty.flags().contains(TypeFlags::Union)
                && ty.types().iter().any(|member| opaque(*member)))
        {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "awaiting an unknown or interface-typed value that may be a thenable is not supported yet",
                )
            });
        }
    }

    /// `for await` awaits each element. The lowering only takes the jobs that awaiting a plain
    /// value takes, so an element that may be a thenable, a Promise included, is refused.
    pub(super) fn reject_awaited_element(&mut self, node: P<Node>) {
        if node.kind() != Kind::ForOfStatement {
            return;
        }
        let iteration = node.as_for_in_or_of_statement();
        let list = iteration.initializer();
        if iteration.await_modifier().is_none() || list.kind() != Kind::VariableDeclarationList {
            return;
        }
        let declarations = list.as_variable_declaration_list().declarations();
        let Some(name) = declarations
            .nodes()
            .iter()
            .next()
            .and_then(|first| first.name())
        else {
            return;
        };
        let ty = self.checker.type_at(name);
        let iterable = iteration.expression();
        let iterable_type = self.checker.type_at(iterable);
        // An array or typed array is built before the loop's `try`.
        if let Ok(
            source @ ValueType {
                payload: Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_)),
                ..
            },
        ) = stored_type(
            self.checker,
            iterable_type,
            Position::Signature,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        ) && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, iterable)
        {
            let thenable = match source.payload {
                Some(PayloadKind::Array(ArrayElementKind::Object(shape))) => {
                    self.thenable_array_element(iterable, iterable_type, ty, shape)
                }
                _ => None,
            };
            self.checked.host_calls.for_await_sources.insert(
                site,
                ForAwaitSource {
                    ty: source,
                    thenable,
                },
            );
        }
        if self.may_have_then(ty) {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "for await is supported only over elements that cannot be a thenable: a primitive or an object type with no `then`",
                )
            });
        }
    }

    /// A Promise cell holds what its producer wrote, in the representation of the producer's value
    /// type. A Promise used where a wider one is declared would be read in another representation.
    pub(super) fn reject_widened_promise(&mut self, node: P<Node>) {
        if !tsrs_ast::is_expression_node(node) {
            for held in crate::check::held_as::held_parts(self.checker, &mut self.holders, node) {
                if self.reads_promise_widened(held.value, held.holder, 0) {
                    self.refuse_widened_promise();
                }
            }
            return;
        }
        // Why an awaited assertion of a call is left: the call is awaited itself, without a cell.
        let parent = wrappers::outer(node, wrappers::ANY).parent();
        if node.kind() == Kind::CallExpression
            && parent.is_some_and(|parent| parent.kind() == Kind::AwaitExpression)
        {
            return;
        }
        let mut held = crate::check::held_as::held_parts(self.checker, &mut self.holders, node);
        // Why not every value: the holders of one are found along the expressions around it, so
        // asking each link of a long chain takes more than linear time. A value of no object type
        // is no Promise and holds none, whatever it is held as.
        let ty = self.checker.type_at(node);
        if !objects(ty).is_empty() || !crate::check::held_as::hands_own_value(node) {
            held.extend(crate::check::held_as::held_expression(
                self.checker,
                &mut self.holders,
                node,
            ));
        }
        for held in held {
            if self.reads_promise_widened(held.value, held.holder, 0) {
                self.refuse_widened_promise();
            }
        }
    }

    /// A Promise returned by an async function is read as the function's own Promise.
    pub(super) fn reject_widened_return(&mut self, function: P<Node>, returned: P<Type>) {
        if self.promise_elements(returned).is_empty() {
            return;
        }
        let signature = self
            .checker
            .get_signature_from_declaration_exported(function);
        let declared = self
            .checker
            .get_return_type_of_signature_exported(signature);
        if self.reads_promise_widened(returned, declared, 0) {
            self.refuse_widened_promise();
        }
    }

    /// The same for the value taken out of a `Promise<void>`: an `await` that is read as a value,
    /// and a handler parameter that names one.
    pub(super) fn reject_read_void(&mut self, node: P<Node>) {
        if node.kind() == Kind::AwaitExpression
            && self.checker.type_at(node).flags() == TypeFlags::Void
            && let Some(target) = self
                .checker
                .get_contextual_type_exported(node, ContextFlags::None)
            && self.reads_awaited_value(target)
        {
            self.refuse_widened_promise();
        }
    }

    /// Why the thenable members are left out: the contextual type of an awaited `return` also
    /// names the `PromiseLike` that an async function may return, which no `await` produces.
    fn reads_awaited_value(&mut self, target: P<Type>) -> bool {
        if target.flags().contains(TypeFlags::Union) {
            return target
                .types()
                .iter()
                .any(|member| self.reads_awaited_value(*member));
        }
        !nullability::declares_no_value(target)
            && self
                .checker
                .get_property_of_type_exported(target, "then")
                .is_none()
    }

    fn adopted_element(&mut self, element: P<Type>) -> Option<P<Type>> {
        if !self.thenables.contains(&element) {
            return None;
        }
        self.checker.get_promised_type_of_promise(element)
    }

    pub(super) fn reject_unrepresented_handler_parameter(
        &mut self,
        call: P<Node>,
        receiver: P<Node>,
    ) {
        let receiver = self.checker.type_at(receiver);
        if !self.promise_elements(receiver).iter().any(|element| {
            element.flags() == TypeFlags::Void || self.adopted_element(*element).is_some()
        }) {
            return;
        }
        let Some(&handler) = call.arguments().first() else {
            return;
        };
        let handler = self.checker.type_at(handler);
        for signature in self
            .checker
            .get_signatures_of_type_exported(handler, tsrs_checker::SignatureKind::Call)
            .to_vec()
        {
            let Some(&parameter) = signature.parameters().first() else {
                continue;
            };
            if !nullability::declares_no_value(self.checker.get_type_of_symbol_exported(parameter))
            {
                self.refuse_widened_promise();
            }
        }
    }

    fn refuse_widened_promise(&mut self) {
        self.metadata_error.get_or_insert_with(|| {
            typeudon_hir::Unsupported::reject(
                "a Promise is used where a Promise of a wider value type is declared, and the value would be read in another representation; declare the Promise with the type it is produced with",
            )
        });
    }

    /// `then` takes its result type from where it is used, while the derived cell holds what the
    /// handler returns.
    pub(super) fn reject_widened_then(&mut self, call: P<Node>) {
        let Some(target) = self
            .checker
            .get_contextual_type_exported(call, ContextFlags::None)
        else {
            return;
        };
        let wanted: Vec<ValueType> = self
            .promise_elements(target)
            .into_iter()
            .filter_map(|element| self.cell_value_type(element))
            .collect();
        if wanted.is_empty() {
            return;
        }
        for argument in call.arguments() {
            let callback = self.checker.type_at(*argument);
            for signature in self
                .checker
                .get_signatures_of_type_exported(callback, tsrs_checker::SignatureKind::Call)
                .to_vec()
            {
                let returned = self
                    .checker
                    .get_return_type_of_signature_exported(signature);
                let adopted = self.promise_elements(returned);
                let results = if adopted.is_empty() {
                    vec![returned]
                } else {
                    adopted
                };
                for result in results {
                    if !result.flags().intersects(TypeFlags::Never)
                        && let Some(value) = self.cell_value_type(result)
                        && !wanted.iter().any(|read| read.payload == value.payload)
                    {
                        self.refuse_widened_promise();
                    }
                }
            }
        }
    }

    /// Whether a value of `source` used as `target` has a Promise, itself or in a property, whose
    /// value `target` reads in another representation.
    fn reads_promise_widened(&mut self, source: P<Type>, target: P<Type>, depth: usize) -> bool {
        // Why the depth: a generic type can expand into new types without end.
        if source == target || depth > 8 {
            return false;
        }
        // Why the answer is kept, not the pair alone: one member that widens can be one of
        // several that all must, and another path to the same pair still has to hear it.
        if let Some(&widened) = self.promise_flows.get(&(source, target)) {
            return widened;
        }
        self.promise_flows.insert((source, target), false);
        let widened = self.reads_promise_widened_once(source, target, depth);
        self.promise_flows.insert((source, target), widened);
        widened
    }

    fn reads_promise_widened_once(
        &mut self,
        source: P<Type>,
        target: P<Type>,
        depth: usize,
    ) -> bool {
        let held = self.promise_elements(source);
        let wanted = self.promise_elements(target);
        if !held.is_empty() && !wanted.is_empty() {
            // Why `void`: a `() => void` function may return a value, which its handler drops and
            // Node's passes on, so no reader may take the value for anything but nothing.
            if held
                .iter()
                .any(|element| element.flags() == TypeFlags::Void)
                && wanted
                    .iter()
                    .any(|element| !nullability::declares_no_value(*element))
            {
                return true;
            }
            let wanted: Vec<ValueType> = wanted
                .into_iter()
                .filter_map(|element| self.cell_value_type(element))
                .collect();
            return !wanted.is_empty()
                && held.into_iter().any(|element| {
                    // Nothing reads the value of a Promise that only rejects.
                    !element.flags().intersects(TypeFlags::Never)
                        && self.cell_value_type(element).is_some_and(|value| {
                            value.payload.is_some()
                                && !wanted.iter().any(|read| read.payload == value.payload)
                        })
                });
        }
        let targets = objects(target);
        if targets.is_empty() {
            return false;
        }
        for from in objects(source) {
            if targets.contains(&from) {
                continue;
            }
            // Why the assignable members only: a member of a union is never the value of a sibling
            // that it cannot be, and it is widened only if every member it can be widens it.
            let widens = match union_arms(self.checker, from, target, &targets) {
                UnionArms::Alone(fits) => fits
                    .into_iter()
                    .all(|to| self.widens_members(from, to, depth)),
                // It can be any of them, so one that widens it is enough.
                UnionArms::Whole => targets
                    .iter()
                    .any(|&to| self.widens_members(from, to, depth)),
                UnionArms::Nowhere => targets
                    .iter()
                    .all(|&to| self.widens_members(from, to, depth)),
            };
            if widens {
                return true;
            }
        }
        false
    }

    /// Whether the two are Promises that settle with different types, `null` and `undefined`
    /// counted. A container is written through either of its types, so what one alias puts in
    /// is read through the other. `never` holds nothing: it is the element of `[]`.
    fn changes_settled_type(&mut self, written: P<Type>, read: P<Type>) -> bool {
        let held = self.promise_elements(written);
        let wanted = self.promise_elements(read);
        let wanted: Vec<ValueType> = wanted
            .into_iter()
            .filter_map(|element| self.cell_value_type(element))
            .collect();
        !wanted.is_empty()
            && held.into_iter().any(|element| {
                !element.flags().intersects(TypeFlags::Never)
                    && self
                        .cell_value_type(element)
                        .is_some_and(|value| !wanted.contains(&value))
            })
    }

    /// The same question for each element type and property of two object types.
    fn widens_members(&mut self, from: P<Type>, to: P<Type>, depth: usize) -> bool {
        if from.object_flags().intersects(ObjectFlags::Reference)
            && to.object_flags().intersects(ObjectFlags::Reference)
        {
            let written = crate::type_arguments(self.checker, from).to_vec();
            let read = crate::type_arguments(self.checker, to).to_vec();
            if written.len() == read.len()
                && written.into_iter().zip(read).any(|(written, read)| {
                    self.changes_settled_type(written, read)
                        || self.reads_promise_widened(written, read, depth + 1)
                })
            {
                return true;
            }
        }
        for property in self.checker.get_properties_of_type_exported(to).to_vec() {
            let name = property.name().to_owned();
            let Some(written) = self.checker.get_property_of_type_exported(from, &name) else {
                continue;
            };
            let written = self.checker.get_type_of_symbol_exported(written);
            let read = self.checker.get_type_of_symbol_exported(property);
            if self.changes_settled_type(written, read)
                || self.reads_promise_widened(written, read, depth + 1)
            {
                return true;
            }
        }
        false
    }

    /// The value types of the library `Promise`s that a type is or unites.
    pub(super) fn promise_elements(&mut self, ty: P<Type>) -> Vec<P<Type>> {
        let members = if ty.flags() == TypeFlags::Union {
            ty.types().to_vec()
        } else {
            vec![ty]
        };
        let mut elements = Vec::new();
        for member in members {
            if member.object_flags().intersects(ObjectFlags::Reference)
                && self.host.core.promise_symbol.is_some()
                && member.symbol() == self.host.core.promise_symbol
                && let [element] = crate::type_arguments(self.checker, member)
            {
                elements.push(*element);
            }
        }
        elements
    }

    /// An element read of a `never[]` has the type `never`, which holds no value: Node answers the
    /// element of whatever a name of another type pushed, which the Number array that holds it
    /// cannot give a read of that type.
    pub(super) fn reject_never_array_element(&mut self, node: P<Node>) {
        if node.kind() != Kind::ElementAccessExpression {
            return;
        }
        let array_targets = self.host.core.array_targets;
        let receiver = self
            .checker
            .type_at(node.as_element_access_expression().expression());
        let receiver = self.checker.get_non_nullable_type(receiver);
        if arrays::is_never_array(self.checker, receiver, array_targets) {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "an element of an empty array that nothing types (`never[]`) has no type to read it as; give the array an element type",
                )
            });
        }
    }

    /// What the cell of a combinator over an array value holds: the array of an `all`, the
    /// winner's value of a `race`.
    pub(super) fn held_combinator_value(
        &mut self,
        promise: P<Type>,
        combinator: PromiseCombinator,
    ) -> Option<ValueType> {
        let [element] = self.promise_elements(promise)[..] else {
            return None;
        };
        match combinator {
            PromiseCombinator::All => self.collected_cell_type(element),
            PromiseCombinator::Race => self
                .cell_value_type(element)
                .filter(|value| !matches!(value.payload, Some(PayloadKind::Array(_)))),
        }
    }

    /// An `await` of a Promise held in a heap cell reads the cell as a value of the type it settles with.
    pub(super) fn register_awaited_cell(&mut self, node: P<Node>) {
        if node.kind() != Kind::AwaitExpression {
            return;
        }
        let (Some(operand), Some(site)) = (
            node.expression(),
            crate::site::Site::of_tsrs_node(self.input.text, node),
        ) else {
            return;
        };
        if !self.is_stored_cell(operand) {
            return;
        }
        let awaited = self.checker.type_at(node);
        let dropped = {
            let parent = wrappers::outer(node, wrappers::PARENTHESES).parent();
            parent.is_some_and(|parent| parent.kind() == Kind::ExpressionStatement)
        };
        // A dropped await reads no value, and no producer gives a cell an array, tuple or object
        // payload (`start_promise` and `settled_promise` refuse one).
        // An array that is not exactly what a stored `Promise.all` collects (a union with
        // `undefined`, say) has no producer, whatever a Promise of that type is passed as.
        let value = match self
            .cell_value_type(awaited)
            .filter(|value| !matches!(value.payload, Some(PayloadKind::Array(_))))
            .or_else(|| {
                if dropped {
                    None
                } else {
                    self.collected_cell_type(awaited)
                }
            }) {
            Some(value)
                if dropped && !matches!(value.payload, None | Some(PayloadKind::Scalar(_))) =>
            {
                ValueType::UNDEFINED
            }
            Some(value) => value,
            None if dropped => ValueType::UNDEFINED,
            None => return,
        };
        // The cell holds what its producer wrote. A conditional over Promises of different
        // representations has no one read type, so it stays without one.
        let operand_type = self.checker.type_at(operand);
        if !dropped && operand_type.flags() == TypeFlags::Union {
            for member in operand_type.types().to_vec() {
                // No cell is there: the await resumes with `undefined`.
                if nullability::is_undefined(member) {
                    continue;
                }
                if !member.object_flags().intersects(ObjectFlags::Reference) {
                    return;
                }
                let [element] = crate::type_arguments(self.checker, member) else {
                    return;
                };
                let element = *element;
                if self
                    .cell_value_type(element)
                    .or_else(|| self.collected_cell_type(element))
                    .is_none_or(|held| held.payload != value.payload)
                {
                    return;
                }
            }
        }
        let value = self.strict_scalar_presence(node, false, value);
        self.checked.host_calls.awaited_cells.insert(site, value);
    }

    /// `return cell;` of an async function adopts the cell: the function's
    /// Promise settles with the cell's outcome after two jobs.
    pub(super) fn register_returned_cell(&mut self, node: P<Node>) {
        let Some(statement) = node.parent() else {
            return;
        };
        if statement.kind() != Kind::ReturnStatement
            || statement.expression() != Some(node)
            || !Self::returned_from_async(node, false)
            || !(self.is_stored_cell(node) || self.promise_origin(node, &mut Default::default()))
        {
            return;
        }
        let node_type = self.checker.type_at(node);
        let (Some(value), Some(site)) = (
            self.settled_cell_type_at(node),
            crate::site::Site::of_tsrs_node(self.input.text, statement),
        ) else {
            return;
        };
        if nullability::may_be_undefined(node_type) {
            self.checked.host_calls.absent_returned_cells.insert(site);
        }
        self.checked.host_calls.returned_cells.insert(site, value);
    }

    /// The receiver of a `then` or `catch` that is a Promise held in a heap cell.
    pub(super) fn register_then_cell(&mut self, receiver: P<Node>, name: P<Node>) {
        if !self.is_stored_cell(receiver) {
            return;
        }
        let (Some(value), Some(site)) = (
            self.settled_cell_type_at(receiver),
            crate::site::Site::of_tsrs(self.input.text, name),
        ) else {
            return;
        };
        self.checked.host_calls.then_cells.insert(site, value);
    }

    pub(super) fn register_property(&mut self, node: P<Node>) {
        if matches!(
            node.kind(),
            Kind::PropertyAccessExpression | Kind::ElementAccessExpression
        ) && let Some(member) = self.member(node)
        {
            self.register_static_reference(node, &member);
            self.register_global_number(node, &member);
            let receiver_type = self.checker.type_at(member.expression());
            let receiver_type = self.checker.get_non_nullable_type(receiver_type);
            self.register_record_field_read(&member, receiver_type);
            self.register_accessor_reads(node, &member, receiver_type);
            self.register_source_field_reference(node, &member, receiver_type);
            self.register_native_member(&member);
            self.register_source_enum_member(&member);
            self.register_host_enum_member(&member);
        }
    }
    /// Records a static member read, keyed by the declaration it resolves to.
    fn register_static_reference(&mut self, node: P<Node>, member: &MemberAccess) {
        let class_declarations = &self.input.class_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        // Static storage is keyed by source declaration identity, never by
        // a property spelling or the structural type of its receiver.
        if let Some(class) = super::calls::static_receiver_class(checker, class_declarations, member.expression())
            && class_declarations.contains(&class)
            && let Some(symbol) = member.symbol(checker)
            && let [declaration] = symbol.declarations()
            && (declaration.kind() == Kind::PropertyDeclaration
                || crate::check::method_fields::is_slot(*declaration))
            && declaration.modifier_flags().contains(ModifierFlags::Static)
            // Why any class of the project and not the receiver's own: the checker found the
            // field through the receiver's `extends` chain, so its class is the receiver's or
            // one above it.
            && declaration
                .parent()
                .is_some_and(|owner| class_declarations.contains(&owner))
            && let Some(name) = declaration.name()
            && let (Some(reference), Some(identity)) = (
                crate::site::Site::of_tsrs(source, member.name()),
                name.global_pos(),
            )
            && let Some(class_name) = class.name()
            && let Some(class_start) = class_name.global_pos()
        {
            let shape = crate::hir::ShapeId(crate::site::checker_offset(
                tsrs_scanner::skip_trivia(source, class_start),
            ));
            checked.references.static_references.insert(
                reference,
                SourceOffset(tsrs_scanner::skip_trivia(source, identity)),
            );
            let start = |node: P<Node>| {
                node.global_pos()
                    .map(|offset| SourceOffset(tsrs_scanner::skip_trivia(source, offset)))
            };
            // The class the field is reached through, which a write that gives the class a field
            // of its own is stored for. `this` and `super` name the enclosing class here; when a
            // member is copied for another receiver class the HIR pass reads that class instead.
            let write_start = value_flow::write_of(node).and_then(|write| {
                start(if write.is_direct() && !write.deletes {
                    write.node
                } else {
                    node
                })
            });
            match member.expression().kind() {
                Kind::ThisKeyword => {
                    if let Some(this) = start(member.expression()) {
                        checked.references.static_this_receivers.insert(this, shape);
                    }
                    if let Some(at) = write_start {
                        checked.references.static_this_receivers.insert(at, shape);
                    }
                }
                Kind::SuperKeyword => {
                    if let Some(above) = start(member.expression()) {
                        checked
                            .references
                            .static_super_receivers
                            .insert(above, shape);
                    }
                    if let Some(at) = write_start {
                        checked.references.static_super_receivers.insert(at, shape);
                    }
                }
                _ => {}
            }
            if let Some(at) = write_start {
                checked.references.static_field_writes.insert(at, shape);
            } else if let Some(at) = start(node) {
                checked.references.static_field_reads.insert(at, shape);
            }
        }
    }
    /// Records the constants of `Math` and `Number` that the global's own symbol names.
    fn register_global_number(&mut self, node: P<Node>, member: &MemberAccess) {
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        // `Math.PI`, `Number.MAX_SAFE_INTEGER` and the other constants of `Math` and `Number`
        // are numbers the language defines, recognized through the global's own symbol.
        if member.expression().kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(member.expression())
            && let Some(reference) = crate::site::Site::of_tsrs_expr(source, node)
        {
            for (global, constants) in [("Math", MATH_CONSTANTS), ("Number", NUMBER_CONSTANTS)] {
                if checker.get_global_symbol_exported(global, SymbolFlags::Value, None)
                    == Some(receiver)
                    && let Some((_, value)) = constants
                        .iter()
                        .find(|(name, _)| *name == member.name_text().as_str())
                {
                    checked
                        .references
                        .global_number_references
                        .insert(reference, *value);
                }
            }
        }
    }
    /// Records a read of a field of a shared record layout.
    fn register_record_field_read(&mut self, member: &MemberAccess, receiver_type: P<Type>) {
        let records = &self.project.records;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if let Some(&shape) = self.closed_index_records.get(&member.expression())
            && let Some(field) = records.field(shape, &member.name_text())
            && let Some(start) = member.name().global_pos()
        {
            checked.object_facts.object_field_references.insert(
                InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)),
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            );
            return;
        }
        if let Some(shape) = records
            .shape(checker, receiver_type, udon_int)
            .or_else(|| return_carriers.expression(checker, member.expression()))
            && let Some(symbol) = member.symbol(checker)
            && let Some(field) = records.field(shape, symbol.name())
            && let Some(start) = member.name().global_pos()
        {
            let at = SourceOffset(tsrs_scanner::skip_trivia(source, start));
            let Some(name_site) = crate::site::Site::of_tsrs(source, member.name()) else {
                return;
            };
            // A property of the shared layout that the type read through does not make
            // optional: the object holds it, so the read is never `undefined`.
            // Why the declared type and not the type at the read: a guard narrows an optional
            // property, and a write through another reference clears it again.
            // Why an object read through a layout another reference may write `undefined` into is
            // still taken as present: the type says the property is there, so the program is
            // rejected once a store that breaks this is known, instead of running with a check
            // the author did not write.
            if field.ty.undefined {
                let declared = super::super::element_types::symbol_type(checker, symbol);
                if !symbol.flags().intersects(SymbolFlags::Optional)
                    && !nullability::may_be_undefined(declared)
                {
                    let shared = records.replaceable.contains(&shape)
                        || records.widened_declared_optional.contains(&shape);
                    if !shared {
                        checked.object_facts.present_reads.insert(name_site);
                    } else if !field.ty.null
                        && (matches!(field.ty.payload, Some(PayloadKind::Object(_)))
                            || field.may_be_absent()
                                && matches!(field.ty.payload, Some(PayloadKind::Scalar(_))))
                    {
                        // The deferred points-to check sees missing properties on any
                        // descriptor-tracked slot, including scalar payloads. This is a
                        // required-view read, not a narrowed optional source property.
                        checked
                            .object_facts
                            .asserted_field_reads
                            .insert(name_site, (shape, field.identity));
                        checked
                            .object_facts
                            .required_field_reads
                            .insert((shape, field.identity), field.name.clone());
                    }
                }
            }
            register_object_field_reference(
                checker,
                checked,
                symbol,
                InstancePosition::authored(at.0),
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            );
        }
    }
    /// Records the getter and setter that a property access runs.
    fn register_accessor_reads(
        &mut self,
        node: P<Node>,
        member: &MemberAccess,
        receiver_type: P<Type>,
    ) {
        let source_shapes = &self.project.source_shapes;
        let class_declarations = &self.input.class_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let by_super = member.expression().kind() == Kind::SuperKeyword;
        let receiver_class = if member.expression().kind() == Kind::Identifier {
            checker
                .symbol_at(member.expression())
                .and_then(|symbol| symbol.value_declaration())
        } else {
            super::calls::static_receiver_class(checker, class_declarations, member.expression())
        };
        // The accessors of a property: a getter, a setter, or both. `p = v` runs the setter,
        // `p += v` and `p++` run the getter and then the setter, and any other use is a read.
        if let Some(symbol) = member.symbol(checker) {
            let declarations = symbol.declarations();
            let written_here = value_flow::write_of(node).filter(|write| !write.deletes);
            let write = written_here.is_some();
            let reads = written_here.is_none_or(|write| write.reads);
            let mut written = false;
            for (wanted, is_write) in [(Kind::GetAccessor, false), (Kind::SetAccessor, true)] {
                if (is_write && !write) || (!is_write && !reads) {
                    continue;
                }
                if let Some(declaration) = declarations
                    .iter()
                    .find(|declaration| declaration.kind() == wanted)
                    && declarations
                        .iter()
                        .all(|other| matches!(other.kind(), Kind::GetAccessor | Kind::SetAccessor))
                    && declarations.len() <= 2
                    && (if declaration.modifier_flags().contains(ModifierFlags::Static) {
                        // `Class.p`: the receiver names the class the accessor belongs to.
                        // A subclass of an admitted hierarchy names the class it inherits it from.
                        receiver_class.is_some_and(|class| {
                            self.project.declares_for(class, declaration.parent())
                        })
                    } else {
                        source_shapes.iter().any(|(class, expected, _)| {
                            declaration.parent() == Some(*class)
                                && (*expected == receiver_type
                                    || member.expression().kind() == Kind::ThisKeyword)
                                // A class that inherits the accessor from a kept base.
                                || *expected == receiver_type
                                    && self.project.declares_for(*class, declaration.parent())
                        }) || by_super
                            && super_accessor_shape(
                                &checked.object_facts,
                                source_shapes,
                                declaration,
                            )
                            .is_some()
                    })
                    && let Some(name) = declaration.name()
                    && let Some(key) = crate::site::Site::of_tsrs(source, member.name())
                    && let Some(method) = name.global_pos()
                {
                    let owner_shape = source_shapes
                        .iter()
                        .find_map(|(class, expected, shape)| {
                            (declaration.parent() == Some(*class)
                                && (*expected == receiver_type
                                    || member.expression().kind() == Kind::ThisKeyword
                                    || (*expected == receiver_type
                                        && self
                                            .project
                                            .declares_for(*class, declaration.parent()))))
                            .then_some(*shape)
                        })
                        .or_else(|| {
                            by_super
                                .then(|| {
                                    super_accessor_shape(
                                        &checked.object_facts,
                                        source_shapes,
                                        declaration,
                                    )
                                })
                                .flatten()
                        });
                    let raw = tsrs_scanner::skip_trivia(source, method);
                    let function = crate::hir::FunctionId(owner_shape.map_or_else(
                        || crate::site::checker_offset(raw),
                        |shape| crate::check::shape_member(shape, raw),
                    ));
                    if is_write {
                        written = true;
                        checked.project_calls.setter_writes.insert(key, function);
                    } else {
                        checked.project_calls.getter_reads.insert(key, function);
                    }
                    // The class a static accessor is reached through, which a body that reads
                    // `this` is lowered once for (see `static_accessor_receivers`). `this` and
                    // `super` name the enclosing class here; a copy for another receiver class
                    // reads that class instead.
                    if declaration.modifier_flags().contains(ModifierFlags::Static)
                        && let Some(class_name) = receiver_class.and_then(|class| class.name())
                        && let Some(class_start) = class_name.global_pos()
                        && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
                    {
                        let shape = crate::hir::ShapeId(crate::site::checker_offset(
                            tsrs_scanner::skip_trivia(source, class_start),
                        ));
                        checked
                            .project_calls
                            .static_accessor_receivers
                            .insert(site, shape);
                        let start = |node: P<Node>| {
                            node.global_pos().map(|offset| {
                                SourceOffset(tsrs_scanner::skip_trivia(source, offset))
                            })
                        };
                        match member.expression().kind() {
                            Kind::ThisKeyword => {
                                if let Some(this) = start(member.expression()) {
                                    checked.references.static_this_receivers.insert(this, shape);
                                }
                            }
                            Kind::SuperKeyword => {
                                if let Some(above) = start(member.expression()) {
                                    checked
                                        .references
                                        .static_super_receivers
                                        .insert(above, shape);
                                }
                            }
                            _ => {}
                        }
                    }
                    let receiver = (member.expression(), receiver_type);
                    record_accessor_receiver(
                        checked,
                        source,
                        source_shapes,
                        receiver,
                        declaration,
                        crate::site::Site::of_tsrs(source, member.name()),
                    );
                }
            }
            // The type a temporary holds the property's value with.
            if written {
                self.register_expression_type(node);
            }
        }
    }
    /// Records a read of a field of a class that keeps a shared layout.
    fn register_source_field_reference(
        &mut self,
        node: P<Node>,
        member: &MemberAccess,
        receiver_type: P<Type>,
    ) {
        let source_shapes = &self.project.source_shapes;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if let Some((class, _, shape)) = source_shapes
            .iter()
            .find(|(_, expected, _)| *expected == receiver_type)
            // A structural member's written symbol belongs to the signature.
            // Use the effective element's declaration to obtain its physical field.
            && let Some(symbol) = (if element_types::node_type(member.expression()).is_some() {
                checker.get_property_of_type_exported(receiver_type, &member.name_text())
            } else {
                member.symbol(checker)
            })
            && let [declaration] = symbol.declarations()
            && !declaration.modifier_flags().contains(ModifierFlags::Static)
            && let Some(field) =
                source_field(self.project, self.input, *class, *shape, *declaration)
            && let Some(start) = member.name().global_pos()
        {
            let at = SourceOffset(tsrs_scanner::skip_trivia(source, start));
            let mut target = ObjectFieldTarget {
                shape: *shape,
                field,
            };
            // A field outside the view's dispatch table still belongs to its checked
            // declaration. Only a completed receiver can select a physical layout.
            if node.kind() == Kind::PropertyAccessExpression
                && declaration.kind() == Kind::PropertyDeclaration
                && !checked.view_facts.view_fields.contains_key(&at)
                && !checked.view_facts.variant_reads.contains_key(&at)
                && let Some(view) = self.project.records.view_types.get(&receiver_type)
                && let Some(layouts) = checked.view_facts.views.get(view)
                && layouts.implementations.len() == 1
                && variants::is_plain_read(
                    node,
                    member.expression(),
                    checker.type_at(member.expression()) == receiver_type,
                )
                && let Some(class) = self.calls.completed_instance(
                    checker,
                    &self.input.source_nodes,
                    member.expression(),
                )
                && member.instance_declaration(checker, class) == Some(*declaration)
                && let Some(&(_, _, shape)) = source_shapes.iter().find(|(actual, _, shape)| {
                    *actual == class && layouts.implementations.contains_key(shape)
                })
                && let Some(field) =
                    source_field(self.project, self.input, class, shape, *declaration)
            {
                target = ObjectFieldTarget { shape, field };
                checked
                    .view_facts
                    .variant_reads
                    .insert(at, (variants::Read::Field { shape, field }, false));
            }
            register_object_field_reference(
                checker,
                checked,
                symbol,
                InstancePosition::authored(at.0),
                target,
            );
        }
    }
    /// Records a member the host declares.
    fn register_native_member(&mut self, member: &MemberAccess) {
        let host_symbols = &self.host.host.trusted;
        let native_declarations = &self.host.native.native_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if let Some(symbol) = member.symbol(checker)
            && let [declaration] = symbol.declarations()
            && let Some((_, capability)) = native_declarations
                .iter()
                .find(|(seed, _)| seed == declaration)
            && let Some(property) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked
                .host_calls
                .native_members
                .insert(property, *capability);
            if declaration.modifier_flags().contains(ModifierFlags::Static)
                && member.expression().kind() == Kind::Identifier
                && declaration.parent().is_some_and(|owner| {
                    host_symbols.iter().any(|(host, symbol)| {
                        *host == owner && *symbol == HostSymbol::TypeUdonBehaviour
                    })
                })
            {
                checked.host_calls.behaviour_static_calls.insert(property);
            }
        }
    }
    /// Records the value of a member of an enum the project declares.
    fn register_source_enum_member(&mut self, member: &MemberAccess) {
        let enum_declarations = &self.input.enum_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let enum_receiver = tsrs_ast::skip_outer_expressions(member.expression(), wrappers::ANY);
        if enum_receiver.kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(enum_receiver)
            && source_enum(receiver, enum_declarations).is_some()
            && let Some(symbol) = member.symbol(checker)
            && let [declaration] = symbol.declarations()
            && declaration.kind() == Kind::EnumMember
            && declaration
                .parent()
                .is_some_and(|owner| receiver.declarations().contains(&owner))
            && let Some(value) = checker.get_constant_value(*declaration)
            && let Some(property) = crate::site::Site::of_tsrs(source, member.name())
        {
            match value {
                tsrs_checker::LiteralValue::Number(value) => {
                    checked.erased.enum_values.insert(property, value.0);
                }
                tsrs_checker::LiteralValue::String(text) => {
                    checked
                        .erased
                        .enum_strings
                        .insert(property, text.to_owned());
                }
                _ => {}
            }
        }
    }
    /// Records the value of a member of an imported host enum.
    fn register_host_enum_member(&mut self, member: &MemberAccess) {
        let host_symbols = &self.host.host.trusted;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let enum_receiver = tsrs_ast::skip_outer_expressions(member.expression(), wrappers::ANY);

        // An imported host enum is reached through an import specifier, so the receiver is
        // compared with the member's enum through the alias. Why the member's own type is not
        // enough: an assertion such as `(ForceMode as unknown as typeof Space).World` names a
        // member of another enum than the one read at run time.
        if enum_receiver.kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(enum_receiver)
            && let receiver = if receiver.flags().contains(SymbolFlags::Alias) {
                checker.get_aliased_symbol(receiver)
            } else {
                receiver
            }
            && let Some(symbol) = member.symbol(checker)
            && let [declaration] = symbol.declarations()
            && declaration.kind() == Kind::EnumMember
            && declaration.parent().is_some_and(|owner| {
                receiver.declarations().contains(&owner)
                    && host_symbols.iter().any(|(host, symbol)| {
                        *host == owner && matches!(symbol, HostSymbol::Enum(_))
                    })
            })
            && let Some(tsrs_checker::LiteralValue::Number(value)) =
                checker.get_constant_value(*declaration)
            && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
        {
            checked.erased.enum_values.insert(site, value.0);
        }
    }
    fn update_operand(node: P<Node>) -> Option<(P<Node>, i32)> {
        let (operator, operand) = match node.kind() {
            Kind::PrefixUnaryExpression => {
                let unary = node.as_prefix_unary_expression();
                (unary.operator, unary.operand)
            }
            Kind::PostfixUnaryExpression => {
                let unary = node.as_postfix_unary_expression();
                (unary.operator, unary.operand)
            }
            _ => return None,
        };
        let step = match operator {
            Kind::PlusPlusToken => 1,
            Kind::MinusMinusToken => -1,
            _ => return None,
        };
        Some((operand, step))
    }

    pub(super) fn register_branded_update(&mut self, node: P<Node>) {
        let Some((mut operand, _)) = Self::update_operand(node) else {
            return;
        };
        // The lowering's parse has no node for parentheses.
        operand = wrappers::skip_outer_expressions(operand, wrappers::PARENTHESES);
        let ty = present_context_type(self.checker.type_at(operand));
        let core = &self.host.core;
        let brand = [
            (core.udon_byte, ScalarKind::UdonByte),
            (core.udon_int, ScalarKind::UdonInt),
            (core.udon_long, ScalarKind::UdonLong),
            (core.udon_uint, ScalarKind::UdonUInt),
            (core.udon_ulong, ScalarKind::UdonULong),
        ]
        .into_iter()
        .find_map(|(expected, kind)| is_udon_int(ty, expected).then_some(kind));
        if let Some(brand) = brand
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, operand)
        {
            self.checked.literals.branded_updates.insert(site, brand);
        }
    }
    pub(super) fn register_branded_literals(&mut self, node: P<Node>) {
        let byte = self.host.core.udon_byte;
        let explicit = matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && node
            .type_node()
            .is_some_and(|ty| is_udon_int(present_context_type(self.checker.type_at(ty)), byte));
        let contextual = matches!(
            node.kind(),
            Kind::NumericLiteral | Kind::PrefixUnaryExpression
        ) && self
            .checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|ty| is_udon_int(present_context_type(ty), byte));
        if explicit || contextual {
            let expression = if explicit {
                node.expression().unwrap()
            } else {
                node
            };
            if let Err(error) = record_byte_literal(
                expression,
                self.input.text,
                &mut self.checked.literals.udon_byte_literals,
            ) {
                self.metadata_error.get_or_insert(error);
            }
        }

        let udon_int = self.host.core.udon_int;
        let udon_long = self.host.core.udon_long;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        let udon_uint = self.host.core.udon_uint;
        if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && let Some(type_node) = node.type_node()
            && is_udon_int(checker.type_at(type_node), udon_uint)
            && let Some(expression) = node.expression()
            && let Err(error) = record_integer_literal(
                expression,
                source,
                &mut checked.literals.udon_uint_literals,
                "UdonUInt literal exceeds UInt32 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::BigIntLiteral | Kind::PrefixUnaryExpression
        ) && checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|ty| is_udon_int(ty, udon_uint))
            && let Err(error) = record_integer_literal(
                node,
                source,
                &mut checked.literals.udon_uint_literals,
                "UdonUInt literal exceeds UInt32 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        let udon_ulong = self.host.core.udon_ulong;
        if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && let Some(type_node) = node.type_node()
            && is_udon_int(checker.type_at(type_node), udon_ulong)
            && let Some(expression) = node.expression()
            && let Err(error) = record_integer_literal(
                expression,
                source,
                &mut checked.literals.udon_ulong_literals,
                "UdonULong literal exceeds UInt64 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::BigIntLiteral | Kind::PrefixUnaryExpression
        ) && checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|ty| is_udon_int(ty, udon_ulong))
            && let Err(error) = record_integer_literal(
                node,
                source,
                &mut checked.literals.udon_ulong_literals,
                "UdonULong literal exceeds UInt64 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && let Some(type_node) = node.type_node()
            && is_udon_int(checker.type_at(type_node), udon_long)
            && let Some(expression) = node.expression()
            && let Err(error) = record_integer_literal(
                expression,
                source,
                &mut checked.literals.udon_long_literals,
                "UdonLong literal exceeds Int64 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::BigIntLiteral | Kind::PrefixUnaryExpression
        ) && checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|ty| is_udon_int(ty, udon_long))
            && let Err(error) = record_integer_literal(
                node,
                source,
                &mut checked.literals.udon_long_literals,
                "UdonLong literal exceeds Int64 range",
            )
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && let Some(type_node) = node.type_node()
            && is_udon_int(checker.type_at(type_node), udon_int)
            && let Some(expression) = node.expression()
            && let Err(error) =
                record_int_literal(expression, source, &mut checked.literals.udon_int_literals)
        {
            metadata_error.get_or_insert(error);
        }
        if matches!(
            node.kind(),
            Kind::BigIntLiteral | Kind::PrefixUnaryExpression
        ) && checker
            .get_contextual_type_exported(node, ContextFlags::None)
            .is_some_and(|ty| is_udon_int(ty, udon_int))
            && let Err(error) =
                record_int_literal(node, source, &mut checked.literals.udon_int_literals)
        {
            metadata_error.get_or_insert(error);
        }
        for widened in held_as::bigint::widened(checker, node, udon_int) {
            if let Some(site) = crate::site::Site::of_tsrs_expr(source, widened) {
                checked.host_calls.widened_integers.insert(site);
            }
        }
        if held_as::bigint::converts_to_udon_int(checker, node, udon_int)
            && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
        {
            checked.host_calls.bigint_udon_int_casts.insert(site);
        }
    }
    /// Records the type of an expression whose value the lowering holds in a typed temporary, by
    /// the expression's start. Types the compiler has no value representation for are left out,
    /// and the lowering refuses the construct that asked for one.
    pub(super) fn register_expression_type(&mut self, expression: P<Node>) {
        // A spread or a hole is no expression of the parse, and the lowering refuses both.
        if matches!(
            expression.kind(),
            Kind::SpreadElement | Kind::OmittedExpression
        ) {
            return;
        }
        // Why the view first: an expression that reads a proven `ArrayLike` parameter is
        // held in a temporary of the class its callers pass, whatever its written type is.
        if let Some(value) = self
            .project
            .records
            .array_like_expression(self.checker, expression)
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, expression)
        {
            self.checked.locals.expression_types.insert(site, value);
            return;
        }
        if let Some(&shape) = self.closed_index_records.get(&expression)
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, expression)
        {
            self.checked
                .locals
                .expression_types
                .insert(site, ValueType::object(shape));
            return;
        }
        let ty = self.checker.type_at(expression);
        if let Some(value) = stored_type(
            self.checker,
            ty,
            Position::Local,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
        )
        .ok()
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, expression)
        {
            self.checked.locals.expression_types.insert(site, value);
        }
    }
    /// Records the operand types around a call that takes a function literal, or around the
    /// construction of a collection that a loop fills. Why: what its statement evaluates before
    /// such a loop may be read into constants.
    pub(super) fn register_callback_operands(&mut self, node: P<Node>) {
        let loops = match node.kind() {
            Kind::CallExpression => node.arguments().iter().any(|argument| {
                matches!(
                    argument.kind(),
                    Kind::ArrowFunction | Kind::FunctionExpression
                )
            }),
            // A collection that a loop fills: its entries are no plain literal.
            Kind::NewExpression => matches!(node.arguments(), [entries]
            if entries.kind() != Kind::ArrayLiteralExpression
                || entries
                    .elements()
                    .iter()
                    .any(|item| item.kind() == Kind::SpreadElement)),
            _ => false,
        };
        if loops {
            self.record_ordered_operands(node);
        }
    }
    /// The operand types around an expression that needs ordered statements.
    pub(super) fn record_ordered_operands(&mut self, node: P<Node>) {
        self.record_ordered_operands_with_frontier(node, None);
    }

    fn record_sequence_operands(&mut self, node: P<Node>) {
        // A structural frontier is useful for comma chains, which register
        // overlapping ancestors. Existing calls retain their uncached route.
        let mut frontier = std::mem::take(&mut self.sequence_operand_frontier);
        self.record_ordered_operands_with_frontier(node, Some(&mut frontier));
        self.sequence_operand_frontier = frontier;
    }

    fn record_ordered_operands_with_frontier(
        &mut self,
        node: P<Node>,
        frontier: Option<&mut super::super::operand_types::OrderedOperandFrontier>,
    ) {
        let (mut operands, targets) = match frontier {
            Some(frontier) => (Some(&mut frontier.operands), Some(&mut frontier.targets)),
            None => (None, None),
        };
        self.record_operands_above_with_frontier(node, operands.as_deref_mut());
        ordered_target_operands(node, targets, |object| {
            self.record_operands_above_with_frontier(object, operands.as_deref_mut());
        });
    }

    fn record_operands_above(&mut self, node: P<Node>) {
        self.record_operands_above_with_frontier(node, None);
    }

    fn record_operands_above_with_frontier(
        &mut self,
        node: P<Node>,
        frontier: Option<&mut HashSet<P<Node>>>,
    ) {
        super::super::operand_types::record_operands_with_frontier(
            self.checker,
            node,
            self.host.core.udon_int,
            self.host.core.array_targets,
            &self.project.source_shapes,
            &self.project.records,
            self.input.text,
            self.checked,
            Some(&self.closed_index_records),
            frontier,
        );
    }
    /// See `condition_types`.
    pub(super) fn register_condition_type(&mut self, node: P<Node>) {
        super::super::optional_guards::register(self.checker, node, self.input.text, self.checked);
        let condition = match node.kind() {
            Kind::BinaryExpression => {
                let binary = node.as_binary_expression();
                matches!(
                    binary.operator_token().kind(),
                    Kind::AmpersandAmpersandToken | Kind::BarBarToken
                )
                .then(|| binary.left())
            }
            Kind::ConditionalExpression => Some(node.as_conditional_expression().condition()),
            _ => None,
        };
        if let Some(condition) = condition
            && let Some(value) = {
                let ty = self.checker.type_at(condition);
                stored_type(
                    self.checker,
                    ty,
                    Position::Local,
                    self.host.core.udon_int,
                    self.host.core.array_targets,
                    &self.project.source_shapes,
                    &self.project.records,
                )
                .ok()
            }
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, condition)
        {
            self.checked.locals.condition_types.insert(site, value);
        }
    }
    /// A fresh selection may read any initial element. Prove the step for
    /// all of them, so neither a dynamic index nor a failing Get needs a
    /// second evaluation. A later write through *any* alias costs this proof.
    fn exact_int_update(&mut self, node: P<Node>, target: P<Node>) -> Option<()> {
        use crate::check::{held_literal, shared_writes::flow::whole, variants::TagLiteral};
        use crate::hir::literals::{NegativeZero, int32_value};
        let (_, step) = Self::update_operand(node)?;
        let source = self.input.text;
        let receiver = value_flow::once_per_origin(self.checker, target.expression()?, node)?;
        if receiver.kind() != Kind::CallExpression
            || *self
                .checked
                .arrays
                .list_ofs
                .get(&crate::site::Site::of_tsrs_call(source, receiver)?)?
                != crate::hir::NativeArrayKind::Int32
        {
            return None;
        }
        for &item in receiver.arguments() {
            if item.kind() != Kind::CallExpression {
                return None;
            }
            let name = item.expression()?.name()?;
            let site = crate::site::Site::of_tsrs(source, name)?;
            if self.checked.host_calls.udon_converter_calls.get(&site)
                != Some(&UdonConverter::ToUdonInt)
            {
                return None;
            }
            let [input] = item.arguments()[..] else {
                return None;
            };
            let TagLiteral::Number(bits) = held_literal::ordinary_held_literal(
                self.checker,
                input,
                &self.project.records,
                self.host.core.udon_int,
            )?
            else {
                return None;
            };
            int32_value(f64::from_bits(bits), NegativeZero::Zero)?.checked_add(step)?;
        }
        whole::follow(
            self.checker,
            &self.input.nodes,
            &mut self.invocation_names,
            receiver,
            None,
        )?
        .only_update(target)
        .then_some(())
    }

    /// Use the existing write-target and native List-index authorities. A
    /// discarded plain or Number arithmetic statement keeps its existing route;
    /// other proven compounds and logical selection use the same checked place
    /// even when discarded.
    /// A wrapper without an exact member receipt is not a new target.
    fn register_list_value_write(&mut self, node: P<Node>) {
        let logical = tsrs_ast::is_logical_or_coalescing_assignment_expression(node);
        let Some(target) = super::super::value_flow::assignment_or_update_target(node) else {
            return;
        };
        let source = self.input.text;
        let Some(site) = crate::site::Site::of_tsrs_expr(source, target) else {
            return;
        };
        let plain = node.kind() == Kind::BinaryExpression
            && node.as_binary_expression().operator_token().kind() == Kind::EqualsToken;
        let Some(&kind) = self.checked.arrays.list_indexes.get(&site) else {
            return;
        };
        let element = crate::hir::ValueType::plain(kind.element());
        let addition = node.kind() == Kind::BinaryExpression
            && node.as_binary_expression().operator_token().kind() == Kind::PlusEqualsToken;
        // Plain and logical Set already use the checked List access. Eager
        // compounds must have the common same-carrier binary proof; the
        // synthetic Number used by an update is not a String addition.
        if !plain
            && !logical
            && !element.same_carrier_compound(addition)
            && !(kind == crate::hir::NativeArrayKind::Int32
                && self.exact_int_update(node, target).is_some())
        {
            return;
        }
        if !logical
            && (plain || kind == crate::hir::NativeArrayKind::Number)
            && node
                .parent()
                .is_some_and(|p| p.kind() == Kind::ExpressionStatement)
        {
            // Preserve the original discarded Number/plain statement route.
            return;
        }
        let Some(whole) = crate::site::Site::of_tsrs_expr(source, node) else {
            return;
        };
        let Some(object) = target.expression() else {
            return;
        };
        self.checked.arrays.list_value_writes.insert(whole);
        // The object, index, old value and surrounding expression types are
        // issued by the same ordered-operand census used by other spills.
        self.record_operands_above(object);
    }

    /// Records the checked type of the operands that a rule of admission reads before anything is
    /// emitted: the target of an assignment and the operands of `+`. Why by span and not by kind: the emitter used to learn these types from the
    /// value it had built, which a rule that runs before emission cannot read. Types with no value
    /// representation are left out.
    pub(super) fn register_operand_types(&mut self, node: P<Node>) {
        self.register_list_value_write(node);
        if self
            .project
            .function_tags
            .ordered_invocation_operands
            .contains(&node)
        {
            self.record_sequence_operands(node);
        }
        // Keep the source operand type separate from a generated position read.
        if let Some(&projection) = self.project.function_tags.sequenced_arguments.get(&node)
            && let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, node)
        {
            self.record_sequence_operands(node);
            if let Some(element) = projection {
                if let Ok(value) = stored_type(
                    self.checker,
                    element,
                    Position::Signature,
                    self.host.core.udon_int,
                    self.host.core.array_targets,
                    &self.project.source_shapes,
                    &self.project.records,
                ) {
                    self.checked
                        .erased
                        .projected_sequence_types
                        .insert(site, value);
                    self.checked.erased.ordered_sequences.insert(site, None);
                }
            } else {
                self.checked.erased.ordered_sequences.insert(site, None);
            }
        }
        if let Some((operand, site)) =
            crate::site::Site::tsrs_sequence_projection(self.input.text, node)
        {
            self.record_sequence_operands(operand);
            if let Some(site) = site {
                crate::wrappers::record_ordered_sequence(
                    &mut self.checked.erased,
                    self.input.text,
                    node,
                    site,
                    match value_flow::origin(node) {
                        value_flow::Origin::Wraps(value) => Some(value),
                        _ => None,
                    },
                );
            }
        }
        let mut operands: Vec<P<Node>> = Vec::new();
        if node.kind() == Kind::BinaryExpression {
            let binary = node.as_binary_expression();
            let operator = binary.operator_token().kind();
            if tsrs_ast::is_assignment_operator(operator) {
                let left = binary.left();
                operands.push(left);
                // A direct write to a lexical parameter or an active catch has both
                // a target identity and a replacement-value receipt. Consumers must
                // prove the actual entry/read order before reusing that carrier.
                if operator == Kind::EqualsToken
                    && left.kind() == Kind::Identifier
                    && (crate::site::Site::of_tsrs_ident(self.input.text, left).is_some_and(
                        |site| self.checked.locals.catch_references.contains_key(&site),
                    ) || self
                        .checker
                        .get_symbol_at_location_exported(left)
                        .and_then(|symbol| symbol.value_declaration())
                        .is_some_and(|declaration| declaration.kind() == Kind::Parameter))
                {
                    operands.push(binary.right());
                }
            } else if operator == Kind::PlusToken {
                operands.push(binary.left());
                operands.push(binary.right());
            }
        }
        for operand in operands {
            // Why the view first, as in `register_expression_type`: the target of an
            // assignment to a proven parameter is held as its class.
            if let Some(value) = self
                .project
                .records
                .array_like_expression(self.checker, operand)
                && let Some(start) = operand.global_pos()
                && let Some(end) = operand.global_end()
            {
                self.checked.operand_types.insert(
                    SourceSpan {
                        start: tsrs_scanner::skip_trivia(self.input.text, start),
                        end,
                    },
                    value,
                );
                continue;
            }
            let ty = self.checker.type_at(operand);
            if let Ok(value) = stored_type(
                self.checker,
                ty,
                Position::Local,
                self.host.core.udon_int,
                self.host.core.array_targets,
                &self.project.source_shapes,
                &self.project.records,
            ) && let Some(start) = operand.global_pos()
                && let Some(end) = operand.global_end()
            {
                self.checked.operand_types.insert(
                    SourceSpan {
                        start: tsrs_scanner::skip_trivia(self.input.text, start),
                        end,
                    },
                    value,
                );
            }
        }
    }
    pub(super) fn register_never_call(&mut self, node: P<Node>) {
        // A never-typed argument is not a proof that evaluation of the call
        // (including its callee and earlier arguments) is unreachable.
        let operand = match node.kind() {
            Kind::ExpressionStatement | Kind::ReturnStatement => node.expression(),
            _ => None,
        };
        if let Some(call) = operand
            && call.kind() == Kind::CallExpression
            && self.checker.type_at(call).flags() == TypeFlags::Never
            && !(node.kind() == Kind::ExpressionStatement && self.calls_inferred_never(call))
            && let Some(site) = crate::site::Site::of_tsrs_call(self.input.text, call)
        {
            self.checked.locals.never_calls.insert(site);
        }
    }
    /// Whether `call` runs a function expression whose `never` is only inferred: TypeScript
    /// does not end the path there, and the call is an ordinary one that happens to throw.
    fn calls_inferred_never(&mut self, call: P<Node>) -> bool {
        self.checker
            .get_resolved_signature_exported(call)
            .declaration()
            .is_some_and(|function| {
                matches!(
                    function.kind(),
                    Kind::ArrowFunction | Kind::FunctionExpression
                ) && function.type_node().is_none()
            })
    }

    pub(super) fn register_binding(&mut self, node: P<Node>) -> bool {
        self.register_swapped_elements(node);
        self.register_array_pattern(node);
        let module_declarations = &self.input.module_declarations;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let code = self.code.clone();
        let library = &self.host.library;
        let assigned = self.input.assigned(self.checker);
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let inert = |checker: &mut Checker, expression| {
            code.runs_none(checker, expression, array_targets, library)
        };
        let flow_authority = super::flow_conditions::FlowAuthority {
            assigned,
            inert: &inert,
        };
        if matches!(
            node.kind(),
            Kind::VariableDeclaration | Kind::BindingElement
        ) && let Some(name) = node.name()
            && name.kind() == Kind::Identifier
            && let Some(symbol) = checker.symbol_at(name)
            && let Some(start) = name.global_pos()
        {
            if crate::site::Site::of_tsrs_ident(source, name)
                .is_some_and(|site| checked.locals.catch_bindings.contains(&site))
            {
                return true;
            }
            // A function that becomes a function of the module is no local.
            if defers_local_function_representation(
                node,
                source,
                checked,
                &self.project.function_tags,
            ) {
                if let Some(site) = crate::site::Site::of_tsrs_ident(source, name) {
                    checked.locals.deferred_callable_storage.insert(site);
                }
                return false;
            }
            let received = if node.kind() == Kind::VariableDeclaration {
                super::super::received_values::received_local(
                    checker,
                    self.input,
                    &mut self.calls,
                    node,
                    &checked.held_iterators.received,
                    source,
                )
            } else {
                None
            };
            let declared_ty = match received {
                Some((ty, start)) => {
                    checked.project_calls.received_values.insert(start);
                    ty
                }
                None => {
                    let ty = super::super::element_types::symbol_type(checker, symbol);
                    // `const alias = this` keeps the type it had: an alias of the receiver is a
                    // separate rule that is refused as a storage type.
                    if node
                        .initializer()
                        .is_some_and(|initializer| initializer.kind() == Kind::ThisKeyword)
                    {
                        ty
                    } else {
                        super::super::types::without_polymorphic_this(checker, ty)
                    }
                }
            };
            let classify = |checker: &mut Checker, ty| {
                stored_type(
                    checker,
                    ty,
                    Position::Local,
                    udon_int,
                    array_targets,
                    source_shapes,
                    records,
                )
            };
            // Why not for an annotation: the union is the author's own and its literals are
            // recorded by no context, so the annotated local keeps the initializer's carrier
            // (a `const`) or its refusal, as before the join of `cond ? count : 0n` was admitted.
            let annotated_union = node.kind() == Kind::VariableDeclaration
                && node.type_node().is_some()
                && super::super::types::is_int_literal_union(declared_ty, udon_int);
            let declared = if annotated_union {
                Err(typeudon_hir::Unsupported::reject(
                    "mixed primitive unions are unsupported",
                ))
            } else {
                classify(checker, declared_ty)
            };
            let iterated = node
                .parent()
                .filter(|list| list.kind() == Kind::VariableDeclarationList)
                .and_then(|list| list.parent())
                .filter(|statement| statement.kind() == Kind::ForOfStatement)
                .map(|statement| statement.as_for_in_or_of_statement());
            // Why only an inferred binding: a proven parameter read into a name with no
            // annotation of its own (`const ys = xs`, an element of `[xs]` in a `for...of`)
            // holds its class, while a name written `ArrayLike<number>` keeps the refusal
            // its annotation has always had. The view's resolution already refuses a name
            // a later write can take another class into.
            let declared = if declared.is_err()
                && node.kind() == Kind::VariableDeclaration
                && node.type_node().is_none()
            {
                let from_initializer = node.initializer().and_then(|initializer| {
                    records
                        .array_like_expression(checker, initializer)
                        .or_else(|| records.array_like_array_literal(checker, initializer))
                });
                // The element of a literal of proven values is the proven value itself.
                let from_for_of = iterated
                    .map(|statement| statement.expression())
                    .and_then(|iterable| records.array_like_array_literal(checker, iterable))
                    .and_then(|array| match array.payload {
                        Some(PayloadKind::Array(ArrayElementKind::TypedArray(kind))) => {
                            Some(ValueType::typed_array(kind))
                        }
                        _ => None,
                    });
                from_initializer.or(from_for_of).map(Ok).unwrap_or(declared)
            } else {
                declared
            };
            let declared = declared.map(|mut ty| {
                if let Some(statement) = iterated
                    && statement.await_modifier().is_none()
                    && tsrs_ast::is_var_const(node)
                    && let Some(site) = crate::site::Site::of_tsrs_ident(source, name)
                {
                    ty.undefined |= register_walk(
                        checker,
                        (node, site, statement.expression(), ty),
                        (&self.local_uses, self.host, &flow_authority),
                        source,
                        |checker, source_type| classify(checker, source_type).ok(),
                        checked,
                    );
                }
                ty
            });
            let declared = declared.or_else(|error| {
                super::function_tags::assignment_callable_local(
                    checker,
                    &self.project.function_tags,
                    node,
                )
                .map_or(Err(error), |carrier| classify(checker, carrier))
            });
            let empty_contract = empty_object_contract(checker, declared_ty);
            // Only an authenticated empty structural record may relax an
            // already supported carrier. Native and nominal object contracts
            // remain authoritative even when their stub has no properties.
            let empty_record = declared.as_ref().is_ok_and(|value| {
                    matches!(value.payload, Some(crate::hir::PayloadKind::Object(shape))
                        if records.shapes.get(&shape).is_some_and(|record| record.fields.is_empty()))
                });
            // Keep supported declared unions. A const binding with an unsupported
            // annotation can use its checked initializer carrier without erasing
            // contextual typing or asserting a runtime discriminator value.
            let storage = if let Some(&shape) = self.closed_index_records.get(&node) {
                Ok(ValueType::object(shape))
            } else if let Some(carrier) =
                super::super::type_projection::PrintableType::local_evaluation_empty_instance_carrier(
                    checker,
                    node,
                    source,
                    checked,
                    udon_int,
                )
            {
                Ok(carrier)
            } else if ((empty_contract && (declared.is_err() || empty_record))
                || declared_ty.flags() == TypeFlags::Unknown
                || (declared.is_err() && declared_ty.flags() == TypeFlags::Union))
                && node.kind() == Kind::VariableDeclaration
                && !module_declarations.contains(&node)
                && tsrs_ast::is_var_const(node)
                && let Some(initializer) = node.initializer()
            {
                let ty = checker.type_at(initializer);
                let carrier = classify(checker, ty).or_else(|error| {
                    return_carriers
                        .expression(checker, initializer)
                        .map(ValueType::object)
                        .ok_or(error)
                });
                if empty_contract {
                    match carrier {
                        Ok(value)
                            if matches!(
                                value.payload,
                                Some(crate::hir::PayloadKind::Scalar(_))
                            ) && !value.nullable() =>
                        {
                            Ok(value)
                        }
                        _ => declared,
                    }
                } else if declared_ty.flags() == TypeFlags::Unknown {
                    Ok(super::super::type_projection::unknown_local_storage(
                        node,
                        assigned,
                        carrier.ok(),
                    ))
                } else {
                    carrier
                }
            } else {
                declared
            };
            // An inferred type that mentions `any` because the initializer reads a callback's own
            // bindings (`arguments[...]` or `new.target`) is retyped after the post-check rewrite.
            // Explicit `any` annotations were already rejected by the source-type validation.
            let deferred_callback_local = node.kind() == Kind::VariableDeclaration
                && node.initializer().is_some_and(|initializer| {
                    literal_keys::reads_own_bindings(checker, initializer)
                })
                && literal_keys::type_contains_any(checker, declared_ty, 0);
            match storage {
                Ok(ty) => register_checked_local(
                    checker,
                    node,
                    source,
                    (
                        declared_ty,
                        ty,
                        self.pending_record_aliases.get(&node).copied(),
                    ),
                    (self.project, array_targets, udon_int),
                    (&mut self.calls, &self.input.nodes),
                    checked,
                ),
                // The annotation is erased at runtime. Keep the actual initializer and
                // transport its value in opaque storage unless independent flow proves it dead.
                Err(_) if deferred_callback_local => {
                    if let Some(site) = crate::site::Site::of_tsrs_ident(source, name) {
                        checked.locals.local_types.insert(site, ValueType::UNKNOWN);
                        checked.literal_keys.deferred_local_types.insert(site);
                    }
                }
                // The variable of a loop over a generator call, or one that stands for the call:
                // the loop is written out after the check (`generator_loops`), where each copy of
                // its loop variable has the type of that yield; the element type of the generator
                // is not a storage type.
                Err(_)
                    if generator_loop_binding(
                        checker,
                        node,
                        source,
                        &checked.held_iterators.looped,
                    ) => {}
                Err(_)
                    if declared_ty.flags() == TypeFlags::Never
                        && node
                            .initializer()
                            .is_some_and(|initializer| !asserts_type(initializer)) =>
                {
                    if let Some(site) = crate::site::Site::of_tsrs_ident(source, name) {
                        checked.locals.never_locals.insert(site);
                        checked.locals.local_types.insert(site, ValueType::UNKNOWN);
                    }
                }
                Err(error) => self.register_local_type_error(node, name, start, declared_ty, error),
            }
        }
        false
    }
    /// `[a, b] = [b, a]` and `[a, b] = array`: the types of the expressions the targets read.
    fn register_swapped_elements(&mut self, node: P<Node>) {
        // `[a, b] = [b, a]`: the elements on the right are evaluated before any target is assigned.
        if node.kind() == Kind::BinaryExpression
            && node.as_binary_expression().operator_token().kind() == Kind::EqualsToken
        {
            let binary = node.as_binary_expression();
            let (left, right) = (binary.left(), binary.right());
            if left.kind() == Kind::ArrayLiteralExpression
                && right.kind() == Kind::ArrayLiteralExpression
            {
                let elements = right.as_array_literal_expression().elements().nodes();
                for element in elements {
                    self.register_expression_type(*element);
                }
            } else if left.kind() == Kind::ArrayLiteralExpression {
                // `[a, b] = array`: the array is held in a temporary the targets read from.
                self.register_expression_type(right);
            }
        }
    }
    /// An array binding pattern that reads the positions of an array or a tuple.
    fn register_array_pattern(&mut self, node: P<Node>) {
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let code = self.code.clone();
        let library = &self.host.library;
        let default_is_inert = |checker: &mut Checker, default| {
            code.runs_none(checker, default, array_targets, library)
        };
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if matches!(
            node.kind(),
            Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
        ) && let Some(pattern) = node
            .name()
            .filter(|n| n.kind() == Kind::ArrayBindingPattern)
            && let Some(source_type) = array_pattern_source(
                checker,
                node,
                records,
                array_targets,
                source,
                &checked.held_iterators.looped,
                &checked.set_iterators.loops,
            )
            && let Some(pattern_site) = crate::site::Site::of_tsrs_node(source, pattern)
        {
            let ty = source_type;
            // An array reads the same positions as a tuple does; a position past its length is
            // `undefined`, as `xs[i]` is. The match array of a `RegExp` is such an array.
            if ((arrays::is_fixed_tuple(ty)
                && array_pattern_reads_tuple(checker, pattern, ty, &default_is_inert))
                || (!arrays::is_fixed_tuple(ty)
                    && (arrays::is_canonical(ty, array_targets)
                        || records.is_regexp_match_array(ty))
                    && array_pattern_names_elements(
                        pattern,
                        Some((&mut *checker, &default_is_inert)),
                    )))
                && let Ok(value) = stored_type(
                    checker,
                    ty,
                    Position::Local,
                    udon_int,
                    array_targets,
                    source_shapes,
                    records,
                )
            {
                checked
                    .locals
                    .array_pattern_roots
                    .insert(pattern_site, value);
                // A tuple that is a record is read by the field of each position.
                if let Some(PayloadKind::Object(shape)) = value.payload {
                    let fields = &records.shapes[&shape].fields;
                    let positions = (0..fields.len())
                        .map_while(|index| {
                            let name = index.to_string();
                            fields.iter().find(|field| field.name == name)
                        })
                        .map(|field| field.ty)
                        .collect();
                    checked
                        .locals
                        .array_pattern_fields
                        .insert(pattern_site, positions);
                }
                if let Some(length) = super::super::tuple_rows::proved_length(
                    checker,
                    pattern,
                    ty,
                    &self.strict_presence,
                ) {
                    checked.tuple_pattern_roots.insert(pattern_site, length);
                }
                if !arrays::is_fixed_tuple(ty)
                    && let Some(rest) = array_pattern_rest(pattern)
                    && rest.global_pos().is_some()
                {
                    // The generated root's slice must be a copy without holes.
                    checked.host_calls.array_rest_patterns.insert(pattern_site);
                }
            }
        }
    }
    /// Gives the reason a local's type was refused, after the reasons its declaration can add.
    fn register_local_type_error(
        &mut self,
        node: P<Node>,
        name: P<Node>,
        start: u32,
        declared_ty: P<Type>,
        error: anyhow::Error,
    ) {
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        // The inferred `any` or `any[]` of `Array(n)` is refused here before the call is
        // lowered, so the call's own reason is the one to give. Only an `any` binding
        // takes it: an annotation, or a call such as `map` that changes the element
        // type, leaves a rejection that a type argument would not cure.
        let error = if names_any(checker, declared_ty, array_targets)
            && source_initializer(checker, node, array_targets).is_some_and(|initializer| {
                super::constructors::has_untyped_array_call(
                    checker,
                    self.host.core.array_constructor_symbol,
                    &self.host.library.array_untyped_call_signatures,
                    initializer,
                )
            }) {
            typeudon_hir::Unsupported::reject(super::UNTYPED_ARRAY_CALL)
        } else {
            // Why the initializer too: a binding declared `unknown`, or as a union
            // with no storage, is held as its initializer, whose type was refused.
            let held = node
                .initializer()
                .map(|initializer| checker.type_at(initializer));
            [Some(declared_ty), held]
                .into_iter()
                .flatten()
                .fold(error, |error, ty| {
                    crate::check::variants::name_tagged_union(checker, ty, records, udon_int, error)
                })
        };
        // Not the whole declaration: its initializer is a construct of its own that
        // can fail for another reason, and it is the binding's type that is rejected here.
        let end = name.global_end().unwrap_or(start);
        metadata_error.get_or_insert_with(|| {
            crate::hir::in_construct(
                error,
                "local",
                crate::hir::Origin {
                    start: tsrs_scanner::skip_trivia(source, start),
                    end,
                },
            )
        });
    }
    /// `target["1"]`, `target[1]` and `target["01"]` on a record or class instance whose property
    /// has that numeric-looking name. The reference is keyed by the key literal, the position a static access
    /// keys its property name at, and the access is recorded so that the normalization layer
    /// rewrites it to that static access. A tuple has its own positions (`register_tuple_element`).
    pub(super) fn register_integer_key_access(&mut self, node: P<Node>) {
        if node.kind() != Kind::ElementAccessExpression || node.question_dot_token().is_some() {
            return;
        }
        let access = node.as_element_access_expression();
        let argument = access.argument_expression();
        if !matches!(argument.kind(), Kind::StringLiteral | Kind::NumericLiteral) {
            return;
        }
        let text = argument.text();
        // Why not `__proto__`: a read of it answers the prototype, which is no property.
        // Why not a name that starts with `#`: printed as a static access it reads as a private
        // member, so the normalized program would not be the access the source wrote.
        if !(argument.kind() == Kind::StringLiteral && is_record_string_key(text)
            || argument.kind() == Kind::NumericLiteral)
        {
            return;
        }
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let source = self.input.text;
        let checker = &mut *self.checker;
        let receiver_type = checker.type_at(access.expression());
        let receiver_type = checker.get_non_nullable_type(receiver_type);
        if arrays::is_fixed_tuple(receiver_type) {
            return;
        }
        let Some(start) = argument.global_pos() else {
            return;
        };
        let name = argument.text();
        let key = SourceOffset(tsrs_scanner::skip_trivia(source, start));
        // `Class["1"]` names the static field of the class, whose storage is keyed by the
        // declaration like a static access by identifier (`register_property`).
        if access.expression().kind() == Kind::Identifier
            && let Some(receiver) = checker.symbol_at(access.expression())
            && let [class] = receiver.declarations()
            && self.input.class_declarations.contains(class)
            && let Some(declaration) =
                class
                    .as_class_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .find(|member| {
                        member.kind() == Kind::PropertyDeclaration
                            && member.modifier_flags().contains(ModifierFlags::Static)
                            && member.name().is_some_and(|field| field.text() == name)
                    })
            && let Some(field) = declaration.name()
            && let Some(identity) = field.global_pos()
        {
            if let Some(site) = crate::site::Site::of_tsrs_expr(source, argument) {
                self.checked.references.static_key_references.insert(
                    site,
                    SourceOffset(tsrs_scanner::skip_trivia(source, identity)),
                );
                self.checked.object_facts.integer_key_accesses.insert(site);
            }
            return;
        }
        let reference = if let Some(shape) = self
            .closed_index_records
            .get(&access.expression())
            .copied()
            .or_else(|| records.shape(checker, receiver_type, udon_int))
            && let Some(field) = records.shapes[&shape]
                .fields
                .iter()
                .find(|field| field.name == name)
        {
            ObjectFieldTarget {
                shape,
                field: field.identity,
            }
        } else if let Some((class, _, shape)) = source_shapes
            .iter()
            .find(|(_, expected, _)| *expected == receiver_type)
            && let Some(property) = checker.get_property_of_type_exported(receiver_type, name)
            && let [declaration] = property.declarations()
            && declaration.kind() == Kind::PropertyDeclaration
            && !declaration.modifier_flags().contains(ModifierFlags::Static)
            && declaration.parent() == Some(*class)
            && let Some((_, field)) = self
                .input
                .fields
                .iter()
                .chain(&self.input.all_fields)
                .find(|(seed, _)| seed == declaration)
        {
            ObjectFieldTarget {
                shape: *shape,
                field: crate::check::shape_member(*shape, *field),
            }
        } else {
            return;
        };
        // The read through the key is present when the type read through has no `undefined` for a
        // property that the layout made optional (as for a property access, `register_property`).
        if !records.replaceable.contains(&reference.shape)
            && !records.widened_declared_optional.contains(&reference.shape)
            && records.shapes.get(&reference.shape).is_some_and(|shape| {
                shape
                    .fields
                    .iter()
                    .any(|field| field.identity == reference.field && field.ty.undefined)
            })
        {
            // The declared type, as for a property access.
            if let Some(property) = checker.get_property_of_type_exported(receiver_type, name)
                && !property.flags().intersects(SymbolFlags::Optional)
                && !nullability::may_be_undefined(super::super::element_types::symbol_type(
                    checker, property,
                ))
            {
                self.checked.object_facts.present_key_reads.insert(key);
            }
        }
        self.checked
            .object_facts
            .object_field_references
            .insert(InstancePosition::authored(key.0), reference);
        if let Some(site) = crate::site::Site::of_tsrs_expr(source, argument) {
            self.checked.object_facts.integer_key_accesses.insert(site);
        }
    }
    /// `record[key]` for a finite `key`, on a record that has a
    /// field of each name. Retain the same targets when a field may be undefined:
    /// a read keeps the field's own presence state; the present-only dispatch still refuses it.
    pub(super) fn register_union_key_read(&mut self, node: P<Node>) {
        if node.kind() != Kind::ElementAccessExpression {
            return;
        }
        let guarded = node.question_dot_token().is_some();
        if guarded && value_flow::write_of(node).is_some() {
            return;
        }
        let access = node.as_element_access_expression();
        let argument = access.argument_expression();
        if matches!(argument.kind(), Kind::StringLiteral | Kind::NumericLiteral) {
            return;
        }
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let source = self.input.text;
        let checker = &mut *self.checker;
        let names = literal_keys::finite_string_keys(checker.type_at(argument));
        // A read of __proto__ answers the prototype, which is no property.
        if names
            .as_ref()
            .is_some_and(|names| names.contains(&"__proto__"))
        {
            return;
        }
        // A numeric delete or pattern write keeps its existing refusal; direct
        // assignment and update targets share the checked finite selection.
        if names.is_none()
            && value_flow::write_of(node).is_some_and(|write| write.deletes || !write.is_direct())
        {
            return;
        }
        let Some(receiver_type) = declared_types::declared_value(checker, access.expression())
        else {
            return;
        };
        let receiver_type = checker.get_non_nullable_type(receiver_type);
        if arrays::is_fixed_tuple(receiver_type) {
            return;
        }
        let Some(shape) = records.shape(checker, receiver_type, udon_int) else {
            return;
        };
        // An optional read is normalized under the receiver-presence test. Compose
        // that existing checked receiver with the complete declared record targets;
        // a narrower or differently represented receiver must not name these fields.
        if guarded
            && !super::super::mixed_reads::span(node, source)
                .and_then(|span| self.checked.erased.optional_receivers.get(&span))
                .is_some_and(|ty| ty.payload == Some(PayloadKind::Object(shape)))
        {
            return;
        }
        let Some(site) = crate::site::Site::of_tsrs_expr(source, argument) else {
            return;
        };
        let fields = &records.shapes[&shape].fields;
        let numeric = names.is_none();
        let write = numeric && value_flow::write_of(node).is_some();
        let keys: Vec<_> = if let Some(names) = names {
            names
                .into_iter()
                .map(|name| {
                    (
                        name.to_owned(),
                        crate::hir::Literal::String(name.to_owned()),
                    )
                })
                .collect()
        } else {
            if !value_flow::numeric_role(checker, argument) {
                return;
            }
            let actual = held_literal::property_choices(
                checker,
                &self.input.nodes,
                &mut self.invocation_names,
                argument,
            )
            .and_then(value_flow::numeric_properties);
            let declared_binding = wrappers::skip_outer_expressions(argument, wrappers::ANY).kind()
                == Kind::Identifier;
            let keys = match actual {
                Some(keys) => Some(keys),
                None if write || declared_binding => {
                    held_literal::numeric_declared_domain(checker, argument)
                }
                None => None,
            };
            let Some(keys) = keys.filter(|keys| keys.iter().all(|(_, number)| number.is_finite()))
            else {
                if let Some(field) = fields.first() {
                    self.checked.object_facts.union_key_reads.insert(
                        site,
                        UnionKeyFields::NumericKey {
                            member: field.name.clone(),
                            finite: false,
                        },
                    );
                }
                return;
            };
            keys.into_iter()
                .map(|(name, value)| (name, crate::hir::Literal::Number(value)))
                .collect()
        };
        if keys.is_empty() {
            return;
        }
        let write_direct =
            value_flow::write_of(node).is_some_and(|write| !write.deletes && write.is_direct());
        let mut targets = Vec::new();
        let mut undefined = None;
        let mut absent = Vec::new();
        for (name, literal) in &keys {
            let Some(field) = fields.iter().find(|field| field.name == *name) else {
                if numeric {
                    self.checked.object_facts.union_key_reads.insert(
                        site,
                        UnionKeyFields::NumericKey {
                            member: name.clone(),
                            finite: true,
                        },
                    );
                }
                return;
            };
            if field.ty.undefined && undefined.is_none() {
                undefined = Some(name.clone());
            }
            if write_direct && field.ty.undefined && !absent.contains(name) {
                absent.push(name.clone());
            }
            targets.push((
                literal.clone(),
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            ));
        }
        let fail_member = if write_direct && !absent.is_empty() {
            let deleted = self.input.nodes.iter().any(|&node| {
                node.kind() == Kind::DeleteExpression
                    && node.expression().is_none_or(|target| {
                        let target =
                            wrappers::skip_outer_expressions(target, wrappers::PARENTHESES);
                        target.kind() != Kind::PropertyAccessExpression
                            || target.name().is_some_and(|name| {
                                absent.iter().any(|member| name.text() == member)
                            })
                    })
            });
            if !deleted
                && self.held_records.record_members_present(
                    checker,
                    &self.input.nodes,
                    access.expression(),
                    &absent,
                )
            {
                None
            } else {
                absent.first().cloned().or_else(|| undefined.clone())
            }
        } else if write_direct {
            None
        } else {
            undefined.clone()
        };
        let key_kind = if numeric {
            crate::hir::ScalarKind::Number
        } else {
            crate::hir::ScalarKind::String
        };
        let fields = if let Some(member) = fail_member {
            UnionKeyFields::MayReadUndefined {
                key_kind,
                member,
                targets,
            }
        } else {
            UnionKeyFields::Present { key_kind, targets }
        };
        self.checked
            .object_facts
            .union_key_reads
            .insert(site, fields);
    }
    /// `tuple[0]` of a tuple whose elements differ in type reads the field named by the index. The
    /// reference is keyed by the index literal, which no enclosing access shares. Every other use
    /// of such a tuple that is not a plain value (a computed index, `length`, a destructuring
    /// pattern) is refused, because the record has no array behind it.
    pub(super) fn register_tuple_element(&mut self, node: P<Node>) {
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let code = self.code.clone();
        let library = &self.host.library;
        let default_is_inert = |checker: &mut Checker, default| {
            code.runs_none(checker, default, array_targets, library)
        };
        let checker = &mut *self.checker;
        let receiver = match node.kind() {
            Kind::ElementAccessExpression if node.question_dot_token().is_none() => {
                node.as_element_access_expression().expression()
            }
            // The checker gives a tuple's `length` no declaration; a method or property that
            // `Array` declares is read through its own declaration.
            Kind::PropertyAccessExpression
                if super::super::called_body::declared_symbol(checker, node)
                    .is_some_and(|symbol| symbol.declarations().is_empty()) =>
            {
                node.as_property_access_expression().expression()
            }
            Kind::VariableDeclaration
                if node
                    .name()
                    .is_some_and(|name| name.kind() == Kind::ArrayBindingPattern) =>
            {
                let Some(initializer) = node.initializer() else {
                    return;
                };
                initializer
            }
            // A pattern an element of a pattern holds reads the value of that element.
            Kind::BindingElement => {
                let Some(name) = node
                    .name()
                    .filter(|name| name.kind() == Kind::ArrayBindingPattern)
                else {
                    return;
                };
                name
            }
            _ => return,
        };
        let ty = checker.type_at(receiver);
        let ty = checker.get_non_nullable_type(ty);
        let optional = arrays::is_optional_tuple(ty) && arrays::is_heterogeneous_tuple(checker, ty);
        if !arrays::is_fixed_tuple(ty) && !optional {
            return;
        }
        let Some(shape) = records.shape(checker, ty, udon_int) else {
            return;
        };
        if matches!(
            node.kind(),
            Kind::VariableDeclaration | Kind::BindingElement
        ) && let Some(pattern) = node.name()
            && array_pattern_reads_tuple(checker, pattern, ty, &default_is_inert)
        {
            // The pattern reads the leading positions by name; `array_pattern_roots` carries the
            // record and the normalized reads name its fields.
            return;
        }
        if optional
            && node.kind() == Kind::PropertyAccessExpression
            && let Some(start) = node.as_property_access_expression().name().global_pos()
            && let Some(field) = records.shapes[&shape]
                .fields
                .iter()
                .find(|field| field.role == FieldRole::TupleLength)
        {
            // The length is a field the literal initialized, since it depends on the value.
            self.checked.object_facts.object_field_references.insert(
                InstancePosition::authored(tsrs_scanner::skip_trivia(self.input.text, start)),
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            );
            return;
        }
        if node.kind() == Kind::PropertyAccessExpression
            && receiver.kind() == Kind::Identifier
            && let Some(reference) = crate::site::Site::of_tsrs_expr(self.input.text, node)
        {
            // The length is part of the tuple's type. Only a name is replaced, so no receiver
            // evaluation is dropped.
            self.checked.references.global_number_references.insert(
                reference,
                ty.target()
                    .map_or(0, |target| target.as_tuple_type().fixed_length())
                    as f64,
            );
            return;
        }
        if optional
            && node.kind() == Kind::ElementAccessExpression
            && let Some(write) = value_flow::write_of(node)
            && let Some(position) = node
                .as_element_access_expression()
                .argument_expression()
                .text()
                .parse::<usize>()
                .ok()
            && position
                >= ty
                    .target()
                    .map_or(0, |target| target.as_tuple_type().min_length())
            && !(write.is_direct()
                && !write.reads
                && write.value.is_some()
                && node.parent() == Some(write.node)
                && records.shapes[&shape]
                    .fields
                    .get(position)
                    .is_some_and(|field| {
                        records.shapes[&shape]
                            .writable_tuple_tail(field.identity)
                            .is_some()
                    }))
        {
            // Only the sole optional tail can be filled unconditionally without
            // creating holes or shortening a longer prefix.
            let rest = arrays::is_rest_record(checker, ty);
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(if rest {
                    "a position of the rest of a tuple whose elements differ in type cannot be written: the tuple's length would stop matching its elements"
                } else {
                    "an optional position of a tuple whose elements differ in type cannot be written: the tuple's length would stop matching its elements"
                })
            });
            return;
        }
        if arrays::is_rest_record(checker, ty)
            && node.kind() == Kind::ElementAccessExpression
            && let argument = node.as_element_access_expression().argument_expression()
            && argument.kind() == Kind::NumericLiteral
            && let Ok(index) = argument.text().parse::<usize>()
            && let Some(leading) = crate::type_arguments(checker, ty).len().checked_sub(1)
            && index >= leading
            && let Some(field) = records.shapes[&shape]
                .fields
                .iter()
                .find(|field| field.role == FieldRole::TupleRest)
            && let Some(start) = argument.global_pos()
        {
            // Writes were refused above: a position at or after the rest changes the length.
            let key = InstancePosition::authored(tsrs_scanner::skip_trivia(self.input.text, start));
            self.checked.object_facts.object_field_references.insert(
                key,
                ObjectFieldTarget {
                    shape,
                    field: field.identity,
                },
            );
            self.checked
                .object_facts
                .rest_tuple_reads
                .insert(key, index - leading);
            return;
        }
        let position = (node.kind() == Kind::ElementAccessExpression)
            .then(|| node.as_element_access_expression().argument_expression())
            .filter(|argument| argument.kind() == Kind::NumericLiteral)
            .and_then(|argument| {
                let field = records.shapes[&shape]
                    .fields
                    .iter()
                    .find(|field| field.name == argument.text())?;
                Some((argument, field.identity))
            });
        let Some((argument, field)) = position else {
            self.metadata_error.get_or_insert_with(|| {
                typeudon_hir::Unsupported::reject(
                    "a tuple whose elements differ in type is read and written only at a constant position of it; a computed index, `length` of a computed receiver and a destructuring pattern other than identifiers are not supported",
                )
            });
            return;
        };
        if let Some(start) = argument.global_pos() {
            self.checked.object_facts.object_field_references.insert(
                InstancePosition::authored(tsrs_scanner::skip_trivia(self.input.text, start)),
                ObjectFieldTarget { shape, field },
            );
        }
    }
    pub(super) fn register_record_literals(&mut self, node: P<Node>) {
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let array_fill = self.host.library.array_fill;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        if node.kind() == Kind::SpreadAssignment {
            let ty = checker.type_at(node.expression().unwrap());
            let ty = checker.get_non_nullable_type(ty);
            // Why optional properties are admitted: a property only some records of a shared layout
            // list, or one declared optional, is absent from the objects built without it, and the
            // lowering copies a spread's property only where the source object has it.
            if node.parent().is_some_and(|literal| {
                literal.kind() == Kind::ObjectLiteralExpression
                    && !crate::check::is_written(literal)
            }) && let Some(site) = crate::site::Site::of_tsrs_node(source, node)
            {
                if let Some(union) = records.spread_union(node) {
                    checked
                        .object_facts
                        .record_spreads
                        .insert(site, SpreadSource::Record(union.shape));
                    for &(leaf, shape) in &union.arms {
                        if let Some(site) = crate::site::Site::of_tsrs_expr(source, leaf) {
                            checked.object_facts.spread_arm_shapes.insert(site, shape);
                        }
                    }
                } else if let Some(shape) = records
                    .literal_or_spread_shape(node)
                    .or_else(|| records.shape(checker, ty, udon_int))
                {
                    checked
                        .object_facts
                        .record_spreads
                        .insert(site, SpreadSource::Record(shape));
                } else if let Some(projection) = self.listings.spread(
                    checker,
                    self.project,
                    self.input,
                    node.expression().unwrap(),
                ) {
                    checked.object_facts.record_spreads.insert(site, projection);
                }
            }
        }
        if node.kind() == Kind::ObjectLiteralExpression {
            // The implied binding-pattern context can make present literal
            // properties optional. Retain the literal's own initialized slots.
            let binding_initializer = node.parent().is_some_and(|parent| {
                matches!(
                    parent.kind(),
                    Kind::VariableDeclaration | Kind::BindingElement
                ) && parent
                    .name()
                    .is_some_and(|name| name.kind() == Kind::ObjectBindingPattern)
            });
            let ty = if binding_initializer || self.input.structural_arguments.contains(&node) {
                checker.type_at(node)
            } else if under_satisfies(node)
                && checker
                    .get_contextual_type_exported(node, ContextFlags::None)
                    .is_some_and(|context| records::is_mapped(present_context_type(context)))
            {
                // Why the literal's own type: `satisfies Partial<T>` only checks the literal, and
                // the expression keeps the properties it wrote as required, so a call that expects
                // them required must not receive the optional layout of the mapped context.
                checker.type_at(node)
            } else if names_stringify_argument(node)
                && resolves_to_stringify(
                    checker,
                    node,
                    &self.host.library.json_stringify_declarations,
                )
            {
                // Why the literal's own type: the parameter of `JSON.stringify` is `any`, which
                // has no layout; the text is written from the literal's own properties.
                checker.type_at(node)
            } else if opaque_declared_initializer_record_type(checker, node, records, udon_int)
                .is_some()
            {
                checker.type_at(node)
            } else {
                allocations::filled_value_context(checker, array_fill, node)
                    .or_else(|| checker.get_contextual_type_exported(node, ContextFlags::None))
                    .map(present_context_type)
                    .map(|context| written_for(checker, node, context))
                    // A flow-narrowed nullish receiver supplies no aggregate
                    // payload context (for example, cache ?? [0] after reset).
                    .filter(|ty| !nullability::is_nullish(*ty))
                    .unwrap_or_else(|| checker.type_at(node))
            };
            let ty = crate::check::element_types::node_type(node).unwrap_or(ty);
            let shape = self
                .closed_index_records
                .get(&node)
                .copied()
                .or_else(|| records.local_stored_literal(node))
                .or_else(|| records.literal_or_spread_shape(node))
                .or_else(|| records.shape(checker, ty, udon_int))
                .or_else(|| {
                    // A union context can select one literal carrier without itself
                    // having a layout. Keep contextual typing, then use that carrier.
                    if ty.flags() == TypeFlags::Union {
                        let literal_ty = checker.type_at(node);
                        // Why the one record the literal is assignable to: a union of objects holds
                        // the literal under that record's layout, and the literal's own type has
                        // only the properties written.
                        if records.object_union(ty) {
                            return match records
                                .checked_object_union_literal_layout(checker, node, ty, udon_int)
                            {
                                Ok(shape) => shape,
                                Err(error) => {
                                    self.metadata_error.get_or_insert(error);
                                    None
                                }
                            };
                        }
                        let literal_ty = records.literal_arm(checker, node).unwrap_or(literal_ty);
                        records.shape(checker, literal_ty, udon_int)
                    } else if under_satisfies(node) {
                        // `satisfies` only checks the literal against its context, which may be a
                        // class without a record layout: the expression keeps the literal's own type.
                        let literal_ty = checker.type_at(node);
                        records.shape(checker, literal_ty, udon_int)
                    } else {
                        None
                    }
                });
            if shape.is_none() && records.interface_view(ty).is_some() {
                // Why a refusal and not a record: an interface view dispatches to the classes the
                // program constructs, and a literal with methods is none of them.
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "an object literal cannot stand for an interface that declares methods or that classes implement; construct a class that implements the interface",
                    )
                });
            }
            // Why not a literal that is an assignment target: the parse has no expression there
            // (a pattern), and the lowering refuses the assignment before any read of the fact.
            if let Some(shape) = shape
                && !crate::check::is_written(node)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            {
                checked.object_facts.record_literals.insert(site, shape);
            }
        }
    }
    /// Records the reference of `node`, by which the stale-narrowing walk tells the store that
    /// narrowed it from a later one.
    fn record_reference(&mut self, node: P<Node>) {
        use crate::check::mixed_reads::{read_span, reference};
        if let Some(read) = read_span(node, self.input.text) {
            let reference = reference(self.checker, node, &self.checked.reference_numbers);
            self.checked.read_references.insert(read, reference);
        }
    }

    /// A read of a variable declared `unknown` where TypeScript has narrowed it by `typeof` to
    /// `number`, `string` or `boolean`. Whether the test still holds is `stale_narrowings`' to say.
    pub(super) fn register_opaque_narrowing(&mut self, node: P<Node>) {
        let checker = &mut *self.checker;
        if node.kind() != Kind::Identifier
            // Only a read the parse has as a variable: not a declaration's own name, which takes
            // the narrowed type of its initializer, a property name, or a `typeof` in a type.
            || !tsrs_ast::is_expression_node(node)
            || tsrs_ast::is_part_of_type_query(node)
            || node.parent().is_some_and(|parent| {
                parent.kind() == Kind::PropertyAccessExpression && parent.name() == Some(node)
            })
            || crate::check::is_written(node)
            || node
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::TypeOfExpression)
        {
            return;
        }
        let Some(symbol) = checker.symbol_at(node) else {
            return;
        };
        // A completed element type already gives the binding its storage kind.
        // Comparing a raw declaration with an effective read invents an unbox
        // even when the read still carries the scalar's absence flags.
        let declared = crate::check::element_types::symbol_type(checker, symbol);
        let beside_function = declared.flags().intersects(TypeFlags::Union)
            && crate::check::types::function_or_primitive(checker, declared).is_some();
        if !beside_function && !declared.flags().intersects(TypeFlags::Unknown) {
            return;
        }
        let checker = &mut *self.checker;
        let narrowed = checker.type_at(node);
        if beside_function
            && let Some((index, false)) = self.project.function_tags.view_of(narrowed)
        {
            // The box holds the function's object, which a call reads out.
            if let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, node) {
                let view =
                    crate::hir::ViewId(self.project.function_tags.view_declarations[index].1.0);
                self.checked.arrays.opaque_functions.insert(site, view);
                self.record_reference(node);
            }
            return;
        }
        let mut flags = narrowed.flags();
        // `"a" | "b"` is what `typeof` leaves of a literal union: each member is the same kind.
        if beside_function && flags == TypeFlags::Union {
            let first = narrowed.types()[0].flags();
            if narrowed
                .types()
                .iter()
                .all(|member| member.flags() == first)
            {
                flags = first;
            }
        }
        // Why literals too beside a function: the box holds no literal's own storage, which a
        // comparison of a `const` narrowed by its initializer needs.
        let kind = if flags == TypeFlags::Number
            || beside_function && flags == TypeFlags::NumberLiteral
        {
            ScalarKind::Number
        } else if flags == TypeFlags::String || beside_function && flags == TypeFlags::StringLiteral
        {
            ScalarKind::String
        } else if flags.intersects(TypeFlags::Boolean)
            || beside_function && flags == TypeFlags::BooleanLiteral
        {
            ScalarKind::Boolean
        } else {
            return;
        };
        if let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, node) {
            self.checked.arrays.opaque_narrowed.insert(site, kind);
            self.record_reference(node);
        }
    }
    /// A once-only transfer can build the record at the read. If the source is
    /// still observable, all its holders must use the record from allocation.
    pub(super) fn register_tuple_conversions(&mut self) {
        let checker = &mut *self.checker;
        let source = self.input.text;
        let mut candidates = Vec::new();
        let refusal = || {
            typeudon_hir::Unsupported::reject(
                "a tuple of one element type is converted to a tuple whose positions differ in type only from a `const` variable that nothing else names, read once outside any loop or function: the two would be separate objects, and a write through one would not show in the other",
            )
        };
        for &node in &self.input.nodes {
            let held = matches!(
                node.kind(),
                Kind::CallExpression
                    | Kind::PropertyAccessExpression
                    | Kind::ElementAccessExpression
            );
            if node.kind() != Kind::Identifier && !held {
                continue;
            }
            let symbol = if held {
                None
            } else {
                let Some(symbol) = super::use_symbol(checker, node) else {
                    continue;
                };
                Some(symbol)
            };
            if node.parent().is_some_and(|parent| {
                parent.kind() == Kind::VariableDeclaration && parent.name() == Some(node)
            }) {
                continue;
            }
            if symbol
                .is_some_and(|symbol| tuple_rows::declared_primitive(checker, symbol).is_some())
            {
                continue;
            }
            // Why every wrapper is walked: assertions, non-null assertions and `satisfies` are all
            // erased, so the value reaches the outermost one unchanged, and only the type of that
            // expression and the position it feeds say what it is read as.
            let outer = wrappers::outer(node, wrappers::ANY);
            let wrapped = outer != wrappers::outer(node, wrappers::PARENTHESES);
            let ty = checker.type_at(node);
            if !arrays::is_fixed_tuple(ty) || arrays::is_heterogeneous_tuple(checker, ty) {
                continue;
            }
            let consumer = checker
                .get_contextual_type_exported(outer, ContextFlags::None)
                .map(|context| checker.get_non_nullable_type(context));
            let outer_type = checker.type_at(outer);
            let context = if wrapped && arrays::is_heterogeneous_tuple(checker, outer_type) {
                outer_type
            } else if let Some(context) =
                consumer.filter(|&ty| arrays::is_heterogeneous_tuple(checker, ty))
            {
                context
            } else {
                continue;
            };
            if arrays::is_rest_record(checker, context) {
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "a tuple of one element type cannot be converted to a tuple with a rest element whose type differs from its leading elements",
                    )
                });
                continue;
            }
            let Some(shape) = self
                .project
                .records
                .shape(checker, context, self.host.core.udon_int)
            else {
                // A pattern can supply a contextual tuple without storing a record.
                // An erased wrapper still needs a proven destination.
                if wrapped {
                    self.metadata_error.get_or_insert_with(refusal);
                }
                continue;
            };
            candidates.push(TupleCandidate {
                node,
                symbol,
                shape,
                context,
                wrapped,
                length: crate::type_arguments(checker, ty).len(),
            });
        }
        if candidates.is_empty() {
            return;
        }
        let mut objects = value_flow::HeldObjects::with_behaviour_storage(
            checker,
            &self.input.nodes,
            source,
            &self.checked.object_facts,
            &self.input.fields,
            &self.checked.project_calls,
        );
        let selection = TupleSelection {
            input: self.input,
            nodes: &self.input.nodes,
            source,
            checked: self.checked,
            host: self.host,
            project: self.project,
        };
        let Some(plans) = selection.plan(checker, &mut objects, &candidates) else {
            self.metadata_error.get_or_insert_with(refusal);
            return;
        };
        for plan in plans {
            match plan {
                TuplePlan::Transfer(site, conversion) => {
                    self.checked
                        .object_facts
                        .tuple_conversions
                        .insert(site, conversion);
                }
                TuplePlan::Direct(plan) => plan.apply(self.checked),
            }
        }
    }
    /// An operand that ECMAScript converts to text and whose type is an array of numbers: the
    /// text is its `join()`, which the lowering writes as the loop of `join` in front of the
    /// statement.
    pub(super) fn register_array_text(&mut self, node: P<Node>) {
        for text in crate::check::conversion_members::text_operands(self.checker, self.host, node) {
            if text.array {
                self.register_array_text_operand(text.operand);
            }
            if let Some(default_hint) = text.object_hint {
                self.register_object_text_operand(text.operand, default_hint);
            }
        }
    }

    /// An operand that is an instance of a project class whose `toString(): string` is declared by
    /// the class or one it extends, and that ECMAScript converts to text: a template substitution
    /// or the argument of `String(...)` (the hint "string", which asks `toString` first), or, with
    /// `default_hint`, an operand of a `+` whose other operand is a string (the hint "default",
    /// which asks `valueOf` first: it is `Object.prototype.valueOf` and returns the object itself,
    /// so `toString` answers, unless the class or one below it declares `valueOf`). Both hints
    /// first consult `Symbol.toPrimitive`. The call is recorded like a method call on the operand:
    /// a class that is kept in a hierarchy answers it through the class table, so the `toString`
    /// of the class that was built runs. Why every class below is asked too: the hint of the
    /// conversion is decided by the members of the built class, not of the declared type.
    fn register_object_text_operand(&mut self, operand: P<Node>, default_hint: bool) {
        let checker = &mut *self.checker;
        let ty = super::super::element_types::type_at(checker, operand);
        let (class, target_ty, shape) = if let Some((class, expected, shape)) = self
            .project
            .source_shapes
            .iter()
            .find(|(_, expected, _)| *expected == ty)
        {
            (*class, *expected, *shape)
        } else if let Some(shape) = self.project.records.regexp_value_shape_of(ty)
            && let Some((class, expected, _)) = self
                .project
                .source_shapes
                .iter()
                .find(|(_, _, candidate)| *candidate == shape)
        {
            (*class, *expected, shape)
        } else {
            self.register_caught_text_operand(operand, default_hint);
            return;
        };
        let below: Vec<P<Type>> = self
            .project
            .source_shapes
            .iter()
            .filter(|(sub, _, _)| *sub != class && self.project.declares_for(*sub, Some(class)))
            .map(|(_, below, _)| *below)
            .collect();
        let Some(declaration) = crate::check::conversion_members::to_string_method(
            checker,
            &self.host.library.object_conversion,
            target_ty,
            &below,
            default_hint,
            |owner| self.project.declares_for(class, owner),
        ) else {
            if default_hint {
                self.register_default_primitive_operand(operand, class, target_ty, shape);
            }
            return;
        };
        // A value typed by a base of an admitted hierarchy holds the class that was built: the view of
        // the base answers, as for a call of the method.
        if self.project.views.check_text_call(
            checker,
            &declaration,
            operand,
            &self.project.records,
            self.input.text,
            self.checked,
        ) {
            return;
        }
        // Why a refusal by silence: a viewed base holds the class that was built, which only the
        // view answers; the static call below would run the declared type's `toString`.
        if self.project.records.view_types.contains_key(&target_ty) {
            return;
        }
        let Some(name) = declaration.name() else {
            return;
        };
        if let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, operand)
            && let Some(method) = name.global_pos()
        {
            self.checked.project_calls.template_text_methods.insert(
                site,
                ObjectMethodTarget {
                    shape,
                    method: crate::check::inheritance::member_identity(
                        class,
                        shape,
                        declaration,
                        tsrs_scanner::skip_trivia(self.input.text, method),
                    ),
                },
            );
        }
    }
    /// Propose an ordinary conversion contract from a lexical catch's
    /// actual authored throw sites. The resolved HIR exception-flow solver
    /// must separately prove every reaching reason has that exact class.
    fn register_caught_text_operand(&mut self, operand: P<Node>, default_hint: bool) {
        let checker = &mut *self.checker;
        let inner = wrappers::skip_outer_expressions(operand, wrappers::ANY);
        let Some(symbol) = checker.symbol_at(inner) else {
            return;
        };
        let Some(declaration) = symbol.value_declaration() else {
            return;
        };
        let Some(catch) = declaration
            .parent()
            .filter(|parent| parent.kind() == Kind::CatchClause)
        else {
            return;
        };
        let candidates = self.caught_conversion_candidates.get_or_init(|| {
            crate::check::conversion_members::CaughtCandidates::collect(
                checker,
                &self.input.source_nodes,
                &self.input.nodes,
                self.project,
                &mut self.calls,
            )
        });
        let Some(crate::check::conversion_members::ClassCandidate { class, ty, shape }) =
            candidates.candidate(catch)
        else {
            return;
        };
        // The packet projection names a concrete layout, never a declared
        // view that could hide a different actual object.
        if self.project.records.view_types.contains_key(&ty) {
            return;
        }
        let declared_by = |owner| self.project.declares_for(class, owner);
        let conversion = &self.host.library.object_conversion;
        let method = if default_hint {
            crate::check::conversion_members::default_primitive_method(
                checker,
                conversion,
                ty,
                declared_by,
            )
            .map(|(method, _)| method)
        } else {
            crate::check::conversion_members::to_string_method(
                checker,
                conversion,
                ty,
                &[],
                false,
                declared_by,
            )
        };
        let Some(declaration) = method else {
            return;
        };
        let Some(method) = declaration
            .name()
            .and_then(|name| super::super::views::offset(name, self.input.text).ok())
        else {
            return;
        };
        if let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, operand) {
            self.checked.project_calls.template_text_methods.insert(
                site,
                ObjectMethodTarget {
                    shape,
                    method: crate::check::inheritance::member_identity(
                        class,
                        shape,
                        declaration,
                        method,
                    ),
                },
            );
        }
    }

    /// The default hint can select different ordinary methods in different
    /// built classes. Reuse the checked class view's actual implementation
    /// census, and give its existing dispatch table a primitive-result member.
    fn register_default_primitive_operand(
        &mut self,
        operand: P<Node>,
        class: P<Node>,
        ty: P<Type>,
        shape: ShapeId,
    ) {
        use crate::hir::{FunctionId, ReturnKind, ViewMember, ViewMemberId, ViewTarget};
        let Some(site) = crate::site::Site::of_tsrs_expr(self.input.text, operand) else {
            return;
        };
        let select = |checker: &mut Checker, owner, actual, shape| {
            let (method, result) = crate::check::conversion_members::default_primitive_method(
                checker,
                &self.host.library.object_conversion,
                actual,
                |declared| self.project.declares_for(owner, declared),
            )?;
            let authored = super::super::views::offset(method.name()?, self.input.text).ok()?;
            Some((
                FunctionId(crate::check::inheritance::member_identity(
                    owner, shape, method, authored,
                )),
                result,
            ))
        };
        let Some(&view) = self.project.records.view_types.get(&ty) else {
            // Without a class view there must not be a distinct actual
            // descendant: a concrete declaration cannot stand for its receiver.
            if self
                .project
                .source_shapes
                .iter()
                .any(|(sub, _, _)| *sub != class && self.project.declares_for(*sub, Some(class)))
            {
                return;
            }
            let Some((method, _)) = select(self.checker, class, ty, shape) else {
                return;
            };
            self.checked.project_calls.template_text_methods.insert(
                site,
                ObjectMethodTarget {
                    shape,
                    method: method.0,
                },
            );
            return;
        };
        let facts = &mut self.checked.view_facts;
        if self
            .checked
            .object_facts
            .owner_reference_views
            .contains_key(&view)
            || !facts.class_views.contains_key(&view)
        {
            return;
        }
        let Some(implementation) = facts.views.get(&view) else {
            return;
        };
        let mut selected = Vec::new();
        let mut joined: Option<ValueType> = None;
        for shape in implementation.implementations.keys().copied() {
            let Some((owner, actual, _)) = self
                .project
                .source_shapes
                .iter()
                .find(|(_, _, id)| *id == shape)
            else {
                return;
            };
            let Some((method, result)) = select(self.checker, *owner, *actual, shape) else {
                return;
            };
            let Some(result) = joined.map_or(Some(result), |previous| previous.join(result).ok())
            else {
                return;
            };
            joined = Some(result);
            selected.push((shape, method));
        }
        let Some(result) = joined else {
            return;
        };
        let (Ok(start), Some(end)) = (
            super::super::views::offset(operand, self.input.text),
            operand.global_end(),
        ) else {
            return;
        };
        if let Some(member) = facts.class_views[&view].primitive_members.iter().copied().find(|member| {
            matches!(implementation.members.get(member), Some(ViewMember::Method { result: ReturnKind::Value(held), .. }) if *held == result)
                && selected.iter().all(|(shape, method)| implementation.implementations[shape].get(member) == Some(&ViewTarget::Method(*method)))
        }) {
            facts.text_view_calls.insert(crate::site::InstanceSpan::authored(start, end), (view, member));
            return;
        }
        let member = ViewMemberId(crate::site::checker_offset(start));
        let function = FunctionId(facts.next_synthetic);
        let Some(next) = facts.next_synthetic.checked_add(1) else {
            return;
        };
        let implementation = facts.views.get_mut(&view).unwrap();
        if implementation.members.contains_key(&member) {
            return;
        }
        facts.next_synthetic = next;
        implementation.members.insert(
            member,
            ViewMember::Method {
                parameters: Vec::new(),
                rest: false,
                result: ReturnKind::Value(result),
                function,
                function_value: false,
                present: None,
            },
        );
        for (shape, method) in selected {
            implementation
                .implementations
                .get_mut(&shape)
                .unwrap()
                .insert(member, ViewTarget::Method(method));
        }
        facts
            .class_views
            .get_mut(&view)
            .unwrap()
            .primitive_members
            .insert(member);
        facts.text_view_calls.insert(
            crate::site::InstanceSpan::authored(start, end),
            (view, member),
        );
    }

    /// The text of one operand, when it is an array of numbers or a typed array.
    pub(super) fn register_array_text_operand(&mut self, operand: P<Node>) {
        // Why the view first: a proven parameter's text is its class's `join`, as a typed
        // array operand's is below, although its written type is the interface's.
        if let Some(value) = self
            .project
            .records
            .array_like_expression(self.checker, operand)
            && let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end())
        {
            self.checked.host_calls.array_text_sites.insert(
                crate::site::InstanceSpan::authored(
                    tsrs_scanner::skip_trivia(self.input.text, start),
                    end,
                ),
                ArrayCallback {
                    method: ArrayCallbackMethod::Join,
                    array: value,
                    element: ValueType::plain(ScalarKind::Number),
                    result: None,
                    require_dense: false,
                    excludes_undefined: false,
                    result_excludes_undefined: false,
                    result_admits_undefined: false,
                },
            );
            return;
        }
        {
            let ty = super::super::element_types::type_at(self.checker, operand);
            let fact = match array_kind(
                self.checker,
                ty,
                self.host.core.array_targets,
                self.host.core.udon_int,
                &self.project.source_shapes,
                &self.project.records,
            ) {
                Ok(
                    kind @ (ArrayElementKind::Scalar(ScalarKind::Number)
                    | ArrayElementKind::NullHoles(ScalarKind::Number)
                    | ArrayElementKind::NullableScalar(ScalarKind::Number)),
                ) => (
                    ValueType::array(kind),
                    ValueType {
                        null: kind.null_holes() || kind.null_payload(),
                        ..kind.value_type()
                    },
                ),
                Ok(_) => return,
                Err(_) => match stored_type(
                    self.checker,
                    ty,
                    Position::Local,
                    self.host.core.udon_int,
                    self.host.core.array_targets,
                    &self.project.source_shapes,
                    &self.project.records,
                ) {
                    Ok(value)
                        if !value.nullable()
                            && matches!(value.payload, Some(PayloadKind::TypedArray(_))) =>
                    {
                        (value, ValueType::plain(ScalarKind::Number))
                    }
                    _ => return,
                },
            };
            let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end()) else {
                return;
            };
            let start = tsrs_scanner::skip_trivia(self.input.text, start);
            self.checked.host_calls.array_text_sites.insert(
                crate::site::InstanceSpan::authored(start, end),
                ArrayCallback {
                    method: ArrayCallbackMethod::Join,
                    array: fact.0,
                    element: fact.1,
                    result: None,
                    require_dense: false,
                    excludes_undefined: false,
                    result_excludes_undefined: false,
                    result_admits_undefined: false,
                },
            );
        }
    }
    /// A fixed tuple spread into the arguments of a call or `new`: the lowering passes its
    /// positions one by one. A tuple that is not a variable (a call result, a field) is read into a
    /// constant first, so its type is recorded as that of a spilled operand. Why a position read
    /// is the spread: the reads follow one another, so nothing runs between them.
    /// Returns whether the call needs an ordered binding for a fixed tuple.
    pub(super) fn register_call_tuple_spreads(&mut self, node: P<Node>) -> bool {
        if !matches!(node.kind(), Kind::CallExpression | Kind::NewExpression) {
            return false;
        }
        let mut spills_fixed_tuple = false;
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let source_shapes = &self.project.source_shapes;
        let source = self.input.text;
        let checker = &mut *self.checker;
        for (index, argument) in node.arguments().iter().enumerate() {
            if argument.kind() != Kind::SpreadElement {
                continue;
            }
            let Some(operand) = argument.expression() else {
                continue;
            };
            let last = index + 1 == node.arguments().len();
            // Why not a literal: its elements are the arguments already, and the rest-parameter
            // spread reads them as written.
            let mut inner = operand;
            inner = wrappers::skip_outer_expressions(inner, wrappers::PARENTHESES);
            if inner.kind() == Kind::ArrayLiteralExpression {
                continue;
            }
            let ty = checker.type_at(operand);
            let ty = checker.get_non_nullable_type(ty);
            if arrays::is_rest_record(checker, ty) {
                // Why a refusal: the lowering reads the leading positions one by one and has no
                // read of the array behind the rest.
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "a tuple with a rest element whose type differs from its leading elements cannot be spread",
                    )
                });
                continue;
            }
            // A tuple carried by an array that starts before the callee's rest parameter: the
            // positions up to it are read one by one and the array from there on fills the rest
            // parameter. Why a variable and the last argument: the array is read once per
            // position and for the tail, and what follows would stand at a position that depends
            // on its length.
            let signature = checker.get_resolved_signature_exported(node);
            let has_rest = signature.has_rest_parameter();
            let before_rest = if last
                && has_rest
                && operand.kind() == Kind::Identifier
                && arrays::is_array_tuple(checker, ty)
            {
                shared_writes::spread_parameters(checker, node, index)
                    .and_then(|filled| {
                        (signature.parameters().len() - 1).checked_sub(*filled.start())
                    })
                    .filter(|&fixed| fixed > 0)
            } else {
                None
            };
            // Why the body: the elements past the leading ones reach every parameter the function
            // that runs has, and an override may have others than the signature called.
            if (before_rest.is_some() || last && !has_rest && arrays::is_rest_tuple(ty))
                && self
                    .calls
                    .of(checker, &self.input.source_nodes, node)
                    .is_none_or(|body| signature.declaration() != Some(body))
            {
                self.metadata_error.get_or_insert_with(|| {
                    typeudon_hir::Unsupported::reject(
                        "a tuple whose length is not fixed is spread only into a function known to be the one that runs: pass the elements one by one, or call a function or method that nothing overrides",
                    )
                });
                continue;
            }
            if let Some(fixed) = before_rest
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, operand)
            {
                self.checked
                    .host_calls
                    .rest_call_tuple_spreads
                    .insert(site, fixed);
                continue;
            }
            // Why a tuple with optional positions needs the last argument and a callee without a
            // rest parameter: its length is a value, so what follows it would stand at a position
            // that depends on it, and a rest array would collect the positions that are absent.
            let optional = arrays::is_optional_tuple(ty);
            let host = if optional {
                if !last || has_rest {
                    continue;
                }
                signature
                    .declaration()
                    .is_some_and(unity_storage::is_host_or_library)
            } else {
                // One that may be shorter or longer is spread as the array it is.
                if !arrays::is_fixed_tuple(ty)
                    || !tuple_rows::keeps_length(operand, ty, &self.strict_presence)
                {
                    continue;
                }
                false
            };
            let (Some(start), Some(end), Some(key)) = (
                operand.global_pos(),
                operand.global_end(),
                crate::site::Site::of_tsrs_expr(source, operand),
            ) else {
                continue;
            };
            let start = tsrs_scanner::skip_trivia(source, start);
            if optional && !arrays::is_heterogeneous_tuple(checker, ty) {
                if host
                    && !arrays::is_rest_tuple(ty)
                    && let Some(length) =
                        tuple_rows::held_length(checker, &self.local_uses, operand)
                {
                    self.checked
                        .host_calls
                        .call_tuple_spreads
                        .insert(key, length);
                    continue;
                }
                // Why every parameter it can fill and not its length: an absent position reads as
                // `undefined`, which an omitted argument is.
                let Some(filled) = shared_writes::spread_parameters(checker, node, index) else {
                    continue;
                };
                let positions = filled.count();
                self.checked
                    .host_calls
                    .optional_call_tuple_spreads
                    .insert(key, positions);
            } else if arrays::is_heterogeneous_tuple(checker, ty) {
                let Some(shape) = records.shape(checker, ty, udon_int) else {
                    continue;
                };
                let required = ty
                    .target()
                    .map_or(0, |target| target.as_tuple_type().min_length());
                self.checked
                    .object_facts
                    .tuple_spreads
                    .insert(key, TupleSpread { shape, required });
            } else {
                let length = ty
                    .target()
                    .map_or(0, |target| target.as_tuple_type().fixed_length());
                self.checked
                    .host_calls
                    .call_tuple_spreads
                    .insert(key, length);
            }
            if operand.kind() != Kind::Identifier
                && arrays::is_fixed_tuple(ty)
                && let (Some(from), Some(to)) = (operand.global_pos(), operand.global_end())
            {
                spills_fixed_tuple = true;
                // Why the position types: a constant reads each position before an argument
                // that runs code after the spread, which could write the tuple.
                let from = tsrs_scanner::skip_trivia(source, from);
                for (position, element) in crate::type_arguments(checker, ty)
                    .to_vec()
                    .into_iter()
                    .enumerate()
                {
                    if let Ok(value) = stored_type(
                        checker,
                        element,
                        Position::Signature,
                        udon_int,
                        array_targets,
                        source_shapes,
                        records,
                    ) {
                        self.checked
                            .erased
                            .spilled_operands
                            .insert(super::super::tuple_position_span(from, to, position), value);
                    }
                }
            }
            if operand.kind() != Kind::Identifier {
                // Start below the call. The first ancestor then records its
                // receiver and earlier arguments before the surrounding operands.
                super::super::operand_types::record_operands(
                    checker,
                    *argument,
                    udon_int,
                    array_targets,
                    source_shapes,
                    records,
                    source,
                    self.checked,
                );
            }
            if operand.kind() != Kind::Identifier
                && let Ok(value) = stored_type(
                    checker,
                    ty,
                    Position::Signature,
                    udon_int,
                    array_targets,
                    source_shapes,
                    records,
                )
            {
                self.checked
                    .erased
                    .spilled_operands
                    .insert(SourceSpan { start, end }, value);
            }
        }
        spills_fixed_tuple
    }
    pub(super) fn register_array_literal(&mut self, node: P<Node>) {
        // The Promises a combinator waits for are never held as an array: the call is refused by
        // name, and the element type would only hide that behind a representation error.
        if node.kind() == Kind::ArrayLiteralExpression && self.is_combined(node) {
            return;
        }
        let array_concat = &self.host.library.array_concat;
        let array_fill = self.host.library.array_fill;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        if node.kind() == Kind::ArrayLiteralExpression
            && collection_initializer(node, checked, source)
        {
            return;
        }
        if node.kind() == Kind::ArrayLiteralExpression {
            let mut recorded_prefix = false;
            for (index, element) in node
                .as_array_literal_expression()
                .elements()
                .nodes()
                .iter()
                .enumerate()
            {
                if element.kind() != Kind::SpreadElement {
                    continue;
                }
                let argument = element.expression().unwrap();
                let ty = checker.type_at(argument);
                let ty = checker.get_non_nullable_type(ty);
                if !arrays::is_heterogeneous_tuple(checker, ty) {
                    continue;
                }
                let Some(shape) = records.shape(checker, ty, udon_int) else {
                    if arrays::is_rest_record(checker, ty) {
                        metadata_error.get_or_insert_with(|| {
                            typeudon_hir::Unsupported::reject(
                                "a tuple with a rest element without a record layout cannot be spread",
                            )
                        });
                    }
                    continue;
                };
                let Some(key) = crate::site::Site::of_tsrs_expr(source, argument) else {
                    metadata_error.get_or_insert_with(|| {
                        typeudon_hir::Unsupported::reject(
                            "a tuple whose elements differ in type is spread in an array literal only through a variable",
                        )
                    });
                    continue;
                };
                let required = ty
                    .target()
                    .map_or(0, |target| target.as_tuple_type().min_length());
                checked
                    .object_facts
                    .tuple_spreads
                    .insert(key, TupleSpread { shape, required });
                // A spread reads the record once per position. The shared evaluation-order
                // normalizer must save an expression that is not a variable first.
                // A variable can also need a snapshot when a later producer
                // moves. Keep the checked types of the surrounding operands.
                if argument.kind() != Kind::Identifier
                    || (!recorded_prefix && index > 0 && arrays::is_optional_tuple(ty))
                {
                    recorded_prefix = true;
                    super::super::operand_types::record_operands(
                        checker,
                        argument,
                        udon_int,
                        array_targets,
                        source_shapes,
                        records,
                        source,
                        checked,
                    );
                }
            }
        }
        if node.kind() == Kind::ArrayLiteralExpression {
            // concat's standard overload supplies ConcatArray<T>, a structural
            // input interface. Allocate the literal with the receiver's
            // canonical element kind, including an empty literal's context.
            let ty = if let Some(receiver) = canonical_concat_receiver(checker, node, array_concat)
            {
                checker.type_at(receiver)
            } else {
                let context = allocations::filled_value_context(checker, array_fill, node)
                    .or_else(|| checker.get_contextual_type_exported(node, ContextFlags::None))
                    .map(present_context_type)
                    .map(array_of_array_or_primitive)
                    // A flow-narrowed nullish receiver supplies no aggregate
                    // payload context (for example, cache ?? [0] after reset).
                    .filter(|ty| !nullability::is_nullish(*ty));
                // Why not the context when it holds `any`: the initializer of an array pattern
                // (`const [a, b] = [1, 2]`) is given the pattern's implied type `[any, any]`, which
                // says nothing about the elements; the literal's own type does.
                match context {
                    // Under `satisfies`, rows whose context is a class with no record layout are
                    // the records the literals in them are, so the literal keeps its own type
                    // (see `under_satisfies`). Why not always its own type there: a context with a
                    // record layout (an interface with an optional field) is the layout its rows
                    // are allocated with too.
                    Some(ty)
                        if !(under_satisfies(node)
                            && classed_rows(checker, records, ty, array_targets, udon_int))
                            && !allocations::contains_any(checker, ty, &mut HashSet::default()) =>
                    {
                        ty
                    }
                    _ => {
                        let own = checker.type_at(node);
                        joined_empty_array(checker, node, own, array_targets).unwrap_or(own)
                    }
                }
            };
            let ty = crate::check::element_types::node_type(node).unwrap_or(ty);
            // The empty default of an Inspector-filled field is not a value the program builds.
            let field_default = node.parent().is_some_and(|parent| {
                parent.kind() == Kind::PropertyDeclaration && parent.initializer() == Some(node)
            });
            if (field_default
                && records.external_array(checker, ty).is_some()
                && node
                    .parent()
                    .is_some_and(|parent| records.serialize_field_decorated(checker, parent)))
                || (field_default
                    && node
                        .parent()
                        .is_some_and(|parent| records.inspector_string_field(checker, parent)))
            {
                return;
            }
            // A tuple of different element types is a record with one field per position, so its
            // literal is a record literal and not an array.
            if (arrays::is_fixed_tuple(ty) || arrays::is_heterogeneous_tuple(checker, ty))
                && let Some(shape) = records.shape(checker, ty, udon_int)
            {
                if !crate::check::is_written(node)
                    && let Some(key) = crate::site::Site::of_tsrs_expr(source, node)
                {
                    checked.object_facts.record_literals.insert(key, shape);
                    for &element in node.elements() {
                        if !tsrs_ast::is_spread_element(element) {
                            continue;
                        }
                        let argument = element.expression().unwrap();
                        if let Some(site) = crate::site::Site::of_tsrs_expr(source, argument)
                            && let Some(segment) = tuple_rows::literal_segment(
                                checker,
                                &self.input.nodes,
                                &mut self.held_records,
                                &self.host.library,
                                argument,
                                None,
                            )
                        {
                            if segment.may_append {
                                super::super::operand_types::record_operands(
                                    checker,
                                    argument,
                                    udon_int,
                                    array_targets,
                                    source_shapes,
                                    records,
                                    source,
                                    checked,
                                );
                            }
                            checked
                                .object_facts
                                .tuple_literal_segments
                                .insert(site, segment);
                        }
                    }
                    if arrays::is_rest_record(checker, ty)
                        && let Some(rest) = crate::type_arguments(checker, ty).last().copied()
                    {
                        let array = checker.create_array_type(rest);
                        match array_kind(
                            checker,
                            array,
                            array_targets,
                            udon_int,
                            source_shapes,
                            records,
                        ) {
                            Ok(kind) => {
                                checked.object_facts.rest_tuple_literals.insert(key, kind);
                            }
                            Err(error) => {
                                metadata_error.get_or_insert(error);
                            }
                        }
                    }
                }
                return;
            }
            // Why the literal's own type when the context gives no array kind (`ArrayLike<number>`, which
            // `set` of a typed array asks for; a context that is an array but unsupported fails the
            // same way again with the declaration's own refusal): the context says nothing about the allocation, and
            // the literal's type is the array it builds.
            let kind = array_kind(checker, ty, array_targets, udon_int, source_shapes, records)
                .or_else(|error| {
                    let own = checker.type_at(node);
                    if own == ty {
                        return Err(error);
                    }
                    array_kind(
                        checker,
                        own,
                        array_targets,
                        udon_int,
                        source_shapes,
                        records,
                    )
                    .map_err(|_| error)
                });
            match kind {
                Ok(kind) => {
                    if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
                        checked.arrays.array_types.insert(site, kind);
                    }
                }
                Err(error) => {
                    // Why the view beside the type: a literal of proven parameters has
                    // the written element type `ArrayLike<number>`, which no array kind
                    // holds, and the one class its elements stand for.
                    let proven = records.array_like_array_literal(checker, node).and_then(
                        |array| match array.payload {
                            Some(PayloadKind::Array(kind)) => Some(kind),
                            _ => None,
                        },
                    );
                    match proven {
                        Some(kind) => {
                            if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
                                checked.arrays.array_types.insert(site, kind);
                            }
                        }
                        None => {
                            metadata_error.get_or_insert_with(|| {
                                let start = node.global_pos();
                                let text = start
                                    .and_then(|start| {
                                        source.get(
                                            tsrs_scanner::skip_trivia(source, start) as usize..,
                                        )
                                    })
                                    .map(|rest| rest.chars().take(160).collect::<String>())
                                    .unwrap_or_default();
                                error.context(format!("array at {start:?}: `{text}`"))
                            });
                        }
                    }
                }
            }
        }
    }
    pub(super) fn register_identifier(&mut self, node: P<Node>) {
        let module_declarations = &self.input.module_declarations;
        let enum_declarations = &self.input.enum_declarations;
        let host = &self.host.host;
        let records = &self.project.records;
        let udon_int = self.host.core.udon_int;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        // Why the shorthand through its own lookup: `{ d }` reads the variable `d`, and the generic
        // lookup of that identifier gives the property it creates.
        let named = crate::symbol_uses::use_symbol(checker, node, |checker, node| {
            (node.kind() == Kind::Identifier)
                .then(|| checker.symbol_at(node))
                .flatten()
        });
        if node.kind() == Kind::Identifier
            && let Some(symbol) = named
        {
            ordinary_scalar_receipts(checker, checked, source, node, records, udon_int);
            // A constant and a type of the same name are one symbol; only the declaration that
            // has a value is the module binding, and a second value declaration is not one.
            if let Some(declaration) = sole_value_declaration(symbol)
                && module_declarations.contains(&declaration)
                && let Some(name) = declaration.name()
                && name.kind() == Kind::Identifier
                && let (Some(reference), Some(declaration_start)) = (
                    crate::site::Site::of_tsrs_ident(source, node),
                    name.global_pos(),
                )
            {
                checked.references.module_references.insert(
                    reference,
                    SourceOffset(tsrs_scanner::skip_trivia(source, declaration_start)),
                );
            }
            if symbol == checker.get_undefined_symbol()
                && let Some(reference) = crate::site::Site::of_tsrs_ident(source, node)
            {
                checked.references.undefined_references.insert(reference);
            }
            // Not `typeof NaN`: the name there is a type-query operand, no expression of the parse,
            // and nothing lowers it as a value.
            if node
                .parent()
                .is_none_or(|parent| parent.kind() != Kind::TypeQuery)
                && let Some(reference) = crate::site::Site::of_tsrs_expr(source, node)
            {
                for (name, value) in [("Infinity", f64::INFINITY), ("NaN", f64::NAN)] {
                    if checker.get_global_symbol_exported(name, SymbolFlags::Value, None)
                        == Some(symbol)
                    {
                        checked
                            .references
                            .global_number_references
                            .insert(reference, value);
                    }
                }
            }
            if let Some(identity) = source_type_home_identity(
                checked,
                &mut self.type_home_identities,
                source,
                symbol,
                |declaration| self.input.source_set().contains(&declaration),
            ) && let Some(reference) = crate::site::Site::of_tsrs_ident(source, node)
            {
                checked
                    .references
                    .type_home_identities
                    .insert(reference, identity);
            }
            if let Some((site, receipt)) =
                retained_type_value_home(source, node, symbol, |declaration| {
                    self.input.source_set().contains(&declaration)
                })
            {
                checked
                    .references
                    .retained_type_value_homes
                    .insert(site, receipt);
            }
            if let Some((site, receipt)) = checked_type_query(
                checker,
                source,
                node,
                symbol,
                self.host.core.array_targets,
                &self.project.source_shapes,
                |declaration| self.input.source_set().contains(&declaration),
            ) {
                checked
                    .references
                    .type_query_projections
                    .insert(site, receipt);
            }
            if let Some(declaration) = source_enum(symbol, enum_declarations)
                && let Some(reference) = crate::site::Site::of_tsrs_ident(source, node)
            {
                checked.references.enum_references.insert(reference);
                if let Some(identity) = source_declaration_identity(source, declaration) {
                    checked
                        .references
                        .enum_identities
                        .insert(reference, identity);
                    if let Some(&last) = symbol.declarations().last()
                        && !super::super::module_evaluation::module_owned_declaration(last)
                        && initialized_before(last, node)
                    {
                        checked
                            .references
                            .initialized_local_enum_references
                            .insert(reference, identity);
                    }
                }
                if read_before_declaration(node, symbol) {
                    checked.references.early_enum_reads.insert(reference);
                }
                let mut receiver = node;
                while let Some(wrapper) = receiver.parent()
                    && tsrs_ast::is_outer_expression(wrapper, wrappers::ANY)
                {
                    receiver = wrapper;
                }
                if let Some(access) = receiver.parent()
                    && access.kind() == Kind::ElementAccessExpression
                    && access.as_element_access_expression().expression() == receiver
                {
                    let index = access.as_element_access_expression().argument_expression();
                    let ty = checker.type_at(index);
                    let text = |ty: P<Type>| ty.flags().intersects(TypeFlags::StringLike);
                    if index.kind() != Kind::StringLiteral
                        && (text(ty)
                            || (ty.flags().intersects(TypeFlags::Union)
                                && ty.types().iter().copied().any(text)))
                    {
                        checked.references.enum_text_indexes.insert(reference);
                    }
                }
            }
            if let Some(host_symbol) = host.identity(checker, symbol)
                && let Some(reference) = crate::site::Site::of_tsrs_ident(source, node)
            {
                checked
                    .references
                    .host_references
                    .insert(reference, host_symbol);
            }
        }
    }
    /// Record the checked evaluation of each numeric enum reverse-lookup index. The shared
    /// operand-effects authority decides repeatability and effects; this registration names the
    /// operand this lowering reads more than once.
    pub(super) fn record_enum_reverse_operand_effects(&mut self) {
        let count = self.input.registered_nodes.len();
        let source = self.input.text;
        for position in 0..count {
            let node = self.input.registered_nodes[position];
            if node.kind() != Kind::ElementAccessExpression || node.question_dot_token().is_some() {
                continue;
            }
            let access = node.as_element_access_expression();
            let receiver = wrappers::skip_outer_expressions(access.expression(), wrappers::ANY);
            if receiver.kind() != Kind::Identifier {
                continue;
            }
            let Some(receiver_site) = crate::site::Site::of_tsrs_ident(source, receiver) else {
                continue;
            };
            if !self
                .checked
                .references
                .enum_identities
                .contains_key(&receiver_site)
                || self
                    .checked
                    .references
                    .enum_text_indexes
                    .contains(&receiver_site)
            {
                continue;
            }
            super::super::operand_effects::record_operand(self, access.argument_expression());
        }
    }
    pub(super) fn register_member_identity(&mut self, node: P<Node>) {
        let member = self.member(node);
        let fields = &self.input.fields;
        let all_fields = &self.input.all_fields;
        let array_index_of = &self.host.library.array_index_of;
        let records = &self.project.records;
        let string_declarations = &self.host.library.string_declarations;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let udon_int = self.host.core.udon_int;
        // `table["a-b"]` is the entry `table.name` would be, for a name that is not an identifier
        // (a key that is one was rewritten to the static access before the check).
        if node.kind() == Kind::ElementAccessExpression && node.question_dot_token().is_none() {
            let access = node.as_element_access_expression();
            let key = access.argument_expression();
            // Why not `__proto__`: written with a colon in an object literal it sets the
            // prototype and is no entry, so the read answers `Object.prototype`.
            if key.kind() == Kind::StringLiteral
                && key.text() != "__proto__"
                && let Some(entry) =
                    const_table_entry_of(checker, access.expression(), key, udon_int, source)
                && !table_read_may_run_early(checker, node, access.expression())
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, key)
            {
                checked.literals.const_table_keys.insert(site, entry);
            }
        }
        if let Some(member) = member {
            if arrays::member_is_array_length(checker, &self.host.library, &member)
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                checked.arrays.array_lengths.insert(site);
            } else if let Some(site) = crate::site::Site::of_tsrs(source, member.name()) {
                let receiver = checker.type_at(member.expression());
                let declarations = member
                    .symbol(checker)
                    .map(|symbol| symbol.declarations().to_vec())
                    .unwrap_or_default();
                // The `length` of a fixed `UdonArray` is its own property, registered with the
                // native array lengths, not a member the Inspector array refuses.
                let native_length = !declarations.is_empty()
                    && declarations
                        .iter()
                        .all(|declaration| declaration.kind() == Kind::PropertyDeclaration)
                    && records.native_array_element(checker, receiver).is_some();
                if !native_length
                    && (records.external_array(checker, receiver).is_some()
                        || records.inspector_string_receiver(checker, member.expression()))
                {
                    checked.arrays.external_array_members.insert(site);
                    if !declarations.is_empty()
                        && declarations.iter().all(|declaration| {
                            array_index_of.contains(declaration)
                                || string_declarations.iter().any(|(seed, capability)| {
                                    seed == declaration
                                        && *capability
                                            == StringMember::Search(
                                                crate::hir::StringSearch::IndexOf,
                                            )
                                })
                        })
                        && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
                    {
                        checked.host_calls.inspector_index_of_calls.insert(site);
                    }
                }
            }
            if let Some(symbol) = member.symbol(checker)
                && let [declaration] = symbol.declarations()
                && let Some((_, capability)) = string_declarations
                    .iter()
                    .find(|(seed, _)| seed == declaration)
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                // Chained members share an expression start; property tokens do not.
                checked.host_calls.string_members.insert(site, *capability);
            }
            if let Some(entry) = member.symbol(checker).and_then(|symbol| {
                const_table_entry_of_symbol(checker, member.expression(), symbol, udon_int, source)
            }) && !table_read_may_run_early(checker, node, member.expression())
                && let Some(site) = crate::site::Site::of_tsrs(source, member.name())
            {
                checked.literals.const_table_members.insert(site, entry);
            }
            let lexical_this = member.expression().kind() == Kind::ThisKeyword;
            let held_current = crate::site::Site::of_tsrs_expr(source, member.expression())
                .is_some_and(|site| checked.nominal_behaviours.current_held(site));
            if let Some(symbol) = if lexical_this {
                member.symbol(checker)
            } else if held_current {
                super::super::called_body::local_value_symbol(checker, node)
            } else {
                None
            } && let [declaration] = symbol.declarations()
                && let Some((_, identity)) = fields
                    .iter()
                    .chain(all_fields)
                    .find(|(seed, _)| seed == declaration)
                && let Some(site) = crate::site::Site::of_tsrs_expr(source, node)
            {
                let field = if lexical_this
                    && let Some((class, shape)) =
                        self.project.lexical_receiver(source, member.expression())
                    && let Some(owner) = self.project.member_shape(class, shape, *declaration)
                {
                    crate::check::shape_member(owner, *identity)
                } else {
                    crate::site::checker_offset(*identity)
                };
                checked
                    .references
                    .field_references
                    .insert(site, crate::hir::FieldId(field));
            }
        }
    }
    // The store's element type is the destination carrier. TypeScript may
    // contextualize a fresh discriminated object to just one arm; registration
    // has already checked the physical layout for that exact literal.
    pub(super) fn register_array_store_literals(&mut self, node: P<Node>) {
        if node.kind() != Kind::CallExpression {
            return;
        }
        let call = node.as_call_expression();
        let callee = call.expression();
        if callee.kind() != Kind::PropertyAccessExpression {
            return;
        }
        let member = callee.as_property_access_expression();
        let source = self.input.text;
        let Some(at) = crate::site::Site::of_tsrs(source, member.name()) else {
            return;
        };
        let checked = &mut *self.checked;
        let start_at = if checked.host_calls.array_push_calls.contains(&at)
            || checked.host_calls.array_unshift_calls.contains(&at)
        {
            0
        } else if checked.host_calls.array_splice_calls.contains(&at) {
            2
        } else {
            return;
        };
        let arguments = call.arguments();
        let operands = arguments.nodes().iter().skip(start_at);
        if !operands
            .clone()
            .any(|operand| operand.kind() == Kind::ObjectLiteralExpression)
        {
            return;
        }
        let records = &self.project.records;
        let checker = &mut *self.checker;
        let receiver = super::super::element_types::type_at(checker, member.expression());
        let Ok(ArrayElementKind::View(view)) = array_kind(
            checker,
            receiver,
            self.host.core.array_targets,
            self.host.core.udon_int,
            &self.project.source_shapes,
            records,
        ) else {
            return;
        };
        let Ok((element, 0)) = records.array_leaf(checker, receiver) else {
            return;
        };
        for &operand in operands {
            if operand.kind() != Kind::ObjectLiteralExpression {
                continue;
            }
            let Some(site) = crate::site::Site::of_tsrs_expr(source, operand) else {
                continue;
            };
            let Some(shape) = checked.object_facts.record_literals.get(&site) else {
                continue;
            };
            if !checked
                .view_facts
                .views
                .get(&view)
                .is_some_and(|facts| facts.implementations.contains_key(shape))
            {
                continue;
            }
            let literal = super::super::element_types::type_at(checker, operand);
            if !checker.is_type_assignable_to_exported(literal, element) {
                continue;
            }
            let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end()) else {
                continue;
            };
            checked
                .view_facts
                .view_coercions
                .entry(SourceSpan {
                    start: tsrs_scanner::skip_trivia(source, start),
                    end,
                })
                .or_insert(view);
        }
    }

    pub(super) fn register_contextual_literals(&mut self) {
        let nodes = &self.input.nodes;
        let udon_int = self.host.core.udon_int;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        let mut memo = ContextualInt32Memo::default();
        for node in nodes.iter().copied() {
            let result = if node.kind() == Kind::SwitchStatement {
                let switch = node.as_switch_statement();
                contextual_int32(
                    checker,
                    switch.expression(),
                    udon_int,
                    source,
                    &mut checked.literals.udon_int_literals,
                    &mut memo,
                )
                .and_then(|proven| {
                    if proven {
                        for clause in switch.case_block().as_case_block().clauses().nodes() {
                            if clause.kind() == Kind::CaseClause
                                && let Some(expression) = clause.expression()
                            {
                                record_int_literal(
                                    wrappers::skip_outer_expressions(expression, wrappers::ANY),
                                    source,
                                    &mut checked.literals.udon_int_literals,
                                )?;
                            }
                        }
                    }
                    Ok(false)
                })
            } else if matches!(
                node.kind(),
                Kind::BinaryExpression | Kind::PrefixUnaryExpression | Kind::ConditionalExpression
            ) {
                contextual_int32(
                    checker,
                    node,
                    udon_int,
                    source,
                    &mut checked.literals.udon_int_literals,
                    &mut memo,
                )
            } else {
                Ok(false)
            };
            if let Err(error) = result {
                metadata_error.get_or_insert(error);
            }
        }
    }
}

/// The first declaration of `symbol` when it is an enum of the source: every declaration of the
/// symbol is one of `enum_declarations`, so a namespace merged into the enum's name keeps it out.
pub(super) fn source_enum(
    symbol: P<tsrs_ast::Symbol>,
    enum_declarations: &[P<Node>],
) -> Option<P<Node>> {
    let declarations = symbol.declarations();
    declarations
        .iter()
        .all(|declaration| enum_declarations.contains(declaration))
        .then(|| declarations.first().copied())
        .flatten()
}

/// The canonical first declaration, in the instance owning the declaration (not the
/// instance of the use). Fact-table keys already carry their instance; their values must
/// likewise name the relocated declaration when it belongs to the active copy.
pub(super) fn source_declaration_identity(
    source: &str,
    declaration: P<Node>,
) -> Option<SourceOffset> {
    let name = declaration.name()?.global_pos()?;
    Some(SourceOffset(crate::site::checker_offset(
        tsrs_scanner::skip_trivia(source, name),
    )))
}

/// Whether `reference`, a name of the merged enum `symbol` of a function body, may run before the
/// last declaration of the enum. Each declaration adds its members to the enum object when
/// control reaches it, so `E.B` between `enum E { A }` and `enum E { B = 1 }` is `undefined`,
/// which the constant the compiler writes for `E.B` is not; the checker reports a read before
/// the first declaration only. A read written before the last declaration may (a nested function
/// there can be called early as well), and so may one inside a function declaration of the
/// scope wherever it is written: the declaration is hoisted, so a statement between the enum's
/// declarations can call it. A function expression or a class is not: its binding has no value
/// before the statement that declares it. An enum of the module is not asked here: the module
/// evaluation order holds it back until its last declaration, calls included.
pub(super) fn read_before_declaration(reference: P<Node>, symbol: P<tsrs_ast::Symbol>) -> bool {
    let [_, .., last] = symbol.declarations() else {
        return false;
    };
    !initialized_before(*last, reference)
}

/// Whether the read `reference` of the constant table `receiver` may run before the table is
/// initialized, where Node throws a `ReferenceError` that the literal written for the read would
/// not.
fn table_read_may_run_early(checker: &mut Checker, reference: P<Node>, receiver: P<Node>) -> bool {
    checker
        .symbol_at(receiver)
        .and_then(sole_value_declaration)
        .is_none_or(|variable| !initialized_before(variable, reference))
}

/// The actual checker symbol owns all these source fragments, or none of them
/// may be transported. Memoized only within this checker registration, so a
/// wide merged interface is not re-proven for every use.
pub(super) fn source_type_home_identity(
    checked: &mut CheckedSource,
    memo: &mut HashMap<P<tsrs_ast::Symbol>, Option<SourceOffset>>,
    source: &str,
    symbol: P<tsrs_ast::Symbol>,
    contains: impl FnMut(P<Node>) -> bool,
) -> Option<SourceOffset> {
    if !symbol
        .flags()
        .intersects(SymbolFlags::TypeAlias | SymbolFlags::Interface)
    {
        return None;
    }
    if let Some(identity) = memo.get(&symbol) {
        return *identity;
    }
    let identity = (|| {
        let first = super::super::lexical_type_homes::source_type_only(symbol, contains)?;
        let identity = source_declaration_identity(source, first)?;
        let sites = symbol
            .declarations()
            .iter()
            .map(|declaration| crate::site::Site::of_tsrs_ident(source, declaration.name()?))
            .collect::<Option<Vec<_>>>()?;
        for site in sites {
            checked.erased.type_home_declarations.insert(site, identity);
        }
        Some(identity)
    })();
    memo.insert(symbol, identity);
    identity
}

/// Only the actual type-name occurrence, not a value read or typeof operand,
/// can carry an independent type-space source declaration receipt.
fn retained_type_value_home(
    source: &str,
    node: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
    contains: impl FnMut(P<Node>) -> bool,
) -> Option<(crate::site::Site<crate::site::Ident>, RetainedTypeValueHome)> {
    let parent = node.parent()?;
    if parent.kind() != Kind::TypeReference || parent.as_type_reference_node().type_name() != node {
        return None;
    }
    let (ty, value) = super::super::lexical_type_homes::source_type_value_pair(symbol, contains)?;
    Some((
        crate::site::Site::of_tsrs_ident(source, node)?,
        RetainedTypeValueHome {
            type_binding: crate::site::Site::of_tsrs_ident(source, ty.name()?)?,
            value_binding: crate::site::Site::of_tsrs_ident(source, value.name()?)?,
        },
    ))
}

/// The exact checker type of the authored query, with both the operand and actual
/// source value declaration attached. The value's runtime readiness is not changed
/// by this type-only fact.
fn checked_type_query(
    checker: &mut Checker,
    source: &str,
    operand: P<Node>,
    symbol: P<tsrs_ast::Symbol>,
    arrays: arrays::Targets,
    shapes: &[(P<Node>, P<Type>, ShapeId)],
    contains: impl FnOnce(P<Node>) -> bool,
) -> Option<(
    crate::site::Site<crate::site::TypeQuery>,
    TypeQueryProjection,
)> {
    let (query, declaration) =
        super::super::lexical_type_homes::source_query(operand, symbol, contains)?;
    let name = declaration.name()?;
    if name.kind() != Kind::Identifier {
        return None;
    }
    let ty = super::super::element_types::type_at(checker, query);
    // This is the same source-type authority used for ordinary capture and
    // written return projections. Use the authenticated canonical targets,
    // not the runtime array carrier or a structural lookalike.
    let projection =
        super::super::type_projection::PrintableType::checked_with_arrays(checker, ty, arrays)
            .or_else(|| {
                super::super::type_projection::PrintableType::source_class(
                    checker, source, ty, shapes,
                )
            });
    // A stable lexical home may retain its exact authored query even when
    // there is no standalone printable type. An unknown or uninstantiated
    // domain cannot establish a new stable source-type receipt.
    if projection.is_none()
        && ty
            .flags()
            .intersects(TypeFlags::AnyOrUnknown | TypeFlags::Instantiable)
    {
        return None;
    }
    Some((
        crate::site::Site::of_tsrs_node(source, query)?,
        TypeQueryProjection {
            operand: crate::site::Site::of_tsrs_ident(source, operand)?,
            binding: crate::site::Site::of_tsrs_ident(source, name)?,
            ty: projection,
        },
    ))
}

/// The literal that `table.entry` or `table["entry"]` reads, when `table` is a `const` bound to
/// `{ ... } as const` and `entry` (the name, or the string of the key) is a literal property of
/// that object. The table cannot be reassigned and its
/// entries are readonly, so the read is that literal wherever it appears.
fn const_table_entry_of(
    checker: &mut Checker,
    receiver: P<Node>,
    entry: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
) -> Option<crate::check::ConstTableEntry> {
    let symbol = checker.symbol_at(entry)?;
    const_table_entry_of_symbol(checker, receiver, symbol, udon_int, source)
}

fn const_table_entry_of_symbol(
    checker: &mut Checker,
    receiver: P<Node>,
    entry: P<tsrs_ast::Symbol>,
    udon_int: Option<P<Type>>,
    source: &str,
) -> Option<crate::check::ConstTableEntry> {
    if receiver.kind() != Kind::Identifier {
        return None;
    }
    let table = checker.symbol_at(receiver)?;
    let variable = sole_value_declaration(table)?;
    if variable.kind() != Kind::VariableDeclaration
        || !variable
            .parent()?
            .flags()
            .contains(tsrs_ast::NodeFlags::Const)
    {
        return None;
    }
    let mut assertion = variable.initializer()?;
    assertion = wrappers::skip_outer_expressions(assertion, wrappers::PARENTHESES);
    if !tsrs_ast::is_const_assertion(assertion) {
        return None;
    }
    let object = assertion.expression()?;
    if object.kind() != Kind::ObjectLiteralExpression {
        return None;
    }
    let [property] = entry.declarations() else {
        return None;
    };
    if property.kind() != Kind::PropertyAssignment || property.parent() != Some(object) {
        return None;
    }
    let initializer = property.initializer()?;
    udon_int_entry(checker, initializer, udon_int, source)
        .or_else(|| super::super::integer_literals::const_table_entry(initializer))
}

/// The entry written `<integer literal> as UdonInt`: the cast is the entry's type, so the value is
/// the Int32 the literal names.
fn udon_int_entry(
    checker: &mut Checker,
    initializer: P<Node>,
    udon_int: Option<P<Type>>,
    source: &str,
) -> Option<crate::check::ConstTableEntry> {
    let mut node = initializer;
    node = wrappers::skip_outer_expressions(node, wrappers::PARENTHESES);
    if !matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression
    ) || !is_udon_int(checker.type_at(node.type_node()?), udon_int)
    {
        return None;
    }
    let mut literals = HashMap::default();
    record_int_literal(node.expression()?, source, &mut literals).ok()?;
    literals
        .into_values()
        .next()
        .map(crate::check::ConstTableEntry::UdonInt)
}

/// The constants of `Math`, as ECMAScript defines them.
const MATH_CONSTANTS: &[(&str, f64)] = &[
    ("E", std::f64::consts::E),
    ("LN10", std::f64::consts::LN_10),
    ("LN2", std::f64::consts::LN_2),
    ("LOG10E", std::f64::consts::LOG10_E),
    ("LOG2E", std::f64::consts::LOG2_E),
    ("PI", std::f64::consts::PI),
    ("SQRT1_2", std::f64::consts::FRAC_1_SQRT_2),
    ("SQRT2", std::f64::consts::SQRT_2),
];

/// The constants of `Number`, as ECMAScript defines them.
const NUMBER_CONSTANTS: &[(&str, f64)] = &[
    ("EPSILON", f64::EPSILON),
    ("MAX_SAFE_INTEGER", 9_007_199_254_740_991.0),
    ("MAX_VALUE", f64::MAX),
    ("MIN_SAFE_INTEGER", -9_007_199_254_740_991.0),
    ("MIN_VALUE", 5e-324),
    ("NaN", f64::NAN),
    ("NEGATIVE_INFINITY", f64::NEG_INFINITY),
    ("POSITIVE_INFINITY", f64::INFINITY),
];

/// Whether `pattern` names the leading elements of the fixed tuple `ty` one by one: with no
/// rest, any default accepted by `default_is_inert`, and none past the tuple's length.
fn array_pattern_reads_tuple(
    checker: &mut Checker,
    pattern: P<Node>,
    ty: P<Type>,
    default_is_inert: InertDefault<'_>,
) -> bool {
    if arrays::is_empty_tuple(ty) {
        return pattern.as_binding_pattern().elements().nodes().is_empty();
    }
    let length = ty
        .target()
        .map_or(0, |target| target.as_tuple_type().fixed_length());
    pattern.as_binding_pattern().elements().nodes().len() <= length
        && array_pattern_names_elements(pattern, Some((checker, default_is_inert)))
        && array_pattern_rest(pattern).is_none()
}

/// Whether an array pattern may read its source by position in front of this default.
type InertDefault<'a> = &'a dyn Fn(&mut Checker, P<Node>) -> bool;

/// A pattern of identifiers or patterns, the last of which may be a rest, with positions that may
/// be left out and, when `defaults` is given, defaults it accepts. Why a default must run no
/// project code: an array pattern reads its source through the array iterator, which stays
/// finished once it has run past the end, while the normalized program reads `xs[i]` at each
/// position; a default that grew the array would make the two differ.
fn array_pattern_names_elements(
    pattern: P<Node>,
    mut defaults: Option<(&mut Checker, InertDefault<'_>)>,
) -> bool {
    let elements = pattern.as_binding_pattern().elements().nodes();
    // A position left out (`[a, , c]`) is a binding element without a name; at least one name is
    // still required.
    elements.iter().any(|element| element.name().is_some())
        && elements.iter().enumerate().all(|(index, element)| {
            element.kind() == Kind::BindingElement
                && (element.as_binding_element().dot_dot_dot_token().is_none()
                    || (index + 1 == elements.len() && element.name().is_some()))
                && element.initializer().is_none_or(|default| {
                    defaults
                        .as_mut()
                        .is_some_and(|(checker, inert)| inert(checker, default))
                })
                && element.name().is_none_or(|name| {
                    matches!(
                        name.kind(),
                        Kind::Identifier | Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
                    )
                })
        })
}

/// The type an array pattern reads: its initializer's, or, for the binding of a `for...of` over an
/// array, the element type of that array (the loop's normalization binds each element first).
fn array_pattern_source(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
    array_targets: arrays::Targets,
    source: &str,
    looped: &HashSet<InstancePosition>,
    held_iterator_loops: &HashMap<SourceSpan, SourceOffset>,
) -> Option<P<Type>> {
    if node.kind() == Kind::Parameter {
        // The root the normalization binds is the parameter itself, so the pattern reads its type.
        return Some(checker.type_at(node));
    }
    if node.kind() == Kind::BindingElement {
        // The element's own value: the root the normalization binds for the pattern it holds, which
        // is the position read, or its default when that is read as `undefined`.
        return Some(checker.type_at(node.name()?));
    }
    if let Some(initializer) = node.initializer() {
        return Some(checker.type_at(initializer));
    }
    let loop_node = node
        .parent()
        .filter(|p| p.kind() == Kind::VariableDeclarationList)
        .and_then(|p| p.parent())
        .filter(|p| p.kind() == Kind::ForOfStatement)?
        .as_for_in_or_of_statement();
    let iterable = loop_node.expression();
    // The elements a generator yields: the loop variable has the element type, and the loop is
    // written out as the generator's body after the check (`generator_loops`).
    if destructure::iterates_generator(checker, iterable, source, looped) {
        return Some(checker.type_at(node.name()?));
    }
    if let (Ok(start), Some(end)) = (
        super::views::offset(iterable, source),
        iterable.global_end(),
    ) && held_iterator_loops.contains_key(&SourceSpan { start, end })
    {
        return Some(checker.type_at(node.name()?));
    }
    let array = checker.type_at(iterable);
    // The match arrays `matchAll` yields.
    if records.is_regexp_string_iterator(array) {
        return Some(checker.type_at(node.name()?));
    }
    if !arrays::is_canonical(array, array_targets) {
        return None;
    }
    // A `for await` may bind the value of a Promise element.
    if loop_node.await_modifier().is_some() {
        return Some(checker.type_at(node.name()?));
    }
    arrays::array_item_type(checker, array)
}

/// The rest element of an array pattern, which `array_pattern_names_elements` has checked.
fn array_pattern_rest(pattern: P<Node>) -> Option<P<Node>> {
    pattern
        .as_binding_pattern()
        .elements()
        .nodes()
        .last()
        .copied()
        .filter(|element| element.as_binding_element().dot_dot_dot_token().is_some())
}

/// Inline lists do not allocate. For a list built at runtime, its checked element
/// layout also owns the fresh pairs in it. The constructor overload's readonly
/// tuple context is not necessarily the physical layout of the array.
fn collection_initializer(node: P<Node>, checked: &mut CheckedSource, source: &str) -> bool {
    let Some(parent) = node.parent() else {
        return false;
    };
    let site = |node: P<Node>| crate::site::Site::of_tsrs_expr(source, node);
    if parent.kind() == Kind::ArrayLiteralExpression {
        let Some(new) = parent
            .parent()
            .filter(|node| tsrs_ast::is_new_expression(*node))
            .and_then(site)
            .filter(|at| checked.host_calls.map_constructors.contains_key(at))
        else {
            return false;
        };
        if checked.host_calls.set_constructors.contains(&new) {
            return false;
        }
        if let Some(element) = site(parent).and_then(|at| checked.arrays.array_types.get(&at))
            && let Some(at) = site(node)
        {
            match element {
                ArrayElementKind::Object(shape) => {
                    checked.object_facts.record_literals.insert(at, *shape);
                }
                ArrayElementKind::Array(array) => {
                    checked.arrays.array_types.insert(at, array.element());
                }
                _ => return false,
            }
        }
        return true;
    }
    if !tsrs_ast::is_new_expression(parent) {
        return false;
    }
    let Some(at) = site(parent).filter(|at| checked.host_calls.map_constructors.contains_key(at))
    else {
        return false;
    };
    let set = checked.host_calls.set_constructors.contains(&at);
    node.as_array_literal_expression()
        .elements()
        .nodes()
        .iter()
        .all(|item| {
            if set {
                !tsrs_ast::is_spread_element(*item)
            } else {
                // Leave an elision to the inline list's hole diagnostic. It has
                // no value for which to infer a tuple layout.
                item.kind() == Kind::OmittedExpression
                    || tsrs_ast::is_array_literal_expression(*item)
            }
        })
}

/// Whether the expression is checked by a `satisfies`, through any parentheses around it, or is a
/// literal written as a property of an object literal or an element of an array literal that is:
/// the outer literal keeps its own type, whose property and element types are those of the
/// literals in it.
fn under_satisfies(node: P<Node>) -> bool {
    let mut at = node;
    while let Some(parent) = at.parent() {
        match parent.kind() {
            Kind::SatisfiesExpression => return true,
            Kind::ParenthesizedExpression
            | Kind::ObjectLiteralExpression
            | Kind::ArrayLiteralExpression => {}
            Kind::PropertyAssignment if parent.initializer() == Some(at) => {}
            _ => return false,
        }
        at = parent;
    }
    false
}

/// Whether the elements of the array type are instances of a class with no record layout.
fn classed_rows(
    checker: &mut Checker,
    records: &records::Records,
    ty: P<Type>,
    array_targets: arrays::Targets,
    udon_int: Option<P<Type>>,
) -> bool {
    let Ok((leaf, _)) = arrays::element_leaf(checker, ty, array_targets) else {
        return false;
    };
    leaf.symbol().is_some_and(|symbol| {
        symbol
            .declarations()
            .iter()
            .any(|declaration| declaration.kind() == Kind::ClassDeclaration)
    }) && records.shape(checker, leaf, udon_int).is_none()
}

/// A callable can have no properties yet still require a particular
/// representation. Its signature prevents the empty-record fallback.
fn empty_object_contract(checker: &mut Checker, ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Object
        && checker.get_properties_of_type_exported(ty).is_empty()
        && [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .all(|kind| checker.get_signatures_of_type_exported(ty, kind).is_empty())
        && checker.get_index_infos_of_type_exported(ty).is_empty()
}

/// Whether a type is `any` or an array whose elements are.
pub(super) fn names_any(
    checker: &mut Checker,
    ty: P<Type>,
    array_targets: arrays::Targets,
) -> bool {
    ty.flags().intersects(TypeFlags::Any)
        || arrays::element_leaf(checker, ty, array_targets)
            .is_ok_and(|(leaf, _)| leaf.flags().intersects(TypeFlags::Any))
}

/// The expression a binding takes its value from: its own initializer, or for a name in a
/// destructuring pattern, the part of the pattern's source that the name selects.
fn source_initializer(
    checker: &mut Checker,
    node: P<Node>,
    array_targets: arrays::Targets,
) -> Option<P<Node>> {
    if node.kind() != Kind::BindingElement {
        return node.initializer();
    }
    let pattern = node.parent()?;
    let source = pattern
        .parent()
        .and_then(|owner| source_initializer(checker, owner, array_targets));
    let default = node.initializer();
    match source.and_then(|source| destructured_part(node, pattern, source)) {
        // Why not the default whenever there is one: it is the value only when the selected part
        // can be `undefined`, and a part that is always present is where the name's type comes
        // from.
        Some(part)
            if default.is_none() || !nullability::states_undefined(checker.type_at(part)) =>
        {
            Some(part)
        }
        Some(_) => default,
        // Why not the default whenever no part is written out: a part whose type is already `any`
        // gives the name that `any` whatever the default is, so the default is not its origin.
        None if default.is_some()
            && destructured_type(checker, node, pattern, array_targets)
                .is_some_and(|part| names_any(checker, part, array_targets)) =>
        {
            None
        }
        // Why the whole source when no part is selected and there is no default: it is still
        // what the name is read from, as in `const [x] = Array(3)`.
        None => default.or(source),
    }
}

/// The type of the element or property that a pattern's name selects from the value the pattern
/// takes apart, before the name's default is considered. `None` when the value's type does not
/// say: a rest, a computed key, an element past the end of a tuple, or a value that is neither an
/// array, a tuple of required elements, nor an object with that property.
fn destructured_type(
    checker: &mut Checker,
    element: P<Node>,
    pattern: P<Node>,
    array_targets: arrays::Targets,
) -> Option<P<Type>> {
    let binding = element.as_binding_element();
    if binding.dot_dot_dot_token().is_some() {
        return None;
    }
    // The type at a pattern is the type of the value it takes apart.
    let whole = checker.type_at(pattern);
    let whole = checker.get_non_nullable_type(whole);
    if whole.flags().intersects(TypeFlags::Any) {
        return Some(whole);
    }
    let part = match pattern.kind() {
        Kind::ArrayBindingPattern => {
            if arrays::is_empty_tuple(whole) || !arrays::is_canonical(whole, array_targets) {
                return None;
            }
            let arguments = crate::type_arguments(checker, whole);
            // Why not the indexed argument of every array: an array has one for all its elements,
            // and only a tuple has one per position.
            if arrays::is_fixed_tuple(whole) {
                let index = pattern
                    .as_binding_pattern()
                    .elements()
                    .nodes()
                    .iter()
                    .position(|other| *other == element)?;
                *arguments.get(index)?
            } else {
                *arguments.first()?
            }
        }
        Kind::ObjectBindingPattern => {
            let key = binding.property_name().or(binding.name())?;
            if key.kind() != Kind::Identifier {
                return None;
            }
            let property = checker.get_property_of_type_exported(whole, key.text())?;
            super::super::element_types::symbol_type(checker, property)
        }
        _ => return None,
    };
    Some(checker.get_non_nullable_type(part))
}

/// The element or property of a literal source that a pattern's name is bound to. A rest, a
/// spread or a computed key selects no single part.
fn destructured_part(element: P<Node>, pattern: P<Node>, source: P<Node>) -> Option<P<Node>> {
    if element.as_binding_element().dot_dot_dot_token().is_some() {
        return None;
    }
    let source =
        tsrs_ast::skip_outer_expressions(source, tsrs_ast::OuterExpressionKinds::Parentheses);
    match (pattern.kind(), source.kind()) {
        (Kind::ArrayBindingPattern, Kind::ArrayLiteralExpression) => {
            let index = pattern
                .as_binding_pattern()
                .elements()
                .nodes()
                .iter()
                .position(|other| *other == element)?;
            let items = source.as_array_literal_expression().elements().nodes();
            let before = items.get(..=index)?;
            before
                .iter()
                .all(|item| item.kind() != Kind::SpreadElement)
                .then(|| items[index])
        }
        (Kind::ObjectBindingPattern, Kind::ObjectLiteralExpression) => {
            let binding = element.as_binding_element();
            let key = binding.property_name().or(binding.name())?;
            if key.kind() != Kind::Identifier {
                return None;
            }
            let mut part = None;
            for &property in source.properties() {
                let name = property.name()?;
                if name.kind() != Kind::Identifier {
                    return None;
                }
                if name.text() == key.text() {
                    // A shorthand or a method has no expression of its own to read.
                    part = (property.kind() == Kind::PropertyAssignment)
                        .then(|| property.initializer())
                        .flatten();
                }
            }
            part
        }
        _ => None,
    }
}

/// The type of the expression that an empty array literal is an arm of, when the literal's own
/// type is `never[]`. Why the parent's type: an arm of `c ? values : []`, `a || []` or `a ?? []`
/// has no contextual type, so the literal is typed `never[]` on its own, but the value flowing
/// out is the union of the arms with `never[]` absorbed, which is the array of the other arm.
fn joined_empty_array(
    checker: &mut Checker,
    node: P<Node>,
    own: P<Type>,
    target: arrays::Targets,
) -> Option<P<Type>> {
    if !arrays::is_never_array(checker, own, target) {
        return None;
    }
    let mut arm = node;
    let mut parent = node.parent()?;
    while parent.kind() == Kind::ParenthesizedExpression {
        arm = parent;
        parent = parent.parent()?;
    }
    let is_arm = match parent.kind() {
        Kind::ConditionalExpression => {
            let conditional = parent.as_conditional_expression();
            conditional.when_true() == arm || conditional.when_false() == arm
        }
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            matches!(
                binary.operator_token().kind(),
                Kind::BarBarToken | Kind::QuestionQuestionToken
            ) && binary.right() == arm
        }
        _ => false,
    };
    if !is_arm {
        return None;
    }
    let joined = checker.type_at(parent);
    (!arrays::is_never_array(checker, joined, target)
        && arrays::is_canonical(joined, target)
        && !crate::type_arguments(checker, joined).is_empty())
    .then_some(joined)
}

/// Whether the expression is a type assertion (`x as T`, `<T>x`, `x!`), possibly in parentheses:
/// it gives a value of the asserted type that exists at run time.
fn asserts_type(mut node: P<Node>) -> bool {
    node = wrappers::skip_outer_expressions(node, wrappers::PARENTHESES);
    matches!(
        node.kind(),
        Kind::AsExpression | Kind::TypeAssertionExpression | Kind::NonNullExpression
    )
}

/// The array a literal is written as when its context is `U | ReadonlyArray<U>`, the return type
/// `flatMap` asks of its callback: a primitive member cannot be the type of an array literal, so
/// the one object member is. Any other union is left as it is.
fn array_of_array_or_primitive(context: P<Type>) -> P<Type> {
    if context.flags() != TypeFlags::Union {
        return context;
    }
    let primitive = TypeFlags::Number | TypeFlags::String | TypeFlags::Boolean;
    let mut objects = context.types().iter().copied().filter(|member| {
        !member
            .flags()
            .intersects(primitive | TypeFlags::BooleanLiteral)
    });
    match (objects.next(), objects.next()) {
        (Some(object), None) if object.flags().intersects(TypeFlags::Object) => object,
        _ => context,
    }
}

/// Whether the node is the only argument of a call, or is written in such an argument as an
/// element of an array or the value of a property.
fn names_stringify_argument(node: P<Node>) -> bool {
    let mut at = node;
    while let Some(parent) = at.parent() {
        match parent.kind() {
            Kind::ArrayLiteralExpression
            | Kind::ObjectLiteralExpression
            | Kind::PropertyAssignment
            | Kind::ParenthesizedExpression
            | Kind::NonNullExpression
            | Kind::SatisfiesExpression => at = parent,
            Kind::CallExpression => {
                return parent.arguments().len() == 1 && parent.arguments()[0] == at;
            }
            _ => return false,
        }
    }
    false
}

/// Whether the call whose argument holds the node resolves to `JSON.stringify`.
fn resolves_to_stringify(checker: &mut Checker, node: P<Node>, declarations: &[P<Node>]) -> bool {
    let mut at = node;
    while let Some(parent) = at.parent() {
        if parent.kind() == Kind::CallExpression {
            return checker
                .get_resolved_signature_exported(parent)
                .declaration()
                .is_some_and(|declaration| declarations.contains(&declaration));
        }
        at = parent;
    }
    false
}

/// Whether `shape` is a class of an admitted hierarchy: one that extends another or is extended.
pub(in crate::check) fn in_kept_hierarchy(facts: &ObjectFacts, shape: &ShapeId) -> bool {
    facts.class_extends.contains_key(shape)
        || facts.class_extends.values().any(|base| base == shape)
}

/// The class that declares the accessor of `super.p`, when it is a class of an admitted hierarchy.
fn super_accessor_shape(
    facts: &ObjectFacts,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    declaration: &P<Node>,
) -> Option<ShapeId> {
    source_shapes
        .iter()
        .find(|(class, _, shape)| {
            declaration.parent() == Some(*class) && in_kept_hierarchy(facts, shape)
        })
        .map(|(_, _, shape)| *shape)
}

/// The facts of the accessor `declaration` called on `receiver` (its expression and type): the
/// call names the class of the receiver like a method call does, and for `super.p` the class that
/// declares it, with the instance as receiver, which `inherit_members` resolves from the class below.
fn record_accessor_receiver(
    checked: &mut CheckedSource,
    source: &str,
    source_shapes: &[(P<Node>, P<Type>, ShapeId)],
    (receiver, receiver_type): (P<Node>, P<Type>),
    declaration: &P<Node>,
    key: Option<crate::site::Site<crate::site::MemberName>>,
) {
    let Some(key) = key else {
        return;
    };
    if receiver.kind() == Kind::SuperKeyword {
        if let Some(shape) = super_accessor_shape(&checked.object_facts, source_shapes, declaration)
            && let Some(start) = receiver.global_pos()
        {
            checked.object_facts.accessor_receivers.insert(key, shape);
            checked
                .object_facts
                .super_receivers
                .insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)));
        }
    } else if receiver.kind() != Kind::ThisKeyword
        && let Some((_, _, shape)) = source_shapes
            .iter()
            .find(|(_, expected, _)| *expected == receiver_type)
    {
        checked.object_facts.member_receiver_shapes.insert(*shape);
        // A class of an admitted hierarchy answers the accessor its own way: the call names the
        // receiver's class like a method call does.
        if in_kept_hierarchy(&checked.object_facts, shape) {
            checked.object_facts.accessor_receivers.insert(key, *shape);
        }
    }
}

/// An object literal written under an explicit opaque declaration keeps the
/// literal's own checked record shape; the declaration supplies storage only.
fn opaque_declared_initializer_record_type(
    checker: &mut Checker,
    node: P<Node>,
    records: &super::records::Records,
    udon_int: Option<P<Type>>,
) -> Option<P<Type>> {
    use tsrs_ast::Kind;
    let declaration = node.parent()?;
    if declaration.kind() != Kind::VariableDeclaration {
        return None;
    }
    let annotation = declaration.type_node()?;
    let declared = checker.get_type_from_type_node_exported(annotation);
    if !declared.flags().intersects(TypeFlags::Unknown) {
        return None;
    }
    let literal_ty = checker.type_at(node);
    records
        .shape(checker, literal_ty, udon_int)
        .map(|_| literal_ty)
}

/// The one member of the union `context` that the object literal `node`, which has no `then`, is
/// written for when the others are thenables, as in the `T | PromiseLike<T>` that a resolved
/// value is expected to have; `context` itself otherwise.
fn written_for(checker: &mut Checker, node: P<Node>, context: P<Type>) -> P<Type> {
    if node.kind() != Kind::ObjectLiteralExpression || context.flags() != TypeFlags::Union {
        return context;
    }
    let literal = checker.type_at(node);
    if checker
        .get_property_of_type_exported(literal, "then")
        .is_some()
    {
        return context;
    }
    let written: Vec<_> = context
        .types()
        .iter()
        .copied()
        .filter(|member| {
            checker
                .get_property_of_type_exported(*member, "then")
                .is_none()
        })
        .collect();
    match written[..] {
        [only]
            if written.len() < context.types().len()
                && only.flags().contains(TypeFlags::Object) =>
        {
            only
        }
        _ => context,
    }
}

/// The object types that `ty` is or unites.
fn objects(ty: P<Type>) -> Vec<P<Type>> {
    let mut members = if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    members.retain(|member| member.flags().intersects(TypeFlags::Object));
    members
}
