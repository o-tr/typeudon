mod fresh_results;
use super::*;
use crate::check::held_as::function_holder;
use crate::check::method_values::{read_context, read_symbol};
use crate::files::GlobalPosition as _;
use crate::wrappers;
pub(crate) use typeudon_frontend_check::check::registration::function_tags::plain_function;
#[cfg(not(test))]
pub(crate) use typeudon_frontend_check::check::registration::function_tags::tag_bindings;

/// Whether a function takes its arguments as plain names, at most `limit` of them: what a dispatch
/// passes it is then each parameter's argument, `undefined` where the call left one out (the
/// closure conversion writes it), which an optional parameter takes as a call without it would.
/// A default is accepted only where `defaults` says the pass moves it into the body. Why not a
/// rest parameter: the dispatch passes only the arguments of the signature, which a rest parameter
/// would read past, and a `this` parameter is no argument at all.
pub(super) fn plain_parameters(
    function: P<Node>,
    limit: usize,
    defaults: bool,
    receiver: bool,
) -> bool {
    let parameters = function.parameters();
    parameters.len() <= limit + usize::from(receiver)
        && parameters.iter().enumerate().all(|(index, parameter)| {
            if tsrs_ast::is_this_parameter(*parameter) {
                return receiver && index == 0;
            }
            (defaults || parameter.initializer().is_none())
                && parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_none()
                && parameter
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
        })
}

/// Whether a value that forwards its arguments to `function`, at most `limit` of them, can stand
/// for it. Why a destructured parameter is admitted, unlike for a tag: the function takes the
/// argument apart itself.
pub(super) fn forwarded_parameters(function: P<Node>, limit: usize) -> bool {
    let parameters = function.parameters();
    parameters.len() <= limit
        && parameters.iter().all(|parameter| {
            parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_none()
                && parameter.name().is_some()
                && !tsrs_ast::is_this_parameter(*parameter)
        })
}

/// A call through a value may leave out a parameter that has a default, so the carried argument
/// admits `undefined`, although the body reads the declared type once the default is assigned.
pub(super) fn omittable_defaults(function: P<Node>, parameters: &mut [ParameterSignature]) {
    for (written, carried) in function.parameters().iter().zip(parameters) {
        carried.ty.undefined |= written.initializer().is_some();
    }
}

/// The recorded carrier of a simple field store whose result is read. A plain assignment
/// produces its RHS, not a field read: only use the carrier the RHS is already converted to
/// for this checked store. The substitution is local to the expression (and a direct const
/// copy of it); the named function's TypeScript type remains unchanged everywhere else.
fn assignment_callable_carrier(
    checker: &mut Checker,
    tags: &super::super::function_tags::Tags,
    expression: P<Node>,
) -> Option<P<Type>> {
    let expression = wrappers::skip_outer_expressions(expression, wrappers::TYPED);
    if expression.kind() != Kind::BinaryExpression {
        return None;
    }
    let binary = expression.as_binary_expression();
    let left = binary.left();
    if binary.operator_token().kind() != Kind::EqualsToken
        || left.kind() != Kind::PropertyAccessExpression
        || in_optional_chain(left)
    {
        return None;
    }
    let field = left.as_property_access_expression();
    if field.expression().kind() == Kind::SuperKeyword {
        return None;
    }
    let field_symbol = checker.symbol_at(field.name())?;
    let declaration = field_symbol.value_declaration()?;
    let declared_field = declaration.kind() == Kind::PropertyDeclaration
        || (declaration.kind() == Kind::Parameter
            && declaration.parent().is_some_and(|parent| {
                parent.kind() == Kind::Constructor
                    && tsrs_ast::is_parameter_property_declaration(declaration, parent)
            }));
    if !declared_field
        || declaration.modifier_flags().contains(ModifierFlags::Static)
        || declaration.question_token().is_some()
    {
        return None;
    }
    let carrier = crate::check::element_types::symbol_type(checker, field_symbol);
    if !matches!(tags.of(carrier), Some((_, false)))
        && !matches!(tags.view_of(carrier), Some((_, false)))
    {
        return None;
    }
    let right = binary.right();
    let reference = wrappers::skip_outer_expressions(right, wrappers::TYPED);
    // A function expression is written as the tag or view object of the signature its
    // context names. The field's carrier is that context, so the assignment result is the
    // same value the store converted to that carrier.
    if matches!(
        reference.kind(),
        Kind::ArrowFunction | Kind::FunctionExpression
    ) && reference.name().is_none()
        && plain_function(reference)
        && checker.get_contextual_type_exported(reference, tsrs_checker::ContextFlags::None)
            == Some(carrier)
    {
        return Some(carrier);
    }
    // The remaining gap is the raw type of a function the module binds, even when the
    // existing conversion gives its RHS reference the contextual tag or view.
    if reference.kind() != Kind::Identifier
        || checker.get_contextual_type_exported(reference, tsrs_checker::ContextFlags::None)
            != Some(carrier)
    {
        return None;
    }
    let named = checker.symbol_at(reference)?.value_declaration()?;
    if named.kind() != Kind::FunctionDeclaration
        || named.parent()?.kind() != Kind::SourceFile
        || !named.modifier_flags().is_empty()
        || named.body().is_none()
        || tsrs_ast::get_source_file_of_node(named)?
            != tsrs_ast::get_source_file_of_node(reference)?
        || !plain_function(named)
        || !checker.get_properties_of_type_exported(carrier).is_empty()
    {
        return None;
    }
    let actual = checker.type_at(reference);
    if !checker.get_properties_of_type_exported(actual).is_empty() {
        return None;
    }
    let [wanted]: [P<tsrs_checker::Signature>; 1] = checker
        .get_signatures_of_type_exported(carrier, SignatureKind::Call)
        .to_vec()
        .try_into()
        .ok()?;
    let [actual]: [P<tsrs_checker::Signature>; 1] = checker
        .get_signatures_of_type_exported(actual, SignatureKind::Call)
        .to_vec()
        .try_into()
        .ok()?;
    if actual.declaration() != Some(named) {
        return None;
    }
    let arity = wanted.parameters().len();
    let plain = |sig: P<tsrs_checker::Signature>| {
        sig.type_parameters().is_empty()
            && !sig.has_rest_parameter()
            && sig.this_parameter().is_none()
            && sig.parameters().len() == arity
            && sig.declaration().is_some_and(|node| {
                plain_parameters(node, arity, false, false)
                    && node
                        .parameters()
                        .iter()
                        .all(|parameter| parameter.question_token().is_none())
            })
    };
    if !plain(wanted) || !plain(actual) {
        return None;
    }
    // No contextual widening: even a TypeScript-assignable function can have a different
    // list of parameters or result. Then the field's dispatcher is not the result's ABI.
    for position in 0..arity {
        let wanted = checker.get_type_at_position_exported(wanted, position);
        if checker.get_type_at_position_exported(actual, position) != wanted {
            return None;
        }
    }
    let wanted_return = checker.get_return_type_of_signature_exported(wanted);
    (checker.get_return_type_of_signature_exported(actual) == wanted_return).then_some(carrier)
}

/// The same assignment result for an inferred local const. Do not transfer a representation
/// through an annotation, mutable binding, module initialization, or a chain of aliases.
pub(super) fn assignment_callable_local(
    checker: &mut Checker,
    tags: &super::super::function_tags::Tags,
    declaration: P<Node>,
) -> Option<P<Type>> {
    if declaration.kind() != Kind::VariableDeclaration
        || !tsrs_ast::is_var_const(declaration)
        || declaration.type_node().is_some()
        || crate::check::value_flow::enclosing_function(declaration).is_none()
    {
        return None;
    }
    assignment_callable_carrier(checker, tags, declaration.initializer()?)
}

/// Type to look up for a call of an assigned function, preserving the ordinary checked type
/// when it already has a carrier. This changes only dispatch selection, not evaluation.
pub(super) fn assignment_callable_callee(
    checker: &mut Checker,
    tags: &super::super::function_tags::Tags,
    callee: P<Node>,
) -> (P<Type>, bool) {
    let ty = checker.type_at(callee);
    if tags.of(ty).is_some() || tags.view_of(ty).is_some() {
        return (ty, false);
    }
    let value = wrappers::skip_outer_expressions(callee, wrappers::TYPED);
    let carrier = if value.kind() == Kind::Identifier {
        checker
            .symbol_at(value)
            .and_then(|symbol| symbol.value_declaration())
            .and_then(|declaration| assignment_callable_local(checker, tags, declaration))
    } else {
        assignment_callable_carrier(checker, tags, value)
    };
    carrier.map_or((ty, false), |carrier| (carrier, true))
}

/// The first argument of `call` when it names a binding or a property that holds a value (not a
/// function or method declaration, whose read is no held value), with the type it is read at.
/// Why the declared type unless nothing assigns the binding: a narrowing may be undone by a call
/// before the argument is read, and a method given `undefined` throws even over an empty array.
pub(super) fn held_argument(
    checker: &mut Checker,
    source: &str,
    assigned: &HashSet<P<Node>>,
    call: P<Node>,
) -> Option<(P<Type>, SourceSpan)> {
    let argument = *call.arguments().first()?;
    let symbol = match argument.kind() {
        Kind::Identifier => checker.symbol_at(argument),
        Kind::PropertyAccessExpression => {
            super::super::called_body::declared_symbol(checker, argument)
        }
        _ => None,
    }?;
    let declaration = symbol.value_declaration()?;
    let ty = match declaration.kind() {
        Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
            if argument.kind() == Kind::Identifier && !assigned.contains(&declaration) =>
        {
            checker.type_at(argument)
        }
        Kind::VariableDeclaration
        | Kind::Parameter
        | Kind::BindingElement
        | Kind::PropertyDeclaration
        | Kind::PropertySignature => checker.get_type_of_symbol_exported(symbol),
        Kind::MethodDeclaration | Kind::MethodSignature
            if argument.kind() == Kind::PropertyAccessExpression =>
        {
            checker.get_type_of_symbol_exported(symbol)
        }
        _ => return None,
    };
    let start = tsrs_scanner::skip_trivia(source, argument.global_pos()?);
    let end = argument.global_end()?;
    Some((ty, SourceSpan { start, end }))
}

/// The incoming source domain includes absence when the checked signature
/// permits omission or a written default handles explicit undefined.
fn incoming_parameter(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    position: usize,
) -> P<Type> {
    let ty = checker.get_type_at_position_exported(signature, position);
    let default = signature.declaration().is_some_and(|declaration| {
        declaration
            .parameters()
            .get(position)
            .is_some_and(|parameter| parameter.initializer().is_some())
    });
    if default || position >= signature.min_argument_count() {
        checker.get_union_type_exported(&[ty, checker.get_undefined_type()])
    } else {
        ty
    }
}

pub(super) fn incoming_domains(
    checker: &mut Checker,
    signature: P<tsrs_checker::Signature>,
    count: usize,
) -> Vec<P<Type>> {
    (0..count)
        .map(|position| incoming_parameter(checker, signature, position))
        .collect()
}

#[derive(Clone, Copy)]
pub(super) struct DomainHomes<'a> {
    pub source: &'a str,
    pub shapes: &'a [(P<Node>, P<Type>, ShapeId)],
    pub arrays: arrays::Targets,
}

pub(super) fn printable_domains(
    homes: DomainHomes<'_>,
    checker: &mut Checker,
    domains: &[P<Type>],
    parameters: &[ParameterSignature],
) -> Vec<Option<super::super::type_projection::PrintableType>> {
    domains
        .iter()
        .zip(parameters)
        .map(|(&domain, parameter)| {
            let scalar =
                type_projection::PrintableType::checked_with_arrays(checker, domain, homes.arrays)
                    .filter(|projection| projection.compatible_with(parameter.ty));
            scalar.or_else(|| {
                type_projection::PrintableType::checked_root_class(
                    checker,
                    homes.source,
                    domain,
                    parameter.ty,
                    homes.shapes,
                )
            })
        })
        .collect()
}

/// Check the printable carrier in the direction of the generated call.
/// Function assignability can be bivariant, and literal and branded types
/// may have the same storage as the full primitive. A target can omit
/// trailing parameters, in which case the dispatch never forwards them.
fn constrain_projection(
    checker: &mut Checker,
    group: &mut TagSignature,
    domains: &[P<Type>],
    target: P<Node>,
) {
    let signature = checker.get_signature_from_declaration_exported(target);
    for (position, projection) in group
        .exact_parameters
        .iter_mut()
        .enumerate()
        .take(signature.parameters().len())
    {
        if projection.is_some() {
            let received = incoming_parameter(checker, signature, position);
            if !domains
                .get(position)
                .is_some_and(|domain| checker.is_type_assignable_to_exported(*domain, received))
            {
                *projection = None;
            }
        }
    }
    let primitives = [
        (ScalarKind::Number, checker.get_number_type()),
        (ScalarKind::String, checker.get_string_type()),
        (ScalarKind::Boolean, checker.get_boolean_type()),
        (ScalarKind::BigInt, checker.get_big_int_type()),
    ];
    let parameters = group
        .signature
        .parameters
        .iter()
        .zip(&mut group.projectable_parameters);
    for ((parameter, printable), symbol) in parameters.zip(signature.parameters()) {
        if !*printable {
            continue;
        }
        let ty = parameter.ty;
        let received = super::super::element_types::symbol_type(checker, *symbol);
        *printable = primitives.iter().any(|&(kind, primitive)| {
            ty.present() == ValueType::plain(kind)
                && checker.is_type_assignable_to_exported(primitive, received)
        }) && (!ty.null
            || checker.is_type_assignable_to_exported(checker.get_null_type(), received))
            && (!ty.undefined
                || checker.is_type_assignable_to_exported(checker.get_undefined_type(), received));
    }
}

/// A call's actual source signature must also be covered by the root
/// dispatch domain. A generic or erased carrier is not sufficient evidence.
fn constrain_call_projection(
    checker: &mut Checker,
    group: &mut TagSignature,
    domains: &[P<Type>],
    call: P<tsrs_checker::Signature>,
) {
    for (position, projection) in group.exact_parameters.iter_mut().enumerate() {
        if projection.is_none() {
            continue;
        }
        if position >= call.parameters().len() {
            *projection = None;
            continue;
        }
        let supplied = incoming_parameter(checker, call, position);
        if domains.get(position) == Some(&supplied) {
            continue;
        }
        if super::super::type_projection::PrintableType::checked(checker, supplied).is_none()
            || !domains
                .get(position)
                .is_some_and(|domain| checker.is_type_assignable_to_exported(supplied, *domain))
        {
            *projection = None;
        }
    }
}

impl<'a> Registration<'a> {
    pub(super) fn domain_homes(&self) -> DomainHomes<'a> {
        DomainHomes {
            source: self.input.text,
            shapes: &self.project.source_shapes,
            arrays: self.host.core.array_targets,
        }
    }
}

impl Registration<'_> {
    fn tag_group(&mut self, declaration: P<Node>) -> Result<Option<(TagSignature, Vec<P<Type>>)>> {
        let source = self.input.text;
        let assigned = self.input.assigned(self.checker);
        let Ok(mut signature) = method_signature(
            self.checker,
            declaration,
            SignatureContext {
                udon_int: self.host.core.udon_int,
                array_targets: self.host.core.array_targets,
                assigned,
                source_shapes: &self.project.source_shapes,
                records: &self.project.records,
                return_carriers: self.returns,
            },
        ) else {
            return Ok(None);
        };
        let Some(start) = super::super::function_tags::declaration_offset(declaration) else {
            return Ok(None);
        };
        omittable_defaults(declaration, &mut signature.parameters);

        let checked_signature = self
            .checker
            .get_signature_from_declaration_exported(declaration);
        let domains = incoming_domains(self.checker, checked_signature, signature.parameters.len());
        let exact = printable_domains(
            self.domain_homes(),
            self.checker,
            &domains,
            &signature.parameters,
        );
        let receiver = if let Some(raw) =
            super::super::function_tags::receiver_type(self.checker, checked_signature)
        {
            let ty = stored_type(
                self.checker,
                raw,
                Position::Signature,
                self.host.core.udon_int,
                self.host.core.array_targets,
                &self.project.source_shapes,
                &self.project.records,
            )?;
            typeudon_hir::ensure_supported!(
                    self.project
                        .source_shapes
                        .iter()
                        .any(|(_, expected, shape)| *expected == raw
                            && ty == ValueType::object(*shape)),
                    "held receiver requires a concrete class layout"
                );
            Some(ParameterSignature {
                ty,
                stable_reference: false,
                never: false,
            })
        } else {
            None
        };
        let mut group = TagSignature {
            receiver,
            projectable_parameters: vec![true; signature.parameters.len()],
            exact_parameters: exact,
            projectable_tag: true,
            callable_formals: HashSet::default(),
            required_tag_bindings: HashSet::default(),
            signature,
            name: SourceOffset(tsrs_scanner::skip_trivia(source, start)),
            targets: Vec::new(),
        };
        constrain_projection(self.checker, &mut group, &domains, declaration);

        Ok(Some((group, domains)))
    }

    /// The module target receives its dynamic receiver before the ordinary parameters.
    /// A nested arrow belongs to that same owner, a nested function does not.
    fn register_receiver_targets(
        &mut self,
        receiver_targets: &HashMap<P<Node>, (SourceOffset, ParameterSignature)>,
        facts: &mut FunctionTagFacts,
    ) -> Result<()> {
        let source = self.input.text;
        let (_, own_source) = self.input.judged();
        for (name, receiver) in receiver_targets.values() {
            let signature = self
                .checked
                .project_calls
                .function_signatures
                .get_mut(name)
                .context("missing receiver target signature")?;
            signature.parameters.insert(0, *receiver);
        }
        if !receiver_targets.is_empty() {
            for &node in own_source {
                if node.kind() == Kind::ThisKeyword
                    && let Some(&(name, _)) =
                        receiver_targets.get(&super::super::this_binding::container(node))
                    && let Some(start) = node.global_pos()
                {
                    facts
                        .receiver_reads
                        .insert(SourceOffset(tsrs_scanner::skip_trivia(source, start)), name);
                }
            }
        }
        Ok(())
    }

    /// The facts of `FunctionTagFacts`. A function, a read or a call that does not fit the
    /// simplest form (a plain call without a spread; a function that is not async, a generator
    /// or named and takes plain parameters; a module function the module declares itself) gets
    /// none, and stays a function value.
    pub fn function_tags(&mut self) -> Result<()> {
        let source = self.input.text;
        // Why before the tags: the closure views write the literals too, with no tagged
        // signature in the source.
        let (own, own_source) = self.input.judged();
        for &node in own {
            if super::closure_views::literal_constant(self.checker, node)
                && let Some(name) = node.name()
                && let Some(start) = name.global_pos()
            {
                let start = SourceOffset(tsrs_scanner::skip_trivia(source, start));
                self.checked.function_tags.literal_constants.insert(start);
            }
        }
        let tags = &self.project.function_tags;
        if !tags.types.is_empty() || !tags.views.is_empty() {
            self.pending_callable_arrays = super::callable_arrays::candidates(
                self.checker,
                self.input,
                self.host.core.array_targets,
            );
        }
        if tags.types.is_empty() {
            return Ok(());
        }
        let assigned = self.input.assigned(self.checker);
        let homes = self.domain_homes();
        let mut facts = std::mem::take(&mut self.checked.function_tags);
        let mut by_signature = HashMap::default();
        let mut source_domains = HashMap::default();
        for (index, declaration) in tags.declarations.iter().enumerate() {
            let Some(FunctionViewSource::Node(declaration)) = declaration else {
                continue;
            };
            let Some((group, domains)) = self.tag_group(*declaration)? else {
                continue;
            };
            by_signature.insert(index, facts.signatures.len());
            source_domains.insert(facts.signatures.len(), domains);
            facts.signatures.push(group);
        }
        let mut target_declarations = HashSet::default();
        let mut callee_declarations = Vec::new();
        let mut receiver_targets = HashMap::default();
        let mut declared_tags: HashMap<(SourceOffset, usize), (usize, u32)> = HashMap::default();
        for node in own_source.iter().copied() {
            let Some((value_method, span)) =
                crate::check::value_methods::function_span(self.checker, source, node)
            else {
                continue;
            };
            match node.kind() {
                kind if value_method
                    || matches!(
                        kind,
                        Kind::ArrowFunction | Kind::FunctionExpression | Kind::FunctionDeclaration
                    ) =>
                {
                    if (node.name().is_some() && !value_method && !tags.locals.contains(&node))
                        || !plain_function(node)
                    {
                        continue;
                    }
                    let expected = tags.value_replace_callbacks.get(&span.start).copied();
                    let own = expected.unwrap_or_else(|| self.checker.type_at(node));
                    let found = tags.of(own).or_else(|| {
                        if expected.is_some() || node.kind() == Kind::FunctionDeclaration {
                            return None;
                        }
                        function_holder(self.checker, node).and_then(|holder| tags.of(holder.ty))
                    });
                    let Some(signature) = found.and_then(|(index, _)| by_signature.get(&index))
                    else {
                        continue;
                    };
                    let limit = facts.signatures[*signature].signature.parameters.len();
                    if !plain_parameters(node, limit, true, false) {
                        continue;
                    }
                    // Why the parameters of the function itself: an annotation may differ from the
                    // signature's (`(t: string | null) => ...` for `(s: string) => void`), and the
                    // module function the pass makes of it has to take what its body reads.
                    let Ok(mut own) = function_parameters(
                        self.checker,
                        node,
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
                    omittable_defaults(node, &mut own);
                    let checked_signature =
                        self.checker.get_signature_from_declaration_exported(node);
                    let domains = incoming_domains(self.checker, checked_signature, own.len());
                    let site = crate::site::InstanceSpan::authored(span.start, span.end);
                    facts
                        .exact_own_parameters
                        .insert(site, printable_domains(homes, self.checker, &domains, &own));
                    let wanted = &facts.signatures[*signature].signature.parameters;
                    if own.len() <= wanted.len() && own != wanted[..own.len()] {
                        facts.own_parameters.insert(span, own);
                    }
                    if tags.locals.contains(&node) {
                        facts
                            .local_values
                            .insert(site, ValueType::plain(ScalarKind::Number));
                    }
                    constrain_projection(
                        self.checker,
                        &mut facts.signatures[*signature],
                        &source_domains[signature],
                        node,
                    );
                    target_declarations.insert((*signature, node));
                    let targets = &mut facts.signatures[*signature].targets;
                    targets.push(TagTarget::Expression(span));
                    facts
                        .functions
                        .insert(span, (*signature, targets.len() as u32));
                }
                Kind::Identifier => {
                    let Some(declaration) = read_symbol(self.checker, node)
                        .and_then(|symbol| symbol.value_declaration())
                    else {
                        continue;
                    };
                    // Why only a function the module declares itself: the dispatch calls it by
                    // the name the module binds, which a nested declaration is not. An export
                    // binds its name in the module as a declaration without one does.
                    if declaration.kind() != Kind::FunctionDeclaration
                        || declaration
                            .parent()
                            .is_none_or(|parent| parent.kind() != Kind::SourceFile)
                        || !(declaration.modifier_flags() & !ModifierFlags::Export).is_empty()
                        || declaration.body().is_none()
                        || !self.input.source_set().contains(&declaration)
                        || !plain_function(declaration)
                        || declaration.name() == Some(node)
                        || node.parent().is_some_and(|parent| {
                            parent.kind() == Kind::PropertyAccessExpression
                                && parent.as_property_access_expression().name() == node
                        })
                        || node.parent().is_some_and(|parent| {
                            parent.kind() == Kind::CallExpression
                                && parent.as_call_expression().expression() == node
                        })
                    {
                        continue;
                    }
                    let Some(context) = read_context(self.checker, node) else {
                        continue;
                    };
                    let Some(found) = tags.of(context) else {
                        continue;
                    };
                    let Some(signature) = by_signature.get(&found.0).copied() else {
                        continue;
                    };
                    let Some(name) = declaration.name().and_then(|name| name.global_pos()) else {
                        continue;
                    };
                    let name = SourceOffset(tsrs_scanner::skip_trivia(source, name));
                    let limit = facts.signatures[signature].signature.parameters.len();

                    if let Some(receiver) = facts.signatures[signature].receiver {
                        let actual_type = self.checker.type_at(node);
                        typeudon_hir::ensure_supported!(
                            super::super::function_tags::same_signature(
                                self.checker,
                                actual_type,
                                context
                            ) && plain_parameters(declaration, limit, false, true),
                            "held receiver and module target require the same fixed signature"
                        );
                        receiver_targets.insert(declaration, (name, receiver));
                    } else if self
                        .checker
                        .get_signature_from_declaration_exported(declaration)
                        .this_parameter()
                        .is_some()
                    {
                        typeudon_hir::bail_unsupported!(
                            "a module target cannot discard its receiver contract"
                        );
                    } else if !plain_parameters(declaration, limit, true, false) {
                        continue;
                    }
                    // A function read as values of several signatures has a tag in each.
                    let tag = *declared_tags.entry((name, signature)).or_insert_with(|| {
                        constrain_projection(
                            self.checker,
                            &mut facts.signatures[signature],
                            &source_domains[&signature],
                            declaration,
                        );
                        let targets = &mut facts.signatures[signature].targets;
                        targets.push(TagTarget::Declaration(name));
                        (signature, targets.len() as u32)
                    });
                    facts.named.insert(span, tag);
                }
                Kind::CallExpression => {
                    if node.question_dot_token().is_some() || in_optional_chain(node) {
                        continue;
                    }
                    if let Some((ty, value_span)) =
                        held_argument(self.checker, source, assigned, node)
                        && let Some((index, false)) = tags.of(ty)
                        && let Some(&signature) = by_signature.get(&index)
                    {
                        facts.callback_values.insert(value_span, (signature, false));
                    }
                    let call = node.as_call_expression();
                    let (callee, count) = self.project.function_tags.invocation(node);
                    if super::super::method_fields::is_callee(
                        source,
                        &self.checked.project_calls.method_fields,
                        self.checker,
                        callee,
                    ) || super::super::method_values::is_declared_callee(
                        self.checker,
                        callee,
                        |declaration| self.input.source_set().contains(&declaration),
                    ) {
                        continue;
                    }
                    let (ty, _) = assignment_callable_callee(self.checker, tags, callee);
                    let Some((index, _)) = tags.of(ty) else {
                        continue;
                    };
                    let Some(signature) = by_signature.get(&index).copied() else {
                        continue;
                    };
                    if facts.signatures[signature].receiver.is_some()
                        && !facts.operations.contains_key(&span)
                    {
                        typeudon_hir::bail_unsupported!(
                            "a held receiver requires a checked call, apply or immediate bind"
                        );
                    }
                    let arguments = call.arguments().nodes();
                    if count > facts.signatures[signature].signature.parameters.len()
                        || arguments
                            .iter()
                            .any(|argument| argument.kind() == Kind::SpreadElement)
                    {
                        continue;
                    }
                    let calls = self
                        .checker
                        .get_signatures_of_type_exported(ty, SignatureKind::Call);
                    if let [call] = calls
                        && let Some(origin) = call.declaration()
                    {
                        constrain_call_projection(
                            self.checker,
                            &mut facts.signatures[signature],
                            &source_domains[&signature],
                            *call,
                        );
                        callee_declarations.push((signature, origin, callee));
                    } else {
                        facts.signatures[signature].projectable_tag = false;
                        facts.signatures[signature].exact_parameters.fill(None);
                    }
                    facts.calls.insert(span, signature);
                }
                _ => {}
            }
        }
        self.pending_record_aliases = tag_bindings::register(
            self.checker,
            self.input,
            tags,
            &by_signature,
            &self.pending_callable_arrays,
            tag_bindings::CallTargets {
                local_uses: &self.local_uses,
                declarations: &target_declarations,
                calls: callee_declarations,
            },
            &mut facts,
        );
        self.register_receiver_targets(&receiver_targets, &mut facts)?;
        self.checked.function_tags = facts;
        Ok(())
    }
}
