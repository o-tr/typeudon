use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;
impl Registration<'_> {
    pub(super) fn register_methods(&mut self) {
        let nodes = &self.input.nodes;
        let declarations = &self.input.declarations;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let assigned = self.input.assigned(checker);
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        for node in nodes.iter().filter(|node| {
            node.kind() == Kind::YieldExpression
                && node.as_yield_expression().asterisk_token().is_some()
        }) {
            register_delegated_type(
                checker,
                *node,
                SignatureContext {
                    udon_int,
                    array_targets,
                    assigned,
                    source_shapes,
                    records,
                    return_carriers,
                },
                checked,
                source,
            );
        }
        for node in nodes
            .iter()
            .filter(|node| node.kind() == Kind::YieldExpression)
        {
            if let Some(start) = super::super::received_values::received_assignment(
                checker,
                self.input,
                &mut self.calls,
                *node,
                source,
            ) {
                checked.project_calls.received_values.insert(start);
            }
        }
        // A method field's signature is its arrow's, under the field's name.
        let position = |at| InstancePosition::authored(tsrs_scanner::skip_trivia(source, at));
        let method_fields: Vec<_> = nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::PropertyDeclaration)
            .filter_map(|field| {
                let at = field.name()?.global_pos()?;
                let start = position(at);
                checked
                    .project_calls
                    .method_fields
                    .contains(&start)
                    .then(|| Some((field, field.initializer()?, start)))?
            })
            .collect();
        for (field, arrow, start) in method_fields {
            // A written function type says which parameters may be omitted; the arrow's own need
            // not.
            let written = field.type_node().and_then(|written| {
                super::super::method_fields::written_function(checker, written)
            });
            if let Some(written) = written {
                for (declared, own) in written.parameters().iter().zip(arrow.parameters().iter()) {
                    if declared
                        .as_parameter_declaration()
                        .question_token()
                        .is_some()
                        && let Some(at) = own.global_pos()
                    {
                        checked
                            .project_calls
                            .method_field_optional_parameters
                            .insert(position(at));
                    }
                }
            }
            let context = SignatureContext {
                udon_int,
                array_targets,
                assigned,
                source_shapes,
                records,
                return_carriers,
            };
            let result = super::super::method_fields::result_type(field);
            // The field can accept fewer values than the arrow. Its selected result
            // says nothing about the storage the body needs for its parameters.
            let signature = if let Some(written) = written
                && result.is_some()
                && written.type_node() == result
            {
                function_parameters(checker, arrow, context).and_then(|parameters| {
                    Ok(MethodSignature {
                        parameters,
                        ..method_signature(checker, written, context)?
                    })
                })
            } else {
                method_signature(checker, arrow, context)
            };
            if let Some(at) = result.and_then(|result| result.global_pos()) {
                checked
                    .project_calls
                    .method_field_results
                    .insert(start, position(at));
            }
            match signature {
                Ok(signature) => {
                    checked.locals.printable_parameters.extend(
                        type_projection::parameter_projections_with_layout(
                            checker,
                            source,
                            arrow,
                            type_projection::ParameterLayout {
                                arrays: array_targets,
                                records,
                                shapes: source_shapes,
                                source_nodes: self.input.source_set(),
                                parameters: &signature.parameters,
                            },
                        ),
                    );
                    checked
                        .project_calls
                        .method_signatures
                        .insert(SourceOffset(start.offset), signature);
                }
                Err(error) => {
                    metadata_error.get_or_insert(error);
                }
            }
        }
        for declaration in declarations {
            let Some(name) = declaration.name() else {
                continue;
            };
            if declaration.kind() == Kind::MethodDeclaration
                && declaration
                    .as_method_declaration()
                    .asterisk_token()
                    .is_some()
            {
                if let Some(start) = name.global_pos() {
                    let usage = if self.input.contributes(*declaration)
                        && self.invocation_names.unreferenced_private_method(
                            checker,
                            &self.input.source_nodes,
                            *declaration,
                        ) {
                        GeneratorMethodUse::Unreferenced
                    } else {
                        GeneratorMethodUse::MaybeReferenced
                    };
                    checked.held_iterators.generator_methods.insert(
                        InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)),
                        usage,
                    );
                }
                if let Err(error) = register_generator_parameters(
                    checker,
                    *declaration,
                    SignatureContext {
                        udon_int,
                        array_targets,
                        assigned,
                        source_shapes,
                        records,
                        return_carriers,
                    },
                    checked,
                    source,
                ) {
                    metadata_error.get_or_insert(error);
                    break;
                }
                continue;
            }
            if let Some(start) = name.global_pos() {
                // An accessor is a method; it may be alone or one of a getter and setter pair.
                if matches!(declaration.kind(), Kind::GetAccessor | Kind::SetAccessor)
                    && checker
                        .symbol_at(name)
                        .is_some_and(|symbol| is_accessor_pair(symbol.declarations(), *declaration))
                {
                    let offset = SourceOffset(tsrs_scanner::skip_trivia(source, start));
                    if declaration.kind() == Kind::GetAccessor {
                        checked.accessors.getter_declarations.insert(offset);
                    } else {
                        checked.accessors.setter_declarations.insert(offset);
                    }
                }
                match method_signature(
                    checker,
                    *declaration,
                    SignatureContext {
                        udon_int,
                        array_targets,
                        assigned,
                        source_shapes,
                        records,
                        return_carriers,
                    },
                ) {
                    Ok(signature) => {
                        let offset = tsrs_scanner::skip_trivia(source, start);
                        if matches!(signature.return_kind, ReturnKind::Value(_))
                            && self.input.contributes(*declaration)
                            && self.invocation_names.unreferenced_method(
                                checker,
                                &self.input.source_nodes,
                                *declaration,
                            )
                        {
                            checked
                                .project_calls
                                .unreferenced_methods
                                .insert(crate::hir::FunctionId(offset));
                        }
                        checked
                            .project_calls
                            .method_signatures
                            .insert(SourceOffset(offset), signature);
                    }
                    Err(error) => {
                        metadata_error.get_or_insert(error);
                        break;
                    }
                }
            }
        }
    }
    pub(super) fn register_constructors(&mut self) {
        let nodes = &self.input.nodes;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let assigned = self.input.assigned(checker);
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        for declaration in nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::Constructor)
        {
            if let Some(start) = declaration.global_pos() {
                match method_signature(
                    checker,
                    declaration,
                    SignatureContext {
                        udon_int,
                        array_targets,
                        assigned,
                        source_shapes,
                        records,
                        return_carriers,
                    },
                ) {
                    Ok(signature) => {
                        checked.project_calls.constructor_signatures.insert(
                            SourceOffset(tsrs_scanner::skip_trivia(source, start)),
                            signature,
                        );
                    }
                    Err(error) => {
                        metadata_error.get_or_insert(error);
                    }
                }
            }
        }
    }
    /// The signature of the function each method, getter or constructor of an Error subclass
    /// becomes: the receiver, then the member's parameters. A constructor returns the receiver.
    pub(super) fn register_error_members(&mut self) {
        let nodes = &self.input.nodes;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        if checked.project_calls.error_members.is_empty() {
            return;
        }
        let assigned = self.input.assigned(checker);
        let receiver = crate::hir::ValueType::builtin(crate::hir::BuiltinKind::Error);
        for declaration in nodes.iter().copied() {
            let constructor = declaration.kind() == Kind::Constructor;
            let start = match declaration.kind() {
                Kind::Constructor => {
                    super::super::builtins::error_constructors::identity(source, declaration)
                }
                Kind::MethodDeclaration | Kind::GetAccessor => declaration
                    .name()
                    .and_then(|name| name.global_pos())
                    .map(|start| tsrs_scanner::skip_trivia(source, start)),
                _ => continue,
            };
            let Some(start) = start.map(SourceOffset) else {
                continue;
            };
            if !checked
                .project_calls
                .error_members
                .contains(&InstancePosition::authored(start.0))
            {
                continue;
            }
            match method_signature(
                checker,
                declaration,
                SignatureContext {
                    udon_int,
                    array_targets,
                    assigned,
                    source_shapes,
                    records,
                    return_carriers,
                },
            ) {
                Ok(mut signature) => {
                    signature.parameters.insert(
                        0,
                        ParameterSignature {
                            ty: receiver,
                            stable_reference: false,
                            never: false,
                        },
                    );
                    if constructor {
                        signature.return_kind = ReturnKind::Value(receiver);
                    }
                    checked
                        .project_calls
                        .function_signatures
                        .insert(start, signature);
                }
                Err(error) => {
                    metadata_error.get_or_insert(error);
                }
            }
        }
    }
    /// The constructor a `super(...)` call of a constructor runs: the one its base declares, or
    /// none when the base declares no constructor.
    pub(super) fn register_super_constructors(&mut self) {
        self.register_inherited_constructors();
        let checked = &mut *self.checked;
        let source = self.input.text;
        for call in self
            .input
            .nodes
            .iter()
            .copied()
            .filter(|node| node.kind() == Kind::CallExpression)
            .filter(|node| node.as_call_expression().expression().kind() == Kind::SuperKeyword)
        {
            let Some(class) = call
                .parent()
                .and_then(|statement| statement.parent())
                .and_then(|block| block.parent())
                .and_then(|constructor| constructor.parent())
                .filter(|class| class.kind() == Kind::ClassDeclaration)
            else {
                continue;
            };
            // Only a class of an admitted hierarchy: a behaviour chain drops its `super()`.
            let Some(name) = class.name().and_then(|name| name.global_pos()) else {
                continue;
            };
            let shape = crate::hir::ShapeId(crate::site::checker_offset(
                tsrs_scanner::skip_trivia(source, name),
            ));
            let Some(&(base, base_shape)) = self.project.parents.get(&shape) else {
                continue;
            };
            let Some(start) = call.global_pos() else {
                continue;
            };
            let constructor = base
                .as_class_declaration()
                .members()
                .nodes()
                .iter()
                .find(|member| member.kind() == Kind::Constructor)
                .and_then(|constructor| constructor.global_pos())
                .map(|offset| {
                    crate::hir::FunctionId(super::super::shape_member(
                        base_shape,
                        tsrs_scanner::skip_trivia(source, offset),
                    ))
                })
                .or_else(|| {
                    checked
                        .object_facts
                        .inherited_constructors
                        .get(&base_shape)
                        .map(|(function, _)| *function)
                });
            let at = SourceOffset(tsrs_scanner::skip_trivia(source, start));
            checked
                .project_calls
                .super_constructors
                .insert(at, constructor);
            checked.object_facts.super_receivers.insert(at);
        }
    }
    /// A class of an admitted hierarchy with no constructor of its own below a base that runs one gets
    /// the constructor `super(...)` forwards to: its signature is the base's, and the `super` call
    /// the normalization writes at the start of the class name runs the base's constructor.
    fn register_inherited_constructors(&mut self) {
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        // Calls outside the template need the forwarding identity before the
        // parent copy's checker supplies its concrete signature.
        for &(class, shape) in &self.project.layouts {
            // An absent object has no literal for a ready layout to start the field from, so such
            // a field needs the constructor that field code needs.
            let needs_constructor = checked
                .object_facts
                .ordered_initializers
                .contains_key(&shape)
                || super::hierarchy::runs_field_code(class)
                || super::hierarchy::has_absent_object_field(checker, class);
            if !(checked.object_facts.class_extends.contains_key(&shape)
                || needs_constructor
                    && checked
                        .object_facts
                        .class_extends
                        .values()
                        .any(|base| *base == shape))
                || class
                    .as_class_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .any(|member| member.kind() == Kind::Constructor)
            {
                continue;
            }
            let inherits = self.project.parents.get(&shape).copied();
            let inherited_fact = inherits
                .and_then(|(_, base_shape)| {
                    checked.object_facts.inherited_constructors.get(&base_shape)
                })
                .is_some();
            let base_has_constructor = inherits.is_some_and(|(base, _)| {
                base.as_class_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .any(|member| member.kind() == Kind::Constructor)
            });
            // Why a constructor of its own: the stores of its initialisers need one, and no
            // class above it declares a constructor that could take them.
            if needs_constructor && !inherited_fact && !base_has_constructor {
                checked.project_calls.constructor_signatures.insert(
                    SourceOffset(shape.0),
                    MethodSignature {
                        parameters: Vec::new(),
                        return_kind: ReturnKind::Void,
                        never: false,
                    },
                );
                if inherits.is_some() {
                    checked
                        .project_calls
                        .super_constructors
                        .insert(SourceOffset(shape.0), None);
                    checked
                        .object_facts
                        .super_receivers
                        .insert(SourceOffset(shape.0));
                }
                checked
                    .object_facts
                    .inherited_constructors
                    .insert(shape, (crate::hir::FunctionId(shape.0), Vec::new()));
                continue;
            }
            let Some((base, base_shape)) = inherits else {
                continue;
            };
            let own = base
                .as_class_declaration()
                .members()
                .nodes()
                .iter()
                .copied()
                .find(|member| member.kind() == Kind::Constructor);
            let (function, optional) = match own {
                Some(constructor) => {
                    let Some(offset) = constructor.global_pos() else {
                        continue;
                    };
                    let optional = constructor
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            parameter.question_token().is_some()
                                || parameter.initializer().is_some()
                        })
                        .collect();
                    (
                        crate::hir::FunctionId(super::super::shape_member(
                            base_shape,
                            tsrs_scanner::skip_trivia(source, offset),
                        )),
                        optional,
                    )
                }
                None => match checked.object_facts.inherited_constructors.get(&base_shape) {
                    Some((function, optional)) => {
                        (crate::hir::FunctionId(function.0), optional.clone())
                    }
                    None => continue,
                },
            };
            if base.type_parameters().is_empty() {
                checked
                    .project_calls
                    .inherit_signature(shape, function, &optional);
            }
            checked
                .project_calls
                .super_constructors
                .insert(SourceOffset(shape.0), Some(function));
            checked
                .object_facts
                .super_receivers
                .insert(SourceOffset(shape.0));
            // Why its own function for a class with stores: a class below runs the constructor
            // the normalization writes for it, not the one it forwards to.
            let own_function = if needs_constructor {
                crate::hir::FunctionId(shape.0)
            } else {
                function
            };
            checked
                .object_facts
                .inherited_constructors
                .insert(shape, (own_function, optional));
        }
    }
    pub(super) fn register_helpers(&mut self) -> Result<()> {
        let nodes = &self.input.nodes;
        let function_declarations = &self.input.function_declarations;
        let descriptor_declaration = self.host.library.descriptor_declaration;
        let checker = &mut *self.checker;
        let checked = &mut *self.checked;
        let source = self.input.text;
        let descriptor_type = descriptor_declaration.and_then(|node| {
            let symbol = checker.symbol_at(node.name()?)?;
            (symbol.declarations() == [node])
                .then(|| checker.get_declared_type_of_symbol_exported(symbol))
        });
        decorators::collect(
            checker,
            nodes,
            function_declarations,
            descriptor_type,
            source,
            checked,
        );
        Ok(())
    }
    pub(super) fn register_functions(&mut self) {
        let function_declarations = &self.input.function_declarations;
        let records = &self.project.records;
        let source_shapes = &self.project.source_shapes;
        let return_carriers = self.returns;
        let udon_int = self.host.core.udon_int;
        let array_targets = self.host.core.array_targets;
        let checker = &mut *self.checker;
        let assigned = self.input.assigned(checker);
        let checked = &mut *self.checked;
        let metadata_error = &mut *self.metadata_error;
        let source = self.input.text;
        for declaration in function_declarations {
            // Why a generator has no signature: the loops over it are written out after the check
            // (`generator_loops`), and one that stays is refused where its call is lowered.
            // An overload signature of a generator has no `*` of its own.
            let overload_of_generator = declaration.as_function_declaration().body().is_none()
                && declaration
                    .name()
                    .and_then(|name| checker.symbol_at(name))
                    .is_some_and(|symbol| {
                        symbol.declarations().iter().any(|other| {
                            other.kind() == Kind::FunctionDeclaration
                                && other.as_function_declaration().asterisk_token().is_some()
                        })
                    });
            if overload_of_generator {
                continue;
            }
            if declaration
                .as_function_declaration()
                .asterisk_token()
                .is_some()
            {
                if let Err(error) = register_generator_parameters(
                    checker,
                    *declaration,
                    SignatureContext {
                        udon_int,
                        array_targets,
                        assigned,
                        source_shapes,
                        records,
                        return_carriers,
                    },
                    checked,
                    source,
                ) {
                    metadata_error.get_or_insert(error);
                    break;
                }
                continue;
            }
            if declaration
                .name()
                .and_then(|name| crate::site::Site::of_tsrs_node(source, name))
                .is_some_and(|site| checked.erased.identity_decorator_functions.contains(&site))
            {
                continue;
            }
            if let Some(name) = declaration.name()
                && let Some(start) = name.global_pos()
            {
                match method_signature(
                    checker,
                    *declaration,
                    SignatureContext {
                        udon_int,
                        array_targets,
                        assigned,
                        source_shapes,
                        records,
                        return_carriers,
                    },
                ) {
                    Ok(signature) => {
                        checked.project_calls.function_signatures.insert(
                            SourceOffset(tsrs_scanner::skip_trivia(source, start)),
                            signature,
                        );
                    }
                    Err(error) => {
                        metadata_error.get_or_insert(error);
                        break;
                    }
                }
            }
        }
    }
}

/// The type of the values a `yield*` forwards: the first type argument of the iterator or array
/// type of its operand, or the string type of a string. A `yield*` whose operand has none, or whose element has no representation,
/// has no entry and is left to the lowering's refusal. A `yield*` of a generator call also has the
/// type of its value (`generator_results`) when that has a representation.
fn register_delegated_type(
    checker: &mut Checker,
    node: P<Node>,
    context: SignatureContext<'_>,
    checked: &mut CheckedSource,
    source: &str,
) {
    let SignatureContext {
        udon_int,
        array_targets,
        source_shapes,
        records,
        ..
    } = context;
    let (Some(operand), Some(start)) = (node.as_yield_expression().expression(), node.global_pos())
    else {
        return;
    };
    let mut peeled = operand;
    peeled = wrappers::skip_outer_expressions(peeled, wrappers::PARENTHESES);
    // Why only these: the first type argument is the element of an array and the yield type of a
    // generator, and is not the element of a `Map`.
    let generator = (peeled.kind() == Kind::CallExpression)
        .then(|| {
            checker
                .get_resolved_signature_exported(peeled)
                .declaration()
        })
        .flatten()
        .and_then(implementation)
        .filter(|declaration| super::super::held_generators::is_generator(*declaration));
    let from_generator = generator.is_some();
    let iterable = checker.type_at(operand);
    // A string yields the strings of its code points.
    let widened = checker.get_widened_literal_type_exported(iterable);
    let array = !from_generator && checker.is_array_type_exported(iterable);
    let element = if widened
        .flags()
        .intersects(TypeFlags::String | TypeFlags::StringLiteral)
    {
        widened
    } else if from_generator || array {
        let Some(element) = types::type_argument(checker, iterable, 0) else {
            return;
        };
        checker.get_widened_literal_type_exported(element)
    } else {
        return;
    };
    let Ok(value) = stored_type(
        checker,
        element,
        Position::Signature,
        udon_int,
        array_targets,
        source_shapes,
        records,
    ) else {
        return;
    };
    let at = InstancePosition::authored(tsrs_scanner::skip_trivia(source, start));
    checked.project_calls.generator_delegates.insert(
        at,
        GeneratorDelegate {
            element: value,
            array,
        },
    );
    if !from_generator {
        return;
    }
    // The value of the expression is the return value of the delegate.
    let returned = checker.type_at(node);
    let returned = checker.get_widened_literal_type_exported(returned);
    if let Ok(value) = stored_type(
        checker,
        returned,
        Position::Signature,
        udon_int,
        array_targets,
        source_shapes,
        records,
    ) {
        let condition = super::super::tested::is_condition(node);
        let ordinary = generator.is_some_and(|body| {
            super::super::held_generators::ordinary_generator_identity(checker, peeled, body)
        });
        let projection = (!value.is_primitive()
            && (value.nullable()
                || matches!(value.payload, Some(crate::hir::PayloadKind::Object(_)))))
        .then(|| {
            use crate::check::type_projection::{GeneratorCompletion, PrintableType};
            match GeneratorCompletion::checked(checker, returned, array_targets, |declaration| {
                source_shapes
                    .iter()
                    .any(|(owner, _, _)| *owner == declaration)
            }) {
                Some(GeneratorCompletion::StructuralRecord(projection))
                | Some(GeneratorCompletion::ExistingProjection(projection)) => Some(projection),
                // A nominal home is needed only for the directly tested
                // condition or the shared present class completion. Do not
                // publish a lexical receipt for an unrelated held, alias,
                // generic, or retaining consumer.
                Some(GeneratorCompletion::PresentRootClass) if ordinary => {
                    PrintableType::checked_root_class(
                        checker,
                        source,
                        returned,
                        value,
                        source_shapes,
                    )
                }
                Some(GeneratorCompletion::NullableRootClassCondition) if condition && ordinary => {
                    PrintableType::checked_root_class_completion(
                        checker,
                        source,
                        returned,
                        value,
                        source_shapes,
                    )
                }
                _ => None,
            }
        })
        .flatten()
        .filter(|projection| {
            projection.compatible_with(value)
                && projection.completion_layout_matches(value, records)
        });
        checked.project_calls.generator_results.insert(
            at,
            crate::check::GeneratorResult {
                carrier: value,
                source: projection,
            },
        );
        // The normalizer can only hold preceding evaluations while the
        // checker's original operand types are still available.
        super::super::operand_types::record_operands(
            checker,
            node,
            udon_int,
            array_targets,
            source_shapes,
            records,
            source,
            checked,
        );
    }
}

/// The types of the parameters of a generator, as the locals the loops over it declare for them.
fn register_generator_parameters(
    checker: &mut Checker,
    declaration: P<Node>,
    context: SignatureContext<'_>,
    checked: &mut CheckedSource,
    source: &str,
) -> Result<()> {
    let signature = generator_signature(checker, declaration, context)?;
    // A generator whose elements have no array representation has no collector, and a collection
    // of it keeps the lowering's refusal.
    if let Ok(collector) =
        collector_signature(checker, declaration, context, signature.parameters.clone())
        && let Some(start) = declaration.name().and_then(|name| name.global_pos())
    {
        checked.project_calls.generator_collectors.insert(
            InstancePosition::authored(tsrs_scanner::skip_trivia(source, start)),
            collector,
        );
    }
    // A `this` parameter is not a binding the body reads as a local; its type is the call's context.
    for (parameter, signature) in declaration
        .parameters()
        .iter()
        .filter(|parameter| !tsrs_ast::is_this_parameter(**parameter))
        .zip(signature.parameters)
    {
        if let Some(site) = parameter
            .name()
            .filter(|name| name.kind() == Kind::Identifier)
            .and_then(|name| crate::site::Site::of_tsrs_ident(source, name))
        {
            checked.locals.local_types.insert(site, signature.ty);
        }
    }
    Ok(())
}

/// Whether `declaration` is one of the accessors in `declarations` and they are at most one getter
/// and one setter, which is all a property can declare as accessors in a class.
fn is_accessor_pair(declarations: &[P<Node>], declaration: P<Node>) -> bool {
    declarations.contains(&declaration)
        && declarations.len() <= 2
        && declarations
            .iter()
            .all(|node| matches!(node.kind(), Kind::GetAccessor | Kind::SetAccessor))
        && declarations
            .iter()
            .filter(|node| node.kind() == declaration.kind())
            .count()
            == 1
}
