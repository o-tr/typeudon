use crate::check::STUB_MODULES;
use crate::check::SourceOffset;
use crate::check::variants::Read;
use crate::check::{CheckedSource, HostSymbol};
use anyhow::{Result, bail, ensure};
use oxc_allocator::{Allocator, Vec};
use oxc_ast::ast::*;
use oxc_span::GetSpan as _;
use typeudon_frontend_registration::top_level;
use typeudon_semantics::property_name::property_name;

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> Result<std::collections::HashMap<String, typeudon_hir::BehaviourOptions>> {
    let mut sync_modes = std::collections::HashMap::new();
    let statements = std::mem::replace(&mut program.body, Vec::new_in(&allocator));
    for statement in statements {
        let span = statement.span();
        // Every refusal of the statement's checks is placed at it when the check names nothing closer.
        (|| -> Result<()> {
            match statement {
                Statement::ImportDeclaration(import) => validate_import(&import, checked)?,
                Statement::ExportDeclaration(export) => match export.unbox().declaration {
                    Declaration::ClassDeclaration(mut class) => {
                        validate_serialized_class_scope(&class, checked)?;
                        if class.id.as_ref().is_some_and(|id| {
                            checked
                                .object_facts
                                .record_classes
                                .contains(&SourceOffset(id.span.start))
                                || checked
                                    .object_facts
                                    .error_subclasses
                                    .contains(&SourceOffset(id.span.start))
                        }) {
                            return Ok(());
                        }
                        if let (Some(options), Some(id)) =
                            (normalize_class(allocator, &mut class, checked)?, &class.id)
                        {
                            sync_modes.insert(id.name.to_string(), options);
                        }
                        program.body.push(Statement::ClassDeclaration(class));
                    }
                    Declaration::FunctionDeclaration(function) => {
                        program.body.push(Statement::FunctionDeclaration(function));
                    }
                    Declaration::TSInterfaceDeclaration(_)
                    | Declaration::TSTypeAliasDeclaration(_) => {}
                    _ => typeudon_hir::bail_unsupported!(
                        "only named class or type exports are supported"
                    ),
                },
                Statement::TSInterfaceDeclaration(_) | Statement::TSTypeAliasDeclaration(_) => {}
                // A normalization pass that removes a top-level statement leaves one behind.
                Statement::EmptyStatement(_) => {}
                Statement::VariableDeclaration(declaration) => {
                    program
                        .body
                        .push(Statement::VariableDeclaration(declaration));
                }
                Statement::FunctionDeclaration(function) => {
                    if function.id.as_ref().is_some_and(|id| {
                        checked.erased.identity_decorator_functions.contains(
                            &typeudon_frontend_registration::site::Site::of_oxc_binding(id),
                        )
                    }) {
                        return Ok(());
                    }
                    program.body.push(Statement::FunctionDeclaration(function))
                }
                Statement::ClassDeclaration(mut class) => {
                    validate_serialized_class_scope(&class, checked)?;
                    if class.id.as_ref().is_some_and(|id| {
                        checked
                            .object_facts
                            .record_classes
                            .contains(&SourceOffset(id.span.start))
                            || checked
                                .object_facts
                                .error_subclasses
                                .contains(&SourceOffset(id.span.start))
                    }) {
                        return Ok(());
                    }
                    if let (Some(options), Some(id)) =
                        (normalize_class(allocator, &mut class, checked)?, &class.id)
                    {
                        sync_modes.insert(id.name.to_string(), options);
                    }
                    program.body.push(Statement::ClassDeclaration(class));
                }
                statement if typeudon_frontend_registration::shared::runs_in_module(&statement) => {
                    program.body.push(statement);
                }
                _ => typeudon_hir::bail_unsupported!(
                    "only trusted host imports and one behaviour class are supported"
                ),
            }
            Ok(())
        })()
        .map_err(|error| {
            let origin = crate::hir::Origin {
                start: span.start,
                end: span.end,
            };
            typeudon_hir::placed(error, "statement", origin)
        })?;
    }
    Ok(sync_modes)
}

fn validate_import(import: &ImportDeclaration<'_>, checked: &CheckedSource) -> Result<()> {
    if import.import_kind.is_type()
        && let Some(specifier) = import.source.value.as_str()
        && checked
            .generated
            .behaviour_classes
            .values()
            .find_map(|c| c.modules.as_ref())
            .is_some_and(|m| m.type_imports.contains(specifier))
    {
        return Ok(());
    }
    typeudon_hir::ensure_supported!(
        import.phase.is_none() && import.with_clause.is_none(),
        "only ordinary named host imports are supported"
    );
    let allowed: &[(HostSymbol, &str)] = match import
        .source
        .value
        .as_str()
        .and_then(|module| module.strip_prefix(STUB_MODULES))
    {
        Some("ArrayTypes") => &[(HostSymbol::UdonArray, "UdonArray")],
        Some("ListTypes") => &[
            (HostSymbol::UdonList, "UdonList"),
            (HostSymbol::UdonListHelper, "ValueType"),
            (HostSymbol::UdonListHelper, "DefaultGuard"),
        ],
        Some("SystemTypes") => &[
            (HostSymbol::Convert, "Convert"),
            (HostSymbol::Type, "Type"),
            (HostSymbol::SystemArray, "SystemArray"),
            (HostSymbol::SystemByteArray, "SystemByteArray"),
            (HostSymbol::SystemBitConverter, "SystemBitConverter"),
            (HostSymbol::SystemStringOps, "SystemStringOps"),
            (HostSymbol::SystemInt32Array, "SystemInt32Array"),
            (HostSymbol::SystemSingle, "SystemSingle"),
            (HostSymbol::SystemInt64Array, "SystemInt64Array"),
            (HostSymbol::SystemBooleanArray, "SystemBooleanArray"),
            (HostSymbol::SystemSingleArray, "SystemSingleArray"),
            (HostSymbol::SystemMath, "SystemMath"),
        ],
        Some("UnityTypes") => &[
            (HostSymbol::Debug, "Debug"),
            (HostSymbol::Mathf, "Mathf"),
            (HostSymbol::Vector3, "Vector3"),
            (HostSymbol::Vector2, "Vector2"),
        ],
        Some("TypeUdonBehaviour") => &[(HostSymbol::TypeUdonBehaviour, "TypeUdonBehaviour")],
        Some("UdonDecorators") => &[
            (HostSymbol::UdonBehaviour, "UdonBehaviour"),
            (HostSymbol::UdonStatic, "UdonStatic"),
            (HostSymbol::SerializeField, "SerializeField"),
            (HostSymbol::SubBehaviour, "SubBehaviour"),
            (HostSymbol::Owner, "Owner"),
            (HostSymbol::UdonSynced, "UdonSynced"),
        ],
        Some("UdonTypes") => &[
            (HostSymbol::UdonInt, "UdonInt"),
            (HostSymbol::UdonByte, "UdonByte"),
            (HostSymbol::UdonLong, "UdonLong"),
            (HostSymbol::UdonUInt, "UdonUInt"),
            (HostSymbol::UdonULong, "UdonULong"),
            (HostSymbol::UdonDouble, "UdonDouble"),
            (HostSymbol::UdonFloat, "UdonFloat"),
            (HostSymbol::UdonTypeConverters, "UdonTypeConverters"),
            (HostSymbol::Nameof, "nameof"),
        ],
        // Unity objects are admitted below by their authenticated declaration.
        Some("VRChatTypes") => &[],
        Some("DataContainerTypes") => &[
            (HostSymbol::DataList, "DataList"),
            (HostSymbol::DataDictionary, "DataDictionary"),
            (HostSymbol::DataToken, "DataToken"),
        ],
        _ => typeudon_hir::bail_unsupported!(
            "unsupported import module `{}`: import from `{STUB_MODULES}` followed by ArrayTypes, DataContainerTypes, ListTypes, SystemTypes, TypeUdonBehaviour, UdonDecorators, UdonTypes, UnityTypes or VRChatTypes",
            import.source.value.as_str().unwrap_or_default()
        ),
    };
    let Some(specifiers) = &import.specifiers else {
        typeudon_hir::bail_unsupported!("side-effect imports are unsupported");
    };
    typeudon_hir::ensure_supported!(!specifiers.is_empty(), "empty host imports are unsupported");
    for specifier in specifiers {
        let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier else {
            typeudon_hir::bail_unsupported!("default and namespace imports are unsupported");
        };
        let capability = checked.references.host_references.get(
            &typeudon_frontend_registration::site::Site::of_oxc_binding(&specifier.local),
        );
        ensure!(
            allowed
                .iter()
                .any(|(kind, name)| Some(kind) == capability && specifier.imported.name() == *name)
                // Unity objects are opaque references, so only their type is importable.
                || (matches!(
                    capability,
                    Some(HostSymbol::External(_) | HostSymbol::Enum(_))
                )
                    && matches!(
                        import
        .source
        .value
        .as_str()
        .and_then(|module| module.strip_prefix(STUB_MODULES)),
                        Some(
                            "UnityTypes"
                                | "VRChatTypes"
                                | "SystemTypes"
                                | "UdonTypes"
                                | "DataContainerTypes"
                        )
                    )),
            "import does not name a declaration of the Udon stubs"
        );
        let type_only = import.import_kind == ImportOrExportKind::Type
            || specifier.import_kind == ImportOrExportKind::Type;
        typeudon_hir::ensure_supported!(
            capability != Some(&HostSymbol::Type) || type_only,
            "System.Type is supported only as a type import from the Udon stubs"
        );
        ensure!(
            !type_only
                || matches!(
                    capability,
                    Some(
                        HostSymbol::Type
                            | HostSymbol::UdonArray
                            | HostSymbol::UdonList
                            | HostSymbol::UdonListHelper
                            | HostSymbol::UdonByte
                            | HostSymbol::UdonInt
                            | HostSymbol::UdonLong
                            | HostSymbol::UdonUInt
                            | HostSymbol::UdonULong
                            | HostSymbol::UdonDouble
                            | HostSymbol::UdonFloat
                            | HostSymbol::DataList
                            | HostSymbol::DataDictionary
                            | HostSymbol::DataToken
                            | HostSymbol::External(_)
                            | HostSymbol::Enum(_)
                    )
                ),
            "only the supported types of the Udon stubs can be imported as types"
        );
    }
    Ok(())
}

/// A class of only static members is a helper, unless it is a base of a behaviour chain: that
/// one is a behaviour whose statics stay on it.
pub fn is_static_helper(class: &Class<'_>, checked: &CheckedSource) -> bool {
    !class.id.as_ref().is_some_and(|id| {
        checked
            .object_facts
            .chain_bases
            .contains_key(&crate::hir::ShapeId(id.span.start))
    }) && !class.body.body.is_empty()
        && class.body.body.iter().all(|member| {
            matches!(member, ClassElement::MethodDefinition(method)
            if method.r#static && method.kind == MethodDefinitionKind::Method)
                || matches!(member, ClassElement::PropertyDefinition(field) if field.r#static)
        })
}

/// A class of fields, static methods and one constructor that no behaviour is: a behaviour that
/// declares nothing else (the base of a chain) is a behaviour all the same.
pub fn is_constructor_helper(class: &Class<'_>, checked: &CheckedSource) -> bool {
    if is_declared_behaviour(class, checked) {
        return false;
    }
    let mut constructors = 0;
    for member in &class.body.body {
        match member {
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor && !method.r#static =>
            {
                constructors += 1
            }
            ClassElement::PropertyDefinition(_) => {}
            ClassElement::MethodDefinition(method)
                if method.r#static && method.kind == MethodDefinitionKind::Method => {}
            _ => return false,
        }
    }
    constructors == 1
}

pub fn is_object_helper(class: &Class<'_>, checked: &CheckedSource) -> bool {
    class.id.as_ref().is_some_and(|name| {
        checked
            .object_facts
            .source_object_shapes
            .contains(&crate::hir::ShapeId(name.span.start))
            || checked
                .object_facts
                .retained_object_shapes
                .contains(&crate::hir::ShapeId(name.span.start))
            // A local that may also be null or undefined holds the class all the same.
            || checked.locals.local_types.values().any(|ty| {
                ty.payload
                    == Some(crate::hir::PayloadKind::Object(crate::hir::ShapeId(
                        name.span.start,
                    )))
            })
            || checked
                .object_facts
                .object_field_shapes
                .values()
                .any(|shape| *shape == crate::hir::ShapeId(name.span.start))
            // A member reached through a value of the class names the member's body, so the class
            // has a layout whether or not anything constructs it. Why not leave it without one
            // because no instance can exist: the value may still be an absent element, a missing
            // Map entry or a null result, and the call, read or write stays in the program.
            || checked
                .object_facts
                .member_receiver_shapes
                .contains(&crate::hir::ShapeId(name.span.start))
            // A field every arm of a union has is read and written by asking which arm the value
            // is, which names the layout of each arm whether or not anything constructs it. Why
            // not every class a view lists: a class that no code reads this way needs no layout,
            // and lowering one would refuse what only its own members hold.
            || dispatches_over(checked, crate::hir::ShapeId(name.span.start))
            // A class of a hierarchy the program keeps, whether or not anything constructs it:
            // a base has its members lowered once, with the layout of the class, and each
            // subclass takes them over.
            || checked
                .object_facts
                .class_extends
                .iter()
                .any(|(class, base)| {
                    [class, base].contains(&&crate::hir::ShapeId(name.span.start))
                })
            || checked
                .project_calls
                .object_method_calls
                .values()
                .any(|target| target.shape == crate::hir::ShapeId(name.span.start))
            || checked
                .object_facts
                .object_field_references
                .values()
                .any(|target| target.shape == crate::hir::ShapeId(name.span.start))
            || (!is_constructor_helper(class, checked)
                && (checked
                    .object_facts
                    .source_constructed_shapes
                    .contains(&crate::hir::ShapeId(name.span.start))
                    || checked
                        .object_facts
                        .object_new_shapes
                        .values()
                        .any(|shape| *shape == crate::hir::ShapeId(name.span.start))))
            || (checked
                .project_calls
                .method_signatures
                .values()
                .chain(checked.project_calls.function_signatures.values())
                .chain(checked.project_calls.constructor_signatures.values())
                .any(|signature| {
                    let target = Some(crate::hir::PayloadKind::Object(crate::hir::ShapeId(
                        name.span.start,
                    )));
                    signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.payload == target)
                        || match signature.return_kind {
                            crate::check::ReturnKind::Void => false,
                            crate::check::ReturnKind::Value(ty) => ty.payload == target,
                            crate::check::ReturnKind::Async(ty) => {
                                ty.is_some_and(|ty| ty.payload == target)
                            }
                        }
                }))
    })
}

/// Records the behaviour classes while their decorators and bases are still in the source.
pub fn record_behaviour_classes(program: &Program<'_>, checked: &mut CheckedSource) {
    let classes: std::vec::Vec<_> = top_level::classes(program)
        .filter_map(|class| Some(SourceOffset(class.id.as_ref()?.span.start)))
        .collect();
    let declared: std::collections::HashSet<_> = classes.iter().copied().collect();
    let written = |class: &SourceOffset| {
        let behaviour = checked.object_facts.written_behaviours.get(class);
        behaviour.map_or((false, false), |written| (written.decorated, written.based))
    };
    // A decorated class that extends a project class: that class and its ancestors are its chain.
    for &class in &classes {
        if !written(&class).0 {
            continue;
        }
        let leaf = crate::hir::ShapeId(class.0);
        let mut at = class;
        // Why bounded: an `extends` cycle must not keep this walking.
        for _ in 0..declared.len() {
            let Some(&base) = checked.object_facts.class_bases.get(&at) else {
                break;
            };
            if !declared.contains(&base) {
                break;
            }
            checked
                .object_facts
                .chain_bases
                .insert(crate::hir::ShapeId(base.0), leaf);
            checked.object_facts.chain_leaves.insert(leaf);
            // Static storage uses the same checked heritage edge as the behaviour
            // chain. Keep any fact already recorded by ordinary hierarchy admission.
            checked
                .object_facts
                .static_extends
                .entry(crate::hir::ShapeId(at.0))
                .or_insert(crate::hir::ShapeId(base.0));
            at = base;
        }
    }
    let classes: std::vec::Vec<_> = classes
        .iter()
        .map(|class| (crate::hir::ShapeId(class.0), written(class)))
        .collect();
    for (shape, (decorated, based)) in classes {
        let based = based || checked.object_facts.chain_leaves.contains(&shape);
        if decorated || based || checked.object_facts.chain_bases.contains_key(&shape) {
            checked.object_facts.behaviour_shapes.insert(shape);
        }
        if decorated && based {
            checked.object_facts.entry_behaviour_shapes.insert(shape);
        }
        if based && !decorated && !checked.object_facts.chain_bases.contains_key(&shape) {
            checked.object_facts.sub_behaviour_shapes.insert(shape);
        }
    }
}

/// Whether the class declares itself a behaviour with both the decorator and the base, which is
/// what makes a class named after its file that file's program.
fn is_entry_behaviour(class: &Class<'_>, checked: &CheckedSource) -> bool {
    class.id.as_ref().is_some_and(|id| {
        checked
            .object_facts
            .entry_behaviour_shapes
            .contains(&crate::hir::ShapeId(id.span.start))
    })
}

/// Whether the class extends `TypeUdonBehaviour` without `@UdonBehaviour`: a sub-behaviour, which
/// is a program of its owner's batch and which only a `@SubBehaviour` field holds.
pub fn is_sub_behaviour(class: &Class<'_>, checked: &CheckedSource) -> bool {
    class.id.as_ref().is_some_and(|id| {
        checked
            .object_facts
            .sub_behaviour_shapes
            .contains(&crate::hir::ShapeId(id.span.start))
    })
}

/// Whether the class is a program: a root or a sub-behaviour.
pub fn is_program_behaviour(class: &Class<'_>, checked: &CheckedSource) -> bool {
    is_entry_behaviour(class, checked) || is_sub_behaviour(class, checked)
}

/// A function value that reads `this` holds the object it was made in, which for a behaviour is a
/// value of a behaviour class: that is refused where the function is written and not as a field
/// of a class the author never wrote.
pub fn reject_captured_behaviour_this(
    program: &Program<'_>,
    checked: &CheckedSource,
) -> Result<()> {
    for statement in &program.body {
        let Some(class) = top_level::declared_class(statement) else {
            continue;
        };
        let Some(id) = class.id.as_ref() else {
            continue;
        };
        // The first such function in the file, which is where the author starts.
        let written = checked
            .function_tags
            .closure_functions
            .iter()
            .filter(|(_, function)| {
                function.owner.is_some_and(|owner| {
                    owner.shape == crate::hir::ShapeId(id.span.start)
                        && !owner
                            .source
                            .zip(owner.native())
                            .is_some_and(|(source, native)| {
                                checked.nominal_behaviours.owner_value(source) == Some(native)
                            })
                })
            })
            .map(|(span, _)| (span.start.offset, span.end))
            .min();
        if let Some((start, end)) = written
            && is_declared_behaviour(class, checked)
        {
            return Err(typeudon_hir::Unsupported::reject_at(
                crate::hir::Origin { start, end },
                format!(
                    "a function value that reads `this` in the behaviour class `{}` is unsupported: it would hold the behaviour itself, and a behaviour cannot be a value held by another object; read the members it needs into locals before making the function, or move them into a helper class",
                    id.name
                ),
            ));
        }
    }
    Ok(())
}

pub fn is_declared_behaviour(class: &Class<'_>, checked: &CheckedSource) -> bool {
    class.id.as_ref().is_some_and(|id| {
        checked
            .object_facts
            .behaviour_shapes
            .contains(&crate::hir::ShapeId(id.span.start))
    })
}

fn normalize_class<'a>(
    allocator: &'a Allocator,
    class: &mut Class<'a>,
    checked: &CheckedSource,
) -> Result<Option<typeudon_hir::BehaviourOptions>> {
    let object_helper = is_object_helper(class, checked);
    if is_static_helper(class, checked) || is_constructor_helper(class, checked) || object_helper {
        typeudon_hir::ensure_supported!(
            !(object_helper && is_declared_behaviour(class, checked)),
            "a behaviour class cannot be used as a value type (a return, field, local, or a parameter of another class; only a parameter of its own methods is supported): pass the data it carries, or move that data into a separate helper class; a behaviour that is a component of its own is held by a `@SubBehaviour` field"
        );
        typeudon_hir::ensure_supported!(
            class.heritage.is_none()
                || class.id.as_ref().is_some_and(|id| {
                    checked
                        .object_facts
                        .class_extends
                        .contains_key(&crate::hir::ShapeId(id.span.start))
                }),
            "a helper class cannot extend another class, Error included unless it can be an Error subclass: scalar fields, methods, getters and a constructor, with no field that other code could observe before ECMAScript defines it: a thrown value is told apart by its class only for such a subclass"
        );
        ensure!(
            class.id.is_some() && !class.declare && class.type_parameters.is_none(),
            "helper classes must be named, ordinary and non-generic"
        );
        // The authenticated declaration returns nothing, so a legacy class decorator leaves the
        // class unchanged and erasing it preserves Node's behaviour.
        typeudon_hir::ensure_supported!(
            class.decorators.iter().all(|decorator| matches!(
                &decorator.expression,
                Expression::Identifier(id)
                    if checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id))
                        == Some(&HostSymbol::UdonStatic)
            )),
            "helper classes support only the @UdonStatic decorator of the Udon stubs"
        );
        // An abstract method stands for the override of each class below it: every call is
        // retargeted to one, so the empty body of the placeholder never runs.
        for member in &mut class.body.body {
            if let ClassElement::MethodDefinition(method) = member
                && method.r#type == MethodDefinitionType::TSAbstractMethodDefinition
            {
                method.r#type = MethodDefinitionType::MethodDefinition;
                let builder = oxc_ast::builder::AstBuilder::new(allocator);
                method.value.body = Some(oxc_allocator::Box::new_in(
                    FunctionBody::new(
                        method.value.span,
                        Vec::new_in(&builder),
                        {
                            let mut statements = Vec::new_in(&builder);
                            // Why a throw and not an empty body: a body that can end without a
                            // value is refused for a method that returns one.
                            statements.push(Statement::new_throw_statement(
                                method.value.span,
                                Expression::new_string_literal(
                                    method.value.span,
                                    "abstract",
                                    None,
                                    &builder,
                                ),
                                &builder,
                            ));
                            statements
                        },
                        &builder,
                    ),
                    &builder,
                ));
            }
        }
        erase_host_declarations(class, &|expression| {
            is_host_declaration(expression, checked)
        });
        return Ok(None);
    }

    // The heritage of a chain names a project class and is kept: the lowering reads it.
    let in_chain = class.id.as_ref().is_some_and(|id| {
        let shape = crate::hir::ShapeId(id.span.start);
        checked.object_facts.chain_bases.contains_key(&shape)
            || checked.object_facts.chain_leaves.contains(&shape)
    });
    if let Some(heritage) = class.heritage.as_ref().filter(|heritage| {
        !(in_chain
            && matches!(&heritage.expression, Expression::Identifier(base)
                if !checked.references.host_references.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_ident(base))))
    }) {
        let Expression::Identifier(base) = &heritage.expression else {
            typeudon_hir::bail_unsupported!(
                "only the TypeUdonBehaviour base of the Udon stubs is supported"
            );
        };
        typeudon_hir::ensure_supported!(
            heritage.type_arguments.is_none()
                && checked
                    .references
                    .host_references
                    .get(&typeudon_frontend_registration::site::Site::of_oxc_ident(base))
                    == Some(&HostSymbol::TypeUdonBehaviour),
            "only the TypeUdonBehaviour base of the Udon stubs is supported"
        );
    }
    typeudon_hir::ensure_supported!(
        class.decorators.len() <= 1,
        "multiple class decorators are unsupported"
    );
    let mut declared = None;
    for decorator in &class.decorators {
        let Expression::CallExpression(call) = &decorator.expression else {
            bail!("expected @UdonBehaviour() imported from the Udon stubs");
        };
        let Expression::Identifier(callee) = &call.callee else {
            bail!("expected @UdonBehaviour() imported from the Udon stubs");
        };
        let options = behaviour_options(&call.arguments);
        typeudon_hir::ensure_supported!(
            !call.optional
                && options.is_some()
                && call.type_arguments.is_none()
                && checked.references.host_references.get(
                    &typeudon_frontend_registration::site::Site::of_oxc_ident(callee)
                ) == Some(&HostSymbol::UdonBehaviour),
            "only @UdonBehaviour() or @UdonBehaviour({{ syncMode: \"None\" | \"Continuous\" | \"Manual\", namespace: \"A.B\" }}) with literal options is supported; a namespace is dot-separated C# identifiers that are no keywords"
        );
        declared = options.filter(|options| *options != typeudon_hir::BehaviourOptions::default());
    }
    // These authenticated host declarations are empty runtime capabilities;
    // allowing Oxc to lower them would introduce unnecessary JavaScript helpers.
    erase_host_declarations(class, &|expression| {
        is_host_declaration(expression, checked)
    });
    Ok(declared)
}

/// Whether `expression` names a host declaration, or calls one, as the checker resolved it.
fn is_host_declaration(expression: &Expression<'_>, checked: &CheckedSource) -> bool {
    let callee = match expression {
        Expression::CallExpression(call) => &call.callee,
        other => other,
    };
    matches!(callee, Expression::Identifier(id)
        if checked.references.host_references.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)))
}

/// Drops the host's decorators from `decorators`: `@SerializeField`, `@UdonSynced`.
pub fn erase_host_decorators(
    decorators: &mut Vec<'_, Decorator<'_>>,
    is_host: &impl Fn(&Expression<'_>) -> bool,
) {
    decorators.retain(|decorator| !is_host(&decorator.expression));
}

/// Drops what a class declares only for the host: its decorators, its `extends` of the host's base
/// and its `implements`, which is checked source typing and not runtime inheritance. `is_host`
/// tells a host declaration from the program's own, which a program's JavaScript keeps.
pub fn erase_host_declarations(class: &mut Class<'_>, is_host: &impl Fn(&Expression<'_>) -> bool) {
    erase_host_decorators(&mut class.decorators, is_host);
    if class
        .heritage
        .as_ref()
        .is_some_and(|heritage| is_host(&heritage.expression))
    {
        class.heritage = None;
    }
    class.implements.clear();
}

/// Whether a field carries a serialized-field decorator. `@SubBehaviour` on a helper field is
/// rewritten into constructor parameters by the held-behaviour AST pass instead, so it is not a
/// serialized field of the helper.
fn has_serialized_decorators(field: &PropertyDefinition<'_>, checked: &CheckedSource) -> bool {
    let sub_behaviour = |decorator: &Decorator<'_>| {
        let callee = match &decorator.expression {
            Expression::Identifier(id) => id,
            Expression::CallExpression(call) => match &call.callee {
                Expression::Identifier(id) => id,
                _ => return false,
            },
            _ => return false,
        };
        checked.references.host_references.get(
            &typeudon_frontend_registration::site::Site::of_oxc_ident(callee),
        ) == Some(&HostSymbol::SubBehaviour)
    };
    field.decorators.iter().any(|decorator| {
        !sub_behaviour(decorator)
            && !checked
                .erased
                .identity_decorators
                .contains(&typeudon_frontend_registration::site::Site::of_oxc_decorator(decorator))
    })
}

fn validate_serialized_class_scope(class: &Class<'_>, checked: &CheckedSource) -> Result<()> {
    if class.body.body.iter().any(|member| {
        matches!(member,
        ClassElement::PropertyDefinition(field) if has_serialized_decorators(field, checked))
    }) {
        let decorated_behavior = class.decorators.iter().any(|decorator| {
            matches!(&decorator.expression, Expression::CallExpression(call)
                if matches!(&call.callee, Expression::Identifier(id)
                    if checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)) == Some(&HostSymbol::UdonBehaviour)))
        });
        let inherited_behavior = class.heritage.as_ref().is_some_and(|heritage| {
            matches!(&heritage.expression, Expression::Identifier(id)
                if checked.references.host_references.get(&typeudon_frontend_registration::site::Site::of_oxc_ident(id)) == Some(&HostSymbol::TypeUdonBehaviour))
        });
        typeudon_hir::ensure_supported!(
            decorated_behavior || inherited_behavior,
            "SerializeField requires a class with @UdonBehaviour or the TypeUdonBehaviour base"
        );
        typeudon_hir::ensure_supported!(
            !is_static_helper(class, checked)
                && !is_constructor_helper(class, checked)
                && !class.id.as_ref().is_some_and(|id| checked
                    .object_facts
                    .record_classes
                    .contains(&SourceOffset(id.span.start))),
            "serialized fields are supported only on the behavior class"
        );
    }
    Ok(())
}

// Called only after frontend admission has retained every supported property
// decorator as owned field metadata. No decorator capability is erased earlier.
pub fn erase_serialized_fields(program: &mut Program<'_>) {
    for statement in &mut program.body {
        if let Statement::ClassDeclaration(class) = statement {
            for member in &mut class.body.body {
                if let ClassElement::PropertyDefinition(field) = member {
                    field.decorators.clear();
                }
            }
        }
    }
}

// Inspect original syntax before pruning unused functions or structural classes.
// A serialized field on a discarded helper must still be diagnosed.
pub fn validate_serialized_scopes(program: &Program<'_>, checked: &CheckedSource) -> Result<()> {
    use oxc_ast_visit::Visit;
    struct Scopes<'c> {
        checked: &'c CheckedSource,
        functions: usize,
        classes: usize,
        error: Option<anyhow::Error>,
    }
    impl<'a> Visit<'a> for Scopes<'_> {
        fn enter_node(&mut self, node: oxc_ast::AstKind<'a>) {
            match node {
                oxc_ast::AstKind::Function(_) => self.functions += 1,
                oxc_ast::AstKind::Class(class) => {
                    if self.error.is_none() {
                        let decorated = class.body.body.iter().any(|m| {
                            matches!(m,
                            ClassElement::PropertyDefinition(f)
                                if has_serialized_decorators(f, self.checked))
                        });
                        self.error = if decorated && (self.functions > 0 || self.classes > 0) {
                            Some(typeudon_hir::Unsupported::reject(
                                "serialized fields are supported only on the top-level behavior class"
                                    .to_string(),
                            ))
                        } else {
                            validate_serialized_class_scope(class, self.checked).err()
                        };
                    }
                    self.classes += 1;
                }
                _ => {}
            }
        }
        fn leave_node(&mut self, node: oxc_ast::AstKind<'a>) {
            match node {
                oxc_ast::AstKind::Function(_) => self.functions -= 1,
                oxc_ast::AstKind::Class(_) => self.classes -= 1,
                _ => {}
            }
        }
    }
    let mut scopes = Scopes {
        checked,
        functions: 0,
        classes: 0,
        error: None,
    };
    scopes.visit_program(program);
    if let Some(error) = scopes.error {
        return Err(error);
    }
    Ok(())
}

/// The options a literal `@UdonBehaviour(...)` names, `None` for any other form. An option is
/// never dropped, because a component left on another sync mode would change what the world does
/// and a stub left in another namespace would not be the class that the scripts call; a form whose
/// value is not known here is refused, as is an option named twice.
fn behaviour_options(arguments: &[Argument<'_>]) -> Option<typeudon_hir::BehaviourOptions> {
    use typeudon_hir::{BehaviourOptions, BehaviourSyncMode};
    let mut declared = BehaviourOptions::default();
    let properties = match arguments {
        [] => return Some(declared),
        [Argument::ObjectExpression(options)] => &options.properties,
        _ => return None,
    };
    let mut seen_sync_mode = false;
    for property in properties {
        let ObjectPropertyKind::ObjectProperty(property) = property else {
            return None;
        };
        if property.computed || property.method || property.shorthand {
            return None;
        }
        let Expression::StringLiteral(value) = &property.value else {
            return None;
        };
        let value = value.value.as_str()?;
        let name = property_name(&property.key)?;
        match () {
            () if name == "syncMode" && !seen_sync_mode => {
                seen_sync_mode = true;
                declared.sync_mode = Some(match value {
                    "None" => BehaviourSyncMode::None,
                    "Continuous" => BehaviourSyncMode::Continuous,
                    "Manual" => BehaviourSyncMode::Manual,
                    _ => return None,
                });
            }
            () if name == "namespace"
                && declared.namespace.is_none()
                && typeudon_hir::is_csharp_namespace(value) =>
            {
                declared.namespace = Some(value.to_owned());
            }
            () => return None,
        }
    }
    Some(declared)
}

/// Whether a shared field read or write of a union asks whether a value is the class `shape`.
fn dispatches_over(checked: &CheckedSource, shape: crate::hir::ShapeId) -> bool {
    let arms = |arms: &[(crate::hir::ShapeId, u32)]| arms.iter().any(|(arm, _)| *arm == shape);
    checked
        .view_facts
        .variant_reads
        .values()
        .any(|(read, _)| matches!(read, Read::Shared { arms: read } if arms(read)))
        || checked
            .view_facts
            .shared_writes
            .values()
            .any(|write| arms(write))
}
