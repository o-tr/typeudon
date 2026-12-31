//! Restore authored ECMAScript semantics in printable programs after lowering.
//! Lowering represents checked class accessors as direct calls. The printable
//! program can retain property operations even for a concrete receiver, as
//! well as dispatch through a view or base class. Restore transformed class
//! accessor declarations and their exact checked call sites for the oracle.
use super::*;
use oxc_allocator::UnstableAddress;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_codegen::Codegen;
use oxc_span::{GetSpan, SourceType};
use typeudon_frontend_registration::static_receivers::{
    LiftArgument, LiftReceiverPlan, plan_lift_receivers,
};

#[path = "output_callbacks.rs"]
pub(super) mod callbacks;

pub(super) enum Property {
    Getter,
    Setter(String),
}

/// Lowering still needs the direct calls and their checked identities.
pub fn typescript(program: &Program<'_>, bindings: &Bindings) -> anyhow::Result<String> {
    if !needs_restore(bindings)
        && bindings.output_callables.is_empty()
        && bindings.output_nominal_homes.is_empty()
        && bindings.output_optional_members.is_empty()
    {
        return Ok(Codegen::new().build(program).code);
    }
    let allocator = Allocator::default();
    let mut copy = program.clone_in(&allocator);
    restore(&allocator, &mut copy, bindings)?;
    print_typescript_final(&allocator, &mut copy, bindings)
}

fn needs_restore(bindings: &Bindings) -> bool {
    !bindings.output_accessors.is_empty()
        || !bindings.output_callbacks.is_empty()
        || !bindings.default_constructors.is_empty()
        || !bindings.output_held_loops.is_empty()
        || !bindings.output_held_discriminants.is_empty()
        || !bindings.output_optional_parameters.is_empty()
        || !bindings.output_static_this.is_empty()
        || bindings.output_direct_lifts.has_private()
}

/// Held TypeScript shares its tree with the JavaScript transform. Keep the
/// module declarations intact there so the executable projection has to
/// prove its own complete call graph after stripping and transformation.
pub fn held_typescript(program: &Program<'_>, bindings: &Bindings) -> anyhow::Result<String> {
    if !bindings.output_direct_lifts.has_private()
        && bindings.output_callables.is_empty()
        && bindings.output_nominal_homes.is_empty()
        && bindings.output_optional_parameters.is_empty()
        && bindings.output_optional_members.is_empty()
    {
        return Ok(Codegen::new().build(program).code);
    }
    let allocator = Allocator::default();
    print_typescript_final(&allocator, &mut program.clone_in(&allocator), bindings)
}

/// Correlated dispatch can clone calls and class transforms can move them.
/// Plan and verify lexical placement on the exact tree consumed by codegen.
pub fn print_final<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
) -> anyhow::Result<String> {
    prepare_printable_homes(allocator, program, bindings)?;
    printable_callables(allocator, program, bindings, false)?;
    Ok(Codegen::new().build(program).code)
}

fn print_typescript_final<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
) -> anyhow::Result<String> {
    prepare_printable_homes(allocator, program, bindings)?;
    restore_optional_parameters(program, &bindings.output_optional_parameters);
    super::optional::restore_printable_members(
        allocator,
        program,
        &bindings.output_optional_members,
    );
    printable_callables(allocator, program, bindings, true)?;
    super::nominal_enum_output::materialize(allocator, program, &bindings.output_nominal_homes)?;
    Ok(Codegen::new().build(program).code)
}

/// One generated class instance owns the captures and the checked calling convention.
/// Return a single bound entry per construction, so aliases and repeated module reads
/// keep their identity. The wider entries still dispatch through that same instance.
/// The assertion is confined to construction: all generated members are installed
/// before the result escapes. No global names are needed in the user's scope.
fn printable_callables<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
    typescript: bool,
) -> anyhow::Result<()> {
    if bindings.output_callables.is_empty() {
        return Ok(());
    }
    for statement in &mut program.body {
        let Statement::ClassDeclaration(class) = statement else {
            continue;
        };
        let Some(entry) = class.id.as_ref().and_then(|id| {
            bindings
                .output_callables
                .get(&crate::hir::ShapeId(id.span.start))
        }) else {
            continue;
        };
        let mut constructor = None;
        let mut primary = None;
        let mut members = String::new();
        for member in &mut class.body.body {
            match member {
                ClassElement::MethodDefinition(method) => {
                    if method.kind == MethodDefinitionKind::Constructor {
                        constructor = Some(method);
                        continue;
                    }
                    let PropertyKey::StaticIdentifier(key) = &method.key else {
                        anyhow::bail!("generated closure method key")
                    };
                    let name = &key.name;
                    if SourceOffset(key.span.start) == *entry {
                        primary = Some(name);
                    } else {
                        members.push_str(&format!("callable.{name} = this.{name}.bind(this);"));
                    }
                }
                ClassElement::PropertyDefinition(field) => {
                    let PropertyKey::StaticIdentifier(key) = &field.key else {
                        anyhow::bail!("generated closure field key")
                    };
                    let name = &key.name;
                    members.push_str(&format!("callable.{name} = this.{name};"));
                }
                _ => anyhow::bail!("unexpected generated closure member"),
            }
        }
        let entry = primary.ok_or_else(|| anyhow::anyhow!("generated closure lost its entry"))?;
        let annotation = if typescript {
            format!(" as this & typeof this.{entry}")
        } else {
            String::new()
        };
        let text = allocator.alloc_str(&format!(
            "class C {{ constructor() {{ const callable = this.{entry}.bind(this){annotation}; callable.{entry} = callable; {members} return callable; }} }}"
        ));
        let mut parsed = oxc_parser::Parser::new(allocator, text, SourceType::ts()).parse();
        anyhow::ensure!(
            parsed.diagnostics.is_empty(),
            "printable callable constructor"
        );
        PrintableSpans.visit_program(&mut parsed.program);
        let Some(Statement::ClassDeclaration(mut template)) = parsed.program.body.pop() else {
            anyhow::bail!("printable callable class template")
        };
        let Some(ClassElement::MethodDefinition(mut method)) = template.body.body.pop() else {
            anyhow::bail!("printable callable constructor template")
        };
        if let Some(existing) = constructor {
            let Some(body) = &mut existing.value.body else {
                anyhow::bail!("generated closure constructor body")
            };
            let tail = method
                .value
                .body
                .take()
                .ok_or_else(|| anyhow::anyhow!("printable callable body"))?;
            body.statements.extend(tail.unbox().statements);
        } else {
            class.body.body.push(ClassElement::MethodDefinition(method));
        }
    }
    Ok(())
}

fn prepare_printable_homes<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
) -> anyhow::Result<()> {
    private_names::materialize_homes(
        allocator,
        program,
        &bindings.output_private_lexical,
        &bindings.output_direct_lifts,
    )?;
    private_names::verify_moved(
        program,
        &bindings.output_private_lexical,
        &bindings.output_direct_lifts,
    )?;
    Ok(())
}

/// Restore the printable program in place. Returns whether scopes changed,
/// so a later transform can rebind.
pub fn restore<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
) -> anyhow::Result<bool> {
    if !needs_restore(bindings) {
        return Ok(false);
    }
    let lifted = restore_lift_receivers(allocator, program, bindings)?;
    let callbacks = bindings
        .output_callbacks
        .restore(allocator, program, bindings)?;
    let mut output = Output {
        allocator,
        bindings,
        scopes_changed: lifted || callbacks,
        held_number: if bindings.output_held_loops.is_empty() {
            None
        } else {
            super::generator_loops::next_number(program)
        },
        error: None,
    };
    output.visit_program(program);
    if let Some(error) = output.error {
        return Err(error);
    }
    Ok(output.scopes_changed)
}

/// Mark only the printed generated protocol parameters whose check-valid call
/// form may omit the value. Lowering retains the generated method's own call
/// shape; this is a printable-signature projection of the same protocol.
fn restore_optional_parameters<'a>(
    program: &mut Program<'a>,
    spans: &HashSet<crate::check::SourceSpan>,
) {
    if spans.is_empty() {
        return;
    }
    struct Optional<'s> {
        spans: &'s HashSet<crate::check::SourceSpan>,
    }
    impl<'a> VisitMut<'a> for Optional<'_> {
        fn visit_formal_parameter(&mut self, parameter: &mut FormalParameter<'a>) {
            let span = parameter.pattern.span();
            if self.spans.contains(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            }) {
                parameter.optional = true;
            }
            walk_mut::walk_formal_parameter(self, parameter);
        }
    }
    let mut optional = Optional { spans };
    optional.visit_program(program);
}

/// Restore the actual receiver carried by directly lifted static arrows. The
/// HIR remains symbolic; only this executable source projection has a class
/// object to pass. Use the same UID allocator as the other normalizations.
fn restore_lift_receivers<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    bindings: &Bindings,
) -> anyhow::Result<bool> {
    if bindings.output_static_this.is_empty() {
        return Ok(false);
    }
    let scoping = oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping();
    let plan = plan_lift_receivers(
        program,
        &scoping,
        &bindings.output_direct_lifts,
        &bindings.output_static_this,
    )?;
    if plan.declarations.is_empty() {
        return Ok(false);
    }
    let mut pass = LiftReceivers {
        plan,
        name: "",
        types: std::collections::BTreeMap::new(),
    };
    traverse_mut(&mut pass, allocator, program, scoping, ());
    anyhow::ensure!(
        pass.plan.declarations.is_empty()
            && pass.plan.reads.is_empty()
            && pass.plan.calls.is_empty(),
        "printable direct-lift receiver evidence was not consumed"
    );
    Ok(true)
}

struct LiftReceivers<'a> {
    plan: LiftReceiverPlan,
    name: &'a str,
    types: std::collections::BTreeMap<u32, &'a str>,
}

impl<'a> Traverse<'a, ()> for LiftReceivers<'a> {
    fn enter_program(&mut self, _: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.name = ctx.generate_uid_name("static_receiver").as_str();
        for &class in self.plan.class_names.keys() {
            self.types.insert(
                class,
                ctx.generate_uid_name("static_receiver_type").as_str(),
            );
        }
    }

    fn exit_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        // Name class values at their actual root home, not inside a lifted
        // function where an authored parameter could shadow that binding.
        // These are erased type aliases, never evaluated class expressions.
        for (&class, name) in self.plan.class_names.iter().rev() {
            let alias = self.types[&class];
            let query = TSType::new_ts_type_query(
                SPAN,
                TSTypeQueryExprName::new_identifier_reference(
                    SPAN,
                    ctx.allocator().alloc_str(name),
                    ctx,
                ),
                None,
                ctx,
            );
            program.body.insert(
                0,
                Statement::new_ts_type_alias_declaration(
                    SPAN,
                    BindingIdentifier::new(SPAN, alias, ctx),
                    None,
                    query,
                    false,
                    ctx,
                ),
            );
        }
    }

    fn enter_function(&mut self, function: &mut Function<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(class) = self.plan.declarations.remove(&function.unstable_address()) {
            let annotation = class.map(|class| {
                TSTypeAnnotation::boxed(
                    SPAN,
                    TSType::new_ts_type_reference(
                        SPAN,
                        TSTypeName::new_identifier_reference(SPAN, self.types[&class], ctx),
                        None,
                        ctx,
                    ),
                    ctx,
                )
            });
            function.params.items.insert(
                0,
                FormalParameter::new(
                    SPAN,
                    Vec::new_in(ctx),
                    BindingPattern::new_binding_identifier(SPAN, self.name, ctx),
                    annotation,
                    None,
                    false,
                    None,
                    false,
                    false,
                    ctx,
                ),
            );
        }
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        match expression {
            Expression::ThisExpression(this)
                if self.plan.reads.remove(&this.unstable_address()) =>
            {
                *expression = Expression::new_identifier(this.span, self.name, ctx);
            }
            Expression::CallExpression(call) => {
                if let Some(argument) = self.plan.calls.remove(&call.unstable_address()) {
                    let receiver = match argument {
                        LiftArgument::This => Expression::new_this_expression(SPAN, ctx),
                        LiftArgument::Parameter => Expression::new_identifier(SPAN, self.name, ctx),
                    };
                    call.arguments.insert(0, Argument::from(receiver));
                }
            }
            _ => {}
        }
    }
}

struct Output<'a, 's> {
    allocator: &'a Allocator,
    bindings: &'s Bindings,
    scopes_changed: bool,
    held_number: Option<usize>,
    error: Option<anyhow::Error>,
}

/// Runtime layout may require a constructor even when the authored derived
/// class inherits its implicit constructor. An explicit empty derived
/// constructor throws; the implicit ECMAScript constructor forwards arguments.
/// Omit only the compiler-created empty method from printable output.
fn empty_synthetic_constructor(member: &ClassElement<'_>, identity: Span) -> bool {
    let ClassElement::MethodDefinition(method) = member else {
        return false;
    };
    method.kind == MethodDefinitionKind::Constructor
        && method.span == identity
        && matches!(&method.key, PropertyKey::StaticIdentifier(name) if name.span == identity)
        && method.value.span == identity
        && method.decorators.is_empty()
        && !method.r#static
        && !method.computed
        && method.value.params.items.is_empty()
        && method.value.params.rest.is_none()
        && method
            .value
            .body
            .as_ref()
            .is_some_and(|body| body.directives.is_empty() && body.statements.is_empty())
}

impl<'a> VisitMut<'a> for Output<'a, '_> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        // Restore sites in the original operands and body before making new output nodes.
        walk_mut::walk_statement(self, statement);
        if self.error.is_none()
            && let Err(error) = self.restore_held_loop(statement)
        {
            self.error = Some(error);
        }
    }
    fn visit_class(&mut self, class: &mut Class<'a>) {
        if class.heritage.is_some()
            && let Some(id) = &class.id
            && self
                .bindings
                .default_constructors
                .contains(&crate::hir::ShapeId(id.span.start))
        {
            let before = class.body.body.len();
            class
                .body
                .body
                .retain(|member| !empty_synthetic_constructor(member, id.span));
            self.scopes_changed |= class.body.body.len() != before;
        }
        walk_mut::walk_class(self, class);
    }

    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        walk_mut::walk_method_definition(self, method);
        let PropertyKey::StaticIdentifier(name) = &mut method.key else {
            return;
        };
        let key = SourceOffset(name.span.start);
        match self.bindings.output_accessors.get(&key) {
            Some(Property::Setter(original)) => {
                name.name = self.allocator.alloc_str(original).into();
                method.kind = MethodDefinitionKind::Set;
            }
            Some(Property::Getter) => method.kind = MethodDefinitionKind::Get,
            None => {}
        }
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        // Restoring the inner call of `obj.callback()()` first would
        // expose its property site to the outer, user-written call.
        if self.restore_held_discriminant(expression) {
            return;
        }
        self.restore_call(expression);
        walk_mut::walk_expression(self, expression);
    }
}

/// A printable template has no checker sites of its own.
struct PrintableSpans;

impl<'a> VisitMut<'a> for PrintableSpans {
    fn visit_span(&mut self, span: &mut Span) {
        *span = SPAN;
    }
}

impl<'a> Output<'a, '_> {
    /// The object still contains a BooleanLiteral at the exact generated result site. Keep its
    /// literal source type in the printable tree so TypeScript retains the checked union's
    /// discrimination, rather than widening the object property to `boolean`.
    fn restore_held_discriminant(&self, expression: &mut Expression<'a>) -> bool {
        let span = expression.span();
        let Some(&value) = self
            .bindings
            .output_held_discriminants
            .get(&crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            })
        else {
            return false;
        };
        if let Expression::TSAsExpression(assertion) = expression
            && matches!(&assertion.expression, Expression::BooleanLiteral(literal) if literal.value == value)
            && let TSType::TSLiteralType(literal) = &assertion.type_annotation
            && matches!(&literal.literal, TSLiteral::BooleanLiteral(literal) if literal.value == value)
        {
            return true;
        }
        if !matches!(expression, Expression::BooleanLiteral(literal) if literal.value == value) {
            return false;
        }
        let builder = AstBuilder::new(self.allocator);
        let Some(ty) = super::synthesized_functions::exact_type(
            &crate::check::type_projection::PrintableType::BooleanLiteral(value),
            &builder,
        ) else {
            return false;
        };
        let operand = std::mem::replace(expression, Expression::new_null_literal(SPAN, &builder));
        *expression = Expression::new_ts_as_expression(span, operand, ty, &builder);
        true
    }

    /// HIR's held iterator loop reads next(), tests done and binds value using
    /// the checked iterator receipt. Its generated class is not an ECMAScript
    /// iterable. Print that same step protocol: the existing surrounding close
    /// logic remains the sole owner of abrupt completion (native IteratorClose
    /// must not call return() a second time). A for update preserves continue
    /// and labels, and the original operand is evaluated once.
    fn restore_held_loop(&mut self, statement: &mut Statement<'a>) -> anyhow::Result<()> {
        let Statement::ForOfStatement(looped) = statement else {
            return Ok(());
        };
        let span = looped.right.span();
        if !typeudon_frontend_registration::site::InstanceSpan::from_oxc(span)
            .is_some_and(|receipt| self.bindings.output_held_loops.contains(&receipt))
        {
            return Ok(());
        }
        // These are the declaration forms that the existing HIR loop admits.
        // Other forms remain for its existing refusal; printing does not admit them.
        let ForStatementLeft::VariableDeclaration(declaration) = &looped.left else {
            return Ok(());
        };
        if looped.r#await
            || declaration.declarations.len() != 1
            || declaration.declarations[0].init.is_some()
        {
            return Ok(());
        }
        let number = self
            .held_number
            .ok_or_else(|| anyhow::anyhow!("held iterator output names exhausted"))?;
        self.held_number = number.checked_add(1);
        let prefix = super::generator_loops::PREFIX;
        let receiver = format!("{prefix}{number}_print_iterator");
        let result = format!("{prefix}{number}_print_step");
        let source = format!(
            "for (let {receiver} = null, {result} = {receiver}.next(); !{result}.done; {result} = {receiver}.next()) {{ let {prefix}{number}_print_value = {result}.value; }}"
        );
        let source = self.allocator.alloc_str(&source);
        let parsed = oxc_parser::Parser::new(self.allocator, source, SourceType::ts()).parse();
        anyhow::ensure!(
            parsed.diagnostics.is_empty(),
            "held iterator output loop template"
        );
        let mut program = parsed.program;
        PrintableSpans.visit_program(&mut program);
        let [Statement::ForStatement(printed)] = program.body.as_mut_slice() else {
            anyhow::bail!("held iterator output loop template statement");
        };
        let printed = &mut **printed;
        let Some(ForStatementInit::VariableDeclaration(init)) = &mut printed.init else {
            anyhow::bail!("held iterator output loop template initializer");
        };
        let Statement::BlockStatement(body) = &mut printed.body else {
            anyhow::bail!("held iterator output loop template body");
        };
        let [Statement::VariableDeclaration(value)] = body.body.as_mut_slice() else {
            anyhow::bail!("held iterator output loop template binding");
        };
        let [value] = value.declarations.as_mut_slice() else {
            anyhow::bail!("held iterator output loop template declaration");
        };
        let value = value
            .init
            .take()
            .ok_or_else(|| anyhow::anyhow!("held iterator output loop template value"))?;
        let [receiver_init, _] = init.declarations.as_mut_slice() else {
            anyhow::bail!("held iterator output loop template operands");
        };
        let builder = AstBuilder::new(self.allocator);
        let Statement::ForOfStatement(original) =
            std::mem::replace(statement, Statement::new_empty_statement(SPAN, &builder))
        else {
            anyhow::bail!("held iterator output lost original loop");
        };
        let original = original.unbox();
        let ForStatementLeft::VariableDeclaration(mut binding) = original.left else {
            anyhow::bail!("held iterator output lost original binding");
        };
        receiver_init.init = Some(original.right);
        binding.declarations[0].init = Some(value);
        body.body.clear();
        body.body.push(Statement::VariableDeclaration(binding));
        body.body.push(original.body);
        printed.span = original.span;
        *statement = program.body.remove(0);
        self.scopes_changed = true;
        Ok(())
    }

    fn restore_call(&mut self, expression: &mut Expression<'a>) {
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let arguments = call.arguments.len();
        let Expression::StaticMemberExpression(member) = &mut call.callee else {
            return;
        };
        let site = SourceOffset(member.property.span.start);
        let builder = AstBuilder::new(self.allocator);
        // A compound update gives its read and write the same property site.
        // The generated getter takes no argument and the setter takes one.
        if arguments == 0
            && let Some(target) = self.bindings.getter_calls.get(&site)
            && let Some(Property::Getter) =
                self.bindings.output_accessors.get(&SourceOffset(target.0))
        {
            *expression = std::mem::replace(
                &mut call.callee,
                Expression::new_null_literal(SPAN, &builder),
            );
        } else if arguments == 1
            && let Some(target) = self.bindings.setter_calls.get(&site)
            && let Some(Property::Setter(original)) =
                self.bindings.output_accessors.get(&SourceOffset(target.0))
        {
            member.property.name = self.allocator.alloc_str(original).into();
            let Expression::StaticMemberExpression(left) = std::mem::replace(
                &mut call.callee,
                Expression::new_null_literal(SPAN, &builder),
            ) else {
                unreachable!()
            };
            *expression = Expression::new_assignment_expression(
                call.span,
                AssignmentOperator::Assign,
                AssignmentTarget::StaticMemberExpression(left),
                call.arguments.remove(0).into_expression(),
                &builder,
            );
        }
    }
}
