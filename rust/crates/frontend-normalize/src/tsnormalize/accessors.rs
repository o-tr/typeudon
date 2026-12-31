use super::function_temps::{FunctionTemps, ReceiverTemp};
use super::*;
use crate::check::SourceOffset;
use crate::check::{ObjectMethodTarget, literal_methods::Accessor};
use oxc_ast_visit::Visit;
use oxc_span::GetSpan;
use typeudon_semantics::property_name::property_name;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
    bindings: &mut Bindings,
) -> anyhow::Result<Scoping> {
    let mut pass = Accessors {
        checked,
        bindings,
        names: HashMap::default(),
        functions: FunctionTemps::default(),
    };
    let scoping = traverse_mut(&mut pass, allocator, program, scoping, ());
    if !pass.bindings.output_record_accessors.is_empty() {
        typeudon_hir::bail_unsupported!(
            "a held record accessor type lacks its exact rewritten callable identity"
        );
    }
    Ok(scoping)
}
struct Accessors<'s, 'a> {
    checked: &'s CheckedSource,
    bindings: &'s mut Bindings,
    names: HashMap<SourceOffset, IdentifierName<'a>>,
    functions: FunctionTemps<'a>,
}
impl<'a> Traverse<'a, ()> for Accessors<'_, 'a> {
    fn enter_statement(&mut self, statement: &mut Statement<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Statement::ExpressionStatement(expression) = statement
            && self.checked.accessors.dead_accessor_deletes.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_expression_statement(
                    expression,
                ),
            )
        {
            *statement = Statement::new_empty_statement(expression.span, ctx);
            self.bindings.rewritten_accessors = true;
        }
    }
    fn enter_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        #[derive(Default)]
        struct Names(HashSet<String>);
        impl<'a> Visit<'a> for Names {
            fn visit_object_property(&mut self, property: &ObjectProperty<'a>) {
                if let Some(name) = property_name(&property.key).map(std::borrow::Cow::into_owned) {
                    self.0.insert(name);
                }
                oxc_ast_visit::walk::walk_object_property(self, property);
            }
        }
        let mut used = Names::default();
        used.visit_program(program);
        let mut methods: std::vec::Vec<_> = self
            .checked
            .accessors
            .literal_accessors
            .iter()
            .copied()
            .collect();
        methods.sort_unstable();
        for method in methods {
            let name = loop {
                let name = ctx.generate_uid_name("accessor");
                if used.0.insert(name.to_string()) {
                    break name;
                }
            };
            self.names
                .insert(SourceOffset(method.0), IdentifierName::new(SPAN, name, ctx));
        }
    }
    fn exit_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        if let PropertyKey::StaticIdentifier(name) = &mut property.key
            && let Some(generated) = self.names.get(&SourceOffset(name.span.start))
        {
            name.name = generated.name;
            property.kind = PropertyKind::Init;
            property.method = true;
            self.bindings.rewritten_accessors = true;
        }
    }
    fn exit_property_definition(
        &mut self,
        field: &mut PropertyDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.record(
            SourceOffset(field.key.span().start),
            field.type_annotation.as_deref_mut(),
            ctx,
        );
    }
    fn exit_formal_parameter(
        &mut self,
        parameter: &mut FormalParameter<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.record(
            SourceOffset(parameter.pattern.span().start),
            parameter.type_annotation.as_deref_mut(),
            ctx,
        );
    }
    fn exit_variable_declarator(
        &mut self,
        declaration: &mut VariableDeclarator<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.record(
            SourceOffset(declaration.id.span().start),
            declaration.type_annotation.as_deref_mut(),
            ctx,
        );
    }
    fn enter_function(&mut self, _: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.functions.enter_function();
    }
    fn exit_function(&mut self, function: &mut Function<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(id) = &function.id {
            self.record(
                SourceOffset(id.span.start),
                function.return_type.as_deref_mut(),
                ctx,
            );
        }
        self.functions.exit_function();
    }
    fn enter_arrow_function_body(
        &mut self,
        body: &mut ArrowFunctionBody<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        self.functions.enter_arrow(body);
    }
    fn exit_arrow_function_body(
        &mut self,
        body: &mut ArrowFunctionBody<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        self.functions.exit_arrow(body);
    }
    fn enter_function_body(&mut self, _: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.functions.enter_body(ctx.current_scope_id());
    }
    fn exit_function_body(&mut self, body: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.functions.exit_body(body, ctx);
    }
    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if !self.functions.has_scope() {
            return;
        }
        let target = match expression {
            Expression::StaticMemberExpression(member) if !member.optional => self
                .checked
                .accessors
                .accessor_references
                .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                .copied(),
            Expression::AssignmentExpression(assign) => match &assign.left {
                AssignmentTarget::StaticMemberExpression(member) if !member.optional => self
                    .checked
                    .accessors
                    .accessor_references
                    .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
                    .copied(),
                _ => None,
            },
            _ => None,
        };
        let Some(target) = target else {
            return;
        };
        let original = std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx));
        *expression = match original {
            Expression::StaticMemberExpression(member) => {
                let (_, receiver) = self.receiver(member.unbox().object, target, ctx);
                self.call(receiver, target.shape, target.get, Vec::new_in(ctx), ctx)
            }
            Expression::AssignmentExpression(assign) => {
                let assign = assign.unbox();
                let AssignmentTarget::StaticMemberExpression(member) = assign.left else {
                    unreachable!()
                };
                let (binding, receiver) = self.receiver(member.unbox().object, target, ctx);
                let value = if let Some(operator) = assign.operator.to_binary_operator() {
                    let get_receiver = binding.create_read_expression(ctx);
                    let get = self.call(
                        get_receiver,
                        target.shape,
                        target.get,
                        Vec::new_in(ctx),
                        ctx,
                    );
                    Expression::new_binary_expression(SPAN, get, operator, assign.right, ctx)
                } else {
                    assign.right
                };
                self.call(
                    receiver,
                    target.shape,
                    target.set,
                    Vec::from_iter_in([Argument::from(value)], ctx),
                    ctx,
                )
            }
            _ => unreachable!(),
        };
    }
}
impl<'a> Accessors<'_, 'a> {
    fn receiver(
        &mut self,
        receiver: Expression<'a>,
        target: Accessor,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> (BoundIdentifier<'a>, Expression<'a>) {
        let binding = self.functions.bind(
            ReceiverTemp::Accessor {
                shape: target.shape,
            },
            self.bindings,
            ctx,
        );
        let expression = Expression::new_assignment_expression(
            SPAN,
            AssignmentOperator::Assign,
            binding.create_write_target(ctx),
            receiver,
            ctx,
        );
        (binding, expression)
    }
    fn call(
        &mut self,
        receiver: Expression<'a>,
        shape: crate::hir::ShapeId,
        method: u32,
        arguments: Vec<'a, Argument<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let reference = match &receiver {
            Expression::Identifier(id) => id.reference_id.get().unwrap(),
            Expression::AssignmentExpression(assign) => {
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left else {
                    unreachable!()
                };
                id.reference_id.get().unwrap()
            }
            _ => unreachable!(),
        };
        self.bindings
            .accessor_calls
            .insert(reference, ObjectMethodTarget { shape, method });
        let member = Expression::new_static_member_expression(
            SPAN,
            receiver,
            IdentifierName::new(SPAN, self.names[&SourceOffset(method)].name, ctx),
            false,
            ctx,
        );
        Expression::new_call_expression(SPAN, member, None, arguments, false, ctx)
    }
}

impl<'a> Accessors<'_, 'a> {
    fn record(
        &mut self,
        site: SourceOffset,
        annotation: Option<&mut TSTypeAnnotation<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Some(members) = self.bindings.output_record_accessors.get(&site) else {
            return;
        };
        let Some(annotation) = annotation else {
            return;
        };
        let TSType::TSTypeLiteral(record) = &mut annotation.type_annotation else {
            return;
        };
        if !members.iter().all(|(ordinal, authored)| {
            self.names.contains_key(authored)
                && matches!(record.members.get(*ordinal), Some(TSSignature::TSMethodSignature(method)) if method.kind != TSMethodSignatureKind::Method)
        }) { return; }
        for &(ordinal, authored) in members {
            let Some(generated) = self.names.get(&authored) else {
                continue;
            };
            let Some(TSSignature::TSMethodSignature(method)) = record.members.get_mut(ordinal)
            else {
                continue;
            };
            if method.kind == TSMethodSignatureKind::Method {
                continue;
            }
            if method.kind == TSMethodSignatureKind::Set {
                method.return_type = Some(TSTypeAnnotation::boxed(
                    SPAN,
                    TSType::new_ts_void_keyword(SPAN, ctx),
                    ctx,
                ));
            }
            method.kind = TSMethodSignatureKind::Method;
            method.key = PropertyKey::StaticIdentifier(oxc_allocator::Box::new_in(
                generated.clone_in(ctx.allocator()),
                ctx,
            ));
        }
        self.bindings.output_record_accessors.remove(&site);
    }
}
