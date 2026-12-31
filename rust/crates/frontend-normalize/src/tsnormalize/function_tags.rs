//! Values of a tagged signature (`check::FunctionTagFacts`), written as the numbers they are held
//! as: a function expression becomes a module function and the number of its tag, a read of a
//! module function as a value becomes its tag, and a call through a value becomes a call of the
//! signature's dispatch, which calls the function of the tag it is given.
//!
//! Why a module function per function expression is sound: the checker gives facts only to a
//! signature whose functions read nothing of an enclosing function (the closure conversion's
//! census), so the body reads the same bindings at the module level. The one exception is a
//! constant of an enclosing function that a literal initializes, which the census takes as no
//! capture: the module function reads the literal in its place.
use super::lexical_queries::{PreparedQueries, moved_function_queries};
use super::literal_substitution::{CapturedLiterals, finish_property};
use typeudon_frontend_registration::top_level;
mod cell_receipts;
pub(super) mod receipts;
mod record_receipts;
use super::*;
use crate::check::{FunctionTagFacts, MethodSignature, ReturnKind, SourceSpan, TagTarget};
use oxc_allocator::{Address, UnstableAddress};
use oxc_span::GetSpan;
use oxc_syntax::operator::BinaryOperator;
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    bindings: &mut Bindings,
    cells: &super::closure_cells::EntryTypes<'a>,
) -> anyhow::Result<Scoping> {
    let facts = &checked.function_tags;
    if facts.signatures.is_empty()
        && facts.function_tests.is_empty()
        && facts.bound_targets.is_empty()
    {
        return Ok(scoping);
    }
    let retained_cells = cells.tagged_retained(program, &scoping, allocator);
    let enums = super::enums::CapturedEnums::new(program, checked, !facts.functions.is_empty());
    let receipts::Verified {
        callable,
        bindings: consumed_bindings,
        captures: mut consumed_captures,
        records: mut record_annotations,
        cell_constructors,
    } = receipts::verified(
        allocator,
        program,
        &scoping,
        checked,
        &bindings.capture_origins,
        &retained_cells,
    )?;
    // The constructor and body must agree on the creation-time carrier.
    // A generated class already has its concrete storage annotation.
    use super::closure_views::BoundEntry;
    for target in &facts.bound_targets {
        let entries = bindings
            .bound_entries
            .get(target)
            .map(|entries| entries.as_slice());
        match (entries, consumed_bindings.contains(target)) {
            (Some([BoundEntry::Tag(constructor), BoundEntry::Tag(body)]), true) => {
                consumed_captures.extend([*constructor, *body])
            }
            (Some([BoundEntry::Closure, BoundEntry::Closure]), false) => (),
            _ => typeudon_hir::bail_unsupported!(
                "a stored bind requires a complete projection of its selected callable"
            ),
        }
    }
    for (call, signature) in &facts.calls {
        if facts.trailing_receivers.contains_key(call) {
            let group = &facts.signatures[*signature];
            if !group.projectable_tag || !group.required_tag_bindings.is_subset(&consumed_bindings)
            {
                return Err(facts.trailing_receiver_error(*call));
            }
        }
    }
    for group in &facts.signatures {
        if group.receiver.is_some()
            && (group.targets.is_empty()
                || !group.projectable_tag
                || !group.required_tag_bindings.is_subset(&consumed_bindings)
                || group
                    .targets
                    .iter()
                    .any(|target| matches!(target, TagTarget::Expression(_))))
        {
            typeudon_hir::bail_unsupported!(
                "held receiver requires proven tag bindings and module targets"
            );
        }
    }
    if !facts.observed_result_bindings.is_subset(&consumed_bindings) {
        typeudon_hir::bail_unsupported!(
            "invoking a stored callable result requires proven tag bindings"
        );
    }
    let queries = moved_function_queries(
        program,
        &scoping,
        checked,
        |span| facts.functions.contains_key(&span_of(span)),
        |pattern| replaced(pattern, &consumed_bindings),
    )?;

    let array_annotations = consumed_bindings
        .iter()
        .filter_map(|key| facts.tagged_bindings.get(key)?.array.as_ref())
        .flat_map(|array| {
            array
                .bindings
                .iter()
                .filter(|binding| binding.annotation.is_some())
                .map(|binding| {
                    (
                        InstancePosition::authored(binding.declaration.start),
                        binding.readonly,
                    )
                })
        })
        .collect();
    bindings.output_callbacks.preserve_callables(&callable);
    let mut pass = FunctionTags {
        callable,
        next: checked.view_facts.next_synthetic,
        selected: HashMap::default(),
        queries,
        allocator,
        enums,
        checked,
        facts,
        literals: CapturedLiterals::default(),
        bindings,
        dispatches: std::vec::Vec::new(),
        targets: HashMap::default(),
        receivers: HashMap::default(),
        declared: std::vec::Vec::new(),
        consumed_bindings,
        array_annotations,
        consumed_captures,
        cell_constructors,
        direct_invocations: std::mem::take(&mut record_annotations.direct_invocations),
        used_dispatches: HashSet::default(),
        direct_dispatches: HashSet::default(),
        record_annotations,
        record_materialization_failed: false,
        unproved_record_tag_call: false,
    };
    let scoping = traverse_mut(&mut pass, allocator, program, scoping, ());
    pass.queries.finish()?;
    if pass.unproved_record_tag_call {
        typeudon_hir::bail_unsupported!(
            "a numeric tagged invocation requires a checked actual stored record function value"
        );
    }
    if pass.record_materialization_failed || !pass.record_annotations.is_empty() {
        typeudon_hir::bail_unsupported!("checked record tag annotation was not materialized");
    }
    checked.view_facts.next_synthetic = pass.next;
    Ok(scoping)
}

fn replaced(pattern: &BindingPattern<'_>, bindings: &HashSet<InstancePosition>) -> bool {
    matches!(pattern, BindingPattern::BindingIdentifier(id) if bindings.contains(&InstancePosition::from_oxc(id.span.start)))
}

struct FunctionTags<'s, 'a> {
    callable: receipts::Callable,
    next: u32,
    selected: HashMap<(usize, TagTarget), (BoundIdentifier<'a>, u32)>,
    allocator: &'a Allocator,
    queries: PreparedQueries,
    enums: super::enums::CapturedEnums<'s>,
    checked: &'s CheckedSource,
    facts: &'s FunctionTagFacts,
    /// The literal of each constant of a function that the checker lists in
    /// `FunctionTagFacts::literal_constants`.
    literals: CapturedLiterals<'a>,
    bindings: &'s mut Bindings,
    /// The name of each signature's dispatch, made before any call of it is written.
    dispatches: std::vec::Vec<BoundIdentifier<'a>>,
    /// The checked module receiver and its authored module-scope annotation.
    receivers: HashMap<SourceOffset, Receiver<'a>>,
    /// The function of each target, with the start of its name and the number of parameters it
    /// takes.
    targets: HashMap<TagTarget, (BoundIdentifier<'a>, u32, usize)>,
    /// The module functions the function expressions became.
    declared: std::vec::Vec<Statement<'a>>,
    consumed_bindings: HashSet<InstancePosition>,
    array_annotations: HashMap<InstancePosition, bool>,
    consumed_captures: HashSet<Address>,
    cell_constructors: HashSet<Address>,
    direct_invocations: HashMap<InstanceSpan, TagTarget>,
    used_dispatches: HashSet<usize>,
    direct_dispatches: HashSet<usize>,
    record_annotations: record_receipts::RecordAnnotations<'a>,
    record_materialization_failed: bool,
    unproved_record_tag_call: bool,
}

struct Receiver<'a> {
    binding: BoundIdentifier<'a>,
    annotation: Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
}

fn span_of(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

fn number<'a>(value: u32, span: Span, ctx: &mut TraverseCtx<'a, ()>) -> Expression<'a> {
    Expression::new_numeric_literal(
        span,
        f64::from(value),
        None,
        oxc_syntax::number::NumberBase::Decimal,
        ctx,
    )
}

/// The signature of a function of `count` parameters that a dispatch of `signature` calls.
fn truncated(signature: &MethodSignature, count: usize) -> MethodSignature {
    MethodSignature {
        parameters: signature.parameters[..count].to_vec(),
        return_kind: signature.return_kind,
        never: signature.never,
    }
}

impl<'a> Traverse<'a, ()> for FunctionTags<'_, 'a> {
    fn enter_ts_type(&mut self, ty: &mut TSType<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.queries.consume(ty, ctx);
    }

    fn enter_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        for _ in &self.facts.signatures {
            let name = ctx.generate_uid_in_root_scope("dispatch", SymbolFlags::Function);
            self.dispatches.push(name);
        }
        for statement in &mut program.body {
            let Some(function) = top_level::declared_function_mut(statement) else {
                continue;
            };
            let Some(id) = &function.id else {
                continue;
            };
            let start = id.span.start;
            let name = BoundIdentifier::from_binding_ident(id);
            let target = TagTarget::Declaration(SourceOffset(start));
            if self
                .facts
                .signatures
                .iter()
                .any(|signature| signature.targets.contains(&target))
            {
                if let Some(this) = function.this_param.take() {
                    let binding = ctx.generate_uid(
                        "receiver",
                        function.scope_id.get().expect("checked scope"),
                        SymbolFlags::FunctionScopedVariable,
                    );
                    let annotation = this.unbox().type_annotation;
                    function.params.items.insert(
                        0,
                        FormalParameter::new(
                            SPAN,
                            Vec::new_in(ctx),
                            binding.create_binding_pattern(ctx),
                            annotation.clone_in(ctx.allocator()),
                            None,
                            false,
                            None,
                            false,
                            false,
                            ctx,
                        ),
                    );
                    self.receivers.insert(
                        SourceOffset(start),
                        Receiver {
                            binding,
                            annotation,
                        },
                    );
                }
                self.targets
                    .insert(target, (name, start, function.params.items.len()));
            }
        }
    }

    fn enter_property_definition(
        &mut self,
        property: &mut PropertyDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let PropertyKey::StaticIdentifier(name) = &property.key {
            let key = InstancePosition::from_oxc(name.span.start);
            if property.type_annotation.is_some()
                && self.consumed_bindings.contains(&key)
                && self
                    .facts
                    .tagged_bindings
                    .get(&key)
                    .is_some_and(|p| p.field.is_some())
            {
                property.type_annotation = Self::tag_annotation(ctx);
            }
        }
    }

    fn enter_method_definition(
        &mut self,
        method: &mut MethodDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let PropertyKey::StaticIdentifier(name) = &method.key {
            if let Some(annotation) = self
                .record_annotations
                .method_returns
                .remove(&name.span.start)
            {
                method.value.return_type = Some(annotation);
            }
            self.project_result(name.span.start, &mut method.value, ctx);
        }
    }

    fn enter_function(&mut self, function: &mut Function<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(id) = &function.id {
            self.project_result(id.span.start, function, ctx);
        }
        if let Some(symbol) = function.id.as_ref().and_then(|id| id.symbol_id.get())
            && let Some(annotation) = self.record_annotations.returns.remove(&symbol)
        {
            self.record_materialization_failed |= !record_receipts::materialize(
                &mut function.return_type,
                record_receipts::AnnotationPlan::Whole(annotation),
            );
        }
    }

    fn enter_variable_declaration(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.literals.collect(
            declaration,
            ctx.scoping(),
            &self.facts.literal_constants,
            self.allocator,
        );
        for declarator in &mut declaration.declarations {
            self.materialize_binding(&declarator.id, &mut declarator.type_annotation, ctx);
        }
    }

    fn exit_variable_declarator(
        &mut self,
        declarator: &mut VariableDeclarator<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        if let BindingPattern::BindingIdentifier(id) = &declarator.id
            && let Some(annotation) = self
                .record_annotations
                .bindings
                .remove(&InstancePosition::from_oxc(id.span.start))
        {
            let kept = declarator.type_annotation.as_ref().is_some_and(|ty| {
                self.facts
                    .typed_by_query(span_of(ty.type_annotation.span()))
            });
            self.record_materialization_failed |=
                !kept && !record_receipts::materialize(&mut declarator.type_annotation, annotation);
        }
    }

    fn enter_formal_parameter(
        &mut self,
        parameter: &mut FormalParameter<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.materialize_binding(&parameter.pattern, &mut parameter.type_annotation, ctx);
        if self
            .cell_constructors
            .contains(&parameter.unstable_address())
        {
            parameter.type_annotation = Self::tag_annotation(ctx);
        }
    }

    fn exit_formal_parameter(
        &mut self,
        parameter: &mut FormalParameter<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        // The authored type has already been traversed; synthesized callable
        // signatures need new semantic scopes for subsequent passes.
        let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
            return;
        };
        let Some(site) = self.checked.locals.ident_site_of_oxc_decl(id.span) else {
            return;
        };
        let Some(projection) = self.checked.locals.printable_record_storage.get(&site) else {
            return;
        };
        let Some(carrier) = self.checked.locals.local_types.get(&site) else {
            return;
        };
        let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
        if let Some(mut annotation) =
            synthesized_functions::held_storage_annotation(projection, *carrier, &builder)
        {
            super::assign_annotation_scopes(&mut annotation, ctx);
            parameter.type_annotation = Some(annotation);
        }
    }

    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Expression::ThisExpression(this) = expression
            && let Some(owner) = self
                .facts
                .receiver_reads
                .get(&SourceOffset(this.span.start))
            && let Some(receiver) = self.receivers.get(owner)
        {
            *expression = receiver.binding.create_read_expression(ctx);
        }
        self.enums
            .enter(expression, |span| self.facts.functions.contains_key(&span));
    }

    fn exit_object_property(
        &mut self,
        property: &mut ObjectProperty<'a>,
        _: &mut TraverseCtx<'a, ()>,
    ) {
        parameters::held_method(property);
        finish_property(property);
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.enums
            .leave(expression, |span| self.facts.functions.contains_key(&span));
        if self
            .enums
            .replace(expression, &self.literals, self.allocator, ctx)
        {
            return;
        }
        match expression {
            Expression::BinaryExpression(binary) => {
                let Some(&present) = self.facts.function_tests.get(&span_of(binary.span)) else {
                    return;
                };
                // A function is present precisely when it is neither null
                // nor undefined. Keep its original operand, evaluated once.
                let binary = binary.as_mut();
                let unary = match (
                    binary.left.without_parentheses_mut(),
                    binary.right.without_parentheses_mut(),
                ) {
                    (Expression::UnaryExpression(unary), _)
                    | (_, Expression::UnaryExpression(unary)) => unary,
                    _ => return,
                };
                binary.left =
                    std::mem::replace(&mut unary.argument, Expression::new_null_literal(SPAN, ctx));
                binary.right = Expression::new_null_literal(SPAN, ctx);
                binary.operator = if present {
                    oxc_syntax::operator::BinaryOperator::Inequality
                } else {
                    oxc_syntax::operator::BinaryOperator::Equality
                };
            }
            Expression::ArrowFunctionExpression(arrow) => {
                let Some((signature, tag)) =
                    self.facts.functions.get(&span_of(arrow.span)).copied()
                else {
                    return;
                };
                let start = arrow.span.start;
                let value = self.tag_value(arrow.span, tag, ctx);
                let Expression::ArrowFunctionExpression(arrow) =
                    std::mem::replace(expression, value)
                else {
                    unreachable!()
                };
                let arrow = arrow.unbox();
                let body = parameters::arrow_body(
                    arrow.body,
                    self.facts.signatures[signature].signature.return_kind == ReturnKind::Void,
                    ctx,
                );
                let scope = arrow
                    .scope_id
                    .get()
                    .expect("a checked function has a scope");
                self.adopt(
                    signature,
                    start,
                    (arrow.params, body, scope, arrow.return_type),
                    ctx,
                );
            }
            Expression::FunctionExpression(function) => {
                let Some((signature, tag)) =
                    self.facts.functions.get(&span_of(function.span)).copied()
                else {
                    return;
                };
                let start = function.span.start;
                let value = self.tag_value(function.span, tag, ctx);
                let Expression::FunctionExpression(function) = std::mem::replace(expression, value)
                else {
                    unreachable!()
                };
                let function = function.unbox();
                let scope = function
                    .scope_id
                    .get()
                    .expect("a checked function has a scope");
                let body = function.body.expect("a function expression has a body");
                self.adopt(
                    signature,
                    start,
                    (function.params, body, scope, function.return_type),
                    ctx,
                );
            }
            Expression::Identifier(identifier) => {
                if let Some((_, tag)) = self.facts.named.get(&span_of(identifier.span)).copied() {
                    *expression = self.tag_value(identifier.span, tag, ctx);
                    return;
                }
                if let Some(inner) = self.enums.scope()
                    && let Some(literal) =
                        self.literals
                            .read(identifier, ctx.scoping(), inner, self.allocator)
                {
                    *expression = literal;
                }
            }
            Expression::CallExpression(call) => {
                if super::closure_views::object_method_call_registered(self.checked, call) {
                    return;
                }
                let site = span_of(call.span);
                let Some(signature) = self.facts.calls.get(&site).copied() else {
                    return;
                };
                if self.facts.record_calls_without_stored_value.contains(&site) {
                    self.unproved_record_tag_call = true;
                    return;
                }
                let span = call.span;
                let Expression::CallExpression(call) =
                    std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx))
                else {
                    unreachable!()
                };
                let mut call = call.unbox();
                parameters::held_call(
                    &mut call,
                    self.facts,
                    self.facts.signatures[signature].signature.parameters.len(),
                    ctx,
                );
                // The retained selected member is a lexical own-data read.
                // Only its complete immutable producer census can remove it.
                // A target with fewer parameters still needs the dispatch to
                // evaluate the ignored arguments in their original order.
                let site = InstanceSpan::from_oxc(span);
                let selected = site
                    .and_then(|site| self.direct_invocations.get(&site))
                    .copied();
                let target = selected
                    .and_then(|target| self.targets.get(&target))
                    .filter(|(_, _, count)| *count == call.arguments.len());
                let mut written = if let Some(selected) = selected
                    && site.is_some_and(|site| {
                        self.facts.fresh_record_calls.contains_key(&site)
                            && !self
                                .record_annotations
                                .discardable_selections
                                .contains(&site)
                    })
                    && target.is_some()
                {
                    // The factory and field read can have effects. Leave the
                    // tag in its original argument position and specialize
                    // only the dispatch body, in module scope.
                    self.direct_dispatches.insert(signature);
                    let (name, start) =
                        if let Some(existing) = self.selected.get(&(signature, selected)) {
                            existing.clone()
                        } else {
                            let name =
                                ctx.generate_uid_in_root_scope("selected", SymbolFlags::Function);
                            let start = self.next;
                            self.next += 1;
                            let declared = self.dispatch(
                                &self.facts.signatures[signature],
                                name.clone(),
                                start,
                                Some(selected),
                                ctx,
                            );
                            self.declared.push(declared);
                            self.selected
                                .insert((signature, selected), (name.clone(), start));
                            (name, start)
                        };
                    call.arguments.insert(0, Argument::from(call.callee));
                    synthesized_functions::call(ctx, self.bindings, &name, start, call.arguments)
                } else if let Some((function, start, _)) = target {
                    self.direct_dispatches.insert(signature);
                    synthesized_functions::call(
                        ctx,
                        self.bindings,
                        function,
                        *start,
                        call.arguments,
                    )
                } else {
                    self.used_dispatches.insert(signature);
                    let mut arguments = Vec::with_capacity_in(call.arguments.len() + 1, ctx);
                    arguments.push(Argument::from(call.callee));
                    arguments.extend(call.arguments);
                    let dispatch = self.dispatches[signature].clone();
                    let start = self.facts.signatures[signature].name.0;
                    synthesized_functions::call(ctx, self.bindings, &dispatch, start, arguments)
                };
                // The call keeps the span of the one it replaces, which the checker keyed what the
                // call gives by.
                if let Expression::CallExpression(written) = &mut written {
                    written.span = span;
                }
                *expression = written;
            }
            _ => {}
        }
    }

    fn exit_program(&mut self, program: &mut Program<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let mut statements = std::mem::take(&mut self.declared);
        let facts = self.facts;
        for (index, tagged) in facts.signatures.iter().enumerate() {
            // A compiled call inside the JSON writer is not a source reference:
            // its dispatch still has to be emitted for the lowered helper call.
            let required = facts.json_dispatches.contains(&tagged.name);
            if !required
                && self.direct_dispatches.contains(&index)
                && !self.used_dispatches.contains(&index)
            {
                continue;
            }
            let name = self.dispatches[index].clone();
            if !required
                && !synthesized_functions::retained_generated_binding(ctx.scoping(), name.symbol_id)
            {
                continue;
            }
            statements.push(self.dispatch(tagged, name, tagged.name.0, None, ctx));
        }
        let at = program
            .body
            .iter()
            .take_while(|statement| matches!(statement, Statement::ImportDeclaration(_)))
            .count();
        program.body.splice(at..at, statements);
    }
}

impl<'a> FunctionTags<'_, 'a> {
    fn tag_value(&self, site: Span, tag: u32, ctx: &mut TraverseCtx<'a, ()>) -> Expression<'a> {
        // Preserve the identity of the replaced value across printable AST copies.
        // An empty span keeps the synthetic literal out of checked source lookups.
        let span = if self.callable.values.contains_key(&span_of(site)) {
            Span::new(site.start, site.start)
        } else {
            SPAN
        };
        number(tag, span, ctx)
    }

    /// Authenticate the retained declaration and actual replacement expression
    /// before printing its numeric representation; an old function annotation
    /// must not survive the tag stored in this binding.
    fn materialize_binding(
        &self,
        pattern: &BindingPattern<'a>,
        annotation: &mut Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
        ctx: &TraverseCtx<'a, ()>,
    ) {
        if annotation.as_ref().is_some_and(|ty| {
            self.facts
                .typed_by_query(span_of(ty.type_annotation.span()))
        }) {
            return;
        }
        if let BindingPattern::BindingIdentifier(id) = pattern
            && let Some(&readonly) = self
                .array_annotations
                .get(&InstancePosition::from_oxc(id.span.start))
            && annotation.is_some()
        {
            let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
            *annotation = Some(TSTypeAnnotation::boxed(
                SPAN,
                synthesized_functions::array_type(
                    TSType::new_ts_number_keyword(SPAN, &builder),
                    readonly,
                    &builder,
                ),
                &builder,
            ));
        } else if (annotation.is_some()
            && replaced(pattern, &self.consumed_bindings)
            && matches!(pattern,BindingPattern::BindingIdentifier(id) if self.facts.tagged_bindings.get(&InstancePosition::from_oxc(id.span.start)).is_some_and(|proof|proof.array.is_none())))
            || matches!(pattern, BindingPattern::BindingIdentifier(id)
                if self.consumed_captures.contains(&id.unstable_address()))
        {
            let absence = match pattern {
                BindingPattern::BindingIdentifier(id) => self
                    .facts
                    .tagged_bindings
                    .get(&InstancePosition::from_oxc(id.span.start))
                    .and_then(|proof| proof.array_element_annotation),
                _ => None,
            };
            *annotation = Self::element_annotation(ctx, absence);
        }
    }

    fn project_result(&self, start: u32, function: &mut Function<'a>, ctx: &TraverseCtx<'a, ()>) {
        let key = InstancePosition::from_oxc(start);
        if self.consumed_bindings.contains(&key)
            && self
                .facts
                .tagged_bindings
                .get(&key)
                .is_some_and(|proof| proof.result.is_some())
            && function.return_type.is_some()
        {
            function.return_type = Self::tag_annotation(ctx);
        }
    }

    fn tag_annotation(
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        Self::element_annotation(ctx, None)
    }

    fn element_annotation(
        ctx: &TraverseCtx<'a, ()>,
        absence: Option<crate::check::type_projection::CallableElementAnnotation>,
    ) -> Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>> {
        use crate::check::type_projection::PrintableType;
        let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
        let mut carrier = typeudon_hir::ValueType::plain(typeudon_hir::ScalarKind::Number);
        let projection = if let Some(absence) = absence {
            let mut parts = vec![PrintableType::Number];
            if absence.null {
                carrier.null = true;
                parts.push(PrintableType::Null);
            }
            if absence.undefined {
                carrier.undefined = true;
                parts.push(PrintableType::Undefined);
            }
            PrintableType::Union(parts)
        } else {
            PrintableType::Number
        };
        synthesized_functions::exact_annotation(&projection, carrier, &builder)
    }

    /// Declares the dispatch of `tagged`: a function of the tag and the signature's arguments that
    /// calls the function of the tag. Why the last one has no test: every value that reaches a
    /// call is the tag of one of them, which the lowering proves where the call passes the callee.
    fn dispatch(
        &mut self,
        tagged: &crate::check::TagSignature,
        name: BoundIdentifier<'a>,
        start: u32,
        selected: Option<TagTarget>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Statement<'a> {
        let targets_of = &self.targets;
        let tag = crate::check::ParameterSignature {
            ty: typeudon_hir::ValueType::plain(typeudon_hir::ScalarKind::Number),
            stable_reference: false,
            never: false,
        };
        let forwarded =
            tagged
                .signature
                .parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(position, parameter)| {
                    let carrier = tagged
                        .projectable_parameters
                        .get(position)
                        .copied()
                        .unwrap_or(false);
                    let exact = tagged.exact_parameters.get(position).cloned().flatten();
                    (parameter, carrier, exact)
                });
        // The checked member-use pass rules out reads of a retained method
        // as a function value. A stored member needs no local annotation,
        // but every local projection the signature relies on must survive.
        let project_tag = tagged
            .required_tag_bindings
            .is_subset(&self.consumed_bindings);
        let receiver = tagged.receiver.map(|p| (p, false, None));
        let parameters = std::iter::once((tag, project_tag, None))
            .chain(receiver)
            .chain(forwarded);
        // Why a target may be missing: a function the checked text declared that no later pass
        // kept has no value to hold its tag (measured: a function inside a function that nothing calls),
        // and its place in the numbering stays so the tags of the others agree with the facts. A call
        // through that tag is not reachable, as the program has no value that carries it.
        let targets: std::vec::Vec<_> = tagged
            .targets
            .iter()
            .filter(|target| selected.is_none_or(|only| **target == only))
            .map(|target| targets_of.get(target).cloned())
            .collect();
        let mut reads = std::vec::Vec::new();
        let void = tagged.signature.return_kind == ReturnKind::Void;
        let mut declared = synthesized_functions::declare_named(
            ctx,
            self.bindings,
            name,
            start,
            parameters,
            tagged.signature.return_kind,
            |bound, ctx| {
                let mut chain = None;
                for (tag, target) in targets.iter().enumerate().rev() {
                    let Some((function, function_start, count)) = target else {
                        continue;
                    };
                    let mut arguments = Vec::with_capacity_in(*count, ctx);
                    for parameter in bound.iter().skip(1).take(*count) {
                        arguments.push(Argument::from(parameter.create_read_expression(ctx)));
                    }
                    let callee = function.create_read_expression(ctx);
                    if let Expression::Identifier(identifier) = &callee
                        && let Some(reference) = identifier.reference_id.get()
                    {
                        reads.push((reference, typeudon_hir::FunctionId(*function_start)));
                    }
                    let call =
                        Expression::new_call_expression(SPAN, callee, None, arguments, false, ctx);
                    // A `void` call returns after it: a branch that leaves the dispatch is what
                    // `specialise_calls` folds for a known tag.
                    let then = if void {
                        let returned = Statement::new_return_statement(SPAN, None, ctx);
                        let call = Statement::new_expression_statement(SPAN, call, ctx);
                        let function = ctx.scoping().symbol_scope_id(bound[0].symbol_id);
                        let scope = ctx.create_child_scope(function, ScopeFlags::empty());
                        Statement::new_block_statement_with_scope_id(
                            SPAN,
                            Vec::from_array_in([call, returned], ctx),
                            scope,
                            ctx,
                        )
                    } else {
                        Statement::new_return_statement(SPAN, Some(call), ctx)
                    };
                    chain = Some(match chain {
                        Some(other) => {
                            let test = Expression::new_binary_expression(
                                SPAN,
                                bound[0].create_read_expression(ctx),
                                BinaryOperator::StrictEquality,
                                number(tag as u32 + 1, SPAN, ctx),
                                ctx,
                            );
                            Statement::new_if_statement(SPAN, test, then, Some(other), ctx)
                        }
                        None => then,
                    });
                }
                // No function has a signature whose chain is empty, so it has no value and no
                // call enters its dispatch: the body is left without one.
                chain.map_or_else(|| Vec::new_in(ctx), |body| Vec::from_array_in([body], ctx))
            },
        );
        if tagged.receiver.is_some()
            && let Statement::FunctionDeclaration(function) = &mut declared.statement
        {
            function.params.items[1].type_annotation = tagged.targets.iter().find_map(|target| {
                let TagTarget::Declaration(name) = target else {
                    return None;
                };
                self.receivers
                    .get(name)?
                    .annotation
                    .clone_in(ctx.allocator())
            });
        }
        self.bindings
            .dispatches
            .insert(crate::hir::FunctionId(start));
        self.bindings.function_reads.extend(reads);
        declared.statement
    }
    /// Declares the function of a function expression at the module level.
    fn adopt(
        &mut self,
        signature: usize,
        start: u32,
        (mut params, mut body, scope, return_type): (
            oxc_allocator::Box<'a, FormalParameters<'a>>,
            oxc_allocator::Box<'a, FunctionBody<'a>>,
            ScopeId,
            Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
        ),
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let root = ctx.scoping().root_scope_id();
        ctx.scoping_mut().change_scope_parent_id(scope, Some(root));
        let count = params.items.len();
        let name = ctx.generate_uid_in_root_scope("function", SymbolFlags::Function);
        let span = self.expression_target(signature, start);
        let target = TagTarget::Expression(span);
        self.targets.insert(target, (name.clone(), start, count));
        let mut own = truncated(&self.facts.signatures[signature].signature, count);
        if let Some(parameters) = self.facts.own_parameters.get(&span) {
            own.parameters.clone_from(parameters);
        }
        if let Some(projections) = InstanceSpan::from_oxc(oxc_span::Span::new(span.start, span.end))
            .and_then(|site| self.facts.exact_own_parameters.get(&site))
        {
            let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
            for ((parameter, carrier), proof) in params
                .items
                .iter_mut()
                .zip(&own.parameters)
                .zip(projections)
            {
                if (parameter.type_annotation.is_none() || parameter.initializer.is_some())
                    && let Some(proof) = proof
                    && let Some(annotation) =
                        synthesized_functions::exact_annotation(proof, carrier.ty, &builder)
                {
                    parameter.type_annotation = Some(annotation);
                }
            }
        }
        super::closure_views::default_prologue(&mut params, &mut body, ctx);
        let mut declared = synthesized_functions::adopt(
            ctx,
            self.bindings,
            name,
            start,
            (params, body, scope),
            own,
        );
        if let Statement::FunctionDeclaration(function) = &mut declared.statement {
            function.return_type =
                return_type.filter(|annotation| self.queries.retains_type(annotation));
        }
        self.bindings
            .tag_materializations
            .insert(SourceOffset(start));
        self.declared.push(declared.statement);
    }

    /// The target of the function expression that starts at `start`.
    fn expression_target(&self, signature: usize, start: u32) -> SourceSpan {
        self.facts.signatures[signature]
            .targets
            .iter()
            .find_map(|target| match target {
                TagTarget::Expression(span) if span.start == start => Some(*span),
                _ => None,
            })
            .expect("the facts list every function expression of a signature")
    }
}
