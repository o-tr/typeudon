//! Calls redirected only during HIR lowering still use the library callback
//! protocol in printable code. Keep the checked inline target across tagging.
use super::*;
use oxc_ast_visit::{Visit, walk};
use typeudon_frontend_registration::site::{CallExpr, InstanceSpan};

#[derive(Default)]
pub(in crate::tsnormalize) struct Callbacks {
    pub(in crate::tsnormalize) forwarders: HashMap<u32, u32>,
    formals: HashSet<u32>,
    functions: HashMap<SourceOffset, (SourceOffset, u32)>,
    calls: HashSet<Site<CallExpr>>,
    helpers: HashSet<String>,
    targets: HashMap<Site<CallExpr>, Target>,
}

enum Target {
    Function(SourceOffset, u32),
    Closure(Span),
}

impl Callbacks {
    pub(in crate::tsnormalize) fn is_empty(&self) -> bool {
        self.helpers.is_empty() && self.targets.is_empty() && self.calls.is_empty()
    }

    pub(in crate::tsnormalize) fn preserve_callables(
        &mut self,
        callable: &super::super::function_tags::receipts::Callable,
    ) {
        for (site, formal) in &callable.calls {
            self.formals.insert(formal.oxc_offset());
            self.calls
                .insert(Site::of_oxc_call_span(Span::new(site.start, site.end)));
        }
        for (span, &target) in &callable.values {
            self.functions.insert(SourceOffset(span.start), target);
        }
    }

    pub(in crate::tsnormalize) fn collect(program: &Program<'_>, checked: &CheckedSource) -> Self {
        let generated = &checked.generated;
        let helpers = [
            &generated.regexp_value_replace_fn,
            &generated.regexp_value_replace_all_fn,
        ]
        .into_iter()
        .flatten()
        .filter(|name| generated.helper_declarations.contains(*name))
        .cloned()
        .collect();
        let mut result = Self {
            helpers,
            ..Self::default()
        };
        if !checked.regexp_value_replace_callbacks.is_empty() {
            Collect {
                checked,
                callbacks: &mut result,
            }
            .visit_program(program);
        }
        result
    }

    pub(super) fn restore<'a>(
        &self,
        allocator: &'a Allocator,
        program: &mut Program<'a>,
        bindings: &Bindings,
    ) -> anyhow::Result<bool> {
        if self.is_empty() {
            return Ok(false);
        }
        if !self.calls.is_empty() && !self.forwarders.is_empty() {
            let mut annotations = HashMap::default();
            for statement in &program.body {
                if let Some(function) =
                    typeudon_frontend_registration::top_level::declared_function(statement)
                    && let Some(id) = &function.id
                {
                    for (position, parameter) in function.params.items.iter().enumerate() {
                        if let BindingPattern::BindingIdentifier(formal) = &parameter.pattern
                            && self.formals.contains(&formal.span.start)
                            && let Some(annotation) = &parameter.type_annotation
                        {
                            annotations
                                .insert((id.span.start, position), annotation.clone_in(allocator));
                        }
                    }
                }
            }
            for statement in &mut program.body {
                let Statement::ClassDeclaration(class) = statement else {
                    continue;
                };
                for member in &mut class.body.body {
                    if let ClassElement::MethodDefinition(method) = member
                        && let Some(&owner) = self.forwarders.get(&method.key.span().start)
                    {
                        for (position, parameter) in
                            method.value.params.items.iter_mut().enumerate()
                        {
                            if let Some(annotation) = annotations.get(&(owner, position)) {
                                parameter.type_annotation = Some(annotation.clone_in(allocator));
                            }
                        }
                    }
                }
            }
        }
        if !self.targets.is_empty() || !self.calls.is_empty() {
            let mut names = HashMap::default();
            for statement in &program.body {
                if let Some(function) =
                    typeudon_frontend_registration::top_level::declared_function(statement)
                    && let Some(id) = &function.id
                    && (!id.span.is_empty()
                        || bindings
                            .tag_materializations
                            .contains(&SourceOffset(id.span.start)))
                {
                    names.insert(SourceOffset(id.span.start), id.name);
                }
            }
            let mut restore = Restore {
                allocator,
                callbacks: self,
                names,
                missing: false,
            };
            restore.visit_program(program);
            if restore.missing {
                typeudon_hir::bail_unsupported!(
                    "cannot identify the generated target of a checked library callback"
                );
            }
        }
        // The all-matches helper can forward to the single replacement helper,
        // which in turn reads a dispatcher. Recheck real reads after each
        // removal so any shared dispatch stays live.
        loop {
            let scoping = rebuilt(program);
            let before = program.body.len();
            program.body.retain(|statement| {
                let Statement::FunctionDeclaration(function) = statement else {
                    return true;
                };
                let Some(id) = &function.id else { return true };
                let generated = self.helpers.contains(id.name.as_str())
                    || (id.span.is_empty()
                        && bindings
                            .dispatches
                            .contains(&crate::hir::FunctionId(id.span.start)));
                !generated
                    || id.symbol_id.get().is_none_or(|symbol| {
                        synthesized_functions::retained_generated_binding(&scoping, symbol)
                    })
            });
            if before == program.body.len() {
                break;
            }
        }
        Ok(true)
    }
}

struct Collect<'s> {
    checked: &'s CheckedSource,
    callbacks: &'s mut Callbacks,
}

impl<'a> Visit<'a> for Collect<'_> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        let site = Site::of_oxc_call(call);
        if self.checked.regexp_value_replace_callbacks.contains(&site)
            && let Some(arg) = call.arguments.get(1).and_then(Argument::as_expression)
        {
            let span = arg.without_parentheses().span();
            let facts = &self.checked.function_tags;
            let source = crate::check::SourceSpan {
                start: span.start,
                end: span.end,
            };
            if let Some(&(_, tag)) = facts.functions.get(&source) {
                self.callbacks
                    .targets
                    .insert(site, Target::Function(SourceOffset(span.start), tag));
            } else if InstanceSpan::from_oxc(span)
                .is_some_and(|key| facts.closure_functions.contains_key(&key))
            {
                self.callbacks.targets.insert(site, Target::Closure(span));
            }
        }
        walk::walk_call_expression(self, call);
    }
}

struct Restore<'a, 's> {
    allocator: &'a Allocator,
    callbacks: &'s Callbacks,
    names: HashMap<SourceOffset, oxc_str::Ident<'a>>,
    missing: bool,
}

impl<'a> VisitMut<'a> for Restore<'a, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        if let Expression::NumericLiteral(number) = expression
            && number.span.is_empty()
            && let Some(&(offset, tag)) = self
                .callbacks
                .functions
                .get(&SourceOffset(number.span.start))
            && number.value == f64::from(tag)
            && let Some(name) = self.names.get(&offset)
        {
            *expression = Expression::new_identifier(SPAN, *name, &AstBuilder::new(self.allocator));
            return;
        }
        walk_mut::walk_expression(self, expression);
    }
    fn visit_call_expression(&mut self, call: &mut CallExpression<'a>) {
        walk_mut::walk_call_expression(self, call);
        if self.callbacks.calls.contains(&Site::of_oxc_call(call))
            && matches!(&call.callee,Expression::Identifier(id) if id.span.is_empty())
            && matches!(call.arguments.first(), Some(Argument::Identifier(_)))
        {
            call.callee = call.arguments.remove(0).into_expression();
            return;
        }
        let Some(target) = self.callbacks.targets.get(&Site::of_oxc_call(call)) else {
            return;
        };
        let Some(arg) = call
            .arguments
            .get_mut(1)
            .and_then(Argument::as_expression_mut)
        else {
            self.missing = true;
            return;
        };
        let arg = arg.without_parentheses_mut();
        let builder = AstBuilder::new(self.allocator);
        match (target, &*arg) {
            (Target::Function(offset, tag), Expression::NumericLiteral(number))
                if number.value == f64::from(*tag)
                    && let Some(name) = self.names.get(offset) =>
            {
                *arg = Expression::new_identifier(SPAN, *name, &builder);
            }
            (Target::Closure(span), Expression::NewExpression(new)) if new.span == *span => {
                // Evaluate the constructor and captures once, at the original
                // argument position, and keep the closure as the method receiver.
                let method = closure_views::FORWARD_CALL;
                let source = self
                    .allocator
                    .alloc_str(&format!("c => c.{method}.bind(c)"));
                let mut bind = oxc_parser::Parser::new(self.allocator, source, SourceType::ts())
                    .parse_expression()
                    .expect("closure receiver binding");
                PrintableSpans.visit_expression(&mut bind);
                let value = std::mem::replace(arg, Expression::new_null_literal(SPAN, &builder));
                *arg = Expression::new_call_expression(
                    SPAN,
                    bind,
                    None,
                    Vec::from_array_in([Argument::from(value)], &builder),
                    false,
                    &builder,
                );
            }
            _ => self.missing = true,
        }
    }
}
