//! A function expression given as an array callback, rewritten to the arrow function the
//! lowering inlines. Runs in the pass that owns the other callback spellings because only here
//! the Oxc scope tree can tell whether the function's own name is used.
use super::super::lexical_arguments::{self, arguments_identifier, is_arguments_identifier};
use super::*;
use crate::check::{ClosureCapture, SourceSpan, type_projection::PrintableType};
use oxc_allocator::CloneIn;
use oxc_ast_visit::{Visit, VisitMut, walk, walk_mut};
use oxc_syntax::{number::NumberBase, scope::ScopeId};
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};
use typeudon_hir::ScalarKind;

/// The values a method passes to its callback: `reduce` gives four, the other methods three.
pub(super) fn callback_arguments(method: ArrayCallbackMethod) -> usize {
    if matches!(
        method,
        ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight
    ) {
        4
    } else {
        3
    }
}

/// Whether a function body or its parameters read what a function expression binds and an arrow
/// does not: `this`, `arguments`, `new.target` and `super`. A nested function has its own, so it
/// is not entered; a nested class is counted as a use, since its computed keys and static blocks
/// run with the outer `this`.
#[derive(Default)]
struct OwnBindings<'s> {
    used: bool,
    function: Option<(ScopeId, &'s Scoping)>,
    argument_reads: HashSet<Span>,
    argument_member_reads: HashSet<Span>,
    called_members: HashSet<Span>,
}

impl<'s> OwnBindings<'s> {
    fn for_function(function: &Function<'_>, scoping: &'s Scoping) -> Self {
        Self {
            function: function.scope_id.get().map(|scope| (scope, scoping)),
            ..Self::default()
        }
    }

    fn strict(&self) -> bool {
        self.function
            .is_some_and(|(scope, scoping)| scoping.scope_flags(scope).is_strict_mode())
    }

    // Oxc resolves implicit arguments to no symbol at the nearest ordinary
    // function boundary. Its exact authored reference supplies the lexical
    // binding and access role before cloning removes semantic ids.
    fn record_argument_read(&mut self, span: Span, object: &Expression<'_>, receiver: bool) {
        let Some((scope, scoping)) = self.function else {
            return;
        };
        let Some(read) = lexical_arguments::read(object, scoping) else {
            return;
        };
        if !span.is_empty() && read.owner == scope && (receiver || !read.member_write_target) {
            self.argument_reads.insert(span);
        }
    }

    // The checked own-binding read also fixes whether a member of the supplied
    // value was read, rather than written or deleted, before cloning the tree.
    fn record_supplied_member_read(&mut self, span: Span, receiver: &Expression<'_>) {
        let Some((scope, scoping)) = self.function else {
            return;
        };
        let Expression::ComputedMemberExpression(argument) = receiver.without_parentheses() else {
            return;
        };
        if let Some(read) = lexical_arguments::read(&argument.object, scoping)
            && read.owner == scope
            && !read.member_write_target
            && !self.called_members.contains(&span)
        {
            self.argument_member_reads.insert(span);
        }
    }

    // A member used as the receiver of another member is read even when the
    // outer property is assigned or deleted. Oxc's member-write flag propagates
    // along the receiver chain, so keep this exact read role before cloning.
    fn record_receiver_read(&mut self, object: &Expression<'_>) {
        if self.function.is_none() {
            return;
        }
        match object.get_inner_expression() {
            Expression::StaticMemberExpression(member) => {
                self.record_argument_read(member.span, &member.object, true)
            }
            Expression::ComputedMemberExpression(member) => {
                self.record_argument_read(member.span, &member.object, true)
            }
            _ => {}
        }
    }
}

impl<'a> Visit<'a> for OwnBindings<'_> {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.used = true;
    }

    fn visit_super(&mut self, _: &Super) {
        self.used = true;
    }

    fn visit_new_target(&mut self, _: &NewTarget) {
        self.used = true;
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        self.used |= is_arguments_identifier(identifier);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        self.record_argument_read(member.span, &member.object, false);
        self.record_supplied_member_read(member.span, &member.object);
        self.record_receiver_read(&member.object);
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        self.record_argument_read(member.span, &member.object, false);
        self.record_receiver_read(&member.object);
        walk::walk_computed_member_expression(self, member);
    }

    fn visit_private_field_expression(&mut self, member: &PrivateFieldExpression<'a>) {
        self.record_receiver_read(&member.object);
        walk::walk_private_field_expression(self, member);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if self.function.is_some() {
            self.called_members
                .insert(call.callee.get_inner_expression().span());
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_new_expression(&mut self, expression: &NewExpression<'a>) {
        if self.function.is_some() {
            self.called_members
                .insert(expression.callee.get_inner_expression().span());
        }
        walk::walk_new_expression(self, expression);
    }

    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}

    fn visit_class(&mut self, _: &Class<'a>) {
        self.used = true;
    }
}

fn parameter_type(fact: ArrayCallback, index: usize) -> ValueType {
    let number = ValueType::plain(ScalarKind::Number);
    if matches!(
        fact.method,
        ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight
    ) {
        match index {
            0 => fact.result.unwrap_or(ValueType::UNKNOWN),
            1 => fact.element,
            2 => number,
            3 => fact.array,
            _ => ValueType::UNKNOWN,
        }
    } else {
        match index {
            0 => fact.element,
            1 => number,
            2 => fact.array,
            _ => ValueType::UNKNOWN,
        }
    }
}

impl<'a> LiteralKeys<'a, '_, '_> {
    /// `xs.map(function (x) { return x; })` as `xs.map((x) => { return x; })`. Why only when the
    /// body reads none of the function's own bindings: the method calls the callback with
    /// `thisArg` as `this` (`undefined` without one), and an arrow has no `this` to receive it.
    /// The checker's facts for the call are keyed by the callee, so the rewrite changes no key.
    pub(super) fn function_callback(&mut self, call: &mut CallExpression<'a>) -> bool {
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return false;
        };
        let Some(fact) = self.array_callback(callee) else {
            return false;
        };
        if !is_literal_callback_method(fact.method) || callee.optional || call.optional {
            return false;
        }
        let Some(Argument::FunctionExpression(function)) = call.arguments.first() else {
            return false;
        };
        if function.r#async
            || function.generator
            || function.this_param.is_some()
            || function.body.is_none()
            || function.id.as_ref().is_some_and(|id| {
                id.symbol_id.get().is_none_or(|symbol| {
                    !self.scoping.get_resolved_reference_ids(symbol).is_empty()
                })
            })
        {
            return false;
        }
        let mut own = OwnBindings::for_function(function, self.scoping);
        own.visit_formal_parameters(&function.params);
        if let Some(body) = &function.body {
            own.visit_function_body(body);
        }
        // What a function binds and an arrow does not is rewritten when the callback's call
        // gives it a known value; `this` and `super` come from `thisArg` and the home object.
        let rewritten = if own.used {
            let Some(ready) = self.without_own_bindings(
                function,
                fact,
                &own,
                function.return_type.is_none()
                    && call.type_arguments.is_none()
                    && self
                        .checked
                        .literal_keys
                        .pending_callback_results
                        .contains(&Site::of_oxc(callee)),
            ) else {
                return false;
            };
            Some(ready)
        } else {
            None
        };
        let placeholder = Argument::from(Expression::new_null_literal(SPAN, &self.builder));
        let Argument::FunctionExpression(function) =
            std::mem::replace(&mut call.arguments[0], placeholder)
        else {
            unreachable!()
        };
        let mut function = function.unbox();
        let mut return_type = None;
        if let Some((params, body, ty)) = rewritten {
            function.params = params;
            function.body = Some(body);
            return_type = ty;
        }
        let Some(body) = function.body.take() else {
            unreachable!()
        };
        function.params.kind = FormalParameterKind::ArrowFormalParameters;
        let arrow = Expression::new_arrow_function_expression(
            function.span,
            false,
            function.type_parameters.take(),
            function.params,
            function.return_type.take(),
            ArrowFunctionBody::FunctionBody(body),
            &self.builder,
        );
        call.arguments[0] = Argument::from(arrow);
        if let Expression::StaticMemberExpression(callee) = &call.callee {
            self.finish_pending_callback_result(callee, fact.method, return_type);
        }
        true
    }

    /// The parameters and body of a function expression with `new.target` and `arguments`
    /// replaced by what the method's call gives them, or `None` when a use cannot be.
    fn without_own_bindings(
        &mut self,
        function: &Function<'a>,
        fact: ArrayCallback,
        own: &OwnBindings<'_>,
        infer_result: bool,
    ) -> Option<(
        oxc_allocator::Box<'a, FormalParameters<'a>>,
        oxc_allocator::Box<'a, FunctionBody<'a>>,
        Option<ValueType>,
    )> {
        let supplied = callback_arguments(fact.method);
        let mut names = Vec::new();
        let mut types = Vec::new();
        let mut parameter_sites = Vec::new();
        for parameter in &function.params.items {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                return None;
            };
            let symbol = name.symbol_id.get()?;
            let assigned = self
                .scoping
                .get_resolved_references(symbol)
                .any(|reference| reference.is_write());
            let ty = self
                .local_types
                .get(&symbol)
                .copied()
                .unwrap_or(ValueType::UNKNOWN);
            types.push(ty);
            parameter_sites.push(Site::of_oxc_binding(name));
            if parameter.initializer.is_some() || parameter.optional {
                names.push(None);
            } else {
                names.push(Some((name.name.to_string(), assigned)));
            }
        }
        if function.params.rest.is_some() || names.len() > supplied {
            return None;
        }
        let mut argument_types = Vec::with_capacity(supplied);
        for index in 0..supplied {
            let ty = if index < names.len() {
                if names[index].is_some() {
                    let ty = types.get(index).copied().unwrap_or(ValueType::UNKNOWN);
                    if ty == ValueType::UNKNOWN {
                        parameter_type(fact, index)
                    } else {
                        ty
                    }
                } else {
                    ValueType::UNKNOWN
                }
            } else {
                parameter_type(fact, index)
            };
            argument_types.push(ty);
        }
        let mut params = function.params.clone_in(self.allocator);
        let mut body = function.body.as_ref()?.clone_in(self.allocator);
        let mut prefix = String::from("__arguments_");
        while self
            .scoping
            .symbol_names()
            .chain(
                self.scoping
                    .root_unresolved_references()
                    .keys()
                    .map(|name| name.as_str()),
            )
            .any(|name| name.starts_with(&prefix))
        {
            prefix.insert(0, '_');
        }
        let pending_arguments = InstanceSpan::from_oxc(function.span).is_some_and(|owner| {
            self.checked
                .function_tags
                .argument_local_functions
                .contains_key(&owner)
        });
        let mut rewrite = Rewrite {
            prefix: &prefix,
            keys: self,
            names: &names,
            argument_types: &argument_types,
            supplied,
            argument_reads: &own.argument_reads,
            strict: own.strict(),
            used: vec![false; supplied],
            reads_arguments: false,
            replacement_types: HashMap::new(),
            snapshot_reads: pending_arguments.then(HashMap::new),
        };
        rewrite.visit_function_body(&mut body);
        let used = std::mem::take(&mut rewrite.used);
        let reads_arguments = rewrite.reads_arguments;
        let replacement_types = std::mem::take(&mut rewrite.replacement_types);
        let snapshot_reads = std::mem::take(&mut rewrite.snapshot_reads);
        if reads_arguments {
            while params.items.len() < supplied {
                let own = format!("{prefix}{}", params.items.len());
                params.items.push(self.plain_parameter(&own));
            }
        }
        let mut prologue = Vec::new();
        let mut snapshots = pending_arguments.then(|| vec![None; supplied]);
        for (index, used) in used.iter().enumerate() {
            if !used {
                continue;
            }
            if let Some(Some((name, _))) = names.get(index) {
                let ty = types
                    .get(index)
                    .copied()
                    .unwrap_or_else(|| parameter_type(fact, index));
                let (statement, binding) = self.const_statement(
                    &format!("{prefix}{index}"),
                    name,
                    parameter_sites[index],
                    if ty == ValueType::UNKNOWN {
                        parameter_type(fact, index)
                    } else {
                        ty
                    },
                );
                if let Some(snapshots) = &mut snapshots {
                    snapshots[index] = Some(binding);
                }
                prologue.push(statement);
            } else if index >= names.len() {
                while params.items.len() <= index {
                    let own = format!("{prefix}{}", params.items.len());
                    params.items.push(self.plain_parameter(&own));
                }
            } else {
                return None;
            }
        }
        for statement in body.statements.drain(..) {
            prologue.push(statement);
        }
        for statement in prologue {
            body.statements.push(statement);
        }
        let mut remaining = OwnBindings::default();
        remaining.visit_formal_parameters(&params);
        remaining.visit_function_body(&body);
        if remaining.used {
            return None;
        }
        let return_type = self.repair_callback_body(
            &body,
            &replacement_types,
            &own.argument_member_reads,
            infer_result,
        );
        if let (Some(reads), Some(bindings)) = (snapshot_reads, snapshots)
            && let Some(owner) = InstanceSpan::from_oxc(function.span)
        {
            self.finish_argument_locals(owner, &reads, &bindings, &own.called_members);
        }
        Some((params, body, return_type))
    }

    /// The checker only records a deferred signature and authored lexical occurrences.
    /// Publish a genuine LocalFunction only after all of its reads have been rewritten by
    /// this very callback's checked supplied-value proof to actual immutable declarations.
    fn finish_argument_locals(
        &mut self,
        owner: InstanceSpan,
        reads: &HashMap<InstanceSpan, Option<SnapshotRead>>,
        bindings: &[Option<SnapshotBinding>],
        called_members: &HashSet<Span>,
    ) {
        let facts = &mut self.checked.function_tags;
        let Some(pending) = facts.argument_local_functions.remove(&owner) else {
            return;
        };
        let mut unresolved = Vec::new();
        for mut function in pending {
            let mut captures = Vec::<ClosureCapture>::new();
            let valid = function.arguments.iter().all(|reference| {
                let Some(Some(read)) = reads.get(reference) else {
                    return false;
                };
                let member = match *read {
                    SnapshotRead::Binding { member, .. } | SnapshotRead::Count { member } => member,
                };
                if called_members.contains(&Span::new(member.start, member.end)) {
                    return false;
                }
                let SnapshotRead::Binding { position, .. } = *read else {
                    // An actual canonical argument-count replacement needs no captured binding.
                    return true;
                };
                let Some(Some(binding)) = bindings.get(position) else {
                    return false;
                };
                if binding.ty == ValueType::UNKNOWN {
                    return false;
                }
                if let Some(capture) = captures
                    .iter_mut()
                    .find(|c| c.declaration == binding.declaration)
                {
                    let Some(read) = InstanceSpan::from_oxc(Span::new(member.start, member.end))
                    else {
                        return false;
                    };
                    capture.reads.push(read);
                } else {
                    captures.push(ClosureCapture {
                        body_guarded: false,
                        declaration: binding.declaration,
                        ty: binding.ty,
                        printable: binding.printable.clone(),
                        cell: false,
                        deferred: false,
                        reads: vec![match InstanceSpan::from_oxc(Span::new(
                            member.start,
                            member.end,
                        )) {
                            Some(read) => read,
                            None => return false,
                        }],
                    });
                }
                true
            });
            if valid {
                function.local.captures.extend(captures);
                facts.required_local_lifts.insert(function.span);
                facts.local_functions.insert(function.span, function.local);
            } else {
                unresolved.push(function);
            }
        }
        if !unresolved.is_empty() {
            facts.argument_local_functions.insert(owner, unresolved);
        }
    }

    fn plain_parameter(&self, name: &str) -> FormalParameter<'a> {
        let span = SPAN;
        let pattern = BindingPattern::new_binding_identifier(span, self.atom(name), &self.builder);
        FormalParameter::new_plain(span, pattern, &self.builder)
    }

    fn const_statement(
        &mut self,
        name: &str,
        init: &str,
        origin: Site<SiteIdent>,
        ty: ValueType,
    ) -> (Statement<'a>, SnapshotBinding) {
        let span = self.synth_span();
        let pattern = BindingPattern::new_binding_identifier(span, self.atom(name), &self.builder);
        if let BindingPattern::BindingIdentifier(identifier) = &pattern {
            let site = Site::of_oxc_binding(identifier);
            self.checked.locals.local_types.insert(site, ty);
            self.checked
                .locals
                .generated_initialized_copies
                .insert(site, origin);
        }
        let value = Expression::new_identifier(span, self.atom(init), &self.builder);
        let declarator =
            VariableDeclarator::new(span, pattern, None, Some(value), false, &self.builder);
        let declaration = VariableDeclaration::boxed(
            span,
            VariableDeclarationKind::Const,
            [declarator],
            false,
            &self.builder,
        );
        (
            Statement::VariableDeclaration(declaration),
            SnapshotBinding {
                declaration: InstancePosition::from_oxc(span.start),
                ty,
                printable: self
                    .checked
                    .locals
                    .printable_parameters
                    .get(&origin)
                    .filter(|projection| projection.compatible_with(ty))
                    .cloned(),
            },
        )
    }
}

/// Replaces `new.target`, `arguments.length` and `arguments[k]` in a function body that is
/// about to become an arrow's.
/// The ordinary argument member replaced by this exact supplied snapshot read.
#[derive(Clone, Copy)]
enum SnapshotRead {
    Binding {
        position: usize,
        member: SourceSpan,
    },
    /// This invocation's canonical argument count is already a literal.
    Count {
        member: SourceSpan,
    },
}

/// Actual generated immutable entry binding and its authenticated value type.
#[derive(Clone)]
struct SnapshotBinding {
    declaration: InstancePosition,
    ty: ValueType,
    printable: Option<PrintableType>,
}

fn source_span(span: Span) -> SourceSpan {
    SourceSpan {
        start: span.start,
        end: span.end,
    }
}

/// A duplicated authored occurrence cannot authenticate a unique transferred read.
fn record_snapshot_read(
    reads: &mut HashMap<InstanceSpan, Option<SnapshotRead>>,
    identifier: Span,
    replacement: SnapshotRead,
) {
    let Some(site) = InstanceSpan::from_oxc(identifier) else {
        return;
    };
    reads
        .entry(site)
        .and_modify(|previous| *previous = None)
        .or_insert(Some(replacement));
}

struct Rewrite<'k, 'a, 's, 'c> {
    prefix: &'k str,
    keys: &'k LiteralKeys<'a, 's, 'c>,
    names: &'k [Option<(String, bool)>],
    argument_types: &'k [ValueType],
    supplied: usize,
    argument_reads: &'k HashSet<Span>,
    strict: bool,
    used: Vec<bool>,
    reads_arguments: bool,
    replacement_types: HashMap<Span, ValueType>,
    snapshot_reads: Option<HashMap<InstanceSpan, Option<SnapshotRead>>>,
}

impl Rewrite<'_, '_, '_, '_> {
    /// The same supplied position whether the key is a numeric literal or an
    /// authenticated constant string. Only the canonical ECMAScript index text
    /// names a supplied argument: e.g. "0" does, "00" and "-0" do not.
    fn argument_position(&self, key: &Expression<'_>) -> Option<usize> {
        let position = match key {
            Expression::NumericLiteral(index) => {
                lexical_arguments::supplied_numeric_position(index.value, self.supplied)?
            }
            _ => {
                let name = self
                    .keys
                    .checked
                    .literal_keys
                    .constant_strings
                    .get(&Site::of_oxc_expr(key))?;
                if !typeudon_frontend_registration::integer_keys::is_array_index(name) {
                    return None;
                }
                name.parse::<usize>().ok()?
            }
        };
        (position < self.supplied).then_some(position)
    }
}

impl<'a> VisitMut<'a> for Rewrite<'_, 'a, '_, '_> {
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        let span = expression.span();
        let length = Ident::from("length");
        let (replacement, ty) = match &*expression {
            Expression::NewTarget(_) => (
                Some(Expression::new_void_0(span, &self.keys.builder)),
                ValueType::UNDEFINED,
            ),
            Expression::StaticMemberExpression(member)
                if !member.optional
                    && member.property.name == length
                    && self.argument_reads.contains(&span)
                    && arguments_identifier(&member.object).is_some() =>
            {
                if let Some(identifier) = arguments_identifier(&member.object)
                    && let Some(reads) = &mut self.snapshot_reads
                {
                    record_snapshot_read(
                        reads,
                        identifier.span,
                        SnapshotRead::Count {
                            member: source_span(span),
                        },
                    );
                }
                (
                    Some(Expression::new_numeric_literal(
                        span,
                        self.supplied as f64,
                        None,
                        NumberBase::Decimal,
                        &self.keys.builder,
                    )),
                    ValueType::plain(ScalarKind::Number),
                )
            }
            Expression::ComputedMemberExpression(member)
                if !member.optional
                    && self.argument_reads.contains(&span)
                    && arguments_identifier(&member.object).is_some() =>
            {
                let Some(position) = self.argument_position(&member.expression) else {
                    return;
                };
                match self.names.get(position) {
                    Some(Some((_, assigned))) if !assigned || self.strict => {}
                    None => {}
                    _ => return,
                }
                self.used[position] = true;
                if let Some(identifier) = arguments_identifier(&member.object)
                    && let Some(reads) = &mut self.snapshot_reads
                {
                    record_snapshot_read(
                        reads,
                        identifier.span,
                        SnapshotRead::Binding {
                            position,
                            member: source_span(span),
                        },
                    );
                }
                let name = format!("{}{position}", self.prefix);
                (
                    Some(Expression::new_identifier(
                        span,
                        self.keys.atom(&name),
                        &self.keys.builder,
                    )),
                    self.argument_types[position],
                )
            }
            _ => (None, ValueType::UNKNOWN),
        };
        match replacement {
            Some(replacement) => {
                self.reads_arguments |= !matches!(expression, Expression::NewTarget(_));
                self.replacement_types.insert(span, ty);
                *expression = replacement;
            }
            None => walk_mut::walk_expression(self, expression),
        }
    }

    fn visit_function(&mut self, _: &mut Function<'a>, _: ScopeFlags) {}
}
