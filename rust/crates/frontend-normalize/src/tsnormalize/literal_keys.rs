//! The post-check normalization of constant member accesses, parser aliases, `Object.values`
//! and array callback forms. The checker records the constant keys and library identities, so
//! this pass runs on the checked AST and keeps every source site the lowering reads.
use crate::check::{
    ArrayCallback, ArrayCallbackMethod, CallbackConversion, CheckedSource, ObjectFieldTarget,
};
use oxc_allocator::{Allocator, CloneIn};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::{GetSpan, SPAN, Span};
use oxc_str::Ident;
use oxc_syntax::{identifier::is_identifier_name, scope::ScopeFlags};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::site::{Ident as SiteIdent, Site};
use typeudon_frontend_registration::top_level;
use typeudon_hir::{PayloadKind, ValueType};

mod callback_types;
mod const_callbacks;
mod function_callbacks;

/// A plain object literal named by an unannotated `const` in the same function: the keys in
/// source order with their property-name spans, and the literal's span.
struct PlainObject<'a> {
    keys: Vec<(&'a str, Span)>,
    literal: Span,
    depth: usize,
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
    checked: &mut CheckedSource,
    undefined: impl Fn(&IdentifierReference<'_>) -> bool,
) -> anyhow::Result<bool> {
    let local_types = collect_local_types(program, checked);
    let reference_bindings = collect_reference_bindings(program, scoping);
    let const_arrows = const_callbacks::collect(
        allocator,
        scoping,
        program,
        &checked.primitive_aliases,
        &undefined,
    );
    let mut keys = LiteralKeys {
        allocator,
        builder: AstBuilder::new(allocator),
        scoping,
        checked,
        objects: HashMap::new(),
        functions: HashMap::new(),
        named_list_for_each: HashSet::new(),
        scopes: Vec::new(),
        function_depth: 0,
        callees: HashSet::new(),
        switch_depth: 0,
        const_arrows,
        inlined: HashMap::new(),
        rewritten: false,
        local_types,
        reference_bindings,
    };
    keys.collect_functions(program);
    keys.visit_program(program);
    keys.remove_inlined(program);
    keys.finish_program_facts(program);
    if !keys
        .checked
        .literal_keys
        .pending_callback_results
        .is_empty()
        || !keys
            .checked
            .literal_keys
            .pending_array_join_calls
            .is_empty()
        || !keys.checked.literal_keys.deferred_local_types.is_empty()
    {
        typeudon_hir::bail_unsupported!(
            "a callback that reads its own `arguments` or `new.target` has no supported lowering here"
        );
    }
    if !keys
        .checked
        .function_tags
        .argument_local_functions
        .is_empty()
    {
        typeudon_hir::bail_unsupported!(
            "a local function's inherited arguments have no proven immutable callback snapshot"
        );
    }
    Ok(keys.rewritten)
}

fn collect_reference_bindings(
    program: &Program<'_>,
    scoping: &Scoping,
) -> HashMap<Site<SiteIdent>, Site<SiteIdent>> {
    struct Collect<'s> {
        scoping: &'s Scoping,
        bindings: HashMap<SymbolId, Site<SiteIdent>>,
        references: Vec<(Site<SiteIdent>, SymbolId)>,
    }
    impl<'a> Visit<'a> for Collect<'_> {
        fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
            if let Some(symbol) = id.symbol_id.get() {
                self.bindings.insert(symbol, Site::of_oxc_binding(id));
            }
        }
        fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
            if let Some(symbol) = id
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            {
                self.references.push((Site::of_oxc_ident(id), symbol));
            }
        }
    }
    let mut collect = Collect {
        scoping,
        bindings: HashMap::new(),
        references: Vec::new(),
    };
    collect.visit_program(program);
    collect
        .references
        .into_iter()
        .filter_map(|(reference, symbol)| {
            collect
                .bindings
                .get(&symbol)
                .map(|binding| (reference, *binding))
        })
        .collect()
}

fn collect_local_types(
    program: &Program<'_>,
    checked: &CheckedSource,
) -> HashMap<SymbolId, ValueType> {
    struct Types<'m> {
        checked: &'m CheckedSource,
        out: HashMap<SymbolId, ValueType>,
    }
    impl<'a> Visit<'a> for Types<'_> {
        fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
            if let Some(symbol) = id.symbol_id.get()
                && let Some(ty) = self
                    .checked
                    .locals
                    .local_types
                    .get(&Site::of_oxc_binding(id))
                && !self.out.contains_key(&symbol)
            {
                self.out.insert(symbol, *ty);
            }
        }
    }
    let mut types = Types {
        checked,
        out: HashMap::new(),
    };
    types.visit_program(program);
    types.out
}

struct LiteralKeys<'a, 's, 'c> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    scoping: &'s Scoping,
    checked: &'c mut CheckedSource,
    objects: HashMap<SymbolId, PlainObject<'a>>,
    /// The functions declared at the top level that never change, by symbol: parameter count and
    /// the function identity the lowering uses.
    functions: HashMap<SymbolId, (usize, crate::hir::FunctionId)>,
    named_list_for_each: HashSet<SymbolId>,
    scopes: Vec<bool>,
    function_depth: usize,
    callees: HashSet<Span>,
    switch_depth: usize,
    const_arrows: HashMap<SymbolId, const_callbacks::ConstArrow<'a>>,
    /// The `const` arrows written in place: how many uses, and the arrow node declared.
    inlined: HashMap<
        SymbolId,
        (
            usize,
            crate::check::SourceSpan,
            typeudon_frontend_registration::site::InstanceSpan,
        ),
    >,
    rewritten: bool,
    /// The checked type of each local binding of the original tree, by symbol.
    local_types: HashMap<SymbolId, ValueType>,
    /// The declaration binding site each reference of the original tree resolves to, so rewritten
    /// copies whose semantic ids were cleared still read the current local type by span.
    reference_bindings: HashMap<Site<SiteIdent>, Site<SiteIdent>>,
}

impl<'a, 's, 'c> LiteralKeys<'a, 's, 'c> {
    fn synth_span(&mut self) -> Span {
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        Span::new(at, at + 1)
    }

    fn atom(&self, name: &str) -> Ident<'a> {
        Ident::from(self.allocator.alloc_str(name))
    }

    fn plain_keys(&self, object: &ObjectExpression<'a>) -> Option<Vec<(&'a str, Span)>> {
        let proto = Ident::from("__proto__");
        let mut keys: Vec<(&'a str, Span)> = Vec::new();
        for member in &object.properties {
            let ObjectPropertyKind::ObjectProperty(property) = member else {
                return None;
            };
            let PropertyKey::StaticIdentifier(key) = &property.key else {
                return None;
            };
            let name = key.name.as_str();
            if property.kind != PropertyKind::Init
                || property.method
                || property.computed
                || name == proto.as_str()
                || !is_identifier_name(name)
                || keys.iter().any(|(known, _)| *known == name)
            {
                return None;
            }
            keys.push((self.allocator.alloc_str(name), key.span));
        }
        (!keys.is_empty()).then_some(keys)
    }

    fn collect_functions(&mut self, program: &Program<'a>) {
        for statement in &program.body {
            let Some(function) = top_level::declared_function(statement) else {
                continue;
            };
            if let Some(id) = &function.id
                && let Some(symbol) = id.symbol_id.get()
                && function.body.is_some()
                && !function.r#async
                && !function.generator
                && function.params.rest.is_none()
                && function.params.items.len() <= 3
                && function.type_parameters.is_none()
                && self
                    .scoping
                    .get_resolved_references(symbol)
                    .all(|reference| !reference.is_write())
            {
                let identity = crate::hir::FunctionId(id.span.start);
                self.functions
                    .insert(symbol, (function.params.items.len(), identity));
                if let [parameter] = function.params.items.as_slice()
                    && function.this_param.is_none()
                    && self.scoping.symbol_redeclarations(symbol).len() <= 1
                    && matches!(&parameter.pattern, BindingPattern::BindingIdentifier(_))
                    && parameter.initializer.is_none()
                    && !parameter.optional
                    && self
                        .checked
                        .project_calls
                        .function_signatures
                        .get(&crate::check::SourceOffset(id.span.start))
                        .is_some_and(|signature| {
                            let [parameter] = signature.parameters.as_slice() else {
                                return false;
                            };
                            parameter.ty == ValueType::plain(typeudon_hir::ScalarKind::Number)
                                && !parameter.never
                        })
                {
                    // The stub supplies three arguments, but the ordinary call below supplies
                    // only the one declared parameter. Do not rewrite a function that can
                    // observe the omitted arguments or its implicit receiver.
                    let mut reads = super::sort_scopes::Reads::new(self.scoping);
                    reads.visit_function(function, ScopeFlags::Function);
                    if reads.ok {
                        self.named_list_for_each.insert(symbol);
                    }
                }
            }
        }
    }

    fn computed_name(&self, key: &Expression<'a>) -> Option<String> {
        self.checked
            .literal_keys
            .computed_members
            .get(&Site::of_oxc_expr(key))
            .cloned()
    }

    fn array_callback(&self, member: &StaticMemberExpression<'a>) -> Option<ArrayCallback> {
        if let Some(fact) = self
            .checked
            .host_calls
            .array_callback_calls
            .get(&Site::of_oxc(member))
            && matches!(
                fact.array.payload,
                Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_))
            )
        {
            return Some(*fact);
        }
        // A Map or Set `forEach` is lowered by inlining its arrow callback too; its arguments are
        // the same three the array `forEach` passes, and its element kind is not an array.
        if self
            .checked
            .host_calls
            .map_for_each_calls
            .contains_key(&Site::of_oxc(member))
        {
            return Some(ArrayCallback {
                method: ArrayCallbackMethod::ForEach,
                array: ValueType::UNKNOWN,
                element: ValueType::UNKNOWN,
                result: None,
                require_dense: false,
                excludes_undefined: false,
                result_excludes_undefined: false,
                result_admits_undefined: false,
            });
        }
        None
    }

    fn rewrite_member(&mut self, expression: &mut Expression<'a>) -> bool {
        let Expression::ComputedMemberExpression(member) = expression else {
            return false;
        };
        let key_span = member.expression.span();
        // A called key keeps its form for the function values held under it; a method of the
        // library is lowered by its name, however it is written.
        if self.callees.contains(&member.span)
            && !self
                .checked
                .host_calls
                .array_callback_calls
                .contains_key(&Site::of_name_span(key_span.start, key_span.end))
        {
            return false;
        }
        let Some(name) = self.computed_name(&member.expression) else {
            return false;
        };
        let name = self.allocator.alloc_str(&name);
        let property = IdentifierName::new(key_span, Ident::from(name), &self.builder);
        let placeholder = Expression::new_null_literal(SPAN, &self.builder);
        let Expression::ComputedMemberExpression(member) =
            std::mem::replace(expression, placeholder)
        else {
            unreachable!()
        };
        let member = member.unbox();
        *expression = Expression::new_static_member_expression(
            member.span,
            member.object,
            property,
            member.optional,
            &self.builder,
        );
        self.rewritten = true;
        true
    }

    fn object_values(&mut self, call: &CallExpression<'a>) -> Option<Expression<'a>> {
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return None;
        };
        let [Argument::Identifier(argument)] = call.arguments.as_slice() else {
            return None;
        };
        let key = Site::of_oxc_call(call);
        let kind = *self.checked.literal_keys.object_values_calls.get(&key)?;
        if call.optional || callee.optional || call.type_arguments.is_some() {
            return None;
        }
        let symbol = self
            .scoping
            .get_reference(argument.reference_id.get()?)
            .symbol_id()?;
        let object = self.objects.get(&symbol)?;
        if object.depth != self.function_depth || object.keys.is_empty() {
            return None;
        }
        let keys = object.keys.clone();
        let literal = object.literal;
        let shape = *self
            .checked
            .object_facts
            .record_literals
            .get(&Site::of_oxc_span(literal))?;
        let field_targets: Vec<_> = keys
            .iter()
            .map(|(name, span)| {
                let field = self
                    .checked
                    .object_facts
                    .record_shapes
                    .get(&shape)?
                    .field_named(name)?;
                Some((*name, *span, field.identity))
            })
            .collect::<Option<Vec<_>>>()?;
        let mut items = oxc_allocator::Vec::new_in(&self.builder);
        for (name, key_span, identity) in field_targets {
            self.checked.object_facts.object_field_references.insert(
                InstancePosition::from_oxc(key_span.start),
                ObjectFieldTarget {
                    shape,
                    field: identity,
                },
            );
            let receiver = Expression::new_identifier(
                argument.span,
                Ident::from(argument.name.as_str()),
                &self.builder,
            );
            let name = self.allocator.alloc_str(name);
            let property = IdentifierName::new(key_span, Ident::from(name), &self.builder);
            let member = Expression::new_static_member_expression(
                call.span,
                receiver,
                property,
                false,
                &self.builder,
            );
            items.push(ArrayExpressionElement::from(member));
        }
        let kind = kind?;
        self.checked
            .arrays
            .array_types
            .insert(Site::of_oxc_span(call.span), kind);
        Some(Expression::new_array_expression(
            call.span,
            items,
            &self.builder,
        ))
    }
}

impl<'a> VisitMut<'a> for LiteralKeys<'a, '_, '_> {
    fn enter_scope(&mut self, flags: ScopeFlags, _scope_id: &Cell<Option<oxc_semantic::ScopeId>>) {
        let function = flags.contains(ScopeFlags::Function);
        self.scopes.push(function);
        self.function_depth += usize::from(function);
    }

    fn leave_scope(&mut self) {
        if self.scopes.pop() == Some(true) {
            self.function_depth -= 1;
        }
    }

    fn visit_switch_statement(&mut self, statement: &mut SwitchStatement<'a>) {
        self.visit_expression(&mut statement.discriminant);
        self.switch_depth += 1;
        for case in &mut statement.cases {
            self.visit_switch_case(case);
        }
        self.switch_depth -= 1;
    }

    fn visit_variable_declarator(&mut self, declarator: &mut VariableDeclarator<'a>) {
        walk_mut::walk_variable_declarator(self, declarator);
        if let (
            BindingPattern::BindingIdentifier(binding),
            None,
            Some(Expression::ObjectExpression(object)),
        ) = (
            &declarator.id,
            &declarator.type_annotation,
            &declarator.init,
        ) && let Some(symbol) = binding.symbol_id.get()
            && self.switch_depth == 0
            && self.scoping.symbol_flags(symbol).is_const_variable()
            && let Some(keys) = self.plain_keys(object)
        {
            self.objects.insert(
                symbol,
                PlainObject {
                    keys,
                    literal: object.span,
                    depth: self.function_depth,
                },
            );
        }
        if let (
            BindingPattern::BindingIdentifier(binding),
            None,
            Some(Expression::Identifier(original)),
        ) = (
            &declarator.id,
            &declarator.type_annotation,
            &declarator.init,
        ) && let Some(symbol) = binding.symbol_id.get()
            && self.switch_depth == 0
            && self.scoping.symbol_flags(symbol).is_const_variable()
            && let Some(source) = original
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            && let Some(plain) = self.objects.get(&source)
            && plain.depth == self.function_depth
        {
            let keys = plain.keys.clone();
            let literal = plain.literal;
            self.objects.insert(
                symbol,
                PlainObject {
                    keys,
                    literal,
                    depth: self.function_depth,
                },
            );
        }
    }

    fn visit_call_expression(&mut self, call: &mut CallExpression<'a>) {
        if let Expression::ComputedMemberExpression(callee) = call.callee.without_parentheses()
            && !matches!(&callee.object, Expression::StaticMemberExpression(object)
                if matches!(object.object, Expression::ThisExpression(_)))
        {
            self.callees.insert(callee.span);
        }
        walk_mut::walk_call_expression(self, call);
    }

    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        if let Expression::CallExpression(call) = &mut *expression {
            if self.rewrite_callbacks(call) {
                return;
            }
            if let Some(array) = self.object_values(call) {
                *expression = array;
                self.rewritten = true;
                return;
            }
        }
        self.rewrite_member(expression);
    }

    fn visit_chain_element(&mut self, element: &mut ChainElement<'a>) {
        walk_mut::walk_chain_element(self, element);
        let ChainElement::ComputedMemberExpression(member) = element else {
            return;
        };
        let key_span = member.expression.span();
        let Some(name) = self.computed_name(&member.expression) else {
            return;
        };
        let name = self.allocator.alloc_str(&name);
        let property = IdentifierName::new(key_span, Ident::from(name), &self.builder);
        let placeholder = ChainElement::new_static_member_expression(
            SPAN,
            Expression::new_null_literal(SPAN, &self.builder),
            IdentifierName::new(SPAN, Ident::from("_"), &self.builder),
            false,
            &self.builder,
        );
        let ChainElement::ComputedMemberExpression(member) =
            std::mem::replace(element, placeholder)
        else {
            unreachable!()
        };
        let member = member.unbox();
        *element = ChainElement::new_static_member_expression(
            member.span,
            member.object,
            property,
            member.optional,
            &self.builder,
        );
        self.rewritten = true;
    }

    fn visit_assignment_target(&mut self, target: &mut AssignmentTarget<'a>) {
        walk_mut::walk_assignment_target(self, target);
        let AssignmentTarget::ComputedMemberExpression(member) = target else {
            return;
        };
        let key_span = member.expression.span();
        let Some(name) = self.computed_name(&member.expression) else {
            return;
        };
        let name = self.allocator.alloc_str(&name);
        let property = IdentifierName::new(key_span, Ident::from(name), &self.builder);
        let placeholder = AssignmentTarget::new_static_member_expression(
            SPAN,
            Expression::new_null_literal(SPAN, &self.builder),
            IdentifierName::new(SPAN, Ident::from("_"), &self.builder),
            false,
            &self.builder,
        );
        let AssignmentTarget::ComputedMemberExpression(member) =
            std::mem::replace(target, placeholder)
        else {
            unreachable!()
        };
        let member = member.unbox();
        *target = AssignmentTarget::new_static_member_expression(
            member.span,
            member.object,
            property,
            member.optional,
            &self.builder,
        );
        self.rewritten = true;
    }

    fn visit_simple_assignment_target(&mut self, target: &mut SimpleAssignmentTarget<'a>) {
        walk_mut::walk_simple_assignment_target(self, target);
        let SimpleAssignmentTarget::ComputedMemberExpression(member) = target else {
            return;
        };
        let key_span = member.expression.span();
        let Some(name) = self.computed_name(&member.expression) else {
            return;
        };
        let name = self.allocator.alloc_str(&name);
        let property = IdentifierName::new(key_span, Ident::from(name), &self.builder);
        let placeholder = SimpleAssignmentTarget::new_static_member_expression(
            SPAN,
            Expression::new_null_literal(SPAN, &self.builder),
            IdentifierName::new(SPAN, Ident::from("_"), &self.builder),
            false,
            &self.builder,
        );
        let SimpleAssignmentTarget::ComputedMemberExpression(member) =
            std::mem::replace(target, placeholder)
        else {
            unreachable!()
        };
        let member = member.unbox();
        *target = SimpleAssignmentTarget::new_static_member_expression(
            member.span,
            member.object,
            property,
            member.optional,
            &self.builder,
        );
        self.rewritten = true;
    }
}

impl<'a> LiteralKeys<'a, '_, '_> {
    fn rewrite_callbacks(&mut self, call: &mut CallExpression<'a>) -> bool {
        if self.name_callback(call) {
            self.rewritten = true;
            return true;
        }
        if self.function_callback(call) {
            self.rewritten = true;
            return true;
        }
        if self.const_callback(call) {
            self.rewritten = true;
            return true;
        }
        if self.held_callback(call) {
            self.rewritten = true;
            return true;
        }
        false
    }

    /// `xs.map(f)` as `xs.map((a) => f(a))` for the array methods whose callback the lowering
    /// takes written in place, when `f` is a conversion, a pure Math function or a fixed project
    /// function.
    fn name_callback(&mut self, call: &mut CallExpression<'a>) -> bool {
        if self.array_from_callback(call) {
            return true;
        }
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return false;
        };
        let list = self
            .checked
            .host_calls
            .array_callback_calls
            .get(&Site::of_oxc(callee))
            .copied()
            .filter(|fact| {
                fact.method == ArrayCallbackMethod::ForEach
                    && matches!(fact.array.payload, Some(PayloadKind::List(_)))
                    && fact.element == ValueType::plain(typeudon_hir::ScalarKind::Number)
            });
        let Some(fact) = list.or_else(|| self.array_callback(callee)) else {
            return false;
        };
        if !is_named_callback_method(fact.method) || callee.optional || call.optional {
            return false;
        }
        let [Argument::Identifier(_) | Argument::StaticMemberExpression(_)] =
            call.arguments.as_slice()
        else {
            return false;
        };
        let Some(argument) = call.arguments[0].as_expression() else {
            return false;
        };
        if list.is_some() {
            let Expression::Identifier(identifier) = argument else {
                return false;
            };
            let symbol = identifier
                .reference_id
                .get()
                .and_then(|reference| self.scoping.get_reference(reference).symbol_id());
            if !symbol.is_some_and(|symbol| self.named_list_for_each.contains(&symbol))
                || call.type_arguments.is_some()
            {
                return false;
            }
        }
        let Some((callee_expression, arity)) = self.named_callee(argument) else {
            return false;
        };
        let parameters: Vec<String> = (0..arity)
            .map(|position| self.fresh_name(&format!("__callback{position}")))
            .collect();
        let narrowed = self
            .checked
            .literal_keys
            .named_callback_facts
            .contains(&Site::of_oxc_expr(argument));
        let Some(arrow) = self.wrapper_arrow(
            parameters,
            arity,
            callee_expression,
            (argument.span(), argument.span()),
            fact,
            narrowed,
        ) else {
            return false;
        };
        call.arguments[0] = Argument::from(arrow);
        true
    }

    /// `Array.from({ length }, f)` as `Array.from({ length }, (a, b) => f(a, b))`, which the
    /// lowering of the length form takes: it passes the absent element and the index.
    fn array_from_callback(&mut self, call: &mut CallExpression<'a>) -> bool {
        if call.optional
            || !self
                .checked
                .host_calls
                .array_from_calls
                .contains(&Site::of_oxc_call(call))
        {
            return false;
        }
        let [
            Argument::ObjectExpression(_),
            argument @ (Argument::Identifier(_) | Argument::StaticMemberExpression(_)),
        ] = call.arguments.as_slice()
        else {
            return false;
        };
        let Some(argument) = argument.as_expression() else {
            return false;
        };
        let Some((callee, arity)) = self.named_callee(argument) else {
            return false;
        };
        if arity > 2 {
            return false;
        }
        let parameters: Vec<String> = (0..arity)
            .map(|position| self.fresh_name(&format!("__callback{position}")))
            .collect();
        let number = ValueType::plain(typeudon_hir::ScalarKind::Number);
        let fact = ArrayCallback {
            method: ArrayCallbackMethod::Map,
            array: ValueType::UNKNOWN,
            element: ValueType::UNDEFINED,
            result: Some(number),
            require_dense: false,
            excludes_undefined: false,
            result_excludes_undefined: false,
            result_admits_undefined: false,
        };
        let span = argument.span();
        let Some(arrow) = self.wrapper_arrow(parameters, arity, callee, (span, span), fact, false)
        else {
            return false;
        };
        call.arguments[1] = Argument::from(arrow);
        true
    }

    /// `xs.map(g)` as `xs.map((a) => g(a))` for a `g` that holds a function value of a
    /// signature that takes what the method passes. The lowering evaluates `g` once, where the
    /// call's argument is evaluated (`FunctionTagFacts::held_callbacks`).
    fn held_callback(&mut self, call: &mut CallExpression<'a>) -> bool {
        let Expression::StaticMemberExpression(callee) = &call.callee else {
            return false;
        };
        let Some(fact) = self.array_callback(callee) else {
            return false;
        };
        if !matches!(
            fact.array.payload,
            Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_))
        ) || !(is_literal_callback_method(fact.method)
            || fact.method == ArrayCallbackMethod::FlatMap)
            || callee.optional
            || call.optional
        {
            return false;
        }
        let Some(argument @ (Argument::Identifier(_) | Argument::StaticMemberExpression(_))) =
            call.arguments.first()
        else {
            return false;
        };
        let Some(argument) = argument.as_expression() else {
            return false;
        };
        let span = argument.span();
        let value = crate::check::SourceSpan {
            start: span.start,
            end: span.end,
        };
        let tags = &self.checked.function_tags;
        let Some(&(index, view)) = tags.callback_values.get(&value) else {
            return false;
        };
        let signature = if view {
            &tags.closures[index].signature
        } else {
            &tags.signatures[index].signature
        };
        // What the method passes, in order. Why the types must be the same: the call written
        // here is one the checker did not see, so nothing converts an argument.
        let number = ValueType::plain(typeudon_hir::ScalarKind::Number);
        let reduce = matches!(
            fact.method,
            ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight
        );
        let mut passed = vec![
            Some(fact.element_argument()),
            Some(number),
            Some(fact.array),
        ];
        if reduce {
            passed.insert(0, fact.result);
        }
        let taken = signature.parameters.len();
        // Why not a signature that also holds a value of more parameters: the method would pass
        // it the index and the array, which this call leaves out.
        if view
            && tags.closure_supers.iter().any(|&(narrow, wide)| {
                wide == index && tags.closures[narrow].signature.parameters.len() > taken
            })
        {
            return false;
        }
        if taken > passed.len()
            || signature
                .parameters
                .iter()
                .zip(&passed)
                .any(|(parameter, passed)| Some(parameter.ty) != *passed)
        {
            return false;
        }
        let narrowed = self
            .checked
            .literal_keys
            .named_callback_facts
            .contains(&Site::of_oxc_expr(argument));
        // A dense receiver can discharge the loop's presence check even when
        // the selected predicate has no matching body. It cannot prove that
        // predicate for a signature that includes stored undefined.
        if fact.require_dense && narrowed {
            return false;
        }
        let parameters: Vec<String> = (0..taken.max(1 + usize::from(reduce)))
            .map(|position| self.fresh_name(&format!("__callback{position}")))
            .collect();
        let held = argument.clone_in(self.allocator);
        let at = self.synth_span();
        let tags = &mut self.checked.function_tags;
        let key = crate::check::SourceSpan {
            start: at.start,
            end: at.end,
        };
        if view {
            tags.closure_calls.insert(
                typeudon_frontend_registration::site::InstanceSpan::authored(at.start, at.end),
                index,
            );
        } else {
            tags.calls.insert(key, index);
        }
        tags.held_callbacks.insert(value);
        // The value is no longer passed to the method, so nothing converts it to the type of
        // the method's parameter.
        self.checked.view_facts.view_coercions.remove(&value);
        let Some(arrow) = self.wrapper_arrow(parameters, taken, held, (span, at), fact, narrowed)
        else {
            return false;
        };
        call.arguments[0] = Argument::from(arrow);
        true
    }

    fn named_callee(&mut self, argument: &Expression<'a>) -> Option<(Expression<'a>, usize)> {
        match argument {
            Expression::Identifier(identifier) => {
                if let Some(conversion) = self
                    .checked
                    .literal_keys
                    .global_conversions
                    .get(&Site::of_oxc_ident(identifier))
                    .copied()
                {
                    let name = match conversion {
                        CallbackConversion::Number => "Number",
                        CallbackConversion::String => "String",
                        CallbackConversion::Boolean => "Boolean",
                    };
                    return Some((
                        Expression::new_identifier(argument.span(), self.atom(name), &self.builder),
                        1,
                    ));
                }
                let symbol = identifier
                    .reference_id
                    .get()
                    .and_then(|reference| self.scoping.get_reference(reference).symbol_id())?;
                let &(arity, identity) = self.functions.get(&symbol)?;
                // Remember the function call at the wrapper's call site: the checker saw only
                // the name as an argument, not this call.
                let name = identifier.name;
                let callee = Expression::new_identifier(argument.span(), name, &self.builder);
                let call_span = argument.span();
                self.checked.project_calls.function_calls.insert(
                    Site::of_oxc_call_span(call_span),
                    crate::check::ProjectFunctionCall::Ordinary(identity),
                );
                Some((callee, arity))
            }
            Expression::StaticMemberExpression(member) => {
                let intrinsic = *self
                    .checked
                    .literal_keys
                    .unary_math_callbacks
                    .get(&Site::of_oxc(member))?;
                self.checked
                    .host_calls
                    .math_calls
                    .insert(Site::of_oxc(member), intrinsic);
                Some((argument.clone_in(self.allocator), 1))
            }
            _ => None,
        }
    }

    fn wrapper_arrow(
        &mut self,
        parameters: Vec<String>,
        taken: usize,
        mut callee: Expression<'a>,
        (arrow_span, call_span): (Span, Span),
        fact: ArrayCallback,
        narrowed: bool,
    ) -> Option<Expression<'a>> {
        let mut items = oxc_allocator::Vec::new_in(&self.builder);
        let mut arguments = oxc_allocator::Vec::new_in(&self.builder);
        // `reduce` passes the accumulator first.
        let element_position = usize::from(matches!(
            fact.method,
            ArrayCallbackMethod::Reduce | ArrayCallbackMethod::ReduceRight
        ));
        for (position, name) in parameters.iter().enumerate() {
            let span = self.synth_span();
            let pattern =
                BindingPattern::new_binding_identifier(span, self.atom(name), &self.builder);
            if position == 0 && narrowed {
                // The wrapper arrow this pass writes stands where the checker saw the callback
                // name, so the parameter facts the checker records for the wrapper are added
                // here.
                let at = typeudon_frontend_registration::site::InstanceSpan::from_oxc(span)?;
                self.checked.narrowed_parameters.insert(at);
            }
            items.push(FormalParameter::new_plain(span, pattern, &self.builder));
            // The element the method passes is read here, where the checker saw no read.
            if position == element_position
                && !fact.element.nullable()
                && matches!(
                    fact.element.payload,
                    Some(PayloadKind::Native(typeudon_hir::NativeKind::External(owner))) if owner.0.unity_object
                )
            {
                self.checked.unity_reads.insert(
                    typeudon_frontend_registration::site::InstanceSpan::from_oxc(span)
                        .expect("synthetic parameter belongs to one instance"),
                );
            }
            if position < taken {
                arguments.push(Argument::from(Expression::new_identifier(
                    span,
                    self.atom(name),
                    &self.builder,
                )));
            }
        }
        if let Expression::Identifier(identifier) = &callee
            && let Some(conversion) = self
                .checked
                .literal_keys
                .global_conversions
                .get(&Site::of_oxc_ident(identifier))
                .copied()
        {
            let site = Site::synthetic(call_span.start, call_span.end);
            match conversion {
                CallbackConversion::Number => {
                    self.checked.host_calls.number_calls.insert(site);
                    if matches!(
                        fact.element.payload,
                        Some(PayloadKind::Scalar(typeudon_hir::ScalarKind::String))
                    ) || matches!(fact.element.payload, Some(PayloadKind::Mixed(_)))
                    {
                        self.checked.host_calls.number_of_string_calls.insert(site);
                    }
                }
                CallbackConversion::String => {
                    self.checked.host_calls.string_calls.insert(site);
                }
                CallbackConversion::Boolean => {
                    self.checked.host_calls.boolean_calls.insert(site);
                }
            }
        }
        let call = Expression::new_call_expression(
            call_span,
            std::mem::replace(
                &mut callee,
                Expression::new_null_literal(SPAN, &self.builder),
            ),
            None,
            arguments,
            false,
            &self.builder,
        );
        let params = FormalParameters::boxed(
            arrow_span,
            FormalParameterKind::ArrowFormalParameters,
            items,
            None,
            &self.builder,
        );
        Some(Expression::new_arrow_function_expression(
            arrow_span,
            false,
            None,
            params,
            None,
            ArrowFunctionBody::from(call),
            &self.builder,
        ))
    }

    fn fresh_name(&self, base: &str) -> String {
        let mut name = base.to_owned();
        while self.scoping.symbol_names().any(|known| known == name)
            || self
                .scoping
                .root_unresolved_references()
                .keys()
                .any(|known| known.as_str() == name)
        {
            name.push('_');
        }
        name
    }
}

/// Whether a library array callback method is lowered by inlining its callback.
pub(super) fn is_literal_callback_method(method: ArrayCallbackMethod) -> bool {
    matches!(
        method,
        ArrayCallbackMethod::Map
            | ArrayCallbackMethod::Filter
            | ArrayCallbackMethod::Some
            | ArrayCallbackMethod::Every
            | ArrayCallbackMethod::Find
            | ArrayCallbackMethod::FindIndex
            | ArrayCallbackMethod::ForEach
            | ArrayCallbackMethod::Reduce
            | ArrayCallbackMethod::ReduceRight
    )
}

/// The methods whose named callback is wrapped by a call of the function.
fn is_named_callback_method(method: ArrayCallbackMethod) -> bool {
    matches!(
        method,
        ArrayCallbackMethod::Map
            | ArrayCallbackMethod::Filter
            | ArrayCallbackMethod::Some
            | ArrayCallbackMethod::Every
            | ArrayCallbackMethod::Find
            | ArrayCallbackMethod::FindIndex
            | ArrayCallbackMethod::ForEach
    )
}
