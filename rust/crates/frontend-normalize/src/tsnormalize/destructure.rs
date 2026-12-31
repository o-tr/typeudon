use super::*;
use crate::check::SourceOffset;
use oxc_syntax::number::NumberBase;
use oxc_syntax::operator::{BinaryOperator, UnaryOperator};
use typeudon_frontend_registration::site::InstancePosition;

impl ClassNormalization<'_, '_> {
    pub(super) fn destructure<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.destructure_in_scope(declaration, ctx.current_scope_id(), ctx);
    }
    pub(super) fn destructure_in_scope<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        scope: ScopeId,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if !matches!(
            declaration.kind,
            VariableDeclarationKind::Const | VariableDeclarationKind::Let
        ) {
            return;
        }
        let flags = SymbolFlags::BlockScopedVariable
            | if declaration.kind == VariableDeclarationKind::Const {
                SymbolFlags::ConstVariable
            } else {
                SymbolFlags::empty()
            };
        let original = std::mem::replace(&mut declaration.declarations, Vec::new_in(ctx));
        for declarator in original {
            let supported = declarator.init.is_some() && self.supports_pattern(&declarator.id);
            if !supported {
                declaration.declarations.push(declarator);
                continue;
            }
            let Some(init) = declarator.init else {
                unreachable!()
            };
            self.bind_pattern(declaration, declarator.id, init, scope, flags, ctx);
        }
    }
    pub(super) fn supports_pattern(&self, binding: &BindingPattern<'_>) -> bool {
        if let BindingPattern::ArrayPattern(pattern) = binding {
            return pattern
                .rest
                .as_ref()
                .is_none_or(|rest| matches!(rest.argument, BindingPattern::BindingIdentifier(_)))
                && pattern
                    .elements
                    .iter()
                    .flatten()
                    .all(|element| self.supports_element(element))
                && self.checked.locals.array_pattern_roots.contains_key(
                    &typeudon_frontend_registration::site::Site::of_oxc_array_pattern(pattern),
                );
        }
        let BindingPattern::ObjectPattern(pattern) = binding else {
            return false;
        };
        if self.checked.view_facts.view_roots.contains_key(
            &typeudon_frontend_registration::site::Site::of_oxc_object_pattern(pattern),
        ) {
            return pattern.rest.is_none()
                && !pattern.properties.is_empty()
                && pattern.properties.iter().all(|p| {
                    !p.computed
                        && matches!(&p.key, PropertyKey::StaticIdentifier(key)
                            if self.checked.view_facts.view_binding_fields.contains_key(&Site::of_oxc_name(key))
                                || self.checked.view_facts.variant_tag_values.contains_key(&typeudon_frontend_registration::site::Site::of_name_span(key.span.start, key.span.end))
                                || self.checked.view_facts.variant_reads.contains_key(&SourceOffset(key.span.start)))
                        && matches!(p.value, BindingPattern::BindingIdentifier(_))
                });
        }
        if pattern.rest.is_none()
            && !pattern.properties.is_empty()
            && pattern.properties.iter().all(|p| {
                !p.computed
                    && matches!(&p.key, PropertyKey::StaticIdentifier(key)
                    if self.checked.locals.this_destructuring_fields.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_name(key))
                        || (self.checked.locals.destructuring_shapes.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_object_pattern(pattern))
                            && self.checked.object_facts.object_field_references.contains_key(&InstancePosition::from_oxc(key.span.start))))
                    && matches!(p.value, BindingPattern::BindingIdentifier(_))
            })
        {
            return true;
        }
        pattern.rest.as_ref().is_none_or(|rest| {
            matches!(&rest.argument, BindingPattern::BindingIdentifier(id)
                if self.checked.locals.object_rests.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_binding(id)))
        }) && !(pattern.properties.is_empty() && pattern.rest.is_none())
            && self
                .checked
                .locals.destructuring_shapes
                .contains_key(&typeudon_frontend_registration::site::Site::of_oxc_object_pattern(pattern))
            && pattern.properties.iter().all(|p| {
                !p.computed
                    && matches!(&p.key, PropertyKey::StaticIdentifier(key)
                    if self.checked.locals.destructuring_fields.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_name(key)))
                    && self.supports_element(&p.value)
            })
    }
    /// One position or key of a pattern: a name, a pattern that the checker registered (it reads
    /// the record or array the position holds), or either of them with a default.
    fn supports_element(&self, element: &BindingPattern<'_>) -> bool {
        match element {
            BindingPattern::BindingIdentifier(_) => true,
            BindingPattern::AssignmentPattern(default) => {
                !matches!(default.left, BindingPattern::AssignmentPattern(_))
                    && self.supports_element(&default.left)
            }
            nested => self.supports_pattern(nested),
        }
    }
    /// The binding that holds the value an object pattern reads.
    fn object_root(
        &self,
        origin: typeudon_frontend_registration::site::Site<
            typeudon_frontend_registration::site::ObjectPattern,
        >,
    ) -> SyntheticBinding {
        match self.checked.view_facts.view_roots.get(&origin) {
            Some(&view) => SyntheticBinding::ViewDestructureRoot { view },
            None => SyntheticBinding::DestructureRoot { origin },
        }
    }
    pub(super) fn destructure_for_of<'a>(
        &mut self,
        statement: &mut ForOfStatement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let ForStatementLeft::VariableDeclaration(declaration) = &mut statement.left else {
            return;
        };
        if declaration.declarations.len() != 1
            || !matches!(
                declaration.kind,
                VariableDeclarationKind::Const | VariableDeclarationKind::Let
            )
        {
            return;
        }
        let kind = declaration.kind;
        let declarator = &mut declaration.declarations[0];
        if declarator.init.is_some() || !self.supports_pattern(&declarator.id) {
            return;
        }
        let loop_scope = statement.scope_id.get().expect("semantic for-of scope");
        let body_scope = ctx.insert_scope_below_statement_from_scope_id(
            &statement.body,
            loop_scope,
            ScopeFlags::empty(),
        );
        let item = ctx.generate_uid(
            "item",
            loop_scope,
            SymbolFlags::BlockScopedVariable
                | if kind == VariableDeclarationKind::Const {
                    SymbolFlags::ConstVariable
                } else {
                    SymbolFlags::empty()
                },
        );
        let pattern = std::mem::replace(&mut declarator.id, item.create_binding_pattern(ctx));
        // The source bindings now live in a per-iteration wrapper block. Keep
        // their symbols and references, moving only their scope ownership.
        let mut moved: std::vec::Vec<&BindingIdentifier<'_>> = std::vec::Vec::new();
        match &pattern {
            BindingPattern::ObjectPattern(object) => {
                let origin =
                    typeudon_frontend_registration::site::Site::of_oxc_object_pattern(object);
                self.bindings
                    .locals
                    .insert(item.symbol_id, self.object_root(origin));
                collect_names(&pattern, &mut moved);
            }
            BindingPattern::ArrayPattern(array) => {
                self.bindings.locals.insert(
                    item.symbol_id,
                    SyntheticBinding::ArrayDestructureRoot {
                        origin: typeudon_frontend_registration::site::Site::of_oxc_array_pattern(
                            array,
                        ),
                    },
                );
                collect_names(&pattern, &mut moved);
            }
            _ => unreachable!(),
        }
        for id in moved {
            ctx.scoping_mut().move_binding_by_symbol_id(
                loop_scope,
                body_scope,
                id.symbol_id.get().unwrap(),
            );
        }
        let mut binding_statement = Statement::new_variable_declaration(
            SPAN,
            kind,
            Vec::from_array_in(
                [VariableDeclarator::new(
                    SPAN,
                    pattern,
                    None,
                    Some(item.create_read_expression(ctx)),
                    false,
                    ctx,
                )],
                ctx,
            ),
            false,
            ctx,
        );
        let Statement::VariableDeclaration(bindings) = &mut binding_statement else {
            unreachable!()
        };
        self.destructure_in_scope(bindings, body_scope, ctx);
        let body = std::mem::replace(
            &mut statement.body,
            Statement::new_empty_statement(SPAN, ctx),
        );
        statement.body = Statement::new_block_statement(
            SPAN,
            Vec::from_array_in([binding_statement, body], ctx),
            ctx,
        );
        let Statement::BlockStatement(block) = &statement.body else {
            unreachable!()
        };
        block.scope_id.set(Some(body_scope));
    }
}

impl ClassNormalization<'_, '_> {
    /// Binds `pattern` from the value of `init`: a name takes it as it is, a pattern is bound once
    /// to a root of its own and each key or position is read from that root in source order. A
    /// pattern that an element holds is bound the same way from the value that element reads.
    fn bind_pattern<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        pattern: BindingPattern<'a>,
        init: Expression<'a>,
        scope: ScopeId,
        flags: SymbolFlags,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        match pattern {
            BindingPattern::ObjectPattern(pattern) => {
                self.object_pattern(declaration, pattern.unbox(), init, scope, flags, ctx);
            }
            BindingPattern::ArrayPattern(pattern) => {
                self.array_pattern(declaration, pattern.unbox(), init, scope, flags, ctx);
            }
            binding => declaration.declarations.push(VariableDeclarator::new(
                SPAN,
                binding,
                None,
                Some(init),
                false,
                ctx,
            )),
        }
    }

    /// The element of a pattern that has a default: the value is read once into `temp`, and the
    /// default stands in for `undefined` only, as it does in a property default. Returns what the
    /// element binds and the value it binds from.
    fn defaulted<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        default: AssignmentPattern<'a>,
        temp: SyntheticBinding,
        read: Expression<'a>,
        (scope, flags): (ScopeId, SymbolFlags),
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> (BindingPattern<'a>, Expression<'a>) {
        let name = match temp {
            SyntheticBinding::ArrayElementValue { .. } => "element",
            _ => "property",
        };
        let temp_binding = ctx.generate_uid(name, scope, flags);
        self.bindings.locals.insert(temp_binding.symbol_id, temp);
        declaration.declarations.push(VariableDeclarator::new(
            SPAN,
            temp_binding.create_binding_pattern(ctx),
            None,
            Some(read),
            false,
            ctx,
        ));
        let undefined = Expression::new_unary_expression(
            SPAN,
            UnaryOperator::Void,
            Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, ctx),
            ctx,
        );
        let test = Expression::new_binary_expression(
            SPAN,
            temp_binding.create_read_expression(ctx),
            BinaryOperator::StrictEquality,
            undefined,
            ctx,
        );
        (
            default.left,
            Expression::new_conditional_expression(
                SPAN,
                test,
                default.right,
                temp_binding.create_read_expression(ctx),
                ctx,
            ),
        )
    }

    /// `const [a, [b], c = 5] = tuple` reads the elements by position, as `tuple[0]` does.
    fn array_pattern<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        pattern: ArrayPattern<'a>,
        init: Expression<'a>,
        scope: ScopeId,
        flags: SymbolFlags,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let root = ctx.generate_uid("destructure", scope, flags);
        self.bindings.locals.insert(
            root.symbol_id,
            SyntheticBinding::ArrayDestructureRoot {
                origin: typeudon_frontend_registration::site::Site::of_oxc_array_pattern(&pattern),
            },
        );
        declaration.declarations.push(VariableDeclarator::new(
            SPAN,
            root.create_binding_pattern(ctx),
            None,
            Some(init),
            false,
            ctx,
        ));
        let positions = pattern.elements.len();
        let pattern_site =
            typeudon_frontend_registration::site::Site::of_oxc_array_pattern(&pattern);
        for (index, element) in pattern.elements.into_iter().enumerate() {
            // A position left out (`[a, , c]`) is read by no name; the others keep theirs.
            let Some(element) = element else {
                continue;
            };
            // Why the element's span only here: the lowering finds by it that this read rests on
            // a narrowing of literals, and nothing else is recorded at an array element.
            let at = oxc_span::GetSpan::span(&element);
            let relies = typeudon_frontend_registration::site::InstanceSpan::from_oxc(at)
                .is_some_and(|site| self.checked.literal_reads.contains(&site));
            let read = Expression::new_computed_member_expression(
                if relies { at } else { SPAN },
                root.create_read_expression(ctx),
                Expression::new_numeric_literal(SPAN, index as f64, None, NumberBase::Decimal, ctx),
                false,
                ctx,
            );
            let (binding, value) = match element {
                BindingPattern::AssignmentPattern(default) => self.defaulted(
                    declaration,
                    default.unbox(),
                    SyntheticBinding::ArrayElementValue {
                        index,
                        origin: pattern_site,
                    },
                    read,
                    (scope, flags),
                    ctx,
                ),
                element => (element, read),
            };
            self.bind_pattern(declaration, binding, value, scope, flags, ctx);
        }
        if let Some(rest) = pattern.rest {
            // `...rest` is the copy of the elements from this position on. The generated
            // root carries the checked array pattern that authorizes the copy.
            let rest = rest.unbox();
            let callee = Expression::new_static_member_expression(
                rest.span,
                root.create_read_expression(ctx),
                IdentifierName::new(rest.span, ctx.allocator().alloc_str("slice") as &str, ctx),
                false,
                ctx,
            );
            let skipped = Expression::new_numeric_literal(
                SPAN,
                positions as f64,
                None,
                NumberBase::Decimal,
                ctx,
            );
            let tail = Expression::new_call_expression(
                rest.span,
                callee,
                None,
                Vec::from_iter_in([Argument::from(skipped)], ctx),
                false,
                ctx,
            );
            declaration.declarations.push(VariableDeclarator::new(
                SPAN,
                rest.argument,
                None,
                Some(tail),
                false,
                ctx,
            ));
        }
    }
}

impl ClassNormalization<'_, '_> {
    /// `const { a, b: { c } } = init`: the record is bound once, each key is read from it, and a key
    /// whose value is a pattern of its own is bound the same way from the field it reads.
    fn object_pattern<'a>(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        pattern: ObjectPattern<'a>,
        init: Expression<'a>,
        scope: ScopeId,
        flags: SymbolFlags,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let Expression::ThisExpression(_) = init
            && pattern.rest.is_none()
            && pattern.properties.iter().all(|p| {
                matches!(&p.key, PropertyKey::StaticIdentifier(key)
                    if self.checked.locals.this_destructuring_fields.contains_key(&typeudon_frontend_registration::site::Site::of_oxc_name(key)))
            })
        {
            // A behaviour's `this` is no record: each key is read from it directly.
            for property in pattern.properties {
                let PropertyKey::StaticIdentifier(key) = property.key else {
                    unreachable!()
                };
                let read = Expression::new_static_member_expression(
                    property.span,
                    Expression::new_this_expression(SPAN, ctx),
                    IdentifierName::new(key.span, key.name, ctx),
                    false,
                    ctx,
                );
                declaration.declarations.push(VariableDeclarator::new(
                    property.span,
                    property.value,
                    None,
                    Some(read),
                    false,
                    ctx,
                ));
            }
            return;
        }
        let root = ctx.generate_uid("destructure", scope, flags);
        let origin = typeudon_frontend_registration::site::Site::of_oxc_object_pattern(&pattern);
        let root_binding = self.object_root(origin);
        self.bindings.locals.insert(root.symbol_id, root_binding);
        declaration.declarations.push(VariableDeclarator::new(
            SPAN,
            root.create_binding_pattern(ctx),
            None,
            Some(init),
            false,
            ctx,
        ));
        for property in pattern.properties {
            let PropertyKey::StaticIdentifier(key) = property.key else {
                unreachable!()
            };
            let receiver = root.create_read_reference(ctx);
            if matches!(root_binding, SyntheticBinding::ViewDestructureRoot { .. })
                && self
                    .checked
                    .view_facts
                    .view_binding_fields
                    .contains_key(&Site::of_oxc_name(&key))
            {
                self.bindings.view_binding_reads.insert(
                    receiver
                        .reference_id
                        .get()
                        .expect("the new bound read has a reference"),
                    Site::of_oxc_name(&key),
                );
            }
            let read = Expression::new_static_member_expression(
                property.span,
                Expression::Identifier(ctx.alloc(receiver)),
                IdentifierName::new(key.span, key.name, ctx),
                false,
                ctx,
            );
            let (binding, value) = match property.value {
                BindingPattern::AssignmentPattern(default) => self.defaulted(
                    declaration,
                    default.unbox(),
                    SyntheticBinding::DestructureValue {
                        property: typeudon_frontend_registration::site::Site::of_oxc_name(&key),
                    },
                    read,
                    (scope, flags),
                    ctx,
                ),
                binding => (binding, read),
            };
            if matches!(binding, BindingPattern::BindingIdentifier(_)) {
                declaration.declarations.push(VariableDeclarator::new(
                    property.span,
                    binding,
                    None,
                    Some(value),
                    false,
                    ctx,
                ));
            } else {
                self.bind_pattern(declaration, binding, value, scope, flags, ctx);
            }
        }
        if let Some(rest) = pattern.rest {
            // `...rest` is a record of its own: the fields the pattern did not name, copied. It is
            // written out as the object literal of reads, which is what the normalized program
            // must say; the lowering of the declaration builds the copy from the shapes
            // (`ObjectRest`, keyed by the name).
            let rest = rest.unbox();
            let copies = match &rest.argument {
                BindingPattern::BindingIdentifier(id) => self
                    .checked
                    .locals
                    .object_rests
                    .get(&typeudon_frontend_registration::site::Site::of_oxc_binding(
                        id,
                    ))
                    .map(|rest| rest.copies.clone()),
                _ => None,
            }
            .expect("a supported object rest is registered");
            let mut properties = Vec::new_in(ctx);
            for copy in copies {
                let name = ctx.allocator().alloc_str(&copy.name) as &str;
                let read = Expression::new_static_member_expression(
                    SPAN,
                    root.create_read_expression(ctx),
                    IdentifierName::new(SPAN, name, ctx),
                    false,
                    ctx,
                );
                properties.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::new_static_identifier(SPAN, name, ctx),
                    read,
                    false,
                    false,
                    false,
                    ctx,
                ));
            }
            declaration.declarations.push(VariableDeclarator::new(
                SPAN,
                rest.argument,
                None,
                Some(Expression::new_object_expression(SPAN, properties, ctx)),
                false,
                ctx,
            ));
        }
    }
}

/// The names a pattern binds, each at the position the declaration it moves with owns it. A
/// default is an expression of the enclosing scope and binds nothing.
fn collect_names<'p, 'a>(
    pattern: &'p BindingPattern<'a>,
    names: &mut std::vec::Vec<&'p BindingIdentifier<'a>>,
) {
    match pattern {
        BindingPattern::BindingIdentifier(id) => names.push(id),
        BindingPattern::AssignmentPattern(default) => collect_names(&default.left, names),
        BindingPattern::ObjectPattern(object) => {
            for property in &object.properties {
                collect_names(&property.value, names);
            }
            if let Some(rest) = &object.rest {
                collect_names(&rest.argument, names);
            }
        }
        BindingPattern::ArrayPattern(array) => {
            for element in array.elements.iter().flatten() {
                collect_names(element, names);
            }
            if let Some(rest) = &array.rest {
                collect_names(&rest.argument, names);
            }
        }
    }
}
