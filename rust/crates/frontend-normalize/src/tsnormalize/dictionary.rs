use super::*;
use crate::hir::{NativeKind, NativeMember};

impl ClassNormalization<'_, '_> {
    fn dictionary_call<'a>(
        &mut self,
        receiver: &BoundIdentifier<'a>,
        member: NativeMember,
        arguments: Vec<'a, Argument<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> Expression<'a> {
        let name = match member {
            NativeMember::DictionaryGetKeys => "GetKeys",
            NativeMember::DictionaryGetItem => "get_Item",
            _ => unreachable!(),
        };
        let object = receiver.create_read_expression(ctx);
        let Expression::Identifier(reference) = &object else {
            unreachable!()
        };
        self.bindings
            .native_calls
            .insert(reference.reference_id.get().unwrap(), member);
        let callee = Expression::new_static_member_expression(
            SPAN,
            object,
            IdentifierName::new(SPAN, name, ctx),
            false,
            ctx,
        );
        Expression::new_call_expression(SPAN, callee, None, arguments, false, ctx)
    }
    pub(super) fn dictionary_iteration<'a>(
        &mut self,
        statement: &mut Statement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let Statement::ForOfStatement(iteration) = statement else {
            return;
        };
        let site = typeudon_frontend_registration::site::Site::of_oxc_for_of(iteration);
        if !self
            .checked
            .host_calls
            .dictionary_iterations
            .contains(&site)
            || iteration.r#await
            || !super::operand_order::preserves_dictionaries(&iteration.body, self.checked)
        {
            return;
        }
        let ForStatementLeft::VariableDeclaration(declaration) = &iteration.left else {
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
        let declarator = &declaration.declarations[0];
        let BindingPattern::ArrayPattern(pattern) = &declarator.id else {
            return;
        };
        if declarator.init.is_some()
            || pattern.rest.is_some()
            || pattern.elements.len() != 2
            || !pattern
                .elements
                .iter()
                .all(|element| matches!(element, Some(BindingPattern::BindingIdentifier(_))))
        {
            return;
        }
        let wrapper_scope = ctx.insert_scope_below_statement(statement, ScopeFlags::empty());
        let Statement::ForOfStatement(mut iteration) =
            std::mem::replace(statement, Statement::new_empty_statement(SPAN, ctx))
        else {
            unreachable!()
        };
        let loop_scope = iteration.scope_id.get().unwrap();
        let body_scope = ctx.insert_scope_below_statement_from_scope_id(
            &iteration.body,
            loop_scope,
            ScopeFlags::empty(),
        );
        let flags = SymbolFlags::BlockScopedVariable | SymbolFlags::ConstVariable;
        let dictionary = ctx.generate_uid("dictionary", wrapper_scope, flags);
        let key = ctx.generate_uid("key", loop_scope, flags);
        self.bindings.locals.insert(
            dictionary.symbol_id,
            SyntheticBinding::Native(NativeKind::Dictionary),
        );
        self.bindings
            .locals
            .insert(key.symbol_id, SyntheticBinding::Native(NativeKind::Token));
        let keys = self.dictionary_call(
            &dictionary,
            NativeMember::DictionaryGetKeys,
            Vec::new_in(ctx),
            ctx,
        );
        let original_rhs = std::mem::replace(&mut iteration.right, keys);
        let capture = Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            Vec::from_array_in(
                [VariableDeclarator::new(
                    SPAN,
                    dictionary.create_binding_pattern(ctx),
                    None,
                    Some(original_rhs),
                    false,
                    ctx,
                )],
                ctx,
            ),
            false,
            ctx,
        );
        let ForStatementLeft::VariableDeclaration(declaration) = &mut iteration.left else {
            unreachable!()
        };
        let kind = declaration.kind;
        declaration.kind = VariableDeclarationKind::Const;
        let pattern = std::mem::replace(
            &mut declaration.declarations[0].id,
            key.create_binding_pattern(ctx),
        );
        let BindingPattern::ArrayPattern(pattern) = pattern else {
            unreachable!()
        };
        let mut declarations = Vec::new_in(ctx);
        for (index, element) in pattern.unbox().elements.into_iter().enumerate() {
            let binding = element.unwrap();
            let BindingPattern::BindingIdentifier(id) = &binding else {
                unreachable!()
            };
            ctx.scoping_mut().move_binding_by_symbol_id(
                loop_scope,
                body_scope,
                id.symbol_id.get().unwrap(),
            );
            let value = if index == 0 {
                key.create_read_expression(ctx)
            } else {
                let argument = key.create_read_expression(ctx).into();
                self.dictionary_call(
                    &dictionary,
                    NativeMember::DictionaryGetItem,
                    Vec::from_array_in([argument], ctx),
                    ctx,
                )
            };
            declarations.push(VariableDeclarator::new(
                SPAN,
                binding,
                None,
                Some(value),
                false,
                ctx,
            ));
        }
        let bindings = Statement::new_variable_declaration(SPAN, kind, declarations, false, ctx);
        let body = std::mem::replace(
            &mut iteration.body,
            Statement::new_empty_statement(SPAN, ctx),
        );
        iteration.body =
            Statement::new_block_statement(SPAN, Vec::from_array_in([bindings, body], ctx), ctx);
        let Statement::BlockStatement(body) = &iteration.body else {
            unreachable!()
        };
        body.scope_id.set(Some(body_scope));
        *statement = Statement::new_block_statement(
            SPAN,
            Vec::from_array_in([capture, Statement::ForOfStatement(iteration)], ctx),
            ctx,
        );
        let Statement::BlockStatement(wrapper) = statement else {
            unreachable!()
        };
        wrapper.scope_id.set(Some(wrapper_scope));
    }
}
