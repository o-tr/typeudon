use super::*;
use oxc_span::GetSpan;

/// Whether the expression holds a function or a class, or reads one of the names.
fn uses_loop_scope(expression: &Expression<'_>, names: &[String]) -> bool {
    use oxc_ast_visit::Visit;
    struct Scan<'n> {
        names: &'n [String],
        found: bool,
    }
    impl<'a> Visit<'a> for Scan<'_> {
        fn visit_identifier_reference(&mut self, reference: &IdentifierReference<'a>) {
            self.found |= self
                .names
                .iter()
                .any(|name| reference.name == name.as_str());
        }
        fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {
            self.found = true;
        }
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {
            self.found = true;
        }
        fn visit_class(&mut self, _: &Class<'a>) {
            self.found = true;
        }
    }
    let mut scan = Scan {
        names,
        found: false,
    };
    scan.visit_expression(expression);
    scan.found
}

impl<'a> ClassNormalization<'_, 'a> {
    pub(super) fn prepare_statement(
        &mut self,
        statement: &mut Statement<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        match statement {
            Statement::WhileStatement(looped) => {
                let WhileStatement { test, body, .. } = &mut **looped;
                self.loop_condition(Some(test), body, ctx);
                return;
            }
            Statement::DoWhileStatement(looped) => {
                let DoWhileStatement { test, body, .. } = &mut **looped;
                self.do_condition(test, body, prelude, ctx);
                return;
            }
            Statement::ForStatement(looped) => {
                let ForStatement {
                    init: head,
                    test,
                    body,
                    ..
                } = &mut **looped;
                // Why in front of the loop: the initializer runs once, before anything else of the
                // loop. Why the first declarator only: a later one runs after the earlier ones,
                // and moving those out of the loop head would change what a closure captures.
                // Why not an initializer that holds a function or names a binding of the head: it
                // runs in the scope of the loop's own bindings, which the statements in front of
                // the loop are outside of.
                let init = match head.as_mut() {
                    Some(ForStatementInit::VariableDeclaration(declaration))
                        if matches!(
                            declaration.kind,
                            VariableDeclarationKind::Const | VariableDeclarationKind::Let
                        ) =>
                    {
                        let names: std::vec::Vec<_> = declaration
                            .declarations
                            .iter()
                            .flat_map(|declarator| declarator.id.get_binding_identifiers())
                            .map(|binding| binding.name.to_string())
                            .collect();
                        declaration
                            .declarations
                            .first_mut()
                            .and_then(|declarator| declarator.init.as_mut())
                            .filter(|init| !uses_loop_scope(init, &names))
                    }
                    Some(init) if init.is_expression() => Some(init.to_expression_mut()),
                    _ => None,
                };
                if let Some(init) = init {
                    self.after_read = false;
                    self.first_evaluation(init, prelude, ctx);
                    self.evaluate_in_order(init, prelude, ctx);
                }
                if let Some(ForStatementInit::VariableDeclaration(declaration)) = head.as_mut() {
                    self.prepare_later_declarators(declaration, prelude, ctx);
                }
                self.loop_condition(test.as_mut(), body, ctx);
                return;
            }
            _ => {}
        }
        let first = match statement {
            Statement::VariableDeclaration(declaration)
                if matches!(
                    declaration.kind,
                    VariableDeclarationKind::Const | VariableDeclarationKind::Let
                ) =>
            {
                self.split_declarators(declaration, prelude, ctx);
                declaration
                    .declarations
                    .first_mut()
                    .and_then(|declarator| declarator.init.as_mut())
            }
            Statement::ExpressionStatement(statement) => Some(&mut statement.expression),
            Statement::ReturnStatement(statement) => statement.argument.as_mut(),
            Statement::ThrowStatement(statement) => Some(&mut statement.argument),
            Statement::IfStatement(statement) => Some(&mut statement.test),
            Statement::SwitchStatement(statement) => Some(&mut statement.discriminant),
            Statement::ForOfStatement(statement) if !statement.r#await => {
                Some(&mut statement.right)
            }
            // A label runs nothing, so the labeled statement starts where the label does. Why the
            // prelude is not placed between the label and its statement: `continue` names a label
            // only when the label is directly on the loop.
            Statement::LabeledStatement(labeled) => {
                return self.prepare_statement(&mut labeled.body, prelude, ctx);
            }
            _ => None,
        };
        if let Some(expression) = first {
            self.after_read = false;
            // Module operands must pass the complete declaration-only probe.
            if !matches!(ctx.parent(), Ancestor::ProgramBody(_)) {
                self.first_evaluation(expression, prelude, ctx);
            }
            self.evaluate_in_order(expression, prelude, ctx);
        }
    }

    /// A declarator after the first in the head of a `for` whose initializer needs statements in
    /// front of it, read in front of the loop. Why only after declarators that run nothing: the
    /// statements run before the ones in the head, so an earlier initializer that reads what they
    /// write, or writes what they read, would see the other order. Why not one that holds a
    /// function or reads a binding of the head: it runs in the scope of those bindings, which the
    /// statements in front of the loop are outside of.
    fn prepare_later_declarators(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if !matches!(
            declaration.kind,
            VariableDeclarationKind::Const | VariableDeclarationKind::Let
        ) {
            return;
        }
        let names: std::vec::Vec<_> = declaration
            .declarations
            .iter()
            .flat_map(|declarator| declarator.id.get_binding_identifiers())
            .map(|binding| binding.name.to_string())
            .collect();
        let mut quiet = true;
        for declarator in declaration.declarations.iter_mut() {
            let Some(init) = declarator.init.as_mut() else {
                continue;
            };
            if quiet && !uses_loop_scope(init, &names) && self.pending(init) {
                self.after_read = false;
                self.first_evaluation(init, prelude, ctx);
                self.evaluate_in_order(init, prelude, ctx);
            }
            quiet &= super::operand_order::constant(init, ctx);
        }
    }

    /// A declaration with a pending declarator after the first is written as one declaration for
    /// each declarator, each prepared in turn, so what a declarator needs before it runs stands
    /// after the declarators before it. Why this changes nothing: the declarators of one
    /// declaration run in order and share its scope, as separate declarations do. The last one is
    /// left in the statement for the caller to prepare.
    fn split_declarators(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let pending = declaration.declarations.iter().skip(1).any(|declarator| {
            declarator
                .init
                .as_ref()
                .is_some_and(|init| self.pending(init))
        });
        if !pending {
            return;
        }
        let first = declaration.declarations.remove(0);
        let kind = declaration.kind;
        let mut alone = Statement::new_variable_declaration(
            SPAN,
            kind,
            Vec::from_array_in([first], ctx),
            false,
            ctx,
        );
        self.prepare_statement(&mut alone, prelude, ctx);
        prelude.push(alone);
        self.split_declarators(declaration, prelude, ctx);
    }

    /// Why a block around the statement and not statements in front of the `if`, the loop or the
    /// `switch` that holds it: there they would run when the branch is not taken, and once instead
    /// of on every pass. Why a `case` is not a list that takes them directly: its declarations
    /// would be visible to the other cases of the `switch`.
    pub(super) fn prepare_lone_statement(
        &mut self,
        statement: &mut Statement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if !matches!(
            ctx.parent(),
            Ancestor::IfStatementConsequent(_)
                | Ancestor::IfStatementAlternate(_)
                | Ancestor::WhileStatementBody(_)
                | Ancestor::DoWhileStatementBody(_)
                | Ancestor::ForStatementBody(_)
                | Ancestor::ForInStatementBody(_)
                | Ancestor::ForOfStatementBody(_)
                | Ancestor::SwitchCaseConsequent(_)
        ) {
            return;
        }
        // Why a declaration of a `case` stays: the block would end the scope of its name.
        if matches!(statement, Statement::VariableDeclaration(_)) {
            return;
        }
        let mut block = Vec::new_in(ctx);
        self.prepare_statement(statement, &mut block, ctx);
        if block.is_empty() {
            return;
        }
        let span = statement.span();
        block.push(std::mem::replace(
            statement,
            Statement::new_empty_statement(SPAN, ctx),
        ));
        let scope = ctx.create_child_scope_of_current(ScopeFlags::empty());
        *statement = Statement::new_block_statement_with_scope_id(span, block, scope, ctx);
    }

    /// Why this runs before the parameters are destructured: that step turns the expression into a
    /// block of its own, after the statements of a block have already been prepared.
    pub(super) fn prepare_expression_body(
        &mut self,
        arrow: &mut ArrowFunctionExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if matches!(arrow.body, ArrowFunctionBody::FunctionBody(_)) {
            return;
        }
        let placeholder = FunctionBody::boxed(SPAN, Vec::new_in(ctx), Vec::new_in(ctx), ctx);
        let mut value = std::mem::replace(
            &mut arrow.body,
            ArrowFunctionBody::FunctionBody(placeholder),
        )
        .into_expression();
        let mut statements = Vec::new_in(ctx);
        self.after_read = false;
        self.first_evaluation(&mut value, &mut statements, ctx);
        self.evaluate_in_order(&mut value, &mut statements, ctx);
        if statements.is_empty() {
            arrow.body = ArrowFunctionBody::from(value);
            return;
        }
        let span = value.span();
        statements.push(Statement::new_return_statement(span, Some(value), ctx));
        arrow.body = ArrowFunctionBody::FunctionBody(FunctionBody::boxed(
            span,
            Vec::new_in(ctx),
            statements,
            ctx,
        ));
    }
}
