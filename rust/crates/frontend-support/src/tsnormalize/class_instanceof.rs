use crate::check::CheckedSource;
use oxc_allocator::{Allocator, CloneIn};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_span::GetSpan;
use oxc_syntax::operator::{BinaryOperator, LogicalOperator};
use typeudon_semantics::constant::source_truth;

/// `x instanceof C` of a class of the project becomes `x != null` when a present `x` is a `C`,
/// and `x != null && false` when it is not: the operand is evaluated once either way. What only
/// a test that cannot hold guards (the branch of an `if`, the arm of a conditional, the right of
/// `&&`) is dropped, because TypeScript narrows `x` there to the intersection of the two classes,
/// whose members have no run-time representation. Returns whether anything was rewritten.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    if checked.references.class_instanceof.is_empty() {
        return false;
    }
    let mut rewrite = Rewrite {
        allocator,
        builder: AstBuilder::new(allocator),
        checked,
        rewritten: false,
    };
    rewrite.visit_program(program);
    rewrite.rewritten
}

struct Rewrite<'a, 'c> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    checked: &'c CheckedSource,
    rewritten: bool,
}
impl<'a> Rewrite<'a, '_> {
    /// In `switch (true)`, the consequent of a case whose test cannot hold is entered only by
    /// falling through from the case before it, so it is dropped when that case never falls
    /// through. Why not drop it after a case that may fall through: the consequent runs then.
    fn drop_refuted_cases(switch: &mut SwitchStatement<'a>) {
        if source_truth(&switch.discriminant) != Some(true) {
            return;
        }
        let mut previous_ends = true;
        for case in &mut switch.cases {
            let refuted = case
                .test
                .as_ref()
                .is_some_and(|test| source_truth(test) == Some(false));
            if refuted && previous_ends && !case.consequent.iter().any(declares_var) {
                case.consequent.clear();
            } else {
                previous_ends = matches!(
                    case.consequent.last(),
                    Some(
                        Statement::BreakStatement(_)
                            | Statement::ContinueStatement(_)
                            | Statement::ReturnStatement(_)
                            | Statement::ThrowStatement(_)
                    )
                );
            }
        }
    }
}
impl<'a> VisitMut<'a> for Rewrite<'a, '_> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        walk_mut::walk_statement(self, statement);
        let span = statement.span();
        let truth = match &*statement {
            Statement::IfStatement(branch) => source_truth(&branch.test),
            Statement::WhileStatement(each) => source_truth(&each.test),
            Statement::ForStatement(each) => each.test.as_ref().and_then(|test| source_truth(test)),
            _ => None,
        };
        if let Statement::SwitchStatement(switch) = statement {
            Self::drop_refuted_cases(switch);
            return;
        }
        let empty = Statement::new_empty_statement(span, &self.builder);
        // Why not drop a body that declares a `var`: the binding is hoisted out of the body, and
        // dropping it would leave an assignment to an undeclared name. Such a body is left for
        // the lowering to refuse.
        // Why not the `else` branch alone: a block made here has no scope, which the traversal
        // that follows requires, and the test is still to be evaluated.
        match (statement, truth) {
            (Statement::IfStatement(branch), Some(false)) if !declares_var(&branch.consequent) => {
                branch.consequent = empty;
            }
            (Statement::IfStatement(branch), Some(true))
                if !branch.alternate.as_ref().is_some_and(declares_var) =>
            {
                branch.alternate = None;
            }
            (Statement::WhileStatement(each), Some(false)) if !declares_var(&each.body) => {
                each.body = empty;
            }
            (Statement::ForStatement(each), Some(false)) if !declares_var(&each.body) => {
                each.update = None;
                each.body = empty;
            }
            _ => {}
        }
    }
    fn visit_expression(&mut self, expression: &mut Expression<'a>) {
        walk_mut::walk_expression(self, expression);
        if let Expression::ConditionalExpression(conditional) = expression
            && let Some(truth) = source_truth(&conditional.test)
        {
            // Why not the live arm alone: the test is still to be evaluated, and the arms keep
            // the type the conditional has.
            if truth {
                conditional.alternate = conditional.consequent.clone_in(self.allocator);
            } else {
                conditional.consequent = conditional.alternate.clone_in(self.allocator);
            }
            self.rewritten = true;
            return;
        }
        if let Expression::LogicalExpression(logical) = expression
            && let Some(left) = source_truth(&logical.left)
            && match logical.operator {
                LogicalOperator::And => !left,
                LogicalOperator::Or => left,
                LogicalOperator::Coalesce => false,
            }
        {
            let span = logical.span;
            let placeholder = Expression::new_null_literal(span, &self.builder);
            let Expression::LogicalExpression(logical) = std::mem::replace(expression, placeholder)
            else {
                unreachable!()
            };
            *expression = logical.unbox().left;
            self.rewritten = true;
            return;
        }
        if let Expression::BinaryExpression(binary) = expression
            && binary.operator == BinaryOperator::Instanceof
            && let Some(&is_instance) = self.checked.references.class_instanceof.get(
                &typeudon_frontend_registration::site::Site::<
                    typeudon_frontend_registration::site::Expr,
                >::of_oxc_span(binary.span),
            )
        {
            let span = binary.span;
            binary.operator = BinaryOperator::Inequality;
            binary.right = Expression::new_null_literal(binary.right.span(), &self.builder);
            if !is_instance {
                let placeholder = Expression::new_null_literal(span, &self.builder);
                let present = std::mem::replace(expression, placeholder);
                *expression = Expression::new_logical_expression(
                    span,
                    present,
                    LogicalOperator::And,
                    Expression::new_boolean_literal(span, false, &self.builder),
                    &self.builder,
                );
            }
            self.rewritten = true;
        }
    }
}

/// Whether `statement` declares a `var` of the function that contains it.
fn declares_var(statement: &Statement<'_>) -> bool {
    #[derive(Default)]
    struct Finder(bool);
    impl<'a> Visit<'a> for Finder {
        fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
            self.0 |= declaration.kind == VariableDeclarationKind::Var;
        }
        fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
        fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
    }
    let mut finder = Finder::default();
    finder.visit_statement(statement);
    finder.0
}
