//! `const x = yield e;` written as `yield e; const x = void 0;`, and `x = yield e;` as
//! `{ yield e; x = void 0; }`, after the type check.
//!
//! Why the value is `undefined`: a loop, a spread and a collection pass no value to `next`, so what
//! is left is the `yield` statement the expansions already read.
//!
//! Why a checker fact decides: the checker has typed the local (`undefined`, or the one primitive
//! kind of its other writes beside it) and has settled that the target admits `undefined`
//! (`ProjectCalls::received_values`); a `yield` without an entry keeps the lowering's diagnostic.
//! An assertion around the `yield` is dropped from the value: `undefined!` has the type `never`,
//! which any annotation accepts.
use super::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    if checked.project_calls.received_values.is_empty() {
        return false;
    }
    let mut sites = Sites {
        builder: AstBuilder::new(allocator),
        checked,
        rewrote: false,
    };
    sites.visit_program(program);
    sites.rewrote
}

struct Sites<'x, 'a> {
    builder: AstBuilder<'a>,
    checked: &'x CheckedSource,
    rewrote: bool,
}

impl<'a> Sites<'_, 'a> {
    fn void_zero(&self, span: oxc_span::Span) -> Expression<'a> {
        let b = &self.builder;
        Expression::new_unary_expression(
            span,
            UnaryOperator::Void,
            Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, b),
            b,
        )
    }

    /// The `yield` the expression is made of, through the parentheses, `as`, `satisfies` and `!`
    /// that only name a type for its value, replaced by `void 0`. `None` when the checker admitted
    /// no rewrite of it.
    fn take_yield(&self, expression: &mut Expression<'a>) -> Option<Expression<'a>> {
        match expression {
            Expression::YieldExpression(yielded) => {
                if !self.checked.project_calls.received_values.contains(
                    &typeudon_frontend_registration::site::InstancePosition::from_oxc(
                        yielded.span.start,
                    ),
                ) {
                    return None;
                }
                // Its span names the `yield`: the class of a held iterator reads the value that
                // `next(value)` was given there (`held_iterators`).
                let value = self.void_zero(yielded.span);
                Some(std::mem::replace(expression, value))
            }
            Expression::ParenthesizedExpression(inner) => self.take_yield(&mut inner.expression),
            Expression::TSAsExpression(inner) => self.take_yield(&mut inner.expression),
            Expression::TSSatisfiesExpression(inner) => self.take_yield(&mut inner.expression),
            Expression::TSNonNullExpression(inner) => {
                let yielded = self.take_yield(&mut inner.expression)?;
                let value = std::mem::replace(&mut inner.expression, self.void_zero(SPAN));
                *expression = value;
                Some(yielded)
            }
            _ => None,
        }
    }

    fn yield_statement(&self, yielded: Expression<'a>) -> Statement<'a> {
        Statement::new_expression_statement(SPAN, yielded, &self.builder)
    }
}

impl<'a> VisitMut<'a> for Sites<'_, 'a> {
    fn visit_statements(&mut self, statements: &mut oxc_allocator::Vec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        let mut index = 0;
        while index < statements.len() {
            if let Statement::VariableDeclaration(declaration) = &mut statements[index]
                && let [declarator] = declaration.declarations.as_mut_slice()
                && let Some(init) = &mut declarator.init
                && let Some(yielded) = self.take_yield(init)
            {
                let statement = self.yield_statement(yielded);
                statements.insert(index, statement);
                self.rewrote = true;
                index += 1;
            }
            index += 1;
        }
    }

    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        walk_mut::walk_statement(self, statement);
        let Statement::ExpressionStatement(each) = statement else {
            return;
        };
        let Expression::AssignmentExpression(assignment) =
            each.expression.without_parentheses_mut()
        else {
            return;
        };
        if assignment.operator != AssignmentOperator::Assign {
            return;
        }
        let Some(yielded) = self.take_yield(&mut assignment.right) else {
            return;
        };
        // One statement stays one statement under an unbraced `if` or loop.
        let original = std::mem::replace(
            statement,
            Statement::new_empty_statement(SPAN, &self.builder),
        );
        let body = oxc_allocator::Vec::from_array_in(
            [self.yield_statement(yielded), original],
            &self.builder,
        );
        *statement = Statement::new_block_statement(SPAN, body, &self.builder);
        self.rewrote = true;
    }
}
