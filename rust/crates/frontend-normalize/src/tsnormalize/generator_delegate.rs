//! `yield* operand;` as a statement, written as the loop that yields what the operand yields,
//! after the type check.
//!
//! Why a loop and not an expansion of its own: the value of the statement is never used, and
//! without it `yield*` forwards the same values in the same order, closes the operand when the
//! consumer stops, and has no other effect, so the loop is the same program and the expansion of
//! a loop over a generator (`generator_loops`) reads it.
//!
//! Why the type of the loop variable is a checker fact: no node of the source has it. The
//! checker records the element type of a `yield*` whose operand is an array or a call of a
//! generator (`ProjectCalls::generator_delegates`), and an operand without one is left as written
//! and keeps the lowering's diagnostic.
use super::generator_loops::{PREFIX, next_number};
use super::*;
use oxc_ast::builder::AstBuilder;
use oxc_ast_visit::{VisitMut, walk_mut};
use typeudon_frontend_registration::site::text_offset;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &mut CheckedSource,
) -> bool {
    if checked.project_calls.generator_delegates.is_empty() {
        return false;
    }
    let Some(number) = next_number(program) else {
        return false;
    };
    let mut sites = Sites {
        allocator,
        builder: AstBuilder::new(allocator),
        checked,
        number,
        rewrote: false,
        asynchronous: false,
    };
    sites.visit_program(program);
    sites.rewrote
}

struct Sites<'x, 'a> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    checked: &'x mut CheckedSource,
    number: usize,
    rewrote: bool,
    /// Whether the generator the visit is in is asynchronous: its `yield*` awaits what it
    /// delegates to, which a plain loop does not.
    asynchronous: bool,
}

impl<'a> VisitMut<'a> for Sites<'_, 'a> {
    fn visit_function(&mut self, function: &mut Function<'a>, flags: oxc_semantic::ScopeFlags) {
        let outer = std::mem::replace(&mut self.asynchronous, function.r#async);
        walk_mut::walk_function(self, function, flags);
        self.asynchronous = outer;
    }

    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        walk_mut::walk_statement(self, statement);
        let Statement::ExpressionStatement(each) = statement else {
            return;
        };
        let Expression::YieldExpression(yielded) = each.expression.without_parentheses() else {
            return;
        };
        if self.asynchronous || !yielded.delegate || yielded.argument.is_none() {
            return;
        }
        let Some(delegate) = self
            .checked
            .project_calls
            .generator_delegates
            .get(
                &typeudon_frontend_registration::site::InstancePosition::from_oxc(
                    yielded.span.start,
                ),
            )
            .cloned()
        else {
            return;
        };
        let at = self.checked.view_facts.next_synthetic;
        self.checked.view_facts.next_synthetic += 2;
        let site = Site::synthetic(at, at + 1);
        self.checked
            .locals
            .local_types
            .insert(site, delegate.element);
        if delegate.array {
            self.checked.locals.array_walks.insert(site);
        }
        self.checked.locals.iteration_forwarders.insert(site);
        let name = self
            .allocator
            .alloc_str(&format!("{PREFIX}{}_d", self.number));
        self.number += 1;
        let b = &self.builder;
        // The statement's own span: the loop replaces it, and no fact is keyed by a statement.
        let span = each.span;
        let operand = {
            let Expression::YieldExpression(yielded) = each.expression.without_parentheses_mut()
            else {
                return;
            };
            let Some(operand) = yielded.argument.take() else {
                return;
            };
            operand
        };
        let declarator = VariableDeclarator::new(
            SPAN,
            BindingPattern::new_binding_identifier(Span::new(at, at + 1), name, b),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            None,
            false,
            b,
        );
        let left = ForStatementLeft::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            oxc_allocator::Vec::from_array_in([declarator], b),
            false,
            b,
        );
        let forward = Statement::new_expression_statement(
            SPAN,
            Expression::new_yield_expression(
                SPAN,
                false,
                // Why a span after the declaration: a read in front of it is one that throws.
                Some(Expression::new_identifier(
                    Span::new(at + 1, at + 2),
                    name,
                    b,
                )),
                b,
            ),
            b,
        );
        let body = Statement::new_block_statement(
            SPAN,
            oxc_allocator::Vec::from_array_in([forward], b),
            b,
        );
        *statement = Statement::new_for_of_statement(span, false, left, operand, body, b);
        self.checked
            .project_calls
            .delegation_loops
            .insert(text_offset(span.start));
        self.rewrote = true;
    }
}
