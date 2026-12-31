//! The body of a callback expanded into the loop of the method it is passed to.
//!
//! A body whose only `return` is its last statement is spliced in and its value used where it
//! stands. A body whose every path ends in a `return` in tail position becomes nested `if`s that
//! store the value, with no loop: the proofs about a local do not reach into one. Any other body becomes a loop that runs once: each `return` stores its value and
//! leaves that loop from whatever depth it is at, as a `break` to a label would, so `finally`
//! blocks run as they do for the `return` it replaces.
use super::*;
use oxc_ast::ast::{
    ArrowFunctionBody, ArrowFunctionExpression, AwaitExpression, Function, IdentifierReference,
    ReturnStatement, Statement, YieldExpression,
};
use oxc_ast_visit::Visit;
use typeudon_frontend_support::definite_assignment::diverges;

/// A character no identifier has keeps the label from matching a program's.
const LABEL: &str = "return#";

/// What the method does with what the callback returns.
#[derive(Clone, Copy)]
pub(super) enum CallbackResult {
    Discard,
    /// Only its truth is read.
    Test,
    Value(h::ValueType),
}

#[derive(Clone)]
pub(super) struct ReturnTarget {
    result: Option<h::Binding>,
    test: bool,
    /// Every `return` is the last thing its path does, so none has anything to leave.
    pub(super) tail: bool,
}

/// What would need the callback's own frame.
#[derive(Default)]
struct Scan {
    own_frame: bool,
    returns: usize,
}

impl<'a> Visit<'a> for Scan {
    fn visit_return_statement(&mut self, it: &ReturnStatement<'a>) {
        self.returns += 1;
        oxc_ast_visit::walk::walk_return_statement(self, it);
    }
    fn visit_await_expression(&mut self, _: &AwaitExpression<'a>) {
        self.own_frame = true;
    }
    fn visit_yield_expression(&mut self, _: &YieldExpression<'a>) {
        self.own_frame = true;
    }
    fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
        self.own_frame |= it.name == "arguments";
    }
    // A nested function has its own `return` and frame.
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
}

fn scan(arrow: &ArrowFunctionExpression<'_>) -> Scan {
    let mut scan = Scan::default();
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(block) => scan.visit_function_body(block),
        expression => {
            if let Some(expression) = expression.as_expression() {
                scan.visit_expression(expression);
            }
        }
    }
    scan
}

fn returns_within(statement: &Statement<'_>) -> bool {
    let mut scan = Scan::default();
    scan.visit_statement(statement);
    scan.returns > 0
}

/// Whether every `return` of `statements` is the last thing its path does: one before the last
/// statement is in an `if` without `else` that cannot complete, whose `else` is then what
/// follows. The last statement must not complete either.
fn all_return_in_tail(statements: &[Statement<'_>]) -> bool {
    for (at, statement) in statements.iter().enumerate() {
        if !returns_within(statement) {
            continue;
        }
        let last = at + 1 == statements.len();
        return match statement {
            Statement::ReturnStatement(_) => last,
            Statement::BlockStatement(block) => last && all_return_in_tail(&block.body),
            Statement::IfStatement(branch) => match &branch.alternate {
                Some(alternate) => {
                    last && returns_in_tail(&branch.consequent) && returns_in_tail(alternate)
                }
                None => {
                    !last
                        && returns_in_tail(&branch.consequent)
                        && all_return_in_tail(&statements[at + 1..])
                }
            },
            _ => false,
        };
    }
    false
}

/// Whether `statement` cannot complete and returns only in tail position.
fn returns_in_tail(statement: &Statement<'_>) -> bool {
    diverges(statement) && all_return_in_tail(std::slice::from_ref(statement))
}

pub(super) fn uses_own_frame(arrow: &ArrowFunctionExpression<'_>) -> bool {
    scan(arrow).own_frame
}

/// Whether the body can be spliced in: it returns nowhere but at its end. A value that is read
/// needs that final `return`.
pub(super) fn returns_at_end(arrow: &ArrowFunctionExpression<'_>, valued: bool) -> bool {
    let ArrowFunctionBody::FunctionBody(block) = &arrow.body else {
        return true;
    };
    let returns = scan(arrow).returns;
    match block.statements.last() {
        Some(Statement::ReturnStatement(last)) if last.argument.is_some() => returns == 1,
        _ => !valued && returns == 0,
    }
}

impl Builder<'_> {
    /// The type of an element stored from `arrow`'s result into an array of `element`s, which
    /// states neither `null` nor `undefined` itself.
    pub(super) fn callback_element_type(
        &self,
        arrow: &ArrowFunctionExpression<'_>,
        mut element: h::ValueType,
    ) -> h::ValueType {
        let site = typeudon_frontend_registration::site::Site::of_oxc_arrow(arrow);
        if let Some(&(undefined, null)) = self.checked.host_calls.callback_returns.get(&site) {
            element.undefined |= undefined;
            element.null |= null;
        }
        element
    }

    /// The statements and value of a callback whose parameters are in scope.
    pub(super) fn callback_body(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
        result: CallbackResult,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        match &arrow.body {
            ArrowFunctionBody::FunctionBody(block) => {
                self.callback_statements(&block.statements, result, arrow.span)
            }
            expression => {
                let expression = expression
                    .as_expression()
                    .ok_or_else(|| anyhow::anyhow!("an arrow body is a block or an expression"))?;
                if matches!(result, CallbackResult::Discard) {
                    self.discards(expression);
                }
                let outer = self.callback_return.take();
                let lowered = self.block_with_tail(&[], Some(expression));
                self.callback_return = outer;
                lowered
            }
        }
    }

    pub(super) fn callback_statements(
        &mut self,
        statements: &[Statement<'_>],
        result: CallbackResult,
        span: oxc_span::Span,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        let mut returns = Scan::default();
        for statement in statements {
            returns.visit_statement(statement);
        }
        let outer = self.callback_return.take();
        let lowered = match statements.split_last() {
            Some((Statement::ReturnStatement(last), rest))
                if returns.returns == 1 && last.argument.is_some() =>
            {
                self.block_with_tail(rest, last.argument.as_ref())
            }
            _ if returns.returns == 0 && matches!(result, CallbackResult::Discard) => {
                self.block_with_tail(statements, None)
            }
            _ => self.returning_loop(statements, result, span),
        };
        self.callback_return = outer;
        lowered
    }

    fn returning_loop(
        &mut self,
        statements: &[Statement<'_>],
        result: CallbackResult,
        span: oxc_span::Span,
    ) -> Result<(h::Block, Option<h::Expr>)> {
        let target = match result {
            CallbackResult::Discard => None,
            CallbackResult::Test => Some(h::ValueType::plain(h::ScalarKind::Boolean)),
            CallbackResult::Value(ty) => Some(ty),
        }
        .map(|ty| self.binding("__returned", ty, true));
        let mut bindings = Vec::new();
        let mut lowered = Vec::new();
        if let Some(target) = &target {
            let initial = self.unreturned_value(target.declared, span)?;
            lowered.push(self.declare(target, initial, span));
            bindings.push(target.clone());
        }
        let tail = target.is_some() && all_return_in_tail(statements);
        self.callback_return = Some(ReturnTarget {
            result: target.clone(),
            test: matches!(result, CallbackResult::Test),
            tail,
        });
        if tail {
            let (body, _) = self.block_with_tail(statements, None)?;
            lowered.push(self.synthetic_statement(h::StmtKind::Block(body), span));
            let value = target.map(|target| self.read(&target, span));
            return Ok((
                h::Block {
                    bindings,
                    statements: lowered,
                },
                value,
            ));
        }
        let once = self.framed(LABEL, span, |this| {
            let kind = this.breakable(
                |this| {
                    let body = this.block_with_tail(statements, None)?.0;
                    Ok(h::StmtKind::DoWhile {
                        body: Box::new(this.synthetic_statement(h::StmtKind::Block(body), span)),
                        test: this.literal(h::Literal::Boolean(false), span),
                    })
                },
                span,
            )?;
            Ok(this.synthetic_statement(kind, span))
        })?;
        lowered.push(self.synthetic_statement(once, span));
        let value = target.map(|target| self.read(&target, span));
        Ok((
            h::Block {
                bindings,
                statements: lowered,
            },
            value,
        ))
    }

    /// What the result holds before a `return` stores into it: `undefined` where the type has it,
    /// which a body that ends without a `return` leaves there. Any other type makes the checker
    /// require a `return` on every path, so the initial value is never read.
    fn unreturned_value(&mut self, ty: h::ValueType, span: oxc_span::Span) -> Result<h::Expr> {
        if ty.undefined {
            return Ok(self.literal(h::Literal::Undefined, span));
        }
        match ty.payload {
            Some(payload) if !ty.null && !matches!(payload, h::PayloadKind::Scalar(_)) => {
                Ok(self.literal(h::Literal::Unset(payload), span))
            }
            _ => self.empty_value(ty, span),
        }
    }

    /// `if (test) return ..;` with statements after it, in a body whose returns are all in tail
    /// position: those statements are its `else`.
    pub(super) fn guard_return(
        &mut self,
        statement: &Statement<'_>,
        rest: &[Statement<'_>],
    ) -> Result<Option<h::Stmt>> {
        let Statement::IfStatement(branch) = statement else {
            return Ok(None);
        };
        if rest.is_empty()
            || branch.alternate.is_some()
            || !returns_within(statement)
            || !self
                .callback_return
                .as_ref()
                .is_some_and(|target| target.tail)
        {
            return Ok(None);
        }
        let test = self.expr(&branch.test)?;
        let yes = self.body_statement(&branch.consequent)?;
        let (no, _) = self.block_with_tail(rest, None)?;
        let span = branch.span;
        let no = self.synthetic_statement(h::StmtKind::Block(no), span);
        Ok(Some(self.synthetic_statement(
            h::StmtKind::If {
                test,
                yes: Box::new(yes),
                no: Some(Box::new(no)),
            },
            span,
        )))
    }

    pub(super) fn callback_return_statement(
        &mut self,
        statement: &ReturnStatement<'_>,
    ) -> Result<h::StmtKind> {
        let span = statement.span;
        let target = self
            .callback_return
            .clone()
            .ok_or_else(|| anyhow::anyhow!("a return inside a callback has a target"))?;
        let mut statements = Vec::new();
        match (&target.result, &statement.argument) {
            (None, Some(argument)) => {
                self.discards(argument);
                let value = self.expr(argument)?;
                statements.push(self.synthetic_statement(h::StmtKind::Eval(value), span));
            }
            (None, None) => {}
            (Some(result), Some(argument)) if target.test => {
                let test = self.expr(argument)?;
                let yes = self.literal(h::Literal::Boolean(true), span);
                let yes = self.assign(result, yes, span);
                let no = self.literal(h::Literal::Boolean(false), span);
                let no = self.assign(result, no, span);
                statements.push(self.synthetic_statement(
                    h::StmtKind::If {
                        test,
                        yes: Box::new(yes),
                        no: Some(Box::new(no)),
                    },
                    span,
                ));
            }
            (Some(result), argument) => {
                let value = match argument {
                    Some(argument) => self.expr(argument)?,
                    None if target.test => self.literal(h::Literal::Boolean(false), span),
                    None => self.literal(h::Literal::Undefined, span),
                };
                statements.push(self.assign(result, value, span));
            }
        }
        if !target.tail {
            let leave = self.labeled_jump(LABEL, true, span)?;
            statements.push(self.synthetic_statement(leave, span));
        }
        Ok(h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements,
        }))
    }
}
