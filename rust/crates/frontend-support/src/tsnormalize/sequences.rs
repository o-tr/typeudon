//! The comma operator where its value is not used.
//!
//! An expression statement `a++, b--;` is `{ a++; b--; }`. A `for` whose init or update is a
//! comma list becomes a block that runs the init, then a `for (;;)` whose body runs the updates
//! unless it is the first iteration, tests, and runs the original body:
//! `{ init; let first = true; for (;;) { if (first) { first = false; } else { u1; u2; } if (!(test)) { break; } body } }`.
//! Why a flag and not the updates at the end of the body: a `continue` must still run them, and
//! it jumps to the top of the loop. Every label of the chain stays on the loop that
//! `continue label` has to name. A comma inside a larger expression (`x = (a++, b)`) is not
//! rewritten here and keeps its diagnostic.
//!
//! Why a `let` of the header stays in it: each iteration has its own copy of it, which a
//! declaration in front of the loop would share among the functions that capture it. The updates
//! run at the top of the next iteration, after the copy that the header makes.
//!
//! A loop test that contains a comma list is rewritten the same way, because the operands cannot
//! be hoisted once before a test that runs on every iteration: `while (t) body` becomes
//! `for (;;) { if (!(t)) { break; } body }`, which leaves the `if` for the later hoisting, and a
//! `do body while (t)` tests from the second iteration on, which is where a `continue` lands.
//!
//! An `if` test with a comma list on the right of `&&`/`||` or in a branch of `?:` runs that
//! operand conditionally, so its operands cannot move in front of the test. Each operand becomes
//! a jump out of labelled blocks that leave the later operands and the branches where the
//! original test put them, so the narrowing a left operand gives them holds, and each branch is
//! written once: `if (a && (x, y)) S else E` is
//! `{ done: { no: { if (!(a)) { break no; } x; if (!(y)) { break no; } { S } break done; } { E } } }`.
//! Each leaf then starts its own statement, which the later hoisting handles. Why a flag when a
//! branch has an own `break` or `continue`: it cannot sit in a labelled block (see
//! `labeled_blocks.rs`), and a branch cannot be copied into every leaf without the expansion that
//! `else if` chains make exponential. The flag loses the narrowing the lowering would otherwise see.
//!
//! A loop test with such a comma list does not go through the `if`: its exit jumps straight to
//! the loop, `while (a && (x, y)) S` being
//! `L: for (;;) { if (!(a)) { break L; } x; if (!(y)) { break L; } S }`, so the body sits in no
//! labelled block and keeps its own `break` and `continue` and the narrowing.
use oxc_allocator::{Allocator, Vec as ArenaVec};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_semantic::Scoping;
use oxc_span::{GetSpan, SPAN};
use oxc_syntax::operator::{AssignmentOperator, LogicalOperator, UnaryOperator};
use typeudon_hir::HashSet;

/// The names of the boolean flags the pass declared, or `None` when nothing was rewritten. The
/// scoping is read for the names the program uses, which no flag or label may take.
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: &Scoping,
) -> Option<std::vec::Vec<String>> {
    let mut used: HashSet<String> = scoping
        .symbol_ids()
        .map(|symbol| scoping.symbol_name(symbol).to_owned())
        .collect();
    used.extend(
        scoping
            .root_unresolved_references()
            .keys()
            .map(|name| name.as_str().to_owned()),
    );
    let mut pass = Sequences {
        allocator,
        builder: AstBuilder::new(allocator),
        used,
        flags: std::vec::Vec::new(),
        names: 0,
        rewritten: false,
    };
    pass.visit_program(program);
    pass.rewritten.then_some(pass.flags)
}

/// Where control goes for one outcome of a test: on to the next statement, or out of a block.
#[derive(Clone)]
enum Target {
    Fall,
    Break(String),
}

/// A loop rewritten in place, with what goes in front of it and the label it needs.
struct Rewritten<'a> {
    before: std::vec::Vec<Statement<'a>>,
    /// A label the loop did not have and its exit jumps to.
    fresh: Option<String>,
}

struct Sequences<'a> {
    allocator: &'a Allocator,
    builder: AstBuilder<'a>,
    used: HashSet<String>,
    flags: std::vec::Vec<String>,
    names: usize,
    rewritten: bool,
}

fn elements<'a>(expression: Expression<'a>) -> std::vec::Vec<Expression<'a>> {
    match expression {
        Expression::SequenceExpression(sequence) => {
            sequence.unbox().expressions.into_iter().collect()
        }
        other => vec![other],
    }
}

fn unparenthesized<'a>(mut expression: Expression<'a>) -> Expression<'a> {
    while let Expression::ParenthesizedExpression(inner) = expression {
        expression = inner.unbox().expression;
    }
    expression
}

/// Whether an expression holds a comma list that runs when the expression does. A function body
/// runs when called, so a comma inside one is not the test's own.
#[derive(Default)]
struct HasSequence(bool);

impl<'a> Visit<'a> for HasSequence {
    fn visit_sequence_expression(&mut self, _: &SequenceExpression<'a>) {
        self.0 = true;
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_syntax::scope::ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}
}

fn has_sequence(expression: &Expression<'_>) -> bool {
    let mut visitor = HasSequence::default();
    visitor.visit_expression(expression);
    visitor.0
}

/// Whether a comma list sits where the test evaluates it only on some paths.
fn has_conditional_sequence(expression: &Expression<'_>) -> bool {
    match expression.without_parentheses() {
        Expression::LogicalExpression(logical)
            if matches!(logical.operator, LogicalOperator::And | LogicalOperator::Or) =>
        {
            has_sequence(&logical.right) || has_conditional_sequence(&logical.left)
        }
        Expression::ConditionalExpression(conditional) => {
            has_sequence(&conditional.consequent)
                || has_sequence(&conditional.alternate)
                || has_conditional_sequence(&conditional.test)
        }
        Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
            has_conditional_sequence(&unary.argument)
        }
        _ => false,
    }
}

impl<'a> Sequences<'a> {
    fn statement_of(&self, expression: Expression<'a>) -> Statement<'a> {
        let span = expression.span();
        Statement::new_expression_statement(span, expression, &self.builder)
    }

    fn block(&self, statements: std::vec::Vec<Statement<'a>>) -> Statement<'a> {
        Statement::new_block_statement(
            SPAN,
            ArenaVec::from_iter_in(statements, &self.builder),
            &self.builder,
        )
    }

    /// A name no identifier of the program has.
    fn fresh(&mut self, stem: &str) -> String {
        loop {
            let name = format!("__typeudon_{stem}{}", self.names);
            self.names += 1;
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }

    fn atom(&self, name: &str) -> &'a str {
        self.allocator.alloc_str(name)
    }

    fn read(&self, name: &str) -> Expression<'a> {
        Expression::new_identifier(SPAN, self.atom(name), &self.builder)
    }

    fn parenthesized(&self, expression: Expression<'a>) -> Expression<'a> {
        Expression::new_parenthesized_expression(SPAN, expression, &self.builder)
    }

    fn not(&self, expression: Expression<'a>) -> Expression<'a> {
        let operand = self.parenthesized(expression);
        Expression::new_unary_expression(SPAN, UnaryOperator::LogicalNot, operand, &self.builder)
    }

    fn break_to(&self, label: Option<&str>) -> Statement<'a> {
        let label = label.map(|name| LabelIdentifier::new(SPAN, self.atom(name), &self.builder));
        Statement::new_break_statement(SPAN, label, &self.builder)
    }

    fn labeled(&self, label: &str, statements: std::vec::Vec<Statement<'a>>) -> Statement<'a> {
        let label = LabelIdentifier::new(SPAN, self.atom(label), &self.builder);
        Statement::new_labeled_statement(SPAN, label, self.block(statements), &self.builder)
    }

    /// `let flag = value;`, a boolean the lowering knows by the flag's name.
    fn declare_flag(&mut self, stem: &str, value: bool) -> (String, Statement<'a>) {
        let name = self.fresh(stem);
        self.flags.push(name.clone());
        let declarator = VariableDeclarator::new(
            SPAN,
            BindingPattern::new_binding_identifier(SPAN, self.atom(&name), &self.builder),
            None::<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>,
            Some(Expression::new_boolean_literal(SPAN, value, &self.builder)),
            false,
            &self.builder,
        );
        let declaration = Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Let,
            ArenaVec::from_array_in([declarator], &self.builder),
            false,
            &self.builder,
        );
        (name, declaration)
    }

    fn assign_flag(&self, name: &str, value: Expression<'a>) -> Statement<'a> {
        Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                AssignmentTarget::new_assignment_target_identifier(
                    SPAN,
                    self.atom(name),
                    &self.builder,
                ),
                value,
                &self.builder,
            ),
            &self.builder,
        )
    }

    fn if_else(
        &self,
        test: Expression<'a>,
        consequent: Statement<'a>,
        alternate: Option<Statement<'a>>,
    ) -> Statement<'a> {
        Statement::new_if_statement(SPAN, test, consequent, alternate, &self.builder)
    }

    /// Statements that send control to `on_true` or `on_false` by the truthiness of `expression`.
    /// At most one target is `Target::Fall`, which means control continues after the statements.
    fn jumps(
        &mut self,
        expression: Expression<'a>,
        on_true: &Target,
        on_false: &Target,
        out: &mut std::vec::Vec<Statement<'a>>,
    ) {
        match unparenthesized(expression) {
            Expression::LogicalExpression(logical)
                if matches!(logical.operator, LogicalOperator::And | LogicalOperator::Or) =>
            {
                let logical = logical.unbox();
                let and = logical.operator == LogicalOperator::And;
                // The operand that decides the result jumps to its target and the other one goes
                // on to the right operand. When the deciding target is `Fall`, the jump has to
                // skip the right operand, which the end of a labelled block gives it.
                let decided = if and { on_false } else { on_true };
                let block = matches!(decided, Target::Fall).then(|| self.fresh("test"));
                let decided = match &block {
                    Some(label) => Target::Break(label.clone()),
                    None => decided.clone(),
                };
                let mut inside = std::vec::Vec::new();
                if and {
                    self.jumps(logical.left, &Target::Fall, &decided, &mut inside);
                    let on_false = if block.is_some() {
                        &Target::Fall
                    } else {
                        on_false
                    };
                    self.jumps(logical.right, on_true, on_false, &mut inside);
                } else {
                    self.jumps(logical.left, &decided, &Target::Fall, &mut inside);
                    let on_true = if block.is_some() {
                        &Target::Fall
                    } else {
                        on_true
                    };
                    self.jumps(logical.right, on_true, on_false, &mut inside);
                }
                match block {
                    Some(label) => out.push(self.labeled(&label, inside)),
                    None => out.extend(inside),
                }
            }
            Expression::ConditionalExpression(conditional) => {
                let conditional = conditional.unbox();
                // The branches end in jumps, so what follows them is the alternate.
                let (end, on_true, on_false) = match (on_true, on_false) {
                    (Target::Fall, other) => {
                        let label = self.fresh("test");
                        (Some(label.clone()), Target::Break(label), other.clone())
                    }
                    (other, Target::Fall) => {
                        let label = self.fresh("test");
                        (Some(label.clone()), other.clone(), Target::Break(label))
                    }
                    (a, b) => (None, a.clone(), b.clone()),
                };
                let alternate = self.fresh("test");
                let mut inside = std::vec::Vec::new();
                let mut consequent = std::vec::Vec::new();
                self.jumps(
                    conditional.test,
                    &Target::Fall,
                    &Target::Break(alternate.clone()),
                    &mut consequent,
                );
                self.jumps(conditional.consequent, &on_true, &on_false, &mut consequent);
                inside.push(self.labeled(&alternate, consequent));
                self.jumps(conditional.alternate, &on_true, &on_false, &mut inside);
                match end {
                    Some(label) => out.push(self.labeled(&label, inside)),
                    None => out.extend(inside),
                }
            }
            Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.jumps(unary.unbox().argument, on_false, on_true, out);
            }
            leaf => {
                let mut elements = elements(leaf);
                let value = elements.pop().expect("a list has an element");
                for element in elements {
                    out.push(self.statement_of(element));
                }
                match (on_true, on_false) {
                    (Target::Fall, Target::Break(label)) => {
                        let jump = self.break_to(Some(label));
                        out.push(self.if_else(self.not(value), jump, None));
                    }
                    (Target::Break(label), Target::Fall) => {
                        let jump = self.break_to(Some(label));
                        out.push(self.if_else(self.parenthesized(value), jump, None));
                    }
                    (Target::Break(then), Target::Break(otherwise)) => {
                        let jump = self.break_to(Some(then));
                        out.push(self.if_else(self.parenthesized(value), jump, None));
                        out.push(self.break_to(Some(otherwise)));
                    }
                    (Target::Fall, Target::Fall) => unreachable!("both outcomes cannot fall"),
                }
            }
        }
    }

    /// Statements that leave the truthiness of `expression` in the flag `flag`.
    fn truthiness_into(
        &mut self,
        expression: Expression<'a>,
        flag: &str,
        out: &mut std::vec::Vec<Statement<'a>>,
    ) {
        match unparenthesized(expression) {
            Expression::LogicalExpression(logical)
                if matches!(logical.operator, LogicalOperator::And | LogicalOperator::Or) =>
            {
                let logical = logical.unbox();
                self.truthiness_into(logical.left, flag, out);
                let guard = if logical.operator == LogicalOperator::And {
                    self.read(flag)
                } else {
                    Expression::new_unary_expression(
                        SPAN,
                        UnaryOperator::LogicalNot,
                        self.read(flag),
                        &self.builder,
                    )
                };
                let mut right = std::vec::Vec::new();
                self.truthiness_into(logical.right, flag, &mut right);
                let right = self.block(right);
                out.push(self.if_else(guard, right, None));
            }
            Expression::ConditionalExpression(conditional) => {
                let conditional = conditional.unbox();
                let (test, declaration) = self.declare_flag("test", false);
                out.push(declaration);
                self.truthiness_into(conditional.test, &test, out);
                let mut consequent = std::vec::Vec::new();
                self.truthiness_into(conditional.consequent, flag, &mut consequent);
                let mut alternate = std::vec::Vec::new();
                self.truthiness_into(conditional.alternate, flag, &mut alternate);
                let (consequent, alternate) = (self.block(consequent), self.block(alternate));
                out.push(self.if_else(self.read(&test), consequent, Some(alternate)));
            }
            Expression::UnaryExpression(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.truthiness_into(unary.unbox().argument, flag, out);
                let flipped = Expression::new_unary_expression(
                    SPAN,
                    UnaryOperator::LogicalNot,
                    self.read(flag),
                    &self.builder,
                );
                out.push(self.assign_flag(flag, flipped));
            }
            leaf => {
                let twice = Expression::new_unary_expression(
                    SPAN,
                    UnaryOperator::LogicalNot,
                    self.not(leaf),
                    &self.builder,
                );
                out.push(self.assign_flag(flag, twice));
            }
        }
    }

    /// The statement that replaces an expression statement holding a comma list.
    fn list(&self, statement: &mut ExpressionStatement<'a>) -> Option<Statement<'a>> {
        if !matches!(statement.expression, Expression::SequenceExpression(_)) {
            return None;
        }
        let expression = std::mem::replace(
            &mut statement.expression,
            Expression::new_null_literal(SPAN, &self.builder),
        );
        let statements = elements(expression)
            .into_iter()
            .map(|element| self.statement_of(element))
            .collect();
        Some(self.block(statements))
    }

    /// An `if` whose test runs a comma list conditionally, as a flag and an `if` on it. Why a
    /// flag here: a branch with an own `break` or `continue` cannot sit in a labelled block, and
    /// the flag drops the narrowing a left operand gives the right operand and the branches.
    fn if_with_flag(&mut self, each: &mut IfStatement<'a>) -> Statement<'a> {
        let (flag, declaration) = self.declare_flag("test", false);
        let mut statements = vec![declaration];
        let test = self.take_expression(&mut each.test);
        self.truthiness_into(test, &flag, &mut statements);
        let consequent = self.take_statement(&mut each.consequent);
        let alternate = each.alternate.take();
        statements.push(self.if_else(self.read(&flag), consequent, alternate));
        self.block(statements)
    }

    fn take_expression(&self, expression: &mut Expression<'a>) -> Expression<'a> {
        std::mem::replace(
            expression,
            Expression::new_null_literal(SPAN, &self.builder),
        )
    }

    fn take_statement(&self, statement: &mut Statement<'a>) -> Statement<'a> {
        std::mem::replace(
            statement,
            Statement::new_empty_statement(SPAN, &self.builder),
        )
    }

    /// An `if` whose test runs a comma list conditionally. Each operand becomes a jump out of
    /// labelled blocks that leave the later operands and the branches in the position the
    /// original test gave them, so a narrowing a left operand makes still holds there, and each
    /// branch is written once.
    fn rewrite_if(&mut self, each: &mut IfStatement<'a>) -> Option<Statement<'a>> {
        if !has_conditional_sequence(&each.test) {
            return None;
        }
        let jumps_out = |statement: &Statement<'_>| super::labeled_blocks::has_own_jump(statement);
        if jumps_out(&each.consequent) || each.alternate.as_ref().is_some_and(jumps_out) {
            return Some(self.if_with_flag(each));
        }
        let no = self.fresh("test");
        let done = each.alternate.as_ref().map(|_| self.fresh("test"));
        let mut inside = std::vec::Vec::new();
        let test = self.take_expression(&mut each.test);
        self.jumps(test, &Target::Fall, &Target::Break(no.clone()), &mut inside);
        let consequent = self.take_statement(&mut each.consequent);
        inside.push(self.block(vec![consequent]));
        if let Some(done) = &done {
            inside.push(self.break_to(Some(done)));
        }
        let mut statements = vec![self.labeled(&no, inside)];
        if let (Some(done), Some(alternate)) = (done, each.alternate.take()) {
            statements.push(self.block(vec![alternate]));
            statements = vec![self.labeled(&done, statements)];
        }
        Some(self.block(statements))
    }

    /// The statements that leave a loop when `test` is false, and the label the loop needs for
    /// them. A test with a comma list on the right of `&&`/`||` or in a branch of `?:` exits by
    /// `break` to the loop's label, so that no labelled block holds the loop body, whose own
    /// `break` and `continue` would be captured by it (see `labeled_blocks.rs`), and what a left
    /// operand narrows still holds for the later operands and the body.
    fn exit(
        &mut self,
        test: Expression<'a>,
        labels: &[String],
    ) -> (std::vec::Vec<Statement<'a>>, Option<String>) {
        if has_conditional_sequence(&test) {
            let (target, fresh) = match labels.first() {
                Some(first) => (first.clone(), None),
                None => {
                    let fresh = self.fresh("test");
                    (fresh.clone(), Some(fresh))
                }
            };
            let mut out = std::vec::Vec::new();
            self.jumps(test, &Target::Fall, &Target::Break(target), &mut out);
            (out, fresh)
        } else {
            let exit = self.if_else(self.not(test), self.break_to(None), None);
            (vec![exit], None)
        }
    }

    /// A `for` whose init, update or test holds a comma list, rewritten in place.
    fn rewrite_for(
        &mut self,
        each: &mut ForStatement<'a>,
        labels: &[String],
    ) -> Option<Rewritten<'a>> {
        let init_sequence = matches!(&each.init, Some(ForStatementInit::SequenceExpression(_)));
        let update_sequence = matches!(&each.update, Some(Expression::SequenceExpression(_)));
        let test_sequence = each.test.as_ref().is_some_and(has_sequence);
        if !init_sequence && !update_sequence && !test_sequence {
            return None;
        }
        if !init_sequence && !update_sequence {
            // Why the header stays: a `let` of the header is a binding per iteration, which a
            // declaration moved in front of the loop would lose for closures that capture it.
            let test = each.test.take()?;
            let (mut inside, fresh) = self.exit(test, labels);
            inside.push(self.take_statement(&mut each.body));
            each.body = self.block(inside);
            return Some(Rewritten {
                before: std::vec::Vec::new(),
                fresh,
            });
        }
        let mut before = std::vec::Vec::new();
        match each.init.take() {
            Some(ForStatementInit::VariableDeclaration(declaration))
                if declaration.kind != VariableDeclarationKind::Var =>
            {
                each.init = Some(ForStatementInit::VariableDeclaration(declaration));
            }
            Some(ForStatementInit::VariableDeclaration(declaration)) => {
                before.push(Statement::VariableDeclaration(declaration));
            }
            Some(other) => {
                for element in elements(other.into_expression()) {
                    before.push(self.statement_of(element));
                }
            }
            None => {}
        }
        let (flag, declaration) = self.declare_flag("first", true);
        before.push(declaration);
        let updates: std::vec::Vec<Statement<'a>> = each
            .update
            .take()
            .map(|update| {
                elements(update)
                    .into_iter()
                    .map(|element| self.statement_of(element))
                    .collect()
            })
            .unwrap_or_default();
        let started = self.assign_flag(
            &flag,
            Expression::new_boolean_literal(SPAN, false, &self.builder),
        );
        let (started, updates) = (self.block(vec![started]), self.block(updates));
        let mut inside = vec![self.if_else(self.read(&flag), started, Some(updates))];
        let mut fresh = None;
        if let Some(test) = each.test.take() {
            let (exit, label) = self.exit(test, labels);
            inside.extend(exit);
            fresh = label;
        }
        inside.push(self.take_statement(&mut each.body));
        each.body = self.block(inside);
        Some(Rewritten { before, fresh })
    }

    /// The loop that replaces `while (t) body`, or `do body while (t)`, whose test holds a comma
    /// list, with what goes in front of it.
    fn rewrite_while(
        &mut self,
        statement: &mut Statement<'a>,
        labels: &[String],
    ) -> Option<Rewritten<'a>> {
        let (span, test, body, repeat) = match statement {
            Statement::WhileStatement(each) if has_sequence(&each.test) => (
                each.span,
                self.take_expression(&mut each.test),
                self.take_statement(&mut each.body),
                false,
            ),
            Statement::DoWhileStatement(each) if has_sequence(&each.test) => (
                each.span,
                self.take_expression(&mut each.test),
                self.take_statement(&mut each.body),
                true,
            ),
            _ => return None,
        };
        let (exit, fresh) = self.exit(test, labels);
        let mut before = std::vec::Vec::new();
        let mut inside = std::vec::Vec::new();
        if repeat {
            // The test runs from the second iteration on.
            let (flag, declaration) = self.declare_flag("first", true);
            before.push(declaration);
            let started = self.assign_flag(
                &flag,
                Expression::new_boolean_literal(SPAN, false, &self.builder),
            );
            let (started, exit) = (self.block(vec![started]), self.block(exit));
            inside.push(self.if_else(self.read(&flag), started, Some(exit)));
        } else {
            inside.extend(exit);
        }
        inside.push(body);
        *statement =
            Statement::new_for_statement(span, None, None, None, self.block(inside), &self.builder);
        Some(Rewritten { before, fresh })
    }

    /// The statement that replaces a loop, or a chain of labels on one.
    fn replace_loop(&mut self, statement: &mut Statement<'a>) -> Option<Statement<'a>> {
        let mut labels = std::vec::Vec::new();
        let mut inner = &mut *statement;
        while let Statement::LabeledStatement(labeled) = inner {
            labels.push(labeled.label.name.as_str().to_owned());
            inner = &mut labeled.body;
        }
        let rewritten = match inner {
            Statement::ForStatement(each) => self.rewrite_for(each, &labels)?,
            Statement::WhileStatement(_) | Statement::DoWhileStatement(_) => {
                self.rewrite_while(inner, &labels)?
            }
            _ => return None,
        };
        let Rewritten { mut before, fresh } = rewritten;
        let mut result = self.take_statement(statement);
        if let Some(label) = fresh {
            let label = LabelIdentifier::new(SPAN, self.atom(&label), &self.builder);
            result = Statement::new_labeled_statement(SPAN, label, result, &self.builder);
        }
        if before.is_empty() {
            return Some(result);
        }
        before.push(result);
        Some(self.block(before))
    }
}

impl<'a> VisitMut<'a> for Sequences<'a> {
    fn visit_statement(&mut self, statement: &mut Statement<'a>) {
        // The statement is rewritten before its children are visited: a label has to find the loop
        // it names, which a rewritten loop inside it would hide.
        let replacement = match statement {
            Statement::ExpressionStatement(each) => self.list(each),
            Statement::IfStatement(each) => self.rewrite_if(each),
            Statement::ForStatement(_)
            | Statement::WhileStatement(_)
            | Statement::DoWhileStatement(_)
            | Statement::LabeledStatement(_) => self.replace_loop(statement),
            _ => None,
        };
        if let Some(replacement) = replacement {
            *statement = replacement;
            self.rewritten = true;
        }
        walk_mut::walk_statement(self, statement);
    }
}
