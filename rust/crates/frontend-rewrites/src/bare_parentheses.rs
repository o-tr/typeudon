//! Parentheses around a name or `this` wherever it is read, and around a key that is a string
//! or numeric literal or a name in square brackets, blanked before the type check.
//!
//! `(this).items`, `(this).items[0]` and `(run)(1)` are `this.items`, `this.items[0]` and
//! `run(1)`, and `(a.f)(1)` is `a.f(1)`: parentheses around a reference do not change what it
//! names or what a call of it receives. Why here and not in each stage that reads a receiver or a callee: the checker, the
//! function-value stages and the lowering each match a bare `this` or a bare name, and one text
//! rewrite gives all of them the form they already read. Why not other parentheses: a comma, an
//! assertion or an optional chain inside them is not transparent (`(a?.f)()` calls `undefined`
//! where `a` is absent, `a?.f()` does not). Why a space and not a
//! deletion: the text keeps its length, so every position a later stage reports is a position in
//! the author's file, and a keyword before the parenthesis (`return(run)()`) stays a token of its
//! own.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;

/// A rule of the syntax phase: records the parentheses to blank. A source that does not parse is
/// left to the stages that report the author's syntax errors with spans.
pub fn collect(syntax: &Syntax<'_>, edits: &mut Edits) {
    let mut found = Receivers {
        source: syntax.program.source_text,
        ..Receivers::default()
    };
    found.visit_program(&syntax.program);
    // A name met through its parent and again as a parenthesized expression of its own is
    // blanked once.
    found.removed.sort_unstable();
    found.removed.dedup();
    for at in found.removed {
        edits.blank(at);
    }
}

#[derive(Default)]
struct Receivers<'s> {
    source: &'s str,
    /// The offsets of the parentheses to blank.
    removed: Vec<usize>,
}

/// Whether the member expression still reads as one without the parentheses at the start of a
/// statement or of an arrow body, where `{`, `function`, `class` and `let [` begin something else.
fn starts_an_expression(mut member: &Expression<'_>) -> bool {
    loop {
        member = match member {
            Expression::StaticMemberExpression(member) => &member.object,
            Expression::ComputedMemberExpression(member) => &member.object,
            Expression::PrivateFieldExpression(member) => &member.object,
            Expression::CallExpression(call) => &call.callee,
            // `let` names no binding in a module, so `let [` cannot arise.
            Expression::Identifier(_)
            | Expression::ThisExpression(_)
            | Expression::Super(_)
            | Expression::ParenthesizedExpression(_) => return true,
            _ => return false,
        };
    }
}

impl Receivers<'_> {
    fn broken(&self, open: u32, inner: u32) -> bool {
        self.source[open as usize..inner as usize].contains(['\n', '\r', '\u{2028}', '\u{2029}'])
    }

    /// Drops the parentheses around `expression` when what they wrap is `this` (`want_this`) or a
    /// name, however deeply they nest.
    fn unwrap(&mut self, expression: &Expression<'_>, want_this: bool) {
        let mut layers = Vec::new();
        let mut inner = expression;
        while let Expression::ParenthesizedExpression(parenthesized) = inner {
            layers.push(parenthesized.span());
            inner = &parenthesized.expression;
        }
        let transparent = match inner {
            Expression::ThisExpression(_) => want_this,
            Expression::Identifier(_) => !want_this,
            Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::PrivateFieldExpression(_) => !want_this && starts_an_expression(inner),
            _ => false,
        };
        // A line break after the parenthesis would end a `return` in front of it.
        if transparent && !self.broken(expression.span().start, inner.span().start) {
            for span in layers {
                self.removed.push(span.start as usize);
                self.removed.push(span.end as usize - 1);
            }
        }
    }
}

impl Receivers<'_> {
    /// Within square brackets a line break cannot end a statement: `o[(key)]` names the
    /// same binding as `o[key]` even when written across lines. Leave expressions that
    /// do not end at a string or numeric literal or a name, including typed assertions, as
    /// written. Keep the literal itself and its original spelling for the consumer's checks.
    fn unwrap_key(&mut self, key: &Expression<'_>) {
        let mut layers = Vec::new();
        let mut inner = key;
        while let Expression::ParenthesizedExpression(parenthesized) = inner {
            layers.push(parenthesized.span());
            inner = &parenthesized.expression;
        }
        if matches!(
            inner,
            Expression::StringLiteral(_)
                | Expression::NumericLiteral(_)
                | Expression::Identifier(_)
        ) {
            for span in layers {
                self.removed.push(span.start as usize);
                self.removed.push(span.end as usize - 1);
            }
        }
    }
}

impl<'a> Visit<'a> for Receivers<'_> {
    /// A name or `this` in parentheses wherever it is read (`JSON.stringify((x))`,
    /// `(e) instanceof C`, `e instanceof (C)`): the parentheses change neither what it names nor
    /// its type, and a stage that matches an operand by its node kind sees the bare form.
    fn visit_parenthesized_expression(&mut self, parenthesized: &ParenthesizedExpression<'a>) {
        let mut layers = vec![parenthesized.span()];
        let mut inner = &parenthesized.expression;
        while let Expression::ParenthesizedExpression(next) = inner {
            layers.push(next.span());
            inner = &next.expression;
        }
        // Why a line break keeps the parentheses: `return (\n x)` blanked would end the statement
        // after `return`, and the same holds for `throw` and `yield`.
        let broken = self.broken(parenthesized.span().start, inner.span().start);
        if !broken
            && matches!(
                inner,
                Expression::ThisExpression(_) | Expression::Identifier(_)
            )
        {
            for span in layers {
                self.removed.push(span.start as usize);
                self.removed.push(span.end as usize - 1);
            }
        }
        walk::walk_parenthesized_expression(self, parenthesized);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        self.unwrap(&member.object, true);
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        self.unwrap(&member.object, true);
        self.unwrap_key(&member.expression);
        walk::walk_computed_member_expression(self, member);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        self.unwrap(&call.callee, false);
        walk::walk_call_expression(self, call);
    }
}
