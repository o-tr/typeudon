//! `for await` over a generator: the expansion of the `for...of` with the reaction jobs ECMAScript
//! takes for the iterator that wraps the generator. A step, the one that finds the end included,
//! takes two jobs. Leaving the loop early closes the generator, which runs its `finally` blocks
//! and then takes its own jobs. A step that throws takes one.

use super::{Make, PREFIX};
use oxc_ast::ast::{Expression, NumberBase, Statement};
use oxc_span::SPAN;

pub(super) struct ForAwait {
    /// Set while the loop body runs: a way out of it closes the generator.
    closing: String,
    /// Set once the generator, or a `break` of the body, has left the expansion.
    ended: String,
    /// What a `continue` of the body leaves, so that the flag is put back.
    pub(super) step: String,
    /// Set when a `finally` of the generator threw: closing it then takes one job.
    failed: Option<String>,
}

impl ForAwait {
    pub(super) fn new(number: usize, throwing: bool) -> Self {
        Self {
            closing: format!("{PREFIX}{number}_a_closing"),
            ended: format!("{PREFIX}{number}_a_ended"),
            step: format!("{PREFIX}{number}_a_step"),
            failed: throwing.then(|| format!("{PREFIX}{number}_a_failed")),
        }
    }

    pub(super) fn flags(&self) -> impl std::iter::Iterator<Item = String> {
        [&self.closing, &self.ended]
            .into_iter()
            .chain(&self.failed)
            .cloned()
    }

    pub(super) fn failed(&self) -> Option<&str> {
        self.failed.as_deref()
    }

    /// The loop body with the waits of its step before it.
    pub(super) fn step<'a>(&self, make: &Make<'_, 'a>, body: Statement<'a>) -> Statement<'a> {
        make.block([
            make.assign(&self.closing, true),
            wait(make),
            wait(make),
            make.labeled(&self.step, body),
            make.assign(&self.closing, false),
        ])
    }

    /// The expansion with the waits that follow it.
    pub(super) fn wrap<'a>(
        &self,
        make: &Make<'_, 'a>,
        mut expansion: std::vec::Vec<Statement<'a>>,
    ) -> std::vec::Vec<Statement<'a>> {
        expansion.push(make.assign(&self.ended, true));
        let second = match &self.failed {
            Some(failed) => make.branch(make.not(failed), wait(make), None),
            None => wait(make),
        };
        let abrupt = make.branch(
            make.read(&self.closing),
            make.block([wait(make), second]),
            Some(make.branch(make.not(&self.ended), make.block([wait(make)]), None)),
        );
        let mut statements: std::vec::Vec<_> =
            self.flags().map(|flag| make.declare(&flag)).collect();
        statements.extend([
            make.guard(expansion, [abrupt]),
            make.branch(
                make.not(&self.closing),
                make.block([wait(make), wait(make)]),
                None,
            ),
        ]);
        statements
    }
}

/// `await 0;`: one job.
fn wait<'a>(make: &Make<'_, 'a>) -> Statement<'a> {
    let nothing =
        Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, make.builder);
    Statement::new_expression_statement(
        SPAN,
        Expression::new_await_expression(SPAN, nothing, make.builder),
        make.builder,
    )
}
