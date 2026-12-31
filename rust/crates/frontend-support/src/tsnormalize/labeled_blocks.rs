//! A labeled block as the loop that runs once.
//!
//! `label: { ...; break label; ... }` is `label: do { ...; break label; ... } while (false);`:
//! `break label` leaves the block in both, and the labeled loop is what the lowering of
//! `break label` already understands. Why only a block with no unlabeled `break` or `continue`
//! of its own: inside the loop, such a jump would leave the loop that runs once instead of the
//! enclosing loop or switch it names in the block, so a block that has one is left as written.
//! A jump inside a loop or switch nested in the block (and a function's own) is that
//! construct's, so it does not count. The loop adds no scope: the block keeps its own.
use oxc_allocator::Allocator;
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_ast_visit::{VisitMut, walk_mut};
use typeudon_frontend_registration::completions::{self, ExitKind};

/// Returns whether any block was rewritten.
pub fn normalize<'a>(allocator: &'a Allocator, program: &mut Program<'a>) -> bool {
    let mut blocks = Blocks {
        builder: AstBuilder::new(allocator),
        rewritten: false,
    };
    blocks.visit_program(program);
    blocks.rewritten
}

struct Blocks<'a> {
    builder: AstBuilder<'a>,
    rewritten: bool,
}

impl<'a> VisitMut<'a> for Blocks<'a> {
    fn visit_labeled_statement(&mut self, labeled: &mut LabeledStatement<'a>) {
        walk_mut::walk_labeled_statement(self, labeled);
        let Statement::BlockStatement(block) = &labeled.body else {
            return;
        };
        // Why `continue` with the block's own label counts: it is invalid for a block, and the
        // loop it becomes would make it valid, so such a block is left for the checker to reject.
        let label = labeled.label.name.as_str();
        if completions::of_statements(&block.body)
            .exits
            .iter()
            .any(|exit| match (exit.kind, exit.label) {
                (ExitKind::Return, _) => false,
                (_, None) => true,
                (kind, Some(to)) => kind == ExitKind::Continue && to == label,
            })
        {
            return;
        }
        let span = block.span;
        let body = std::mem::replace(
            &mut labeled.body,
            Statement::new_empty_statement(span, &self.builder),
        );
        let test = Expression::new_boolean_literal(span, false, &self.builder);
        labeled.body = Statement::new_do_while_statement(span, body, test, &self.builder);
        self.rewritten = true;
    }
}

/// Whether the statement holds an unlabeled `break` or `continue` of its own, which a block made
/// from it would capture.
pub fn has_own_jump(statement: &Statement<'_>) -> bool {
    completions::of_statement(statement)
        .exits
        .iter()
        .any(|exit| exit.kind != ExitKind::Return && exit.label.is_none())
}
