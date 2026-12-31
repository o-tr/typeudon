//! `const it = g(args); for (const x of it) body`, where nothing else names `it`, written as the
//! loop over the call.
//!
//! Why: the passes that write out the body of a generator, or hold its iterator, read a loop over
//! the call. Which pairs are one is the checker's decision (`HeldIterators::looped`), which gives
//! the variable no type.
use super::*;
use oxc_ast_visit::{VisitMut, walk_mut};
use typeudon_frontend_registration::site::InstancePosition;

pub(super) fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> bool {
    let looped = &checked.held_iterators.looped;
    if looped.is_empty() {
        return false;
    }
    let mut pairs = Pairs { allocator, looped };
    pairs.visit_program(program);
    true
}

struct Pairs<'c, 'a> {
    allocator: &'a Allocator,
    looped: &'c HashSet<InstancePosition>,
}

impl<'a> Pairs<'_, 'a> {
    /// The call that `statement` starts a variable with that stands for it.
    fn call(&self, statement: &mut Statement<'a>) -> Option<Expression<'a>> {
        let Statement::VariableDeclaration(declaration) = statement else {
            return None;
        };
        let [declarator] = declaration.declarations.as_mut_slice() else {
            return None;
        };
        let BindingPattern::BindingIdentifier(id) = &declarator.id else {
            return None;
        };
        let stands = self
            .looped
            .contains(&InstancePosition::from_oxc(id.span.start));
        stands.then(|| declarator.init.take()).flatten()
    }
}

impl<'a> VisitMut<'a> for Pairs<'_, 'a> {
    fn visit_statements(&mut self, statements: &mut oxc_allocator::Vec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        let mut kept = oxc_allocator::Vec::with_capacity_in(statements.len(), &self.allocator);
        let mut call = None;
        for mut statement in statements.drain(..) {
            if let Some(started) = self.call(&mut statement) {
                call = Some(started);
                continue;
            }
            if let Some(call) = call.take()
                && let Statement::ForOfStatement(looped) = &mut statement
            {
                looped.right = call;
            }
            kept.push(statement);
        }
        *statements = kept;
    }
}
