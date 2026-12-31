//! What a text rewrite that moves a function body must establish, shared by the rewrites that
//! move one.
//!
//! A rewrite is accepted for the preconditions its own `normalize` establishes on the syntax and
//! the scopes. That the rewritten text type-checks says only that it is
//! well-formed: `a - b` and `b - a` both check. Why one module: each rewrite re-derived "reads
//! nothing that changes meaning at the target" and the derivations disagreed (`new.target` was
//! missing from two of them).
//!
//! A body that moves must not read what its place gives it: `this`, `super`, `arguments` and
//! `new.target` mean something else in the function it moves into.
use oxc_ast::ast::*;
use oxc_ast_visit::Visit;

/// Whether code reads `this`, `super`, `arguments` or `new.target`.
#[derive(Default)]
pub struct Receiver {
    pub found: bool,
    /// `this` is the same object at the target (a method written as the field of its instance).
    pub allow_this: bool,
}

impl<'a> Visit<'a> for Receiver {
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.found |= !self.allow_this;
    }
    fn visit_super(&mut self, _: &Super) {
        self.found = true;
    }
    fn visit_new_target(&mut self, _: &NewTarget) {
        self.found = true;
    }
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        if identifier.name == "arguments" {
            self.found = true;
        }
    }
}
