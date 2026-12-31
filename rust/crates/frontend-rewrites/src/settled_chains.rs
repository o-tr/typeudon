//! `?.` on a `const` that holds a literal or a new object, blanked before the type check.
//!
//! Such a binding is never `null` or `undefined`, so `re?.exec(text)` is `re.exec(text)`. Why
//! before the check: the transform that follows spells an optional chain as a test of a
//! temporary, which no later stage reads as the member call the author wrote. Why only a binding
//! without an annotation: TypeScript does not carry the narrowing of `const a: T | null` into
//! every function, where the dot access would be an error that the author's `?.` is not.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;
use std::collections::HashSet;

/// A rule of the syntax phase: the text without those marks, of the same width, or `None` when
/// there is none to blank.
pub fn rewrite(source: &str) -> Option<String> {
    if !source.contains("?.") {
        return None;
    }
    crate::shared_parse::with(source, |syntax| {
        let mut edits = Edits::default();
        collect(syntax?, &mut edits);
        edits.apply(source)
    })
}

fn collect(syntax: &Syntax<'_>, edits: &mut Edits) {
    let Some(scoping) = syntax.scoping() else {
        return;
    };
    let mut settled = Settled::default();
    settled.visit_program(&syntax.program);
    if settled.0.is_empty() {
        return;
    }
    Accesses {
        source: syntax.program.source_text,
        comments: &syntax.program.comments,
        scoping,
        settled: settled.0,
        edits,
    }
    .visit_program(&syntax.program);
}

/// The `const` bindings that start as a value that is not `null` or `undefined`.
#[derive(Default)]
struct Settled(HashSet<SymbolId>);

impl<'a> Visit<'a> for Settled {
    fn visit_variable_declaration(&mut self, declaration: &VariableDeclaration<'a>) {
        if declaration.kind == VariableDeclarationKind::Const && !declaration.declare {
            for declarator in &declaration.declarations {
                if let BindingPattern::BindingIdentifier(id) = &declarator.id
                    && declarator.type_annotation.is_none()
                    && matches!(
                        declarator
                            .init
                            .as_ref()
                            .map(Expression::without_parentheses),
                        Some(
                            Expression::RegExpLiteral(_)
                                | Expression::ObjectExpression(_)
                                | Expression::ArrayExpression(_)
                                | Expression::StringLiteral(_)
                                | Expression::TemplateLiteral(_)
                                | Expression::NewExpression(_)
                                | Expression::FunctionExpression(_)
                                | Expression::ArrowFunctionExpression(_)
                        )
                    )
                {
                    self.0.extend(id.symbol_id.get());
                }
            }
        }
        walk::walk_variable_declaration(self, declaration);
    }
}

struct Accesses<'s, 'e> {
    source: &'s str,
    comments: &'s [Comment],
    scoping: &'s Scoping,
    settled: HashSet<SymbolId>,
    edits: &'e mut Edits,
}

impl Accesses<'_, '_> {
    /// Blanks the `?.` after `object`, keeping the dot of a member name.
    fn settle(&mut self, object: &Expression<'_>, keeps_dot: bool) {
        let Expression::Identifier(id) = object.without_parentheses() else {
            return;
        };
        let held = id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            .is_some_and(|symbol| self.settled.contains(&symbol));
        if !held {
            return;
        }
        let from = object.span().end as usize;
        let Some(at) = self.source[from..]
            .match_indices("?.")
            .map(|(at, _)| from + at)
            .find(|at| {
                !self.comments.iter().any(|comment| {
                    (comment.span.start as usize..comment.span.end as usize).contains(at)
                })
            })
        else {
            return;
        };
        self.edits.blank(at);
        if !keeps_dot {
            self.edits.blank(at + 1);
        }
    }
}

impl<'a> Visit<'a> for Accesses<'_, '_> {
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if member.optional {
            self.settle(&member.object, true);
        }
        walk::walk_static_member_expression(self, member);
    }

    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if member.optional {
            self.settle(&member.object, false);
        }
        walk::walk_computed_member_expression(self, member);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if call.optional {
            self.settle(&call.callee, false);
        }
        walk::walk_call_expression(self, call);
    }
}
