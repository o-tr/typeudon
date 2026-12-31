//! `for (target of list)` and `for (key in record)`, where the loop assigns a target declared
//! elsewhere, written as a loop that declares its own constant and assigns it first:
//! `for (const t of list) { (target = t); body }`.
//!
//! Why here and not in the loop lowerings: every source a loop can walk (an array, its keys and
//! entries, a `Set`, a `Map`, a string, a generator) has its own lowering, and each binds a
//! declaration. One rewrite of the syntax gives all of them every target, with the checker's own
//! rules for the assignment. Why the block around the body: a body that declares the target's name
//! again declares it inside the block the author wrote, so the assignment still names the target.
use crate::shared_parse::Syntax;
use crate::syntax_edits::Edits;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::{GetSpan, Span};

/// Which loop the header is of.
#[derive(Clone, Copy)]
enum Head {
    Of,
    Await,
    In,
}

/// The name of the constant of the loop at `start`, which no other loop begins at.
fn constant(start: u32) -> String {
    format!("__tu_of_{start}")
}

/// A rule of the syntax phase. Returns whether it changed the text, which shifts the offsets
/// after each edit (the line numbers stay).
pub fn collect(syntax: &Syntax<'_>, edits: &mut Edits) -> bool {
    let mut targets = Targets {
        source: syntax.program.source_text,
        edits,
        found: false,
    };
    targets.visit_program(&syntax.program);
    targets.found
}

struct Targets<'s, 'e> {
    source: &'s str,
    edits: &'e mut Edits,
    found: bool,
}

impl Targets<'_, '_> {
    /// `head` opens the loop up to its source: the whole header before it is replaced, with the
    /// parentheses that may be written around the target and that its span leaves out.
    fn declare(
        &mut self,
        head: Head,
        statement: Span,
        left: &ForStatementLeft<'_>,
        right: Span,
        body: &Statement<'_>,
    ) {
        if matches!(left, ForStatementLeft::VariableDeclaration(_)) {
            return;
        }
        let at = |span: Span| span.start as usize..span.end as usize;
        let target = &self.source[at(left.span())];
        let name = constant(statement.start);
        let header = statement.start as usize..right.start as usize;
        // The lines of the header around the target are kept, and the target takes its own
        // with it, so that later ones keep their numbers.
        let around = [
            header.start..left.span().start as usize,
            left.span().end as usize..header.end,
        ];
        let lines = around
            .into_iter()
            .flat_map(|part| self.source[part].chars())
            .filter(char::is_ascii_control)
            .collect::<String>();
        // Why the parentheses only around a target that is no pattern: they keep those of an
        // assertion, which the span leaves out, and no pattern may have them.
        let target = if matches!(
            left,
            ForStatementLeft::ArrayAssignmentTarget(_)
                | ForStatementLeft::ObjectAssignmentTarget(_)
        ) {
            target.to_owned()
        } else {
            format!("({target})")
        };
        let (opening, keyword) = match head {
            Head::Of => ("for", "of"),
            Head::Await => ("for await", "of"),
            Head::In => ("for", "in"),
        };
        let body = at(body.span());
        self.edits
            .rewrite(header, format!("{opening} (const {name} {keyword} {lines}"));
        self.edits
            .rewrite(body.start..body.start, format!("{{ ({target} = {name}); "));
        self.edits.rewrite(body.end..body.end, " }".to_owned());
        self.found = true;
    }
}

impl<'a> Visit<'a> for Targets<'_, '_> {
    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        let head = if statement.r#await {
            Head::Await
        } else {
            Head::Of
        };
        self.declare(
            head,
            statement.span,
            &statement.left,
            statement.right.span(),
            &statement.body,
        );
        walk::walk_for_of_statement(self, statement);
    }

    fn visit_for_in_statement(&mut self, statement: &ForInStatement<'a>) {
        self.declare(
            Head::In,
            statement.span,
            &statement.left,
            statement.right.span(),
            &statement.body,
        );
        walk::walk_for_in_statement(self, statement);
    }
}
