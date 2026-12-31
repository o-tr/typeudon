//! Notation that breaks TypeScript's type safety, refused in the text the author wrote.
//!
//! Why here, at ingress, and not with the checks of the checked text: the linker and the
//! normalization write `!` themselves, and only the author's text can tell the two apart.
use crate::location::LineIndex;
use crate::shared_parse;
use anyhow::Result;
use oxc_ast::ast::TSNonNullExpression;
use oxc_ast_visit::{Visit, walk};
use tsrs_ast::{CommentDirectiveKind, SourceFileParseOptions};
use tsrs_core::ScriptKind;

/// Refuses `value!` and the directives that silence the checker
/// (`@ts-ignore`, `@ts-expect-error`, `@ts-nocheck`).
pub fn refuse(source: &str) -> Result<()> {
    shared_parse::with(source, |syntax| {
        // A text with syntax errors is refused by the stage that reports them.
        let Some(syntax) = syntax else {
            return Ok(());
        };
        let mut found = FirstAssertion(None);
        found.visit_program(&syntax.program);
        let Some((start, end)) = found.0 else {
            // A cheap prescreen, not the directive authority: ordinary comments
            // may mention a spelling, and strings or regexp literals are not comments.
            let might_contain_directive = syntax.program.comments.iter().any(|comment| {
                let text = &source[comment.span.start as usize..comment.span.end as usize];
                ["@ts-expect-error", "@ts-ignore", "@ts-nocheck"]
                    .iter()
                    .any(|name| text.to_ascii_lowercase().contains(name))
            });
            return if might_contain_directive {
                refuse_directive(source)
            } else {
                Ok(())
            };
        };
        let written = &source[start as usize..end as usize];
        let (line, column) = LineIndex::new(source)
            .position(source, start as usize)
            .unwrap_or_default();
        Err(typeudon_hir::Unsupported::reject_at(
            typeudon_hir::Origin { start, end },
            format!(
                "`{written}` at {line}:{column}: non-null assertions are unsupported because nothing proves the value is present; keep it in a variable and test it (`const item = items[i]; if (item !== undefined) {{ ... }}`), give a fallback (`items[i] ?? 0`), or declare a type that says the value is always there"
            ),
        ))
    })
}

fn refuse_directive(source: &str) -> Result<()> {
    // Use the same parser result the TypeScript checker uses to suppress diagnostics,
    // while the text is still authored. No source AST escapes this short-lived region.
    let region = tsrs_core::arena::Region::new_scratch(1 << 20);
    let _scope = region.enter();
    let file = tsrs_parser::parse_source_file_owned(
        SourceFileParseOptions {
            file_name: "/input.ts".to_owned(),
            ..Default::default()
        },
        source.to_owned(),
        ScriptKind::TS,
    );
    let comment = file.comment_directives.get().iter().find_map(|directive| {
        let name = match directive.kind {
            CommentDirectiveKind::ExpectError => "@ts-expect-error",
            CommentDirectiveKind::Ignore => "@ts-ignore",
            _ => return None,
        };
        let start = directive
            .loc
            .pos()
            .expect_source("an authored comment directive has a source position");
        Some((start, name))
    });
    // `@ts-nocheck` is a file pragma, not a comment directive; the last of it and `@ts-check` wins.
    let file_pragma = file
        .check_js_directive()
        .filter(|directive| !directive.enabled)
        .map(|directive| (directive.range.pos(), "@ts-nocheck"));
    let Some((start, name)) = file_pragma.or(comment) else {
        return Ok(());
    };
    let (line, column) = LineIndex::new(source)
        .position(source, start as usize)
        .unwrap_or_default();
    Err(typeudon_hir::Unsupported::reject_at(
        typeudon_hir::Origin {
            start,
            end: start + 1,
        },
        format!(
            "`{name}` at {line}:{column}: checker suppression directives are unsupported; remove it and address TypeScript diagnostics directly"
        ),
    ))
}

struct FirstAssertion(Option<(u32, u32)>);

impl<'a> Visit<'a> for FirstAssertion {
    fn visit_ts_non_null_expression(&mut self, assertion: &TSNonNullExpression<'a>) {
        self.0
            .get_or_insert((assertion.span.start, assertion.span.end));
        walk::walk_ts_non_null_expression(self, assertion);
    }
}
