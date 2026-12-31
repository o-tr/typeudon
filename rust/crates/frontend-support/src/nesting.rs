//! Ingress limit on syntax-tree nesting. Every later stage recurses on the native stack, so a
//! source nested deeper than the compile thread's stack allows would abort the process instead of
//! producing a diagnostic.
use anyhow::Result;
use oxc_ast::ast::Program;
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;

/// There is deliberately no bound before parsing. The Oxc parser recurses too, but a lexical
/// pre-scan would have to cover every recursive shape (brackets, unary chains, arrow chains) to
/// mean anything, and the compile stack already holds the parser to about 250,000 levels of one
/// repeated token, a source of half a megabyte that no idiomatic program resembles.
///
/// Deep enough for any hand-written program, shallow enough that the compile thread's stack
/// (`typeudon_rust_spike::COMPILE_STACK_BYTES`) holds every stage's frames at this depth.
pub const MAX_NESTING: usize = 1000;

/// What one level of nesting costs, in units that let a left-associative chain cost less.
const LEVEL: usize = 4;

/// A link of a left-associative chain (`a + b + c`, `a && b && c`) costs a quarter of a level.
/// Every stage recurses over such a chain too, but its frames are the smallest of any syntax
/// shape (a binary expression reads its operands and returns), and nothing but this limit bounds
/// it. Long left-associative chains are ordinary TypeScript expressions, but allowing unlimited
/// depth risks exhausting the compiler's stack. The lower weight admits longer chains while
/// retaining a margin below the stack capacity.
const CHAIN_LINK: usize = 1;

/// How much the node costs: only a binary or logical expression that has another as its left
/// operand is a chain link.
fn weight(node: oxc_ast::AstKind<'_>) -> usize {
    use oxc_ast::AstKind;
    use oxc_ast::ast::Expression;
    let is_chain = |left: &Expression<'_>| {
        matches!(
            left,
            Expression::BinaryExpression(_) | Expression::LogicalExpression(_)
        )
    };
    match node {
        AstKind::BinaryExpression(binary) if is_chain(&binary.left) => CHAIN_LINK,
        AstKind::LogicalExpression(logical) if is_chain(&logical.left) => CHAIN_LINK,
        _ => LEVEL,
    }
}

pub fn ensure_shallow(program: &Program<'_>) -> Result<()> {
    struct Depth {
        current: usize,
        exceeded: Option<oxc_span::Span>,
    }
    impl<'a> Visit<'a> for Depth {
        // Once the limit is passed nothing further down can change the verdict, so the walk stops
        // descending instead of recursing through the rest of an arbitrarily deep tree. Every
        // recursive shape reaches one of these dispatch points (a qualified type name recurses inside one `TSType`, so it needs its own).
        fn visit_expression(&mut self, it: &oxc_ast::ast::Expression<'a>) {
            if self.exceeded.is_none() {
                walk::walk_expression(self, it);
            }
        }
        fn visit_statement(&mut self, it: &oxc_ast::ast::Statement<'a>) {
            if self.exceeded.is_none() {
                walk::walk_statement(self, it);
            }
        }
        fn visit_ts_type(&mut self, it: &oxc_ast::ast::TSType<'a>) {
            if self.exceeded.is_none() {
                walk::walk_ts_type(self, it);
            }
        }
        fn visit_binding_pattern(&mut self, it: &oxc_ast::ast::BindingPattern<'a>) {
            if self.exceeded.is_none() {
                walk::walk_binding_pattern(self, it);
            }
        }
        fn visit_ts_type_name(&mut self, it: &oxc_ast::ast::TSTypeName<'a>) {
            if self.exceeded.is_none() {
                walk::walk_ts_type_name(self, it);
            }
        }
        fn visit_assignment_target(&mut self, it: &oxc_ast::ast::AssignmentTarget<'a>) {
            if self.exceeded.is_none() {
                walk::walk_assignment_target(self, it);
            }
        }
        fn enter_node(&mut self, node: oxc_ast::AstKind<'a>) {
            self.current += weight(node);
            if self.current > MAX_NESTING * LEVEL && self.exceeded.is_none() {
                self.exceeded = Some(node.span());
            }
        }
        fn leave_node(&mut self, node: oxc_ast::AstKind<'a>) {
            self.current -= weight(node);
        }
    }
    let mut depth = Depth {
        current: 0,
        exceeded: None,
    };
    depth.visit_program(program);
    match depth.exceeded {
        Some(span) => Err(crate::check::unsupported(
            format!("syntax nesting deeper than {MAX_NESTING} levels"),
            span,
        )),
        None => Ok(()),
    }
}

/// The same limit for a caller-supplied source string, which never passes through the loader.
pub fn ensure_source_shallow(source: &str) -> Result<()> {
    crate::shared_parse::with(source, |syntax| {
        // A source that does not parse is reported by the stage that owns that diagnostic.
        let Some(syntax) = syntax else {
            return Ok(());
        };
        ensure_shallow(&syntax.program)
    })
}
