//! A `const name = class { ... };` declaration is the class declaration `class name { ... };`.
//!
//! Why: the checker and the lowering identify a project class by a declaration node. An anonymous
//! class expression assigned to a `const` has the same inferred name (`name`), the same block
//! binding and the same construction as the declaration, so writing it as one lets a copied class
//! in a loop or generator body be lowered from the declaration identity. A named expression needs the checked
//! module binding and receiver proof before its lexical name can become a declaration.
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};

/// Returns `None` when no class expression is rewritten, so unchanged sources keep their text.
pub fn normalize(source: &str) -> Option<String> {
    let mut named = false;
    let local = crate::shared_parse::with(source, |syntax| {
        let syntax = syntax?;
        named = syntax.program.body.iter().any(|statement| {
            matches!(statement, Statement::VariableDeclaration(declaration)
                if declaration.declarations.iter().any(|binding| {
                    matches!(&binding.init, Some(Expression::ClassExpression(class)) if class.id.is_some())
                }))
        });
        let mut finder = Finder {
            source,
            edits: Vec::new(),
            generator: false,
            loops: 0,
        };
        finder.visit_program(&syntax.program);
        if finder.edits.is_empty() {
            return None;
        }
        finder.edits.sort_by_key(|(start, _, _)| *start);
        let mut output = String::new();
        let mut cursor = 0usize;
        for (start, end, text) in finder.edits {
            output.push_str(&source[cursor..start]);
            output.push_str(&text);
            cursor = end;
        }
        output.push_str(&source[cursor..]);
        Some(output)
    });
    if named {
        crate::check::class_expressions::normalize(local.as_deref().unwrap_or(source)).or(local)
    } else {
        local
    }
}

struct Finder<'s> {
    source: &'s str,
    edits: Vec<(usize, usize, String)>,
    /// Whether the innermost enclosing function is a generator.
    generator: bool,
    /// How many loops the innermost enclosing function is inside of.
    loops: usize,
}

impl<'a> Visit<'a> for Finder<'_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_syntax::scope::ScopeFlags) {
        let generator = std::mem::replace(&mut self.generator, function.generator);
        let loops = std::mem::replace(&mut self.loops, 0);
        walk::walk_function(self, function, flags);
        self.generator = generator;
        self.loops = loops;
    }

    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        let generator = std::mem::replace(&mut self.generator, false);
        let loops = std::mem::replace(&mut self.loops, 0);
        walk::walk_arrow_function_expression(self, arrow);
        self.generator = generator;
        self.loops = loops;
    }

    fn visit_for_statement(&mut self, statement: &ForStatement<'a>) {
        self.loops += 1;
        walk::walk_for_statement(self, statement);
        self.loops -= 1;
    }

    fn visit_for_in_statement(&mut self, statement: &ForInStatement<'a>) {
        self.loops += 1;
        walk::walk_for_in_statement(self, statement);
        self.loops -= 1;
    }

    fn visit_for_of_statement(&mut self, statement: &ForOfStatement<'a>) {
        self.loops += 1;
        walk::walk_for_of_statement(self, statement);
        self.loops -= 1;
    }

    fn visit_while_statement(&mut self, statement: &WhileStatement<'a>) {
        self.loops += 1;
        walk::walk_while_statement(self, statement);
        self.loops -= 1;
    }

    fn visit_do_while_statement(&mut self, statement: &DoWhileStatement<'a>) {
        self.loops += 1;
        walk::walk_do_while_statement(self, statement);
        self.loops -= 1;
    }

    fn visit_statement(&mut self, statement: &Statement<'a>) {
        if (self.generator || self.loops > 0)
            && let Statement::VariableDeclaration(declaration) = statement
            && declaration.kind == VariableDeclarationKind::Const
            && declaration.declarations.len() == 1
        {
            let declarator = &declaration.declarations[0];
            if let (BindingPattern::BindingIdentifier(id), Some(Expression::ClassExpression(class))) =
                (&declarator.id, &declarator.init)
                && class.id.is_none()
                && class.decorators.is_empty()
                && declarator.type_annotation.is_none()
            {
                let span = class.span;
                // An Oxc class expression's span starts at its `class` keyword.
                let text = &self.source[span.start as usize..span.end as usize];
                self.edits.push((
                    declaration.span.start as usize,
                    declaration.span.end as usize,
                    format!("class {} {};", id.name, &text[5..]),
                ));
                return;
            }
        }
        walk::walk_statement(self, statement);
    }
}
