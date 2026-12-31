//! The JavaScript of a program in which a helper holds the behaviour that built it.
//!
//! The IR is lowered from the erased program, which reads a member the helper no longer has, so
//! Node cannot run the JavaScript of that program. Node runs the held one: the normalized text,
//! stripped the way the host stage strips every other program (the declarations of the stub
//! modules, which the host provides, are dropped) and then without its types.
//!
//! Why not the stage that does this for other programs: it runs on the text the checker accepted,
//! and the checker rejects a helper that holds a behaviour, which is why the erasure exists.
use crate::check::CheckedSource;
use crate::tsnormalize;
use anyhow::{Result, ensure};
use oxc_allocator::{Allocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_semantic::Scoping;
use oxc_syntax::symbol::SymbolId;
use oxc_transformer::{TransformOptions, Transformer};
use std::collections::HashSet;
use std::path::Path;

/// The JavaScript of `program`, the held program after the normalization of the checked text.
pub fn javascript<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
    bindings: &tsnormalize::Bindings,
) -> Result<String> {
    tsnormalize::prepare_javascript(allocator, program, checked)?;
    // Why not `const_table_keys` as the other programs' JavaScript has: it would write `table["a-b"]`
    // reads as their literals and change the text of this program's JavaScript, which Node reads
    // the same either way.
    let mut host = HashSet::new();
    let statements = std::mem::replace(&mut program.body, ArenaVec::new_in(&allocator));
    for statement in statements {
        match statement {
            Statement::ImportDeclaration(import) => {
                if import.source.value.starts_with(crate::check::STUB_MODULES) {
                    for specifier in import.specifiers.iter().flatten() {
                        host.insert(specifier.local().symbol_id());
                    }
                } else {
                    program.body.push(Statement::ImportDeclaration(import));
                }
            }
            Statement::ExportDeclaration(export) => match export.unbox().declaration {
                Declaration::ClassDeclaration(class) => {
                    program.body.push(Statement::ClassDeclaration(class));
                }
                Declaration::FunctionDeclaration(function) => {
                    program.body.push(Statement::FunctionDeclaration(function));
                }
                _ => {}
            },
            other => program.body.push(other),
        }
    }
    Strip {
        scoping: &scoping,
        host: &host,
    }
    .visit_program(program);
    let options = TransformOptions::default();
    let transformed = Transformer::new(allocator, Path::new("input.ts"), &options)
        .build_with_scoping(scoping, program);
    ensure!(
        transformed.diagnostics.is_empty(),
        "Oxc transform: {:?}",
        transformed.diagnostics
    );
    tsnormalize::output::print_final(allocator, program, bindings)
}

struct Strip<'s> {
    scoping: &'s Scoping,
    /// The names the stub modules declare.
    host: &'s HashSet<SymbolId>,
}

impl Strip<'_> {
    /// Whether `expression` is a host declaration or a call of one: `@UdonBehaviour()`,
    /// `@SerializeField`, `extends TypeUdonBehaviour`.
    fn is_host(&self, expression: &Expression<'_>) -> bool {
        let callee = match expression {
            Expression::CallExpression(call) => &call.callee,
            other => other,
        };
        matches!(callee, Expression::Identifier(name)
            if self
                .scoping
                .get_reference(name.reference_id())
                .symbol_id()
                .is_some_and(|symbol| self.host.contains(&symbol)))
    }
}

impl<'a> VisitMut<'a> for Strip<'_> {
    fn visit_class(&mut self, class: &mut Class<'a>) {
        tsnormalize::host::erase_host_declarations(class, &|expression| self.is_host(expression));
        walk_mut::walk_class(self, class);
    }

    fn visit_property_definition(&mut self, property: &mut PropertyDefinition<'a>) {
        tsnormalize::host::erase_host_decorators(&mut property.decorators, &|expression| {
            self.is_host(expression)
        });
        walk_mut::walk_property_definition(self, property);
    }

    fn visit_method_definition(&mut self, method: &mut MethodDefinition<'a>) {
        tsnormalize::host::erase_host_decorators(&mut method.decorators, &|expression| {
            self.is_host(expression)
        });
        walk_mut::walk_method_definition(self, method);
    }
}
