//! Project declarations that merge into a library or SDK declaration, refused at ingress.
//!
//! Why every merge and not the ones a diagnostic would report: the compiler trusts the declared
//! library types, the libraries themselves are not checked, and even an added member types a value
//! the runtime does not have.
use crate::files::GlobalPosition as _;
use crate::tsrs_session::OwnedProgram;
use tsrs_ast::{Kind, Node};
use tsrs_core::P;
use tsrs_core::context::Context;

/// A project declaration whose symbol also has a declaration outside the project.
pub struct LibraryMerge {
    pub file_name: String,
    /// The declared name, in the offsets of the program.
    pub start: u32,
    pub end: u32,
    name: String,
}

impl LibraryMerge {
    /// The refusal of this declaration, written at `line`:`column` of its file.
    pub fn refusal(&self, line: u32, column: u32, start: u32, end: u32) -> anyhow::Error {
        let name = &self.name;
        typeudon_hir::Unsupported::reject_at(
            typeudon_hir::Origin { start, end },
            format!(
                "`{name}` at {line}:{column}: merging a declaration into a TypeScript library or SDK declaration is unsupported because the compiler relies on those types; declare your own type under a new name in a module (a file with `import` or `export`), or write a function that takes the value"
            ),
        )
    }
}

/// The first such declaration of the files named `project`, which are all the project's files
/// in `program`.
pub fn first_library_merge(
    program: &OwnedProgram,
    ctx: &Context,
    project: &[String],
) -> Option<LibraryMerge> {
    for file_name in project {
        // A file the program did not load declares nothing in it.
        let Some(file) = program.get_source_file(file_name) else {
            continue;
        };
        let mut checker = program.get_type_checker_for_file(ctx, file);
        // Only the nodes that declare into the scope of a file, a namespace or an augmentation.
        let mut pending: Vec<P<Node>> = file.as_node().statements().iter().rev().copied().collect();
        while let Some(node) = pending.pop() {
            let inside = matches!(
                node.kind(),
                Kind::ModuleDeclaration
                    | Kind::ModuleBlock
                    | Kind::VariableStatement
                    | Kind::VariableDeclarationList
                    | Kind::VariableDeclaration
                    | Kind::ObjectBindingPattern
                    | Kind::ArrayBindingPattern
                    | Kind::BindingElement
            );
            if inside {
                let first = pending.len();
                node.for_each_child(&mut |child| {
                    pending.push(child);
                    false
                });
                pending[first..].reverse();
            }
            // `declare global` names no symbol of its own; its statements are what merges.
            if tsrs_ast::is_global_scope_augmentation(node) {
                continue;
            }
            let (Some(symbol), Some(name)) = (node.symbol(), node.name()) else {
                continue;
            };
            let merged = checker.get_merged_symbol_exported(symbol);
            let outside = merged.declarations().iter().any(|&declaration| {
                tsrs_ast::get_source_file_of_node(declaration)
                    .is_none_or(|declaring| !project.iter().any(|own| own == declaring.file_name()))
            });
            if outside && let (Some(start), Some(end)) = (name.global_pos(), name.global_end()) {
                let start = tsrs_scanner::skip_trivia(file.text(), start);
                return Some(LibraryMerge {
                    file_name: file_name.clone(),
                    start,
                    end,
                    name: file.text()[start as usize..end as usize].to_owned(),
                });
            }
        }
    }
    None
}
