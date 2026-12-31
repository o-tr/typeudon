//! The default-library or published-stub declaration an identifier of a program resolves to.
//!
//! Why the checker answers and not the spelling: a name written in a program is a built-in only
//! when it resolves to the library's declaration, and a stub imported under another name still is
//! the stub's declaration. The passes that rewrite text before the check ask here for the names
//! of the declarations behind the identifiers they cannot decide from syntax.
use super::*;
use crate::files::GlobalPosition as _;
use tsrs_ast::SourceFile;

/// A declaration supplied by this checked program's default library, not an
/// authored declaration or a published host stub with the same name.
pub fn is_default_library_declaration(
    program: &tsrs_compiler::Program,
    declaration: P<Node>,
) -> bool {
    tsrs_ast::get_source_file_of_node(declaration)
        .is_some_and(|file| program.is_source_file_default_library(file.path()))
}

/// Require a real declaration and reject a symbol that merged with an
/// authored or stub declaration, even if some of its declarations are built-ins.
pub fn only_default_library_declarations(
    program: &tsrs_compiler::Program,
    declarations: &[P<Node>],
) -> bool {
    only_default_library_declarations_where(declarations, |path| {
        program.is_source_file_default_library(path)
    })
}

/// The same check for a caller that has only the checker's program view.
pub(super) fn only_default_library_declarations_where(
    declarations: &[P<Node>],
    is_default_library: impl Fn(&tsrs_core::tspath::Path) -> bool,
) -> bool {
    !declarations.is_empty()
        && declarations.iter().all(|&declaration| {
            tsrs_ast::get_source_file_of_node(declaration)
                .is_some_and(|file| is_default_library(file.path()))
        })
}

/// What the library declares: the interface or class a member belongs to (`None` for a global
/// function, variable or class) and the declared name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryName {
    pub container: Option<String>,
    pub name: String,
}

impl LibraryName {
    pub(super) fn of(symbol: P<Symbol>, first: P<Node>) -> Self {
        let container = first.parent().and_then(|parent| match parent.kind() {
            Kind::InterfaceDeclaration | Kind::ClassDeclaration => {
                parent.name().map(|name| name.text().to_owned())
            }
            _ => None,
        });
        Self {
            container,
            name: symbol.name().to_owned(),
        }
    }

    /// Whether the declaration is `name` of `container`, or the global `name` for `None`.
    pub fn is(&self, container: Option<&str>, name: &str) -> bool {
        self.container.as_deref() == container && self.name == name
    }
}

/// Resolves an identifier to the library declaration it names, when it resolves to a declaration
/// outside the program and to nothing else, one identifier at a time. Why not one batch:
/// the checker narrows a member access by walking the flow back to the declaration, so asking for
/// every member name of a long function costs the square of its length, and a pass reads the
/// names of a few calls.
pub struct LibraryResolver {
    /// Why held: the nodes belong to this program, and the kept program of the thread may be
    /// replaced while a pass still asks.
    program: Rc<InputProgram>,
    file: P<SourceFile>,
    /// The identifier that starts at each offset, in source order.
    identifiers: std::collections::HashMap<u32, P<Node>>,
}

impl LibraryResolver {
    pub fn new(source: &str) -> Option<Self> {
        Self::with_libs(source, &[])
    }

    /// The resolver over a program checked with `libs` besides the default ones.
    pub fn with_libs(source: &str, libs: &[&str]) -> Option<Self> {
        let program = input_program_with_libs(source, libs);
        let file = program.get_source_file(&crate::check::input_path())?;
        let mut nodes = Vec::new();
        collect_nodes(file.as_node(), &mut nodes);
        let mut identifiers = std::collections::HashMap::new();
        for node in nodes {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(start) = node.global_pos() else {
                continue;
            };
            identifiers
                .entry(tsrs_scanner::skip_trivia(source, start))
                .or_insert(node);
        }
        Some(Self {
            program,
            file,
            identifiers,
        })
    }

    pub fn resolve(&mut self, start: u32) -> Option<LibraryName> {
        let node = *self.identifiers.get(&start)?;
        // Why the checker is taken for each question: the handle locks the checker, and a resolver
        // that kept it would block the check of the same text that runs while a pass still holds
        // the library.
        let mut checker = self
            .program
            .get_type_checker_for_file(&self.program.context, self.file);
        let mut symbol = checker.get_symbol_at_location_exported(node)?;
        if symbol.flags().contains(SymbolFlags::Alias) {
            symbol = checker.get_aliased_symbol(symbol);
        }
        let declarations = symbol.declarations();
        let first = declarations.first()?;
        if declarations
            .iter()
            .any(|declaration| in_file(*declaration, self.file.as_node()))
        {
            return None;
        }
        Some(LibraryName::of(symbol, *first))
    }
}

/// The class that the declared type of a field, written as a type reference, stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclaredClass {
    /// A declaration outside the program, by its declared name; `aliased` where the field
    /// writes a type alias of the program for it, whose type arguments are not the declaration's.
    Library { name: String, aliased: bool },
    /// A class that the program declares.
    Program,
}

/// The class of each field whose name starts at one of `names` and whose type is written as a
/// reference. Why the checker and not the written name: an alias, an import under another name
/// and a type parameter all change what a name stands for.
pub fn declared_field_classes(
    source: &str,
    names: &[u32],
) -> std::collections::HashMap<u32, DeclaredClass> {
    let mut found = std::collections::HashMap::new();
    if names.is_empty() {
        return found;
    }
    let Some(resolver) = LibraryResolver::new(source) else {
        return found;
    };
    let mut checker = resolver
        .program
        .get_type_checker_for_file(&resolver.program.context, resolver.file);
    for start in names {
        let Some(annotation) = resolver
            .identifiers
            .get(start)
            .and_then(|name| name.parent())
            .filter(|field| field.kind() == Kind::PropertyDeclaration)
            .and_then(|field| field.type_node())
            .filter(|annotation| annotation.kind() == Kind::TypeReference)
        else {
            continue;
        };
        let Some(symbol) = checker
            .get_type_from_type_node_exported(annotation)
            .symbol()
        else {
            continue;
        };
        let declarations = symbol.declarations();
        let in_program = |declaration: &P<Node>| in_file(*declaration, resolver.file.as_node());
        if declarations.iter().any(|declaration| {
            declaration.kind() == Kind::ClassDeclaration && in_program(declaration)
        }) {
            found.insert(*start, DeclaredClass::Program);
        } else if !declarations.is_empty() && !declarations.iter().any(in_program) {
            let written = annotation.as_type_reference_node().type_name();
            let aliased = checker
                .get_symbol_at_location_exported(written)
                .is_some_and(|written| written.flags().contains(SymbolFlags::TypeAlias));
            let name = symbol.name().to_owned();
            found.insert(*start, DeclaredClass::Library { name, aliased });
        }
    }
    found
}

/// Whether `node` is inside `file`.
fn in_file(mut node: P<Node>, file: P<Node>) -> bool {
    while let Some(parent) = node.parent() {
        node = parent;
    }
    node == file
}
