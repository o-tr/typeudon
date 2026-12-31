//! Project ingress retains original module identity until symbol-directed linking.
#[cfg(feature = "project-input-trace")]
pub mod input;
#[cfg(not(feature = "project-input-trace"))]
use std::fs as input;
pub mod load;
mod metadata_probe;
mod normalize;
use anyhow::{Context as _, Result, ensure};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_span::SourceType;
use std::path::{Path, PathBuf};
use typeudon_frontend_registration::top_level;
const HOST: &str = include_str!("../../../assets/udon.d.ts");

pub struct SourceOrigin {
    pub path: PathBuf,
    pub linked_start: u32,
    pub linked_end: u32,
}
/// A program that the link found it must be compiled next to the entry's own, because it differs from
/// the file's class in a way only this entry knows (a sub-behaviour built with arguments). It has
/// no file: `text` replaces the text of `path`, so the relative imports of `path` resolve as
/// they do for the file, and the program is named `name` instead of after the class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedProgram {
    pub name: String,
    pub path: std::path::PathBuf,
    pub text: String,
}

pub struct LinkedProject {
    /// A refusal of the text as written that is reported only if it otherwise compiles (see
    /// `check::refuse_unchecked_index_access`). A linked graph has none: it admits no type error.
    pub held_refusal: Option<anyhow::Error>,
    /// Checked authored requests relocated by the linker's actual occurrence map.
    pub deferred_reason_claims:
        Vec<typeudon_frontend_registration::unsafe_assertions::DeferredReasonClaim>,
    /// The entry file the linker read, canonicalized: a link names its target here.
    pub entry: std::path::PathBuf,
    pub source: String,
    pub origins: Vec<SourceOrigin>,
    /// The edits of each file, for the linker only.
    pub(crate) text_forms: std::collections::HashMap<std::path::PathBuf, normalize::TextForm>,
    /// Linker-generated declaration names with the names they were written as, for diagnostics.
    pub renames: Vec<(String, String)>,
    /// The classes the entry file declares itself, as written. A class that reaches the linked
    /// program through an import or re-export is not among them.
    pub entry_classes: Vec<String>,
    /// `<package name>:<module path>` of the entry; see `identity`.
    pub identity: Option<String>,
    /// For each class the program reaches only as a type, the `<identity>#<Class>(` its type id
    /// begins with, under the name the linked source gives the class. A caller compares the type
    /// id of the behaviour it holds with it.
    pub type_id_prefixes: Vec<(String, typeudon_frontend_registration::shared::TypeIdPrefix)>,
    pub original_classes: Vec<typeudon_frontend_registration::shared::OriginalClassDeclaration>,
    /// The classes the program reaches only as a type that carry `@UdonBehaviour`, under the name
    /// the linked source gives them: roots, which a `@SubBehaviour` field cannot hold.
    pub root_classes: Vec<String>,
    /// The behaviour classes whose constructor body was scanned and kept in place, under the
    /// name the linked source gives them (see `CompileOptions::constructed_classes`).
    pub constructed_classes: Vec<String>,
    /// For each class the entry declares, the `<identity>#<Class>(` of the classes it extends.
    pub ancestor_prefixes: Vec<(String, Vec<String>)>,
    /// For each class the entry declares, the interfaces it exports a name set for.
    pub interface_exports: Vec<(String, Vec<crate::InterfaceExport>)>,
    /// The linked names of declarations in `source` whose values are behaviour handles.
    pub behaviour_handles: Vec<String>,
    /// The methods each class of the linked files writes (see `CompileOptions::behaviour_classes`).
    pub behaviour_classes: Vec<typeudon_frontend_registration::shared::BehaviourClass>,
    /// `source` is the entry file as written, so an offset in it is one in that file. Why not
    /// `origins` having one entry: the linker edits a single file whose classes it projects.
    pub verbatim: bool,
    /// Where `source` differs from the files as written: that text, before the linker's names and
    /// `method_interfaces` changed it, which maps an offset in `source` to one in the author's
    /// files.
    joined: Option<JoinedText>,
    /// The programs this entry needs beside its own; see `DerivedProgram`.
    pub derived: Vec<DerivedProgram>,
    /// For each `@SubBehaviour` field: its name, the class it builds, and the program it holds
    /// (the class itself, or the program derived for its arguments).
    pub sub_programs: Vec<(String, String, String)>,
}

/// The files of a project, one after another, and where the text compiled for it has other bytes.
#[derive(Clone, Default)]
pub(crate) struct JoinedText {
    pub(crate) text: String,
    /// The replaced ranges in the compiled text and in `text`, in order.
    replaced: Vec<(std::ops::Range<u32>, std::ops::Range<u32>)>,
}

impl JoinedText {
    pub(crate) fn replaced(
        &mut self,
        compiled: std::ops::Range<u32>,
        written: std::ops::Range<u32>,
    ) {
        self.replaced.push((compiled, written));
    }

    /// The one file that `method_interfaces` rewrites, as the text compiled for it and the
    /// text as written.
    pub(crate) fn method_interfaces(source: &str) -> Option<(String, Self)> {
        let rewritten = crate::method_interfaces::normalize(source)?;
        let written = Self {
            text: source.to_owned(),
            replaced: rewritten.replaced,
        };
        Some((rewritten.text, written))
    }

    pub(crate) fn replaced_ranges(&self) -> &[(std::ops::Range<u32>, std::ops::Range<u32>)] {
        &self.replaced
    }

    /// The offset in the compiled text of an offset in `text` that no replaced range holds.
    pub(crate) fn compiled_offset(&self, offset: u32) -> u32 {
        let before = self
            .replaced
            .partition_point(|(_, written)| written.end <= offset);
        match before.checked_sub(1).map(|at| &self.replaced[at]) {
            Some((compiled, written)) => compiled.end + (offset - written.end),
            None => offset,
        }
    }

    /// An occurrence can be moved through this already authenticated text
    /// edit map only when it touches no edited range. Even an equal-width
    /// replacement may have changed the node within it.
    fn unchanged_range(
        &self,
        origin: typeudon_hir::Origin,
        written: bool,
    ) -> Option<typeudon_hir::Origin> {
        let ranges = |at: &(std::ops::Range<u32>, std::ops::Range<u32>)| {
            if written { at.1.clone() } else { at.0.clone() }
        };
        let first = self
            .replaced
            .partition_point(|at| ranges(at).end < origin.start);
        if self
            .replaced
            .get(first)
            .is_some_and(|at| ranges(at).start <= origin.end)
        {
            return None;
        }
        let map = |offset| {
            if written {
                self.compiled_offset(offset)
            } else {
                self.written_offset(offset)
            }
        };
        Some(typeudon_hir::Origin {
            start: map(origin.start),
            end: map(origin.end),
        })
    }

    /// The offset in `text` of an offset in the compiled one; inside a replaced range, its start.
    fn written_offset(&self, offset: u32) -> u32 {
        let before = self
            .replaced
            .partition_point(|(compiled, _)| compiled.start <= offset);
        let Some((compiled, written)) = before.checked_sub(1).map(|at| &self.replaced[at]) else {
            return offset;
        };
        if offset < compiled.end {
            written.start
        } else {
            written.end + (offset - compiled.end)
        }
    }
}

/// Gives the author's position of many spans of a linked project's text; see `LinkedProject::location`.
pub struct Locator<'a> {
    project: &'a LinkedProject,
    /// The text the positions are counted in: the file as written for one file, else `source`.
    text: &'a str,
    lines: crate::LineIndex,
}

impl Locator<'_> {
    /// The files the positions are in, by the index `position` gives.
    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.project
            .origins
            .iter()
            .map(|origin| origin.path.as_path())
    }

    /// The file, 1-based line and UTF-16 column the author wrote the construct at `offset` of the
    /// linked text in. Code the compiler made has identities past the end of the text: no position.
    pub fn position(&self, offset: u32) -> Option<(usize, u32, u32)> {
        let project = self.project;
        if offset as usize > project.source.len() {
            return None;
        }
        let offset = match &project.joined {
            Some(joined) => joined.written_offset(offset) as usize,
            None => offset as usize,
        };
        let (line, column) = self.lines.position(self.text, offset)?;
        // Files kept as written are one after another, each from the start of a line.
        let file = self
            .project
            .origins
            .partition_point(|origin| project.written_start(origin) <= offset)
            .saturating_sub(1);
        let start = project.written_start(self.project.origins.get(file)?);
        let (first, _) = self.lines.position(self.text, start)?;
        Some((file, line - first + 1, column))
    }
}

impl LinkedProject {
    /// A locator for spans of `source`, when the linker kept one file as written or recorded
    /// where `source` differs from the files.
    pub fn locator(&self) -> Option<Locator<'_>> {
        let text = match self.origins.as_slice() {
            [_, ..] if self.verbatim => self.source.as_str(),
            _ => self.joined.as_ref()?.text.as_str(),
        };
        Some(Locator {
            project: self,
            text,
            lines: crate::LineIndex::new(text),
        })
    }

    /// Where the file of `origin` starts in the text a locator counts in.
    fn written_start(&self, origin: &SourceOrigin) -> usize {
        match &self.joined {
            Some(joined) => joined.written_offset(origin.linked_start) as usize,
            None => origin.linked_start as usize,
        }
    }

    /// Where a span of `source` is in the author's file, when it is in a file the linker kept as
    /// written or a single file that `method_interfaces` rewrote.
    pub fn location(&self, (start, length): (u32, u32)) -> Option<crate::Location> {
        match self.origins.as_slice() {
            origins if self.verbatim => {
                let origin = origins
                    .iter()
                    .find(|origin| (origin.linked_start..=origin.linked_end).contains(&start))?;
                let file = self
                    .source
                    .get(origin.linked_start as usize..origin.linked_end as usize)?;
                let start = start - origin.linked_start;
                crate::Location::new(origin.path.clone(), file, (start, length))
            }
            origins => {
                let joined = self.joined.as_ref()?;
                let origin = origins
                    .iter()
                    .find(|origin| (origin.linked_start..=origin.linked_end).contains(&start))?;
                let bounds = joined.written_offset(origin.linked_start)
                    ..joined.written_offset(origin.linked_end);
                let file = joined
                    .text
                    .get(bounds.start as usize..bounds.end as usize)?;
                let written = joined.written_offset(start);
                let end = joined.written_offset(start.checked_add(length)?);
                crate::Location::new(
                    origin.path.clone(),
                    file,
                    (written - bounds.start, end - written),
                )
            }
        }
    }
}

/// The root of the project `entry` belongs to: the nearest ancestor with a `tsconfig.json`, else
/// the nearest with `.git` or `package.json`, else the entry's own directory.
pub fn project_root(entry: &Path) -> Option<&Path> {
    entry
        .ancestors()
        .skip(1)
        .find(|parent| {
            input::metadata(parent.join("tsconfig.json").as_path()).is_ok_and(|m| m.is_file())
                || input::metadata(parent.join(".git").as_path()).is_ok()
                || input::metadata(parent.join("package.json").as_path()).is_ok_and(|m| m.is_file())
        })
        .or_else(|| entry.parent())
}

type Packages = std::collections::HashMap<PathBuf, Option<(PathBuf, String)>>;

thread_local! {
    // The project root and package name of each directory, while a link runs. Every module of the
    // project asks for its identity, and each answer would walk the ancestors and parse the
    // manifest again. Why scoped: the manifest is a file of the project, and a later compile of
    // the same directory has to read it again.
    static PACKAGES: std::cell::RefCell<Option<Packages>> =
        const { std::cell::RefCell::new(None) };
}

/// Keeps `identity` from reading the project root and manifest more than once per directory until
/// it is dropped.
pub(crate) struct PackageMemo;

impl PackageMemo {
    pub(crate) fn begin() -> Self {
        PACKAGES.with(|cache| *cache.borrow_mut() = Some(Packages::default()));
        Self
    }
}

impl Drop for PackageMemo {
    fn drop(&mut self) {
        PACKAGES.with(|cache| *cache.borrow_mut() = None);
    }
}

/// The root of the project `entry` belongs to and the `name` of its manifest, when it has one.
fn package_of(entry: &Path) -> Result<Option<(PathBuf, String)>> {
    let directory = entry.parent().map(Path::to_path_buf);
    if let Some(directory) = &directory
        && let Some(known) = PACKAGES.with(|cache| {
            cache
                .borrow()
                .as_ref()
                .and_then(|known| known.get(directory).cloned())
        })
    {
        return Ok(known);
    }
    let found = read_package(entry)?;
    if let Some(directory) = directory {
        PACKAGES.with(|cache| {
            if let Some(known) = cache.borrow_mut().as_mut() {
                known.insert(directory, found.clone());
            }
        });
    }
    Ok(found)
}

fn read_package(entry: &Path) -> Result<Option<(PathBuf, String)>> {
    let Some(root) = project_root(entry) else {
        return Ok(None);
    };
    let manifest = root.join("package.json");
    // The manifest is a file of the untrusted project, so it is read under the same limit as its
    // other configuration; a file that is absent or is no JSON object just names nothing.
    if !input::metadata(&manifest).is_ok_and(|m| m.is_file()) {
        return Ok(None);
    }
    let manifest = load::read_limited(&manifest, load::MAX_CONFIG_BYTES, "a package manifest")?;
    Ok(serde_json::from_str::<serde_json::Value>(&manifest)
        .ok()
        .and_then(|manifest| manifest.get("name")?.as_str().map(str::to_owned))
        .filter(|name| !name.is_empty())
        .map(|name| (root.to_path_buf(), name)))
}

/// The identity of the entry's module as a behaviour class names itself in the world: the `name`
/// of the `package.json` at the project root, then the entry's path from that root with `/`
/// separators and no extension. The root is the nearest ancestor with a `tsconfig.json`, else the
/// nearest with `.git` or `package.json`, as the loader finds it. A project without a name has no
/// namespace, so it has no identity.
pub fn identity(entry: &Path) -> Result<Option<String>> {
    let Some((root, name)) = package_of(entry)? else {
        return Ok(None);
    };
    let root = root.as_path();
    let Ok(module) = entry.strip_prefix(root) else {
        return Ok(None);
    };
    let module: Vec<_> = module
        .with_extension("")
        .components()
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect();
    let module = module.join("/");
    // The type id parses `|` and `&` as the separators of the ancestors and the interface
    // segments, so a name that held one could forge another declaration's segment.
    typeudon_hir::ensure_supported!(
        ![&name, &module]
            .iter()
            .any(|part| part.contains(['|', '&'])),
        "the package name and the module path of a behaviour cannot contain `|` or `&`, which the type id uses as separators: {name}:{module}"
    );
    Ok(Some(format!("{name}:{module}")))
}

fn declared_classes(program: &oxc_ast::ast::Program<'_>) -> Vec<String> {
    top_level::classes_with_default(program)
        .filter_map(|class| class.id.as_ref().map(|id| id.name.to_string()))
        .collect()
}

/// Candidate declaration homes for the verbatim path. The source checker, not
/// the spelling of a class, authenticates the actual host lineage.
fn nominal_candidates(
    program: &oxc_ast::ast::Program<'_>,
    identity: Option<&str>,
) -> Vec<typeudon_frontend_registration::shared::OriginalClassDeclaration> {
    use typeudon_frontend_registration::shared::{
        OriginalClassDeclaration, TypeIdKind, TypeIdPrefix,
    };
    let Some(identity) = identity else {
        return Vec::new();
    };
    top_level::classes_with_default(program)
        .filter_map(|class| {
            let id = class.id.as_ref()?;
            let name = id.name.to_string();
            let prefix = TypeIdPrefix {
                kind: TypeIdKind::Class,
                identity: identity.to_owned(),
                name: name.clone(),
                bases: vec![],
            };
            Some(OriginalClassDeclaration {
                linked_name: name,
                prefix: prefix.clone(),
                declaration_start: id.span.start,
                published_as: vec![prefix],
                projected: false,
            })
        })
        .collect()
}

/// Proves that a batch input cannot declare its own program, without requiring that a helper
/// be a valid standalone Udon program. An unreadable or ambiguous input is left to the normal
/// compiler for its diagnostic: this is an exclusion proof, not another admission path.
pub fn definitely_helper(entry: &Path) -> bool {
    fn prove(entry: &Path) -> Result<bool> {
        let entry = load::real_path(entry)?;
        let source = load::read_limited(&entry, load::MAX_FILE_BYTES, "one source file")?;
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &source, SourceType::ts()).parse();
        if !parsed.diagnostics.is_empty() {
            return Ok(false);
        }
        let Some(name) = entry.file_stem().and_then(|stem| stem.to_str()) else {
            return Ok(true);
        };
        // A decorated subclass under another name is a behaviour the file misnames: the compilation
        // reports it, which it cannot do for a file excluded here.
        if top_level::classes_with_default(&parsed.program).any(|class| {
            !class.r#abstract
                && !class.decorators.is_empty()
                && class.heritage.is_some()
                && class.id.as_ref().is_none_or(|id| id.name != name)
        }) {
            return Ok(false);
        }
        let candidates: Vec<_> = top_level::classes_with_default(&parsed.program)
            .filter(|class| class.id.as_ref().is_some_and(|id| id.name == name))
            .collect();
        // An explicitly decorated abstract class still deserves the normal diagnostic.
        if candidates.iter().all(|class| {
            class.heritage.is_none() || (class.r#abstract && class.decorators.is_empty())
        }) {
            return Ok(true);
        }
        if candidates.len() != 1 {
            return Ok(false);
        }
        crate::nesting::ensure_shallow(&parsed.program)?;
        // A direct import of the host base is enough to retain a candidate. The full
        // compilation will authenticate its binding; the filter never admits a program.
        use oxc_ast::ast::{Expression, ImportDeclarationSpecifier, Statement};
        if let Some(Expression::Identifier(base)) = candidates[0]
            .heritage
            .as_ref()
            .map(|heritage| heritage.expression.get_inner_expression())
            && parsed.program.body.iter().any(|statement| {
                matches!(statement, Statement::ImportDeclaration(import)
                if import.source.value.as_str().is_some_and(load::host)
                    && import.specifiers.iter().flatten().any(|specifier| {
                        matches!(specifier, ImportDeclarationSpecifier::ImportSpecifier(specifier)
                            if specifier.local.name == base.name
                                && specifier.imported.name() == "TypeUdonBehaviour")
                    }))
            })
        {
            return Ok(false);
        }
        // The name of a base alone cannot distinguish a host class, a local class or an import
        // alias. Resolve just the class lineage with the same module resolver and checker as
        // linking, before checking any method body or applying Udon-specific restrictions.
        let graph = load::Graph::lineage(&entry, &source)?;
        normalize::proven_non_behaviour(&entry, name, &graph)
    }
    prove(entry).unwrap_or(false)
}

fn extends_local_class(program: &oxc_ast::ast::Program<'_>) -> bool {
    use oxc_ast::ast::{Class, Expression};
    fn names(class: &Class<'_>) -> (Option<String>, Option<String>) {
        let base = class.heritage.as_ref().and_then(|heritage| {
            match heritage.expression.get_inner_expression() {
                Expression::Identifier(base) => Some(base.name.to_string()),
                _ => None,
            }
        });
        (class.id.as_ref().map(|id| id.name.to_string()), base)
    }
    let classes: Vec<_> = top_level::classes(program).map(names).collect();
    classes.iter().any(|(_, base)| {
        base.as_ref()
            .is_some_and(|base| classes.iter().any(|(name, _)| name.as_ref() == Some(base)))
    })
}

/// The names an alias stands for: the target of `type A = B` and the parts of `type A = B & C`.
fn alias_targets<'a>(ty: &'a oxc_ast::ast::TSType<'_>, out: &mut Vec<&'a str>) {
    use oxc_ast::ast::{TSType, TSTypeName};
    match ty {
        TSType::TSTypeReference(reference) if reference.type_arguments.is_none() => {
            if let TSTypeName::IdentifierReference(name) = &reference.type_name {
                out.push(name.name.as_str());
            }
        }
        TSType::TSIntersectionType(intersection) => intersection
            .types
            .iter()
            .for_each(|part| alias_targets(part, out)),
        TSType::TSParenthesizedType(inner) => alias_targets(&inner.type_annotation, out),
        _ => {}
    }
}

/// A class that implements an interface the same file declares. Why it is linked as a project
/// though no other file is read: the interface's name set belongs to the interface, and only linking finds the interfaces a class implements.
fn implements_local_interface(program: &oxc_ast::ast::Program<'_>) -> bool {
    use oxc_ast::ast::{Class, Declaration, Statement, TSTypeName};
    let mut interfaces = Vec::new();
    // `type Handle = Port` stands for `Port`, however long the chain of such aliases is.
    let mut renamed: Vec<(&str, &str)> = Vec::new();
    let mut classes: Vec<&Class<'_>> = Vec::new();
    for statement in &program.body {
        let declaration = match statement {
            Statement::ExportDeclaration(export) => Some(&export.declaration),
            _ => None,
        };
        match (statement, declaration) {
            (Statement::TSInterfaceDeclaration(interface), _)
            | (_, Some(Declaration::TSInterfaceDeclaration(interface))) => {
                interfaces.push(interface.id.name.as_str());
            }
            (Statement::TSTypeAliasDeclaration(alias), _)
            | (_, Some(Declaration::TSTypeAliasDeclaration(alias)))
                if alias.type_parameters.is_none() =>
            {
                if crate::method_interfaces::is_method_alias(alias) {
                    interfaces.push(alias.id.name.as_str());
                } else {
                    let mut targets = Vec::new();
                    alias_targets(&alias.type_annotation, &mut targets);
                    renamed.extend(
                        targets
                            .into_iter()
                            .map(|target| (alias.id.name.as_str(), target)),
                    );
                }
            }
            (Statement::ClassDeclaration(class), _)
            | (_, Some(Declaration::ClassDeclaration(class))) => classes.push(class),
            _ => {}
        }
    }
    while let Some(&(alias, _)) = renamed
        .iter()
        .find(|(alias, target)| interfaces.contains(target) && !interfaces.contains(alias))
    {
        interfaces.push(alias);
    }
    classes.iter().any(|class| {
        class.implements.iter().any(|implemented| {
            matches!(&implemented.expression, TSTypeName::IdentifierReference(name)
                if interfaces.contains(&name.name.as_str()))
        })
    })
}

/// A decorated property typed by an interface the same file declares. Why it is linked as a
/// project: only linking marks such an interface as a type of behaviour handles.
fn holds_local_interface(program: &oxc_ast::ast::Program<'_>) -> bool {
    let (mut interfaces, mut fields, mut aliases) =
        (Default::default(), Vec::new(), Default::default());
    load::record_interfaces(program, &mut interfaces, &mut fields, &mut aliases);
    load::holds_interface(&fields, &interfaces, &aliases)
}

/// A class that extends something and declares a constructor: a behaviour constructor that only
/// stores literals is rewritten into field initializers while linking.
fn derived_constructor(program: &oxc_ast::ast::Program<'_>) -> bool {
    use oxc_ast::ast::{ClassElement, MethodDefinitionKind};
    let derived = |class: &oxc_ast::ast::Class<'_>| {
        class.heritage.is_some()
            && class.body.body.iter().any(|element| {
                matches!(element, ClassElement::MethodDefinition(method)
                    if method.kind == MethodDefinitionKind::Constructor)
            })
    };
    top_level::classes(program).any(derived)
}

/// Whether a top-level value of the file has one of the `taken` names.
fn declares_taken(
    syntax: &crate::shared_parse::Syntax<'_>,
    taken: &std::collections::HashSet<String>,
) -> bool {
    use oxc_syntax::symbol::SymbolFlags;
    let scoping = syntax.scoping_recovered();
    let root = scoping.root_scope_id();
    scoping.symbol_ids().any(|symbol| {
        scoping.symbol_scope_id(symbol) == root
            && scoping
                .symbol_flags(symbol)
                .intersects(SymbolFlags::Value | SymbolFlags::Import)
            && taken.contains(scoping.symbol_name(symbol))
    })
}

/// A class that extends `Error` and declares a method, which only linking moves out of the class.
fn error_with_method(source: &str, syntax: &crate::shared_parse::Syntax<'_>) -> bool {
    use oxc_ast::ast::{ClassElement, Expression, MethodDefinitionKind};
    let program = &syntax.program;
    /// The library's error classes whose subclass with a method needs the whole project.
    const ERRORS: [&str; 3] = ["Error", "RangeError", "TypeError"];
    // The classes with a method whose base is a plain name; the checker is asked about those only.
    fn base<'p, 'a>(
        class: &'p oxc_ast::ast::Class<'a>,
    ) -> Option<&'p oxc_ast::ast::IdentifierReference<'a>> {
        let Some(Expression::Identifier(base)) =
            class.heritage.as_ref().map(|heritage| &heritage.expression)
        else {
            return None;
        };
        class
            .body
            .body
            .iter()
            .any(|element| {
                matches!(element, ClassElement::MethodDefinition(method)
                    if method.kind == MethodDefinitionKind::Method)
            })
            .then_some(&**base)
    }
    let bases: Vec<_> = top_level::classes(program).filter_map(base).collect();
    if bases.is_empty() {
        return false;
    }
    // A recovered entry still needs routing; only the stage that owns an
    // error may report it. Share this bind with the strict single-file pass.
    let scoping = syntax.scoping_recovered();
    let library = typeudon_frontend_registration::library::Library::new(source, program, scoping);
    bases.iter().any(|base| {
        base.reference_id
            .get()
            .is_some_and(|reference| scoping.get_reference(reference).symbol_id().is_none())
            && library.global(base).is_some_and(|declared| {
                declared.container.is_none() && ERRORS.contains(&declared.name.as_str())
            })
    })
}

pub use normalize::SharedChecks;
#[cfg(feature = "program-counter")]
pub use normalize::graphs_checked;

/// Lets this thread reuse the checked program for entries that import the same files, until the
/// returned guard is dropped. The caches that keep analysed files and remembered answers hold at
/// most `cache_bytes` of weight together (the batch budget's `Cache` allowance).
pub fn share_checks(cache_bytes: usize) -> SharedChecks {
    normalize::share_checks(cache_bytes)
}

pub fn link(entry: &Path) -> Result<LinkedProject> {
    link_text(entry, None)
}

/// `link` of `entry` with `text` read in place of the file's own text, for a `DerivedProgram`.
/// Why not write the text to a file: the program has no source file, and a file would be a
/// second place the project's boundary, size limit and cleanup rules have to hold.
pub fn link_text(entry: &Path, text: Option<&str>) -> Result<LinkedProject> {
    static NONE: std::sync::LazyLock<std::collections::HashSet<String>> =
        std::sync::LazyLock::new(Default::default);
    link_text_naming(entry, text, &NONE)
}

/// `link_text` of a program that the compiler's helper sources are appended to: a top-level
/// declaration under one of `taken` is linked, which gives it a name of its own, so that the
/// helpers keep reading the names they were written with.
pub fn link_text_naming(
    entry: &Path,
    text: Option<&str>,
    taken: &'static std::collections::HashSet<String>,
) -> Result<LinkedProject> {
    // Quoted and escaped: a path that failed to resolve is often one with a stray space or a
    // byte-order mark, which `display` would print as nothing at all.
    let entry = load::real_path(entry).with_context(|| format!("{entry:?}"))?;
    let source = match text {
        Some(text) => text.to_owned(),
        None => load::read_limited(&entry, load::MAX_FILE_BYTES, "one source file")?,
    };
    let (entry_classes, entry_identity, project, original_classes) =
        crate::shared_parse::with_recovered_for_reuse(
            &source,
            |parsed| -> Result<_> {
                // A source that does not parse is reported by the stage that owns that diagnostic.
                if parsed.is_valid() {
                    crate::nesting::ensure_shallow(&parsed.program)
                        .with_context(|| entry.display().to_string())?;
                }
                use oxc_ast::ast::Statement;
                let project = parsed.program.body.iter().any(|statement| match statement {
                    Statement::ImportDeclaration(import) => {
                        import.source.value.as_str().is_some_and(|s| !load::host(s))
                    }
                    Statement::ExportFromDeclaration(_) | Statement::ExportAllDeclaration(_) => {
                        true
                    }
                    _ => false,
                });
                let entry_classes = declared_classes(&parsed.program);
                let entry_identity = identity(&entry)?;
                // A class that extends a class of the same file is a chain that only linking flattens.
                let project = project
                    || declares_taken(parsed, taken)
                    || extends_local_class(&parsed.program)
                    || derived_constructor(&parsed.program)
                    || error_with_method(&source, parsed)
                    || implements_local_interface(&parsed.program)
                    || holds_local_interface(&parsed.program);
                if !project {
                    // A project's files, the entry included, are checked as they are collected.
                    load::reject_reference_directives(&entry, &source, &parsed.program)?;
                }
                let nominal = if project || !parsed.is_valid() {
                    Vec::new()
                } else {
                    nominal_candidates(&parsed.program, entry_identity.as_deref())
                };
                Ok((entry_classes, entry_identity, project, nominal))
            },
            |outcome| matches!(outcome, Ok((_, _, false, _))),
        )?;
    if !project {
        // A project's files are refused this as they are collected; this one is not collected.
        let in_entry = |error: anyhow::Error| {
            let site = crate::FileSite::in_written(&entry, &source, &error);
            error.context(site)
        };
        let mut methods = typeudon_hir::HashMap::default();
        let mut deferred_reason_claims = Vec::new();
        let held_refusal = typeudon_frontend_registration::unsafe_syntax::refuse(&source)
            .and_then(|()| crate::unproven_assertions::refuse(&source))
            .and_then(|()| {
                typeudon_frontend_registration::check::refuse_unchecked_index_access_with_claims(
                    &source,
                    Some(&mut methods),
                    Some(&mut deferred_reason_claims),
                )
            })
            .map_err(in_entry)?
            .map(in_entry);
        // A file that needs no linking still has callers, which record its classes as written.
        let mut behaviour_classes = Vec::new();
        crate::shared_parse::with_recovered_for_reuse(
            &source,
            |parsed| {
                normalize::record_classes(
                    &parsed.program,
                    &entry,
                    normalize::ClassRecordContext {
                        helper_names: &Default::default(),
                        lineage_homes: &Default::default(),
                        authored_methods: &methods,
                        nominal: &original_classes,
                        original_source: &source,
                        written_offset: &|start| start,
                    },
                    &mut behaviour_classes,
                );
            },
            |()| false,
        );
        // A file that `method_interfaces` rewrote keeps the text as written, which `location`
        // maps positions back to.
        let (source, joined) = match JoinedText::method_interfaces(&source) {
            Some((rewritten, written)) => (rewritten, Some(written)),
            None => (source, None),
        };
        let compiled = |pos| joined.as_ref().map_or(pos, |map| map.compiled_offset(pos));
        for class in &mut behaviour_classes {
            for method in &class.methods {
                let Some(member) = &method.origin else {
                    continue;
                };
                let Some(written) = methods.get(&crate::check::SourceOffset(member.key_start))
                else {
                    continue;
                };
                for &(key, end) in &written.direct_sites {
                    class.selections.insert(
                        (compiled(key), compiled(end)),
                        typeudon_frontend_registration::shared::BehaviourSelection {
                            lineage: vec![(
                                class.name.clone(),
                                class.site.clone(),
                                class.origin.clone(),
                            )],
                            owner: class.name.clone(),
                            checked_start: compiled(member.key_start),
                            key_start: member.key_start,
                            name: member.name.clone(),
                            overloaded: false,
                        },
                    );
                }
            }
        }
        let written = joined
            .as_ref()
            .map_or(source.as_str(), |map| map.text.as_str());
        let deferred_reason_claims = deferred_reason_claims
            .into_iter()
            .map(|claim| {
                let from = claim.origin();
                let missing = || {
                    typeudon_hir::Unsupported::reject(
                        "a deferred rejection reason claim lost its exact linked occurrence",
                    )
                };
                let origin = match &joined {
                    Some(map) => map.unchanged_range(from, true).ok_or_else(missing)?,
                    None => from,
                };
                claim
                    .relocated(written, &source, origin)
                    .ok_or_else(missing)
            })
            .collect::<Result<Vec<_>>>()?;
        return Ok(LinkedProject {
            held_refusal,
            deferred_reason_claims,
            text_forms: Default::default(),
            entry: entry.clone(),
            origins: vec![SourceOrigin {
                path: entry,
                linked_start: 0,
                linked_end: source.len().try_into()?,
            }],
            source,
            renames: vec![],
            entry_classes,
            identity: entry_identity,
            type_id_prefixes: vec![],
            original_classes,
            root_classes: vec![],
            constructed_classes: vec![],
            ancestor_prefixes: vec![],
            interface_exports: vec![],
            behaviour_handles: Vec::new(),
            behaviour_classes,
            verbatim: joined.is_none(),
            joined,
            derived: vec![],
            sub_programs: vec![],
        });
    }
    let mut graph = load::Graph::load(&entry, text)?;
    graph.taken = taken.clone();
    let derived = graph.derived.clone();
    let mut linked = normalize::link(&entry, graph)?;
    crate::unproven_assertions::refuse_extended(&linked.source)
        .with_context(|| entry.display().to_string())?;
    linked.derived = derived;
    linked.entry_classes = entry_classes;
    linked.identity = entry_identity;
    Ok(linked)
}

/// The refusal of a behaviour whose constructor has a required parameter. Only a `@SubBehaviour`
/// field that passes the arguments gives such a class a program (`DerivedProgram`), so a batch
/// that derives one drops this refusal of the class's own file.
#[derive(Debug)]
pub struct RequiredConstructorParameter;

impl std::fmt::Display for RequiredConstructorParameter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("behaviour constructor with a required parameter")
    }
}

impl std::error::Error for RequiredConstructorParameter {}
