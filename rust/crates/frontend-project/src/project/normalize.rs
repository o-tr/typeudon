use super::*;
use typeudon_frontend_registration::check::module_evaluation::module_declaration;
use typeudon_frontend_registration::files::GlobalPosition as _;
use typeudon_frontend_registration::shared::{TypeIdKind, TypeIdPrefix};
use typeudon_frontend_registration::site::{Expr, KINDS, Site, SiteIndex, SiteMiss, SiteRef};
use typeudon_frontend_registration::syntax_effects::is_constant_node_where;
use typeudon_frontend_registration::top_level;
use typeudon_frontend_registration::wrappers;
use typeudon_hir::{HashMap, HashSet};
mod as_written;
mod behaviour_table;
mod constructor_checks;
mod erased_classes;
mod interface_form;
mod text_form;
pub(crate) use text_form::TextForm;
mod inferred_returns;
mod interface_exports;
mod interface_handles;
mod text_facts;
mod type_queries;
mod written_type;
use crate::check::SourceOffset;
use crate::check::inheritance;
use crate::tsrs_session::OwnedProgram;
use oxc_ast::ast::*;
use oxc_ast_visit::{VisitMut, walk_mut};
use oxc_span::GetSpan;
use oxc_syntax::scope::ScopeFlags;
use std::sync::Arc;
use tsrs_ast::{Kind, Node, Symbol, SymbolFlags};
use tsrs_checker::{LiteralValue, TypeFlags};
use tsrs_compiler::{Context, new_compiler_host};
use tsrs_core::{
    CompilerOptions, ModuleKind, ModuleResolutionKind, P, Tristate, collections::OrderedMap,
};
use tsrs_vfs::{bundled, cachedvfs, vfstest};

/// Stem for hidden methods and the type export that keeps a joined file a module.
const BEHAVIOUR_PREFIX: &str = "__tu_projected_behaviour_";

fn nodes(node: P<Node>, out: &mut Vec<P<Node>>) {
    out.push(node);
    node.for_each_child(&mut |child| {
        nodes(child, out);
        false
    });
}
/// Whether the class keeps a nominal carrier when a type-only module projects it, which is
/// `erased_classes::needs_nominal_carrier` on the checker's tree.
fn needs_nominal_carrier(class: P<Node>) -> bool {
    use tsrs_ast::ModifierFlags;
    class.members().iter().any(|member| {
        let is_static = member.modifier_flags().contains(ModifierFlags::Static);
        match member.kind() {
            Kind::PropertyDeclaration => !is_static && member.question_token().is_some(),
            Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor => !is_static,
            Kind::Constructor => member.parameters().iter().any(|parameter| {
                parameter.question_token().is_some()
                    && tsrs_ast::is_parameter_property_declaration(*parameter, *member)
            }),
            _ => false,
        }
    })
}

/// Whether the checker types an array literal as the library's `Array` or `ReadonlyArray`, both by
/// the literal's own type and by the type its position expects, so that its value has storage. A
/// tuple on either side does not, whatever syntax spells the type: an annotation, an alias of one,
/// or the element type of an enclosing array. `project` says whether a declaration belongs to a
/// source of the project, where a class named `Array` is not the library's.
fn typed_as_library_array(
    checker: &mut tsrs_checker::Checker,
    literal: P<Node>,
    project: &dyn Fn(P<Node>) -> bool,
) -> bool {
    use tsrs_checker::{ContextFlags, ObjectFlags, TypeFlags};
    let library_array = |ty: P<tsrs_checker::Type>| {
        ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
            && ty
                .target()
                .and_then(|target| target.symbol())
                .is_some_and(|symbol| {
                    matches!(symbol.name(), "Array" | "ReadonlyArray")
                        && !symbol.declarations().iter().any(|node| project(*node))
                })
    };
    library_array(checker.get_type_at_location(literal))
        && checker
            .get_contextual_type_exported(literal, ContextFlags::None)
            .is_some_and(library_array)
}
/// Whether `node` or anything below it is a `typeof` query. A kept constant that named another
/// value this way would point at a declaration the erased module no longer has.
fn mentions_type_query(node: P<Node>) -> bool {
    let mut found = node.kind() == Kind::TypeQuery;
    node.for_each_child(&mut |child| {
        found |= mentions_type_query(child);
        false
    });
    found
}
fn canonical(checker: &mut tsrs_checker::Checker, symbol: P<Symbol>) -> P<Symbol> {
    if symbol.flags().contains(SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    }
}

/// The declaration the linker named that `symbol` reaches alias by alias, or the one its aliases
/// end at. Why not only the end: the end of an alias of a host declaration is outside the
/// project, and the name is that of the import or re-export on the way.
fn linked_target(
    checker: &mut tsrs_checker::Checker,
    names: &HashMap<P<Symbol>, String>,
    symbol: P<Symbol>,
) -> P<Symbol> {
    let mut at = symbol;
    while !names.contains_key(&at) && at.flags().contains(SymbolFlags::Alias) {
        match checker.get_immediate_aliased_symbol_exported(at) {
            Some(next) if next != at => at = next,
            _ => return canonical(checker, at),
        }
    }
    at
}

/// The symbol of what a class declaration extends, resolved through any import alias.
fn extended_class(checker: &mut tsrs_checker::Checker, node: P<Node>) -> Option<P<Symbol>> {
    match inheritance::extends(checker, node) {
        inheritance::Extends::Class(base) => base.name().and_then(|name| checker.symbol_at(name)),
        inheritance::Extends::Other(symbol) => symbol,
        inheritance::Extends::Nothing => None,
    }
}

/// Whether `class` is a class of a runtime module, outside the behaviour lineage, that a
/// type-only class may extend. The base stays a real class in the linked source, and nothing
/// constructs the erased subclass, so the subclass is only a type over the base's own layout.
/// A class that reaches the host's `TypeUdonBehaviour` is a program of its own, the entry among
/// them, so it is no such base. Why the entry's file is not refused as a whole: the program is
/// the class that extends the host base, and a plain class declared beside it stays a real
/// class in the linked source as one of any other runtime module does.
fn runtime_class_base(
    checker: &mut tsrs_checker::Checker,
    class: P<Symbol>,
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &HashMap<P<Symbol>, P<Node>>,
    runtime: &HashSet<PathBuf>,
    host_base: Option<P<Node>>,
) -> bool {
    let mut current = class;
    let mut seen = HashSet::default();
    loop {
        let Some((home, _)) = class_homes.get(&current) else {
            return false;
        };
        if !runtime.contains(home) || !seen.insert(current) {
            return false;
        }
        let Some(&node) = class_nodes.get(&current) else {
            return false;
        };
        // An ambient class has no declaration in the linked source to extend.
        if node.flags().intersects(tsrs_ast::NodeFlags::Ambient) {
            return false;
        }
        let Some(next) = extended_class(checker, node) else {
            // A base that no identifier names is not known to stay outside the behaviour lineage.
            return inheritance::extends_expression(node).is_none();
        };
        if host_base.is_some_and(|base| next.declarations() == [base]) {
            return false;
        }
        current = next;
    }
}

/// Whether `class` is a class of a runtime module whose `extends` chain of runtime classes ends in
/// the host's `TypeUdonBehaviour`: a base that the entry's behaviour chain extends.
fn runtime_behaviour_class(
    checker: &mut tsrs_checker::Checker,
    class: P<Symbol>,
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &HashMap<P<Symbol>, P<Node>>,
    runtime: &HashSet<PathBuf>,
    host_base: Option<P<Node>>,
) -> bool {
    let mut current = class;
    let mut seen = HashSet::default();
    loop {
        let Some((home, _)) = class_homes.get(&current) else {
            return false;
        };
        if !runtime.contains(home) || !seen.insert(current) {
            return false;
        }
        let Some(next) = class_nodes
            .get(&current)
            .and_then(|&node| extended_class(checker, node))
        else {
            return false;
        };
        if host_base.is_some_and(|base| next.declarations() == [base]) {
            return true;
        }
        current = next;
    }
}

/// Whether `symbol` is a built-in Error constructor of the library: no declaration of it belongs
/// to a source of the project, whose roots are `project_roots`.
fn library_error(symbol: P<Symbol>, project_roots: &HashSet<P<Node>>) -> bool {
    matches!(symbol.name(), "Error" | "RangeError" | "TypeError")
        && symbol.declarations().iter().all(|declaration| {
            let mut root = *declaration;
            while let Some(parent) = root.parent() {
                root = parent;
            }
            !project_roots.contains(&root)
        })
}

/// Whether `class` is a class of a runtime module whose `extends` chain ends in a built-in Error
/// constructor of the library.
fn runtime_error_class(
    checker: &mut tsrs_checker::Checker,
    class: P<Symbol>,
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &HashMap<P<Symbol>, P<Node>>,
    runtime: &HashSet<PathBuf>,
    project_roots: &HashSet<P<Node>>,
) -> bool {
    let mut current = class;
    let mut seen = HashSet::default();
    loop {
        let Some((home, _)) = class_homes.get(&current) else {
            return false;
        };
        if !runtime.contains(home) || !seen.insert(current) {
            return false;
        }
        let Some(&node) = class_nodes.get(&current) else {
            return false;
        };
        let Some(next) = extended_class(checker, node) else {
            return false;
        };
        if library_error(next, project_roots) {
            return true;
        }
        current = next;
    }
}

/// The class whose static member `node.member` names, when `node` (under wrappers with no
/// runtime effect) is the object of that property access, or the left of `typeof node.member`,
/// and every declaration of the member is a static member of that one class.
fn static_member_owner(checker: &mut tsrs_checker::Checker, node: P<Node>) -> Option<P<Node>> {
    Some(static_member(checker, node)?.owner)
}

#[derive(Clone, Copy)]
struct StaticMember {
    owner: P<Node>,
    public_field: bool,
}

fn static_member(checker: &mut tsrs_checker::Checker, node: P<Node>) -> Option<StaticMember> {
    let parent = node.parent()?;
    if parent.kind() == Kind::QualifiedName {
        let qualified = parent.as_qualified_name();
        let mut outer = parent;
        while outer.kind() == Kind::QualifiedName {
            outer = outer.parent()?;
        }
        if qualified.left() != node || outer.kind() != Kind::TypeQuery {
            return None;
        }
        let mut member = static_owner(checker, qualified.right())?;
        // Keep type-query admission as before: the new receipt is a runtime
        // field access, not a broader class type/value carrier.
        member.public_field = false;
        return Some(member);
    }
    let mut access = parent;
    while access.kind() != Kind::PropertyAccessExpression {
        if !wrappers::is_outer_expression(access, wrappers::ANY) {
            return None;
        }
        access = access.parent()?;
    }
    let access = access.as_property_access_expression();
    if wrappers::skip_outer_expressions(access.expression(), wrappers::ANY) != node {
        return None;
    }
    static_owner(checker, access.name())
}

/// The class that declares the member `name` names, when every declaration of it is a static
/// member of that one class.
fn static_owner(checker: &mut tsrs_checker::Checker, name: P<Node>) -> Option<StaticMember> {
    let symbol = checker.symbol_at(name)?;
    let owner =
        typeudon_frontend_registration::check::private_members::static_member_owner_of(symbol)?;
    let public_field = match symbol.declarations() {
        [field] => {
            field.kind() == Kind::PropertyDeclaration
                && field
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                && !field.modifier_flags().intersects(
                    tsrs_ast::ModifierFlags::Private | tsrs_ast::ModifierFlags::Protected,
                )
        }
        _ => false,
    };
    Some(StaticMember {
        owner,
        public_field,
    })
}

/// The shared source class table represents an inherited public static field as its
/// declaring cell, and a write through a subclass creates a distinct own cell.
/// Only a checked field of a source ancestor is eligible, not a method or a class
/// value, and the behaviour chain must still pass the ordinary chain admission.
fn inherited_public_field(
    checker: &mut tsrs_checker::Checker,
    receiver: P<Symbol>,
    member: StaticMember,
    extends_of: &HashMap<P<Symbol>, P<Symbol>>,
    chain_bases: &HashSet<P<Symbol>>,
) -> bool {
    if !member.public_field {
        return false;
    }
    let Some(owner) = member.owner.name().and_then(|name| checker.symbol_at(name)) else {
        return false;
    };
    let owner = canonical(checker, owner);
    chain_bases.contains(&owner)
        && std::iter::successors(extends_of.get(&receiver).copied(), |at| {
            extends_of.get(at).copied()
        })
        .take(extends_of.len())
        .any(|at| at == owner)
}

/// The class whose static member, static block or static initializer `this` is the class in,
/// through arrow functions, which bind no `this` of their own.
fn static_this_class(this: P<Node>) -> Option<P<Node>> {
    let mut node = this.parent()?;
    loop {
        match node.kind() {
            Kind::ArrowFunction | Kind::ComputedPropertyName => {}
            Kind::ClassStaticBlockDeclaration => return node.parent(),
            Kind::MethodDeclaration
            | Kind::GetAccessor
            | Kind::SetAccessor
            | Kind::PropertyDeclaration => {
                return node
                    .modifier_flags()
                    .contains(tsrs_ast::ModifierFlags::Static)
                    .then(|| node.parent())
                    .flatten();
            }
            Kind::FunctionDeclaration
            | Kind::FunctionExpression
            | Kind::Constructor
            | Kind::ClassDeclaration
            | Kind::ClassExpression
            | Kind::SourceFile => return None,
            _ => {}
        }
        node = node.parent()?;
    }
}

/// The spelling of a path in the checker's file system, which takes `/` as the separator on every
/// platform: a Windows spelling with `\\` is refused as not normalized.
fn vfs_path(path: &Path) -> String {
    let text = path.to_string_lossy();
    if cfg!(windows) {
        let mut text = text.replace('\\', "/");
        // The file system is case-sensitive while a drive letter is not, and every file of the
        // project is keyed with the canonical (upper case) letter.
        if text.as_bytes().get(1) == Some(&b':') {
            text[..1].make_ascii_uppercase();
        }
        text
    } else {
        text.into_owned()
    }
}

/// The directory the checker's file system is rooted at: the root of the entry's drive on Windows,
/// where a path without a drive is not a rooted path, and `/` elsewhere.
fn host_root(entry: &Path) -> String {
    let path = vfs_path(entry);
    match path.split_once('/') {
        Some((drive, _)) if drive.ends_with(':') => format!("{drive}/"),
        _ => "/".into(),
    }
}

fn host_declaration_path(entry: &Path) -> String {
    format!("{}__typeudon_host.d.ts", host_root(entry))
}

/// Builds the same bound program for linking and for the batch's ancestry-only exclusion proof.
fn bound_program(entry: &Path, graph: &load::Graph) -> OwnedProgram {
    build_bound_program(entry, graph, Tristate::Unknown)
}

fn module_paths(graph: &load::Graph) -> Vec<(String, Vec<String>)> {
    let mut paths = Vec::new();
    for (name, alias) in &graph.aliases {
        paths.push((
            name.clone(),
            alias
                .targets
                .iter()
                .map(|target| {
                    if alias.directory != graph.base {
                        // Relative to the file that wrote `paths`, which is not the base the
                        // checker is given, so the checker is given the whole path.
                        vfs_path(&alias.directory.join(target))
                    } else if target.starts_with('.') {
                        target.clone()
                    } else if Path::new(target).is_absolute() || target.starts_with(['/', '\\']) {
                        // A target rooted without a drive is on the drive of the base.
                        vfs_path(&graph.base.join(target))
                    } else {
                        format!("./{target}")
                    }
                })
                .collect(),
        ));
    }
    paths
}

fn build_bound_program(
    entry: &Path,
    graph: &load::Graph,
    no_unchecked_indexed_access: Tristate,
) -> OwnedProgram {
    let mut files: Vec<_> = graph
        .files
        .values()
        .map(|file| (vfs_path(&file.path), file.source.clone()))
        .collect();
    let host_file = host_declaration_path(entry);
    files.push((host_file.clone(), HOST.into()));
    // Every module resolution stats and lists directories, and the test filesystem rebuilds a
    // sorted listing for each of them.
    let fs = bundled::wrap_fs(cachedvfs::from(vfstest::from_map(
        files.iter().map(|(p, s)| (p.as_str(), s.as_str())),
        true,
    )));
    let host = new_compiler_host(
        &host_root(entry),
        Arc::new(fs),
        &bundled::lib_path(),
        None,
        None,
        None,
    );
    let mut paths = OrderedMap::default();
    for (name, targets) in module_paths(graph) {
        paths.insert(name, Some(targets));
    }
    let options = CompilerOptions {
        strict: Tristate::True,
        strict_null_checks: Tristate::True,
        no_unchecked_indexed_access,
        experimental_decorators: Tristate::True,
        no_emit: Tristate::True,
        allow_importing_ts_extensions: Tristate::True,
        single_threaded: Tristate::True,
        skip_default_lib_check: Tristate::True,
        module: ModuleKind::ES_NEXT,
        module_resolution: ModuleResolutionKind::BUNDLER,
        paths: Some(std::sync::Arc::new(paths)),
        paths_base_path: vfs_path(&graph.base),
        lib: Some(graph.libs.clone()),
        ..Default::default()
    };
    let config = tsrs_tsoptions::new_parsed_command_line(
        P::new(options),
        // A file the entry does not import (an implementer of an interface it calls through)
        // is a root too, so that the cycle check sees it.
        // In the graph's order, whichever file is the entry: entries of a batch that import the same
        // files share one program (`share_checks`), and a program whose roots are ordered by its
        // first entry would merge declarations differently for the others.
        graph
            .files
            .keys()
            .map(|path| vfs_path(path))
            .chain([host_file.clone()])
            .collect(),
        vec![],
        Default::default(),
    );
    // Why the host declarations are not a shared file: `skip_host_diagnostics` marks this program's.
    let program = OwnedProgram::new(config, host, None);
    skip_host_diagnostics(&program, &host_file, graph);
    program
}

/// Leaves the host declarations, fixed text, undiagnosed when no project file can merge a
/// declaration into them. A script file or a module augmentation can, and a conflict it causes
/// may be reported in the host declarations alone. Why not `skip_lib_check`: it would also
/// silence the project's own declaration files, which no later check sees.
fn skip_host_diagnostics(program: &OwnedProgram, host_file: &str, graph: &load::Graph) {
    let closed = graph.files.values().all(|file| {
        program
            .get_source_file(&vfs_path(&file.path))
            .is_some_and(|file| {
                file.external_module_indicator().is_some() && file.module_augmentations().is_empty()
            })
    });
    let Some(host) = program.get_source_file(host_file).filter(|_| closed) else {
        return;
    };
    // The checker's own switch for one file, which it otherwise reads from `// @ts-nocheck`.
    host.check_js_directive
        .set(Some(P::new(tsrs_ast::CheckJsDirective {
            enabled: false,
            range: tsrs_ast::CommentRange {
                text_range: Default::default(),
                kind: Kind::SingleLineCommentTrivia,
                has_trailing_new_line: true,
            },
        })));
}

/// Only a chain that resolves to ordinary class declarations and ends without a base proves
/// that an entry is a helper. Unknown or cyclic heritage must take the normal diagnostic path.
pub(super) fn proven_non_behaviour(entry: &Path, name: &str, graph: &load::Graph) -> Result<bool> {
    let program = bound_program(entry, graph);
    let ctx = Context::default();
    let root = program
        .get_source_file(&vfs_path(entry))
        .context("entry missing from lineage")?;
    let Some(host_base) = crate::check::host_behaviour(&program).type_udon_behaviour else {
        return Ok(false);
    };
    let mut candidates = root.as_node().statements().iter().copied().filter(|node| {
        node.kind() == Kind::ClassDeclaration && node.name().is_some_and(|n| n.text() == name)
    });
    let Some(mut current) = candidates.next() else {
        return Ok(false);
    };
    if candidates.next().is_some() {
        return Ok(false);
    }
    let mut checker = program.get_type_checker_for_file(&ctx, root);
    let _memo = SymbolMemo::begin();
    let mut seen = HashSet::default();
    while seen.insert(current) {
        if current == host_base {
            return Ok(false);
        }
        if inheritance::extends_expression(current).is_none() {
            return Ok(true);
        }
        let Some(base) = extended_class(&mut checker, current) else {
            return Ok(false);
        };
        let [declaration] = base.declarations() else {
            return Ok(false);
        };
        if declaration.kind() != Kind::ClassDeclaration {
            return Ok(false);
        }
        current = *declaration;
    }
    Ok(false)
}

type DeferredReasonClaims =
    HashMap<PathBuf, Vec<typeudon_frontend_registration::unsafe_assertions::DeferredReasonClaim>>;

/// The members that `inferred_returns::hidden_in_members` finds, by where the name starts in the
/// checked text, with its place in the author's. Why not refused by the check: only the linker
/// knows which members it writes a type for.
type HiddenMembers = HashMap<(PathBuf, SourceOffset), Option<crate::Location>>;

/// Type-checks the linked project graph.
fn checked_program(entry: &Path, graph: &load::Graph) -> Result<Checked> {
    #[cfg(feature = "program-counter")]
    GRAPHS_CHECKED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let program = bound_program(entry, graph);
    let ctx = Context::default();
    refuse_diagnostics(&program, &ctx, graph, None)?;
    refuse_library_merges(&program, &ctx, graph)?;
    let (hidden, deferred) = refuse_unchecked_index_access(entry, graph, (&program, &ctx))?;
    Ok(Checked {
        ctx,
        program,
        hidden,
        deferred,
    })
}

/// Refuses a project declaration that merges into a library or SDK declaration.
fn refuse_library_merges(program: &OwnedProgram, ctx: &Context, graph: &load::Graph) -> Result<()> {
    let project: Vec<String> = graph.files.keys().map(|path| vfs_path(path)).collect();
    let Some(merge) =
        typeudon_frontend_registration::library_merges::first_library_merge(program, ctx, &project)
    else {
        return Ok(());
    };
    let (path, file) = graph
        .files
        .iter()
        .find(|(path, _)| vfs_path(path) == merge.file_name)
        .context("merging file missing from the graph")?;
    // The program's text is the checked one; the position reported is in the authored one.
    let location = written_location(file, merge.start, merge.end - merge.start)
        .context("merging declaration outside its file")?;
    let error = merge.refusal(location.line, location.column, merge.start, merge.end);
    Err(error.context(crate::FileSite {
        path: path.clone(),
        location: Some(location),
    }))
}

/// `error`, placed in the text the author wrote of `file`.
fn in_file(error: anyhow::Error, file: &load::File) -> anyhow::Error {
    let location = typeudon_hir::innermost_span(&error)
        .and_then(|origin| written_location(file, origin.start, origin.end - origin.start));
    error.context(crate::FileSite {
        path: file.path.clone(),
        location,
    })
}

/// The second check of a graph that passed the first, with `noUncheckedIndexedAccess` on, so that
/// every diagnostic is one the option adds. The type assertions are judged here
/// (`unsafe_assertions`). Why not the linker's program: its element reads
/// would be typed `T | undefined`, and the passes read those types.
fn refuse_unchecked_index_access(
    entry: &Path,
    graph: &load::Graph,
    (linked, linked_ctx): (&OwnedProgram, &Context),
) -> Result<(HiddenMembers, DeferredReasonClaims)> {
    let program = build_bound_program(entry, graph, Tristate::True);
    let ctx = Context::default();
    refuse_diagnostics(
        &program,
        &ctx,
        graph,
        Some(crate::check::UNCHECKED_INDEX_ADVICE),
    )?;
    let host_file = host_declaration_path(entry);
    let mut hidden = HiddenMembers::default();
    let mut deferred = DeferredReasonClaims::default();
    for file in graph.files.values() {
        let source = program
            .get_source_file(&vfs_path(&file.path))
            .context("project source missing from checked program")?;
        let mut checker = program.get_type_checker_for_file(&ctx, source);
        let mut claims = Vec::new();
        typeudon_frontend_registration::unsafe_assertions::refuse_in_deferred(
            &program,
            &mut checker,
            source.as_node(),
            &file.source,
            &host_file,
            false,
            &mut claims,
        )
        .map_err(|error| in_file(error, file))?;
        if !claims.is_empty() {
            deferred.insert(file.path.clone(), claims);
        }
        let plain = linked
            .get_source_file(&vfs_path(&file.path))
            .context("project source missing from linked program")?;
        let mut reader = linked.get_type_checker_for_file(linked_ctx, plain);
        if let Some(callee) = inferred_returns::hidden_missed_read(
            (&mut reader, plain.as_node()),
            (&mut checker, source.as_node()),
            crate::check::host_behaviour(linked).type_udon_behaviour,
            |declaration| {
                tsrs_ast::get_source_file_of_node(Some(declaration)).is_some_and(|source| {
                    graph
                        .files
                        .keys()
                        .any(|path| vfs_path(path) == source.file_name())
                })
            },
        ) {
            let location = node_location(file, callee);
            return Err(crate::check::TypeScriptDiagnostics::with_location(
                location,
                "this calls a method of another behaviour whose type is inferred from an element read that may be `undefined`, which the inferred type does not say here; write the type of the method (`: (number | undefined)[]`), or test the element there before giving it on".to_owned(),
            )
            .into());
        }
        for name in inferred_returns::hidden_in_members(
            (&mut reader, plain.as_node()),
            (&mut checker, source.as_node()),
        ) {
            if let Some(start) = name.global_pos() {
                let site = SourceOffset(tsrs_scanner::skip_trivia(&file.source, start));
                hidden.insert((file.path.clone(), site), node_location(file, name));
            }
        }
    }
    Ok((hidden, deferred))
}

/// Refuses the first member whose hiding type the linker writes.
fn refuse_hidden_member(written: &mut inferred_returns::Collected) -> Result<()> {
    let Some(location) = written.hidden.take() else {
        return Ok(());
    };
    Err(crate::check::TypeScriptDiagnostics::with_location(
        location,
        "the type of this member is inferred from an element read that may be `undefined`, which the inferred type does not say where only the type of the class is imported; write the type of the member (`first: [number, number] | [number] = ...`)".to_owned(),
    )
    .into())
}

/// Where the author wrote `node` of `file`'s checked text.
fn node_location(file: &load::File, node: P<Node>) -> Option<crate::Location> {
    let (start, end) = node.global_pos().zip(node.global_end())?;
    let start = tsrs_scanner::skip_trivia(&file.source, start);
    written_location(file, start, end - start)
}

/// The position in the text the author wrote of an offset into `file`'s checked text.
fn written_location(file: &load::File, start: u32, length: u32) -> Option<crate::Location> {
    let (written, start) = match &file.written {
        Some(written) => (written.text.as_str(), written.written_offset(start)),
        None => (file.source.as_str(), start),
    };
    crate::Location::new(file.path.clone(), written, (start, length))
}

/// The authored graph and its linked registration agree on the checked match
/// metadata reads they can defer to typed lowering. Never borrow a proof
/// from another file, a host declaration, or a different diagnostic.
fn proved_metadata_optional_diagnostics(
    program: &OwnedProgram,
    ctx: &Context,
    graph: &load::Graph,
    diagnostics: &[P<tsrs_ast::Diagnostic>],
) -> bool {
    let sites = diagnostics
        .iter()
        .map(|diagnostic| {
            let file = diagnostic.file()?;
            graph
                .files
                .contains_key(Path::new(file.file_name()))
                .then_some((file, diagnostic.code(), diagnostic.pos()?))
        })
        .collect::<Option<Vec<_>>>();
    sites.is_some_and(|sites| crate::check::proved_metadata_diagnostics(program, ctx, sites))
}

fn refuse_diagnostics(
    program: &OwnedProgram,
    ctx: &Context,
    graph: &load::Graph,
    advice: Option<&str>,
) -> Result<()> {
    let diagnostics = crate::check::program_diagnostics(program, ctx);
    if diagnostics.is_empty()
        || proved_metadata_optional_diagnostics(program, ctx, graph, &diagnostics)
    {
        return Ok(());
    }
    // Each project file is checked as the author wrote it, so the first diagnostic's offset
    // is exact for its own file; a diagnostic in a host declaration has no such file.
    let located = diagnostics.first().and_then(|d| {
        let path = PathBuf::from(d.file()?.file_name());
        written_location(graph.files.get(&path)?, d.pos()?, d.len().unwrap_or(0))
    });
    let listed = diagnostics
        .iter()
        .map(|d| {
            // A diagnostic in a host declaration has no position in a project file.
            let at = d
                .file()
                .and_then(|f| {
                    let path = PathBuf::from(f.file_name());
                    let location =
                        written_location(graph.files.get(&path)?, d.pos()?, d.len().unwrap_or(0))?;
                    Some(format!(
                        "{}:{}:{}",
                        path.display(),
                        location.line,
                        location.column
                    ))
                })
                .unwrap_or_else(|| {
                    d.file()
                        .map(|f| f.file_name().to_owned())
                        .unwrap_or_default()
                });
            format!(
                "{at}: TS{}: {}",
                d.code(),
                crate::check::diagnostic_text(*d, false)
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let message = match advice {
        Some(advice) => format!("{advice}\n{listed}"),
        None => listed,
    };
    Err(crate::check::TypeScriptDiagnostics::with_location(located, message).into())
}

#[cfg(feature = "program-counter")]
static GRAPHS_CHECKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many project graphs the linker has built and checked a program for, so that a test can show
/// that entries sharing a graph were checked once.
#[cfg(feature = "program-counter")]
pub fn graphs_checked() -> usize {
    GRAPHS_CHECKED.load(std::sync::atomic::Ordering::Relaxed)
}

/// A checked program with the context it was checked in. `ctx` is declared first so that it is
/// dropped before the program its handles point into.
struct Checked {
    ctx: Context,
    program: OwnedProgram,
    hidden: HiddenMembers,
    deferred: DeferredReasonClaims,
}

/// What decides the checker's verdict on a project graph, apart from which file is the entry: two
/// 64-bit hashes of it with different salts. Why not the text itself: a key that held every source
/// would keep a second copy of the graph for as long as the program lives.
type GraphKey = (u64, u64);

fn graph_key(graph: &load::Graph) -> GraphKey {
    use std::hash::{Hash, Hasher};
    let hash = |salt: u8| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        salt.hash(&mut hasher);
        for file in graph.files.values() {
            file.path.hash(&mut hasher);
            file.source.hash(&mut hasher);
        }
        graph.libs.hash(&mut hasher);
        for (name, alias) in &graph.aliases {
            name.hash(&mut hasher);
            alias.directory.hash(&mut hasher);
            alias.targets.hash(&mut hasher);
        }
        graph.base.hash(&mut hasher);
        hasher.finish()
    };
    (hash(1), hash(2))
}

thread_local! {
    // The program of the last graph this thread linked. Entries of a batch that import the same
    // files are checked against the same program instead of building and checking it again.
    static CHECKED: std::cell::RefCell<Option<(GraphKey, std::rc::Rc<Checked>)>> =
        const { std::cell::RefCell::new(None) };
}

thread_local! {
    static SHARING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While it lives, the thread keeps the program of the graph it linked for the next entry.
/// Why only on request: a program dropped in the destructor of a thread-local, at thread exit,
/// aborts the process, so a thread that does not call `release` must not keep one.
pub struct SharedChecks(load::Sharing);

pub(super) fn share_checks(cache_bytes: usize) -> SharedChecks {
    SHARING.with(|sharing| sharing.set(true));
    SharedChecks(load::Sharing::begin(cache_bytes))
}

impl Drop for SharedChecks {
    fn drop(&mut self) {
        SHARING.with(|sharing| sharing.set(false));
        CHECKED.with(|cache| cache.borrow_mut().take());
    }
}

pub(super) fn link(entry: &Path, graph: load::Graph) -> Result<LinkedProject> {
    let _packages = super::PackageMemo::begin();
    let ahead = text_facts::start(
        graph
            .files
            .values()
            .map(|file| file.source.clone())
            .collect(),
    );
    if !SHARING.with(std::cell::Cell::get) {
        let checked = checked_program(entry, &graph)?;
        return link_checked(entry, graph, &checked, ahead);
    }
    let key = graph_key(&graph);
    let known = CHECKED.with(|cache| {
        cache
            .borrow()
            .as_ref()
            .filter(|(known, _)| *known == key)
            .map(|(_, checked)| checked.clone())
    });
    let checked = match known {
        Some(checked) => checked,
        None => {
            // The program of the previous graph goes first, so that a worker never holds two.
            CHECKED.with(|cache| cache.borrow_mut().take());
            let checked = std::rc::Rc::new(checked_program(entry, &graph)?);
            CHECKED.with(|cache| *cache.borrow_mut() = Some((key, checked.clone())));
            checked
        }
    };
    link_checked(entry, graph, &checked, ahead)
}

thread_local! {
    // The symbol each node of the program being linked resolves to. Every pass of the linker asks
    // again for the same identifiers, and a lookup costs far more than a map probe.
    static SYMBOLS: std::cell::RefCell<HashMap<P<Node>, Option<P<Symbol>>>> =
        std::cell::RefCell::new(HashMap::default());
}

/// Empties the symbol memo when the linker starts and when it ends. Why both: the nodes are
/// handles into one program, and a node of the next program may sit at the address of a freed one.
struct SymbolMemo;

impl SymbolMemo {
    fn begin() -> Self {
        SYMBOLS.with(|symbols| symbols.borrow_mut().clear());
        Self
    }
}

impl Drop for SymbolMemo {
    fn drop(&mut self) {
        SYMBOLS.with(|symbols| symbols.borrow_mut().clear());
    }
}

/// `get_symbol_at_location_exported`, remembered for the program being linked.
trait SymbolAt {
    fn symbol_at(&mut self, node: P<Node>) -> Option<P<Symbol>>;
}

impl SymbolAt for tsrs_checker::Checker {
    fn symbol_at(&mut self, node: P<Node>) -> Option<P<Symbol>> {
        if let Some(known) = SYMBOLS.with(|symbols| symbols.borrow().get(&node).copied()) {
            return known;
        }
        let symbol = self.get_symbol_at_location_exported(node);
        SYMBOLS.with(|symbols| symbols.borrow_mut().insert(node, symbol));
        symbol
    }
}

/// What the declarations of every project file contribute to the linked unit: their generated
/// names, the classes and interfaces by home, and the declarations a type-only module erases.
struct Declarations {
    names: HashMap<P<Symbol>, String>,
    renames: Vec<(String, String)>,
    type_id_prefixes: Vec<(String, TypeIdPrefix)>,
    root_classes: Vec<String>,
    class_homes: HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: HashMap<P<Symbol>, P<Node>>,
    interface_homes: HashMap<P<Symbol>, (PathBuf, String, P<Node>)>,
    erased: HashSet<P<Symbol>>,
    projected_classes: HashSet<P<Symbol>>,
    projected_nodes: Vec<(P<Symbol>, P<Node>)>,
    constant_candidates: Vec<(P<Symbol>, PathBuf, SourceOffset)>,
    project_roots: HashSet<P<Node>>,
    enum_candidates: Vec<(P<Symbol>, PathBuf, SourceOffset)>,
    /// The next number of a generated name.
    next: usize,
}

/// A namespace whose checked binding has no runtime instance can stay in a
/// type-only module without introducing an initializer. Reuse the binder's
/// module-instance classification, not a repeated traversal of its members.
/// Ordinary namespace normalization still owns its supported shape and flattening.
fn retained_type_declaration(checker: &mut tsrs_checker::Checker, node: P<Node>) -> bool {
    typeudon_frontend_registration::check::lexical_type_homes::declares_only_a_type(node)
        || (node.kind() == Kind::ModuleDeclaration
            && node
                .name()
                .and_then(|name| checker.symbol_at(name))
                .is_some_and(|symbol| {
                    let flags = symbol.flags();
                    flags.contains(SymbolFlags::NamespaceModule)
                        && !flags.contains(SymbolFlags::ValueModule)
                }))
}

/// Renaming a shared enum only in the linked caller breaks TypeScript's
/// compatibility check against the imported signature. Keep the binding
/// only when no other identifier can capture it. Reserve its generated
/// slot as usual so unrelated linked names never move.
fn bind_shared_enums(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    lineage: &HashSet<(PathBuf, String)>,
    graph: &load::Graph,
    entry: &Path,
    names: &mut HashMap<P<Symbol>, String>,
    renames: &mut Vec<(String, String)>,
) {
    if lineage.is_empty() {
        return;
    }
    let mut candidates = HashMap::default();
    for &symbol in names.keys() {
        if let [node] = symbol.declarations()
            && node.kind() == Kind::EnumDeclaration
            && let Some(name) = node.name()
        {
            candidates.insert(name.text(), symbol);
        }
    }
    if candidates.is_empty() {
        return;
    }
    // Only original files behind a behaviour import coexist with the
    // linked input. The caller replaces its own snapshot on a back-edge.
    let mut pending: Vec<_> = lineage.iter().map(|(path, _)| path).collect();
    let mut imported = HashSet::default();
    while let Some(path) = pending.pop() {
        if path != entry && imported.insert(path) {
            pending.extend(graph.files[path].edges.iter().map(|edge| &edge.target));
        }
    }
    let mut shared = HashSet::default();
    for (file, _, nodes) in inventories {
        let original = imported.contains(&file.path);
        for &node in nodes {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(&expected) = candidates.get(node.text()) else {
                continue;
            };
            if checker
                .symbol_at(node)
                .is_none_or(|symbol| canonical(checker, symbol) != expected)
            {
                candidates.remove(node.text());
            } else if original && node.parent() != expected.declarations().first().copied() {
                shared.insert(expected);
            }
        }
    }
    for (name, symbol) in candidates {
        if shared.contains(&symbol)
            && let Some(linked) = names.get_mut(&symbol)
        {
            renames.retain(|(generated, _)| generated != linked);
            *linked = name.to_owned();
        }
    }
}

/// Names every top-level declaration of the project and sorts it into the sets later phases read.
fn collect_declarations(
    entry: &Path,
    inventories: &Inventories,
    facts: &[Arc<text_facts::TextFacts>],
    checker: &mut tsrs_checker::Checker,
    reserved: &mut HashSet<String>,
) -> Result<Declarations> {
    let mut names: HashMap<P<Symbol>, String> = HashMap::default();
    let mut renames = Vec::new();
    let mut type_id_prefixes = Vec::new();
    // By the linker's name for the class, so two classes of one name stay distinct.
    let mut root_classes = Vec::new();
    let mut class_homes: HashMap<P<Symbol>, (std::path::PathBuf, String)> = HashMap::default();
    let mut class_nodes: HashMap<P<Symbol>, P<Node>> = HashMap::default();
    let mut interface_homes: HashMap<P<Symbol>, (PathBuf, String, P<Node>)> = HashMap::default();
    let mut erased = HashSet::default();
    let mut projected_classes = HashSet::default();
    let mut projected_nodes = Vec::new();
    let mut constant_candidates = Vec::new();
    let project_roots: HashSet<P<Node>> = inventories
        .iter()
        .map(|(_, source, _)| source.as_node())
        .collect();
    let mut enum_candidates = Vec::new();
    let mut next = 0;
    for (index, (file, source, inventory)) in inventories.iter().enumerate() {
        let roots = &facts[index].roots;
        for &node in inventory {
            let declaration = module_declaration(node, source.as_node())
                && matches!(
                    node.kind(),
                    Kind::ClassDeclaration
                        | Kind::FunctionDeclaration
                        | Kind::VariableDeclaration
                        | Kind::InterfaceDeclaration
                        | Kind::TypeAliasDeclaration
                        | Kind::EnumDeclaration
                        | Kind::ModuleDeclaration
                );
            let host_alias = node.kind() == Kind::ImportSpecifier
                && node
                    .parent()
                    .and_then(|n| n.parent())
                    .and_then(|n| n.parent())
                    .is_some_and(|import| {
                        import.kind() == Kind::ImportDeclaration
                            && load::host(import.as_import_declaration().module_specifier().text())
                    });
            // A re-export from a host module binds the name its importers reach.
            let host_reexport = node.kind() == Kind::ExportSpecifier
                && node.parent().and_then(|n| n.parent()).is_some_and(|export| {
                    export.kind() == Kind::ExportDeclaration
                        && export
                            .as_export_declaration()
                            .module_specifier()
                            .is_some_and(|from| load::host(from.text()))
                })
                // A name written as a string is not one an identifier can be put over.
                && node.name().is_some_and(|name| name.kind() == Kind::Identifier);
            if !declaration && !host_alias && !host_reexport {
                continue;
            }
            let name = node
                .name()
                .context("project declarations require named identifier bindings")?;
            typeudon_hir::ensure_supported!(
                name.kind() == Kind::Identifier,
                "{}:{}: destructured module declarations unsupported",
                file.path.display(),
                file.written_offset(node.global_pos().context("declaration lacks a position")?)
            );
            let symbol = checker
                .symbol_at(name)
                .context("declaration lacks checker binding identity")?;
            if declaration && node.kind() == Kind::ModuleDeclaration {
                typeudon_hir::ensure_supported!(
                    symbol.declarations() == [node],
                    "{}: a namespace's name is declared once",
                    file.path.display()
                );
                // Runtime modules keep the namespace's actual declaration and
                // initialization order. Type-only modules cannot acquire that
                // runtime instance just to make the qualified type printable.
                if !file.runtime && !retained_type_declaration(checker, node) {
                    typeudon_hir::ensure_supported!(
                        !node
                            .modifier_flags()
                            .contains(tsrs_ast::ModifierFlags::Export),
                        "{}: unsupported exported declaration",
                        file.path.display()
                    );
                    continue;
                }
            }
            // An ambient function names something outside the project: nothing binds its
            // name.
            let ambient = node.kind() == Kind::FunctionDeclaration
                && node
                    .modifier_flags()
                    .contains(tsrs_ast::ModifierFlags::Ambient);
            let keep = ambient || file.path == entry && node.kind() == Kind::ClassDeclaration;
            let generated = if keep {
                name.text().to_owned()
            } else {
                loop {
                    let name = format!("__tu_module_{next}");
                    next += 1;
                    if reserved.insert(name.clone()) {
                        break name;
                    }
                }
            };
            if generated != name.text() {
                renames.push((generated.clone(), name.text().to_owned()));
            }
            names.entry(symbol).or_insert(generated.clone());
            if node.kind() == Kind::ClassDeclaration {
                class_homes.insert(symbol, (file.path.clone(), name.text().to_owned()));
                class_nodes.insert(symbol, node);
            }
            if node.kind() == Kind::InterfaceDeclaration {
                interface_homes.insert(symbol, (file.path.clone(), name.text().to_owned(), node));
            }
            if node.kind() == Kind::ClassDeclaration && !file.runtime {
                // The type id the class exports when it is compiled as the entry of its own
                // project, which a caller compares before it raises an event on the class.
                if file.path.to_string_lossy().ends_with(".d.ts") {
                    // A hand-written behaviour exports no type id: its call is not checked
                    // against one.
                    type_id_prefixes.push((
                        generated.clone(),
                        TypeIdPrefix {
                            kind: TypeIdKind::HandWritten,
                            identity: String::new(),
                            name: name.text().to_owned(),
                            bases: Vec::new(),
                        },
                    ));
                } else if let Some(identity) = super::identity(&file.path)? {
                    type_id_prefixes.push((
                        generated.clone(),
                        TypeIdPrefix {
                            kind: TypeIdKind::Class,
                            identity,
                            name: name.text().to_owned(),
                            bases: Vec::new(),
                        },
                    ));
                }
                if roots.iter().any(|class| class == name.text()) {
                    root_classes.push(generated.clone());
                }
                projected_classes.insert(symbol);
                projected_nodes.push((symbol, node));
            }
            // Only a type-only module erases its constants, so only there is one asked about. A
            // table of constants in a module that is only imported for its types can then stay,
            // because its type is what `typeof` names. A readonly tuple has no storage, and only
            // the checker knows whether an array literal is one.
            let constant = !file.runtime
                && node.kind() == Kind::VariableDeclaration
                && node
                    .parent()
                    .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const))
                && node.initializer().is_some_and(|value| {
                    let project = |declaration: P<Node>| {
                        let mut root = declaration;
                        while let Some(parent) = root.parent() {
                            root = parent;
                        }
                        project_roots.contains(&root)
                    };
                    is_constant_node_where(value, &mut |literal| {
                        typed_as_library_array(&mut *checker, literal, &project)
                    })
                })
                && !mentions_type_query(node);
            if declaration
                && !file.runtime
                && node.kind() != Kind::ClassDeclaration
                && !retained_type_declaration(checker, node)
            {
                // The declaration stays for `typeof` and for a read by a retained class body; any other read of its value is refused.
                if constant && let Some(start) = name.global_pos() {
                    constant_candidates.push((
                        symbol,
                        file.path.clone(),
                        SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                    ));
                }
                if node.kind() == Kind::EnumDeclaration
                    && let Some(start) = name.global_pos()
                {
                    enum_candidates.push((
                        symbol,
                        file.path.clone(),
                        SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                    ));
                }
                erased.insert(symbol);
            }
        }
    }
    Ok(Declarations {
        names,
        renames,
        type_id_prefixes,
        root_classes,
        class_homes,
        class_nodes,
        interface_homes,
        erased,
        projected_classes,
        projected_nodes,
        constant_candidates,
        project_roots,
        enum_candidates,
        next,
    })
}

type Inventories = Vec<(load::File, P<tsrs_ast::SourceFile>, Vec<P<Node>>)>;

/// The inventory of every project file, after the checks that read each file alone, and the
/// identifiers the sources already write.
fn inventory_files(
    program: &tsrs_compiler::Program,
    graph: &load::Graph,
    checker: &mut tsrs_checker::Checker,
    certificates: Vec<Result<Arc<crate::initialization::Certificates>>>,
) -> Result<(Inventories, HashSet<String>)> {
    let mut inventories = Vec::new();
    let mut reserved = HashSet::default();
    let mut certificates = certificates.into_iter();
    for file in graph.files.values() {
        let source = program
            .get_source_file(&vfs_path(&file.path))
            .context("project source missing from checked program")?;
        let mut inventory = Vec::new();
        nodes(source.as_node(), &mut inventory);
        crate::check::validate_source_types(&mut *checker, &inventory, &file.source)
            .map_err(|error| in_file(error, file))?;
        let certificates = certificates
            .next()
            .context("a certificate for every file")??;
        crate::initialization::validate(&mut *checker, &inventory, &file.source, &certificates)
            .map_err(|error| in_file(error, file))?;
        for node in &inventory {
            if node.kind() == Kind::Identifier {
                reserved.insert(node.text().to_owned());
            }
        }
        inventories.push((file.clone(), source, inventory));
    }
    // The storage check's exemption reads every construction and assignment of the program.
    let program_nodes: Vec<_> = inventories
        .iter()
        .flat_map(|(_, _, inventory)| inventory.iter().copied())
        .collect();
    let mut uses = crate::check::UnityUseSites::new(&program_nodes);
    for (file, _, inventory) in &inventories {
        crate::check::validate_unity_storage(&mut *checker, inventory, &mut uses)
            .with_context(|| file.path.display().to_string())?;
    }
    Ok((inventories, reserved))
}

/// Names the type-id prefix of each handle interface, and returns where each is named.
#[allow(clippy::too_many_arguments)]
fn handle_spellings(
    inventories: &Inventories,
    checker: &mut tsrs_checker::Checker,
    names: &HashMap<P<Symbol>, String>,
    handle_interfaces: &HashSet<P<Node>>,
    type_id_prefixes: &mut Vec<(String, TypeIdPrefix)>,
) -> Result<HashSet<(PathBuf, SourceOffset)>> {
    // A caller finds the type-id segment of each handle interface by the `&` that starts the
    // prefix it is given.
    let mut handle_offsets: HashSet<(PathBuf, SourceOffset)> = HashSet::default();
    for (file, _, inventory) in inventories {
        for &node in inventory {
            if node.kind() != Kind::InterfaceDeclaration {
                continue;
            }
            let Some(name) = node.name().filter(|_| handle_interfaces.contains(&node)) else {
                continue;
            };
            let Some(symbol) = checker.symbol_at(name) else {
                continue;
            };
            if let Some(start) = name.global_pos() {
                handle_offsets.insert((
                    file.path.clone(),
                    SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                ));
            }
            if let (Some(generated), Some(identity)) =
                (names.get(&symbol), super::identity(&file.path)?)
            {
                type_id_prefixes.push((
                    generated.clone(),
                    TypeIdPrefix {
                        kind: TypeIdKind::Interface,
                        identity,
                        name: name.text().to_owned(),
                        bases: Vec::new(),
                    },
                ));
            }
        }
    }
    Ok(handle_offsets)
}

type BaseEdges = Vec<(P<Symbol>, (PathBuf, String), PathBuf)>;

struct Lineage {
    lineage: HashSet<P<Symbol>>,
    base_edges: BaseEdges,
    runtime_base_edges: BaseEdges,
    lineage_homes: HashSet<(PathBuf, String)>,
    kept_classes: HashSet<(PathBuf, String)>,
    class_based: HashSet<P<Symbol>>,
    error_lineage: HashSet<P<Symbol>>,
}

/// Decides which type-only classes are behaviours or their bases, which stay classes, and which
/// extend `Error`.
#[allow(clippy::too_many_arguments)]
fn behaviour_lineage(
    checker: &mut tsrs_checker::Checker,
    host: crate::check::HostBehaviour,
    projected_nodes: &[(P<Symbol>, P<Node>)],
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &HashMap<P<Symbol>, P<Node>>,
    graph: &load::Graph,
    facts: &[Arc<text_facts::TextFacts>],
    inventory_of: &HashMap<PathBuf, usize>,
    project_roots: &HashSet<P<Node>>,
) -> Lineage {
    // A type-only class whose `extends` chain reaches the host's `TypeUdonBehaviour` is a
    // behaviour, or the base of one. No other program runs its code, and it is compiled and
    // checked as an entry of its own, so the projection needs only its type surface. Each base
    // is resolved once, and the lineage grows from the host's base down a map of derived classes.
    let mut lineage: HashSet<P<Symbol>> = HashSet::default();
    let mut derived: HashMap<P<Symbol>, Vec<P<Symbol>>> = HashMap::default();
    let mut pending = Vec::new();
    for &(symbol, node) in projected_nodes {
        let base = extended_class(checker, node);
        let Some(base) = base else {
            continue;
        };
        if host
            .type_udon_behaviour
            .is_some_and(|host_base| base.declarations() == [host_base])
            || runtime_behaviour_class(
                checker,
                base,
                class_homes,
                class_nodes,
                &graph.runtime,
                host.type_udon_behaviour,
            )
        {
            pending.push(symbol);
        } else {
            derived.entry(base).or_default().push(symbol);
        }
    }
    // The classes that extend a class of another type-only module, by home, with the module of
    // the base. A class must follow its base in the linked source (see `base_files`).
    let mut base_edges: Vec<(P<Symbol>, (PathBuf, String), PathBuf)> = Vec::new();
    // The same for a class that extends a class of a runtime module, which every type-only module
    // otherwise precedes.
    let mut runtime_base_edges: Vec<(P<Symbol>, (PathBuf, String), PathBuf)> = Vec::new();
    for (base, children) in &derived {
        let Some((base_file, _)) = class_homes.get(base) else {
            continue;
        };
        let edges = if graph.runtime.contains(base_file) {
            &mut runtime_base_edges
        } else {
            &mut base_edges
        };
        for child in children {
            if let Some(home) = class_homes.get(child)
                && home.0 != *base_file
            {
                edges.push((*child, home.clone(), base_file.clone()));
            }
        }
    }
    while let Some(symbol) = pending.pop() {
        if lineage.insert(symbol) {
            pending.extend(derived.remove(&symbol).unwrap_or_default());
        }
    }
    // A type-only class of a behaviour lineage without `@UdonBehaviour()` is no program of its own,
    // only the base of one, where its statics are kept apart and no method counter
    // counts them; its projection leaves them out to count as that program does, whether
    // or not the class that extends it is loaded here.
    let lineage_homes: HashSet<(PathBuf, String)> = lineage
        .iter()
        .filter_map(|symbol| class_homes.get(symbol).cloned())
        .collect();
    // Classes the projection keeps as classes: a derived class that stays a class can extend only
    // one of these, because a class cannot extend an interface. Decided from the declaration, so
    // the order the modules are visited in does not matter.
    let mut kept_classes: HashSet<(PathBuf, String)> = HashSet::default();
    for path in graph.files.keys().filter(|p| !graph.runtime.contains(*p)) {
        for name in &facts[inventory_of[path]].kept_classes {
            let home = (path.clone(), name.clone());
            if !lineage_homes.contains(&home) {
                kept_classes.insert(home);
            }
        }
    }
    // A class whose base stays a class stays one as well, whatever its own members are: projected
    // to an interface it would extend a class, which has no representation as a value, so a
    // parameter or a field of its type would be refused. The base's layout is the proof
    // the retained class is laid out over, as it is for a subclass that keeps its methods.
    // An ambient subclass is erased by the transform and stays out, as in `kept_class_names`.
    let mut class_based: HashSet<P<Symbol>> = HashSet::default();
    // The classes that extend the library's `Error`, or a class that does: a type-only one stays a
    // class as written, so that the later Error-subclass check sees its constructor.
    let mut error_lineage: HashSet<P<Symbol>> = HashSet::default();
    {
        let mut pending: Vec<P<Symbol>> = Vec::new();
        for (base, children) in &derived {
            if library_error(*base, project_roots)
                || runtime_error_class(
                    checker,
                    *base,
                    class_homes,
                    class_nodes,
                    &graph.runtime,
                    project_roots,
                )
            {
                pending.extend(children.iter().copied());
            }
        }
        while let Some(class) = pending.pop() {
            let Some((home, _)) = class_homes.get(&class) else {
                continue;
            };
            if !error_lineage.insert(class) {
                continue;
            }
            // A class of a runtime module stays a class in the linked source anyway; it only
            // carries the lineage to the type-only classes that extend it.
            if !graph.runtime.contains(home) {
                kept_classes.insert(class_homes[&class].clone());
                class_based.insert(class);
            }
            pending.extend(derived.get(&class).into_iter().flatten().copied());
        }
    }
    loop {
        let before = class_based.len();
        for (base, children) in &derived {
            let stays = class_homes
                .get(base)
                .is_some_and(|home| kept_classes.contains(home))
                || runtime_class_base(
                    checker,
                    *base,
                    class_homes,
                    class_nodes,
                    &graph.runtime,
                    host.type_udon_behaviour,
                );
            if !stays {
                continue;
            }
            for child in children {
                if class_nodes[child]
                    .flags()
                    .intersects(tsrs_ast::NodeFlags::Ambient)
                {
                    continue;
                }
                kept_classes.insert(class_homes[child].clone());
                class_based.insert(*child);
            }
        }
        if class_based.len() == before {
            break;
        }
    }
    Lineage {
        lineage,
        base_edges,
        runtime_base_edges,
        lineage_homes,
        kept_classes,
        class_based,
        error_lineage,
    }
}

struct Chains {
    extends_of: HashMap<P<Symbol>, P<Symbol>>,
    ancestor_prefixes: Vec<(String, Vec<String>)>,
    interface_exports: Vec<(String, Vec<crate::InterfaceExport>)>,
    handle_implements: HashMap<PathBuf, HashMap<SourceOffset, Vec<String>>>,
    rooted: HashSet<P<Symbol>>,
    chain_bases: HashSet<P<Symbol>>,
}

/// Resolves the `extends` edges of runtime classes, the type-id prefixes of the entry's
/// ancestors, the interfaces each class exports and implements handles of, and the classes
/// that are bases of a behaviour chain.
#[allow(clippy::too_many_arguments)]
fn class_chains(
    checker: &mut tsrs_checker::Checker,
    host: crate::check::HostBehaviour,
    entry: &Path,
    inventories: &Inventories,
    graph: &load::Graph,
    projected_nodes: &[(P<Symbol>, P<Node>)],
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &HashMap<P<Symbol>, P<Node>>,
    interface_homes: &HashMap<P<Symbol>, (PathBuf, String, P<Node>)>,
    handle_interfaces: &HashSet<P<Node>>,
    names: &HashMap<P<Symbol>, String>,
    type_id_prefixes: &mut [(String, TypeIdPrefix)],
) -> Result<Chains> {
    // A runtime class that another runtime class extends, down a chain that ends in the host's
    // `TypeUdonBehaviour`, is a base of a behaviour chain. Its members are copied into the leaf,
    // so the class itself is not emitted as a separate program. Its exact written
    // declaration may also name a handle type; uses as a class value stay refused.
    // A helper class is not a behaviour,
    // and its inheritance keeps its own rules.
    let mut extends_of: HashMap<P<Symbol>, P<Symbol>> = HashMap::default();
    for (file, _, inventory) in inventories {
        if !file.runtime {
            continue;
        }
        for &node in inventory {
            if node.kind() != Kind::ClassDeclaration {
                continue;
            }
            let Some(symbol) = node.name().and_then(|name| checker.symbol_at(name)) else {
                continue;
            };
            let base = extended_class(checker, node);
            if let Some(base) = base {
                extends_of.insert(symbol, base);
            }
        }
    }
    // The type ids of the classes an entry class extends, nearest first: a program that holds
    // the entry as one of them finds it by any of these. The host's own base is no project
    // class, so the climb stops there.
    let mut ancestor_prefixes: Vec<(String, Vec<String>)> = Vec::new();
    for (file, _, inventory) in inventories {
        if file.path != entry {
            continue;
        }
        for &node in inventory {
            if node.kind() != Kind::ClassDeclaration {
                continue;
            }
            let Some(symbol) = node.name().and_then(|name| checker.symbol_at(name)) else {
                continue;
            };
            let mut prefixes = Vec::new();
            let mut current = symbol;
            while let Some(base) = extends_of.get(&current).copied() {
                let Some((path, written)) = class_homes.get(&base) else {
                    break;
                };
                if let Some(identity) = super::identity(path)? {
                    prefixes.push(format!(
                        "{}(",
                        crate::qualified_type_identity(&identity, written)
                    ));
                }
                current = base;
            }
            if let Some(name) = node.name() {
                ancestor_prefixes.push((name.text().to_owned(), prefixes));
            }
        }
    }
    // The interfaces each entry class exports a name set for.
    let mut interface_exports = Vec::new();
    let mut eligibility = interface_exports::Eligibility::new(interface_exports::Declarations {
        classes: class_nodes,
        interfaces: interface_homes,
    });
    // The interfaces handles are held of that each projected class implements, directly or by a
    // base or an extended interface: its projection extends them, so a handle of the class can be
    // held as a handle of any of them.
    let mut handle_implements: HashMap<PathBuf, HashMap<SourceOffset, Vec<String>>> =
        HashMap::default();
    // A class the program compiles as the entry or imports at run time is checked as well: any
    // behaviour class may be what a handle of the interface is assigned in the scene.
    for (&symbol, &node) in class_nodes {
        if node.decorators().is_empty() {
            continue;
        }
        let Some(name) = node.name() else {
            continue;
        };
        for (interface, member) in eligibility.unoffered(checker, symbol) {
            if let Some((_, written, interface_node)) =
                eligibility.declarations.interfaces.get(&interface)
                && handle_interfaces.contains(interface_node)
            {
                let error = typeudon_hir::Unsupported::reject(format!(
                    "class {} implements {written}, which the program holds behaviour handles of, \
                     but the method {member} of {written} is not a public synchronous method with a \
                     plain parameter list, so no call through the handle could succeed",
                    name.text()
                ));
                let error = typeudon_frontend_registration::files::at_node(error, node);
                let home = inventories
                    .iter()
                    .find(|(_, _, inventory)| inventory.contains(&node));
                return Err(match home {
                    Some((file, ..)) => in_file(error, file),
                    None => error,
                });
            }
        }
    }
    for &(symbol, node) in projected_nodes {
        let (Some(name), Some((path, _))) = (node.name(), class_homes.get(&symbol)) else {
            continue;
        };
        // Only the interfaces the class exports a name set for: an ambiguous identity
        // or members that cannot be exported leave no segment in
        // the type id, so a call through it would throw.
        let exported = eligibility.of_class(checker, symbol);
        let mut implemented: Vec<String> = eligibility
            .closure(checker, symbol)
            .into_iter()
            .filter(|interface| {
                eligibility
                    .declarations
                    .interfaces
                    .get(interface)
                    .is_some_and(|(path, written, node)| {
                        handle_interfaces.contains(node)
                            && super::identity(path)
                                .ok()
                                .flatten()
                                .is_some_and(|identity| {
                                    exported.iter().any(|export| {
                                        export.identity
                                            == crate::qualified_type_identity(&identity, written)
                                    })
                                })
                    })
            })
            .filter_map(|interface| names.get(&interface).cloned())
            .collect();
        implemented.sort();
        implemented.dedup();
        if let (false, Some(start)) = (implemented.is_empty(), name.global_pos()) {
            handle_implements.entry(path.clone()).or_default().insert(
                SourceOffset(tsrs_scanner::skip_trivia(&graph.files[path].source, start)),
                implemented,
            );
        }
    }
    for (file, _, inventory) in inventories {
        if file.path != entry {
            continue;
        }
        for &node in inventory {
            let Some(symbol) = (node.kind() == Kind::ClassDeclaration)
                .then(|| node.name())
                .flatten()
                .and_then(|name| checker.symbol_at(name))
            else {
                continue;
            };
            let exports = eligibility.of_class(checker, symbol);
            if let Some(name) = node.name().filter(|_| !exports.is_empty()) {
                interface_exports.push((name.text().to_owned(), exports));
            }
        }
    }
    let mut bases: HashMap<String, Vec<String>> = HashMap::default();
    for (&interface, (path, written, _)) in interface_homes {
        // An interface whose file has no usable identity is left out, as its exports are: a class
        // that implements it only as a type still compiles.
        let Ok(Some(identity)) = super::identity(path) else {
            continue;
        };
        let mut texts = Vec::new();
        for base in interface_exports::ancestors(checker, &eligibility.declarations, interface) {
            if let Some((path, written, _)) = interface_homes.get(&base)
                && let Ok(Some(identity)) = super::identity(path)
            {
                texts.push(format!(
                    "&{}(",
                    crate::qualified_type_identity(&identity, written)
                ));
            }
        }
        texts.sort();
        bases.insert(crate::qualified_type_identity(&identity, written), texts);
    }
    for (_, prefix) in type_id_prefixes {
        if let Some(texts) = bases.get(&prefix.qualified_identity()) {
            prefix.bases.clone_from(texts);
        }
    }
    let mut derived: HashMap<P<Symbol>, Vec<P<Symbol>>> = HashMap::default();
    for (class, base) in &extends_of {
        derived.entry(*base).or_default().push(*class);
    }
    let mut rooted: HashSet<P<Symbol>> = HashSet::default();
    let mut pending: Vec<_> = extends_of
        .iter()
        .filter(|(_, base)| {
            host.type_udon_behaviour
                .is_some_and(|host_base| base.declarations() == [host_base])
        })
        .map(|(class, _)| *class)
        .collect();
    while let Some(class) = pending.pop() {
        if rooted.insert(class) {
            pending.extend(derived.get(&class).into_iter().flatten().copied());
        }
    }
    let mut chain_bases: HashSet<P<Symbol>> = HashSet::default();
    for (class, base) in &extends_of {
        if rooted.contains(class) && rooted.contains(base) {
            chain_bases.insert(*base);
        }
    }
    Ok(Chains {
        extends_of,
        ancestor_prefixes,
        interface_exports,
        handle_implements,
        rooted,
        chain_bases,
    })
}

struct BaseUses {
    typed_bases: HashSet<P<Symbol>>,
    chain_base_names: HashSet<String>,
}

/// Classifies every use of a behaviour-chain base: the statics it receives, the types that name
/// it, and the chains the class table carries as written. Refuses a use that cannot be kept.
fn base_uses(
    runtime_names: &HashMap<P<Node>, &str>,
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    extends_of: &HashMap<P<Symbol>, P<Symbol>>,
    rooted: &HashSet<P<Symbol>>,
    chain_bases: &HashSet<P<Symbol>>,
    names: &HashMap<P<Symbol>, String>,
) -> Result<BaseUses> {
    let mut typed_bases: HashSet<P<Symbol>> = HashSet::default();
    for (file, _, inventory) in inventories {
        if chain_bases.is_empty() {
            continue;
        }
        let runtime = file.runtime;
        for &node in inventory {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(symbol) = checker.symbol_at(node) else {
                continue;
            };
            let class = canonical(checker, symbol);
            // Nothing of a type-only module runs.
            if !runtime {
                continue;
            }
            if !chain_bases.contains(&class) {
                // The shared static class table carries a checked inherited public field.
                // Other inherited static members remain outside behaviour-chain admission.
                if rooted.contains(&class)
                    && let Some(member) = static_member(checker, node)
                    && chain_bases
                        .iter()
                        .any(|base| base.declarations().contains(&member.owner))
                    && !inherited_public_field(checker, class, member, extends_of, chain_bases)
                {
                    typeudon_hir::bail_unsupported!(
                        "{}: a static member is reached through a behaviour that inherits it from its base class: name the class that declares it",
                        file.path.display()
                    );
                }
                continue;
            }
            // A wrapper with no runtime effect around the extended name is still the heritage.
            let mut parent = node.parent();
            while let Some(wrapper) =
                parent.filter(|p| wrappers::is_outer_expression(*p, wrappers::ANY))
            {
                parent = wrapper.parent();
            }
            let own_name = parent.is_some_and(|p| p.kind() == Kind::ClassDeclaration);
            let specifier = parent
                .is_some_and(|p| matches!(p.kind(), Kind::ImportSpecifier | Kind::ExportSpecifier));
            let extended = parent.is_some_and(|p| {
                p.kind() == Kind::ExpressionWithTypeArguments
                    && p.parent().is_some_and(|clause| {
                        clause.kind() == Kind::HeritageClause
                            && clause.as_heritage_clause().token() == Kind::ExtendsKeyword
                    })
            });
            // A type names a reference to a behaviour of the base or a class derived from it; the
            // nominal table supplies the retained declaration's handle identity.
            let typed = parent.is_some_and(|p| p.kind() == Kind::TypeReference);
            if typed {
                typed_bases.insert(canonical(checker, symbol));
            }
            // A static member the base declares itself, or a checked public field it inherits,
            // names class storage, not a runtime class value.
            let member = static_member(checker, node);
            let owner = member.map(|member| member.owner);
            let static_member = member.is_some_and(|member| {
                class.declarations().contains(&member.owner)
                    || inherited_public_field(checker, class, member, extends_of, chain_bases)
            });
            typeudon_hir::ensure_supported!(
                static_member
                    || !owner.is_some_and(|owner| chain_bases
                        .iter()
                        .any(|base| base.declarations().contains(&owner))),
                "{}: a static member is reached through a base class of a behaviour that inherits it: name the class that declares it",
                file.path.display()
            );
            typeudon_hir::ensure_supported!(
                own_name || specifier || extended || typed || static_member,
                "{}: a base class of a behaviour is used as a value or a type, which is unsupported: its members are copied into the class that extends it",
                file.path.display()
            );
        }
    }
    // `this` in a static member may name an own static member or a checked inherited
    // public field; both keep the receiver class in the shared static table.
    for (file, _, inventory) in inventories {
        if chain_bases.is_empty() || !file.runtime {
            continue;
        }
        for &node in inventory {
            if node.kind() != Kind::ThisKeyword {
                continue;
            }
            let Some(class) = static_this_class(node) else {
                continue;
            };
            let base = class
                .name()
                .and_then(|name| checker.symbol_at(name))
                .map(|symbol| canonical(checker, symbol));
            let Some(base) = base.filter(|base| chain_bases.contains(base)) else {
                continue;
            };
            typeudon_hir::ensure_supported!(
                static_member(checker, node).is_some_and(|member| {
                    member.owner == class
                        || inherited_public_field(checker, base, member, extends_of, chain_bases)
                }),
                "{}: `this` in a static member of a base class of a behaviour names something other than a static member that class declares, which is unsupported: name the class that declares it",
                file.path.display()
            );
        }
    }
    let chain_base_names: HashSet<String> = chain_bases
        .iter()
        .filter_map(|base| names.get(base).cloned())
        .collect();
    // Refuses a chain that the class table cannot carry.
    {
        let mut super_users: HashSet<P<Symbol>> = HashSet::default();
        for (file, _, inventory) in inventories {
            if !file.runtime {
                continue;
            }
            for &node in inventory {
                if node.kind() != Kind::SuperKeyword
                    || node
                        .parent()
                        .is_some_and(|access| runtime_names.contains_key(&access))
                {
                    continue;
                }
                // A call of a method that a class of the program declares runs that method on the
                // one object; any other `super` (the host's methods, a value) is flattened or
                // refused where it is handled.
                if behaviour_table::super_method_call(node)
                    && node
                        .parent()
                        .and_then(|access| access.name())
                        .and_then(|name| checker.symbol_at(name))
                        .is_some_and(|method| {
                            matches!(method.declarations(), [declaration]
                                if declaration.kind() == Kind::MethodDeclaration
                                    && declaration
                                        .parent()
                                        .and_then(|class| class.name())
                                        .and_then(|name| checker.symbol_at(name))
                                        .is_some_and(|class| rooted.contains(&class)))
                        })
                {
                    continue;
                }
                if behaviour_table::super_constructor_call(node) {
                    continue;
                }
                let mut above = node.parent();
                while let Some(parent) = above {
                    if parent.kind() == Kind::ClassDeclaration
                        && let Some(symbol) = parent.name().and_then(|name| checker.symbol_at(name))
                    {
                        super_users.insert(symbol);
                    }
                    above = parent.parent();
                }
            }
        }
        // A base that anything but a heritage clause or an import names, in a module that runs
        // or not, stands for the behaviours below it as a type, or as a value.
        let mut named = typed_bases.clone();
        for (_, _, inventory) in inventories {
            for &node in inventory {
                if node.kind() != Kind::Identifier {
                    continue;
                }
                let Some(symbol) = checker.symbol_at(node) else {
                    continue;
                };
                let class = canonical(checker, symbol);
                if !chain_bases.contains(&class) {
                    continue;
                }
                let mut parent = node.parent();
                while let Some(wrapper) =
                    parent.filter(|p| wrappers::is_outer_expression(*p, wrappers::ANY))
                {
                    parent = wrapper.parent();
                }
                let heritage = parent.is_some_and(|p| {
                    p.kind() == Kind::ExpressionWithTypeArguments
                        && p.parent().is_some_and(|clause| {
                            clause.kind() == Kind::HeritageClause
                                && clause.as_heritage_clause().token() == Kind::ExtendsKeyword
                        })
                });
                // `Base.member` of a static the base declares reaches the base itself: the table
                // keeps the statics on their class.
                let own_static = static_member_owner(checker, node)
                    .is_some_and(|owner| class.declarations().contains(&owner));
                if !heritage
                    && !own_static
                    && !parent.is_some_and(|p| {
                        matches!(
                            p.kind(),
                            Kind::ClassDeclaration | Kind::ImportSpecifier | Kind::ExportSpecifier
                        )
                    })
                {
                    named.insert(class);
                }
            }
        }
        let mut derived_count: HashMap<P<Symbol>, usize> = HashMap::default();
        for (class, base) in extends_of {
            if rooted.contains(class) && rooted.contains(base) {
                *derived_count.entry(*base).or_default() += 1;
            }
        }
        for leaf in extends_of.keys() {
            if !rooted.contains(leaf) || chain_bases.contains(leaf) {
                continue;
            }
            let mut chain = vec![*leaf];
            while let Some(base) = extends_of.get(chain.last().unwrap())
                && rooted.contains(base)
            {
                chain.push(*base);
            }
            if chain.len() > 1
                && let Err(why) = behaviour_table::admitted(
                    checker,
                    &chain,
                    &super_users,
                    chain_bases,
                    &derived_count,
                )
            {
                typeudon_hir::bail_unsupported!(
                    "the behaviour chain of {}: {why}",
                    names.get(leaf).map_or("a class", String::as_str)
                );
            }
        }
    }
    Ok(BaseUses {
        typed_bases,
        chain_base_names,
    })
}

struct Reachability {
    reached: HashSet<P<Symbol>>,
    inferred_returns: inferred_returns::Collected,
    kept_types: HashSet<(PathBuf, SourceOffset)>,
    kept_constant_symbols: HashSet<P<Symbol>>,
}

/// Decides which constants and type declarations of type-only modules stay: the ones a `typeof`
/// names, a kept class reads, or the type graph reaches.
#[allow(clippy::too_many_arguments)]
fn reachability(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    graph: &load::Graph,
    types: &written_type::LinkedTypes<'_>,
    kept_classes: &HashSet<(PathBuf, String)>,
    constant_candidates: &[(P<Symbol>, PathBuf, SourceOffset)],
    invocations: &typeudon_frontend_registration::check::InvocationInventory,
    hidden: &HiddenMembers,
) -> Reachability {
    // Only a constant that a `typeof` names is kept: any other would reach lowering for nothing.
    let mut queried = HashSet::default();
    // A class of a type-only module that stays a class keeps no code but what the checker has to
    // see (`erased_classes`): its signatures (`typeof limit`), the `super(...)` call of a derived
    // constructor, and the field initializers of a derived class without a constructor. Nothing
    // runs those, so a constant one of them reads is kept as far as it is one of the constants
    // that the module declares: the value it names is the one written there.
    let mut read_by_class = HashSet::default();
    // Type aliases and interfaces survive projection whole, and so does every declaration of a
    // runtime module, so a `typeof` in one of them always reaches the erased-reference check; a
    // `typeof` in a declaration that projection drops, such as a value or a class member of a
    // type-only module, would keep a constant that nothing needs.
    for (file, source, inventory) in inventories {
        for &node in inventory {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let mut statement = node;
            while let Some(parent) = statement.parent()
                && parent != source.as_node()
            {
                statement = parent;
            }
            // A static member does not survive projection, so what it reads is not a reason to
            // keep anything either.
            // What a kept member loses: a body and a default value of a parameter.
            let mut member = node;
            let mut replaced = false;
            let mut initializer = false;
            let mut super_argument = false;
            while let Some(parent) = member.parent()
                && parent != statement
            {
                replaced |= parent.kind() == Kind::Block
                    || (parent.kind() == Kind::Parameter && parent.initializer() == Some(member));
                initializer |= parent.kind() == Kind::PropertyDeclaration
                    && parent.initializer() == Some(member);
                super_argument |= parent.kind() == Kind::CallExpression
                    && parent.expression() != Some(member)
                    && parent
                        .expression()
                        .is_some_and(|callee| callee.kind() == Kind::SuperKeyword);
                member = parent;
            }
            // A field initializer stays only where no constructor of the class can stop it.
            let inherits_constructor = |class: P<Node>| {
                inheritance::extends_clause(class).is_some()
                    && !class
                        .as_class_declaration()
                        .members()
                        .nodes()
                        .iter()
                        .any(|member| member.kind() == Kind::Constructor)
            };
            if statement.kind() == Kind::ClassDeclaration
                && !file.runtime
                && if initializer {
                    inherits_constructor(statement)
                } else {
                    !replaced || (member.kind() == Kind::Constructor && super_argument)
                }
                && !member
                    .modifier_flags()
                    .contains(tsrs_ast::ModifierFlags::Static)
                && let Some(symbol) = checker.symbol_at(node)
            {
                read_by_class.insert(canonical(checker, symbol));
            }
            if !file.runtime && !retained_type_declaration(checker, statement) {
                continue;
            }
            let mut parent = node.parent();
            while let Some(qualified) = parent.filter(|p| p.kind() == Kind::QualifiedName) {
                parent = qualified.parent();
            }
            if parent.is_some_and(|p| p.kind() == Kind::TypeQuery)
                && let Some(symbol) = checker.symbol_at(node)
            {
                queried.insert(canonical(checker, symbol));
            }
        }
    }
    // A type-only module keeps the interfaces and type aliases that its classes or a runtime module
    // reach, directly or through each other; an unused one could name something the compiler cannot
    // represent and would fail a program that never used it. Classes are always kept (they are
    // compiled as entries of their own), so what they name is reached. Everything else in such a
    // module is dropped, so a reference inside that is not a reason to keep anything.
    let mut type_candidates = Vec::new();
    // A constant that a `typeof` names is kept whole, so what its annotation names is reached too.
    let mut reached: HashSet<P<Symbol>> = queried.clone();
    let mut edges: HashMap<P<Symbol>, Vec<P<Symbol>>> = HashMap::default();
    for (file, source, inventory) in inventories {
        let runtime = file.runtime;
        for &node in inventory {
            if node.kind() == Kind::Identifier {
                let mut statement = node;
                while let Some(parent) = statement.parent()
                    && parent != source.as_node()
                {
                    statement = parent;
                }
                let Some(symbol) = checker.symbol_at(node) else {
                    continue;
                };
                let symbol = canonical(checker, symbol);
                if runtime || statement.kind() == Kind::ClassDeclaration {
                    reached.insert(symbol);
                } else if let Some(owner) = match statement.kind() {
                    _ if retained_type_declaration(checker, statement) => statement.name(),
                    Kind::VariableStatement => {
                        let mut declaration = node;
                        while declaration.kind() != Kind::VariableDeclaration
                            && let Some(parent) = declaration.parent()
                        {
                            declaration = parent;
                        }
                        declaration.name()
                    }
                    _ => None,
                }
                .and_then(|name| checker.symbol_at(name))
                {
                    edges.entry(owner).or_default().push(symbol);
                }
            } else if !runtime
                && module_declaration(node, source.as_node())
                && retained_type_declaration(checker, node)
                && let Some(name) = node.name()
                && let Some(symbol) = checker.symbol_at(name)
                && let Some(start) = name.global_pos()
            {
                type_candidates.push((
                    symbol,
                    file.path.clone(),
                    SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                ));
            }
        }
    }
    let inferred_returns = inferred_returns::collect(
        checker,
        inventories,
        &graph.runtime,
        types,
        kept_classes,
        invocations,
        hidden,
    );
    reached.extend(inferred_returns.reached.iter().copied());
    let mut pending: Vec<_> = reached.iter().copied().collect();
    while let Some(symbol) = pending.pop() {
        for &next in edges.get(&symbol).into_iter().flatten() {
            if reached.insert(next) {
                pending.push(next);
            }
        }
    }
    let kept_types: HashSet<_> = type_candidates
        .into_iter()
        .filter(|(symbol, _, _)| reached.contains(symbol))
        .map(|(_, path, offset)| (path, offset))
        .collect();
    let kept_constant_symbols: HashSet<_> = constant_candidates
        .iter()
        .map(|(symbol, _, _)| *symbol)
        .filter(|symbol| queried.contains(symbol) || read_by_class.contains(symbol))
        .collect();
    Reachability {
        reached,
        inferred_returns,
        kept_types,
        kept_constant_symbols,
    }
}

struct KeptDeclarations {
    kept_enums: HashSet<(PathBuf, SourceOffset)>,
    kept_constants: HashSet<(PathBuf, SourceOffset)>,
}

/// Decides which enums and constants of type-only modules stay, and which chain bases a kept
/// type names.
#[allow(clippy::too_many_arguments)]
fn kept_declarations(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    chain_bases: &HashSet<P<Symbol>>,
    reached: &HashSet<P<Symbol>>,
    kept_constant_symbols: &HashSet<P<Symbol>>,
    enum_candidates: Vec<(P<Symbol>, PathBuf, SourceOffset)>,
    constant_candidates: Vec<(P<Symbol>, PathBuf, SourceOffset)>,
    typed_bases: &mut HashSet<P<Symbol>>,
    extending_bases: &mut Vec<(P<Symbol>, P<Symbol>)>,
) -> Result<KeptDeclarations> {
    // An enum of a type-only module is kept only when a type position that survives projection
    // names it: an enum nothing names would reach enum validation for nothing, and one the
    // compiler cannot represent would fail a program that never used it.
    let mut named_as_type = HashSet::default();
    for (file, source, inventory) in inventories {
        let runtime = file.runtime;
        for &node in inventory {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let mut statement = node;
            while let Some(parent) = statement.parent()
                && parent != source.as_node()
            {
                statement = parent;
            }
            // A kept constant is written with its annotation, so that names an enum too; a
            // declarator beside it that is dropped does not.
            let kept = match statement.kind() {
                Kind::ClassDeclaration => true,
                _ if retained_type_declaration(checker, statement) => statement
                    .name()
                    .and_then(|name| checker.symbol_at(name))
                    .is_some_and(|owner| reached.contains(&owner)),
                Kind::VariableStatement => {
                    let mut declaration = node;
                    while declaration.kind() != Kind::VariableDeclaration
                        && let Some(parent) = declaration.parent()
                    {
                        declaration = parent;
                    }
                    declaration
                        .name()
                        .and_then(|name| checker.symbol_at(name))
                        .is_some_and(|owner| kept_constant_symbols.contains(&owner))
                }
                _ => false,
            };
            if !runtime && !kept {
                continue;
            }
            let mut parent = node.parent();
            while let Some(qualified) = parent.filter(|p| p.kind() == Kind::QualifiedName) {
                parent = qualified.parent();
            }
            if parent.is_some_and(|p| p.kind() == Kind::TypeReference)
                && let Some(symbol) = checker.symbol_at(node)
            {
                named_as_type.insert(canonical(checker, symbol));
            }
        }
    }
    // A type-only module runs nothing, but a type it keeps can still name a base as the type a
    // runtime module uses; one the projection drops names nothing.
    if !chain_bases.is_empty() {
        for (file, source, inventory) in inventories {
            if file.runtime {
                continue;
            }
            for &node in inventory {
                if node.kind() != Kind::Identifier {
                    continue;
                }
                let Some(symbol) = checker.symbol_at(node) else {
                    continue;
                };
                let symbol = canonical(checker, symbol);
                if !chain_bases.contains(&symbol) {
                    continue;
                }
                // The projection keeps a type-only class's surface and the aliases and
                // interfaces the type graph reaches; a body, an initializer or a decorator is
                // dropped, and so is what it names.
                let mut kept = true;
                let mut child = node;
                let mut statement = node;
                while let Some(parent) = statement.parent()
                    && parent != source.as_node()
                {
                    let initializer = matches!(
                        parent.kind(),
                        Kind::PropertyDeclaration
                            | Kind::Parameter
                            | Kind::VariableDeclaration
                            | Kind::BindingElement
                    ) && parent.initializer() == Some(child);
                    if matches!(parent.kind(), Kind::Block | Kind::Decorator) || initializer {
                        kept = false;
                    }
                    child = parent;
                    statement = parent;
                }
                let kept = kept
                    && (statement.kind() == Kind::ClassDeclaration
                        || retained_type_declaration(checker, statement)
                            && statement
                                .name()
                                .and_then(|name| checker.symbol_at(name))
                                .is_some_and(|owner| reached.contains(&owner)));
                let mut parent = node.parent();
                while let Some(qualified) = parent.filter(|p| p.kind() == Kind::QualifiedName) {
                    parent = qualified.parent();
                }
                // A type-only class that extends the base is a type over the base's members too.
                let mut heritage = node.parent();
                while let Some(wrapper) =
                    heritage.filter(|p| wrappers::is_outer_expression(*p, wrappers::ANY))
                {
                    heritage = wrapper.parent();
                }
                let extended = heritage.is_some_and(|p| {
                    p.kind() == Kind::ExpressionWithTypeArguments
                        && p.parent().is_some_and(|clause| {
                            clause.kind() == Kind::HeritageClause
                                && clause.as_heritage_clause().token() == Kind::ExtendsKeyword
                        })
                });
                if kept && parent.is_some_and(|p| p.kind() == Kind::TypeReference) {
                    typed_bases.insert(symbol);
                } else if kept
                    && extended
                    && let Some(subclass) = (statement.kind() == Kind::ClassDeclaration)
                        .then(|| statement.name())
                        .flatten()
                        .and_then(|name| checker.symbol_at(name))
                {
                    // Whether the subclass stays is decided with the helpers that are dropped.
                    extending_bases.push((symbol, canonical(checker, subclass)));
                }
            }
        }
    }
    let kept_enums: HashSet<_> = enum_candidates
        .into_iter()
        .filter(|(symbol, _, _)| named_as_type.contains(symbol))
        .map(|(_, path, offset)| (path, offset))
        .collect();
    let kept_constants: HashSet<_> = constant_candidates
        .into_iter()
        .filter(|(symbol, _, _)| kept_constant_symbols.contains(symbol))
        .map(|(_, path, offset)| (path, offset))
        .collect();
    Ok(KeptDeclarations {
        kept_enums,
        kept_constants,
    })
}

/// Whether a class member is no part of the type the class is projected to.
fn outside_surface(member: P<Node>) -> bool {
    matches!(
        member.kind(),
        Kind::PropertyDeclaration | Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
    ) && (member.modifier_flags().intersects(
        tsrs_ast::ModifierFlags::Static
            | tsrs_ast::ModifierFlags::Private
            | tsrs_ast::ModifierFlags::Protected,
    ) || member
        .name()
        .is_some_and(|name| name.kind() == Kind::PrivateIdentifier))
}

/// Whether a type in a method's signature still resolves when the declaration `name` refers to
/// has no member: the whole of a parameter's or the return type, or an element or a union member of
/// it. Any other use, such as an indexed access, a type query or a type argument, can ask for more.
fn needs_name_only(name: P<Node>, method: P<Node>) -> bool {
    let Some(mut written) = name
        .parent()
        .filter(|parent| parent.kind() == Kind::TypeReference)
    else {
        return false;
    };
    while let Some(parent) = written.parent() {
        match parent.kind() {
            Kind::ArrayType | Kind::UnionType | Kind::ParenthesizedType => written = parent,
            // A destructuring pattern asks the type for its members.
            Kind::Parameter => {
                return parent.parent() == Some(method)
                    && parent
                        .name()
                        .is_some_and(|name| name.kind() == Kind::Identifier);
            }
            _ => return parent == method,
        }
    }
    false
}

/// The member names that something the projection keeps may read although the member is private:
/// TypeScript lets an element access, an indexed access type and a type query reach one, and the
/// `super(...)` that a derived constructor keeps may read one of another instance.
fn member_names_read(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
) -> HashSet<String> {
    let mut names = HashSet::default();
    for (_, _, inventory) in inventories {
        for &node in inventory {
            let key = match node.kind() {
                Kind::ElementAccessExpression => {
                    let key = node.as_element_access_expression().argument_expression();
                    if key.kind() == Kind::NumericLiteral {
                        continue;
                    }
                    checker.get_type_at_location(key)
                }
                Kind::IndexedAccessType => checker.get_type_from_type_node_exported(
                    node.as_indexed_access_type_node().index_type(),
                ),
                Kind::Identifier | Kind::PrivateIdentifier => {
                    let read = std::iter::successors(node.parent(), |parent| parent.parent())
                        .take_while(|parent| parent.kind() != Kind::ClassDeclaration)
                        .any(|parent| parent.kind() == Kind::TypeQuery || is_super_call(parent));
                    if read {
                        names.insert(node.text().to_string());
                    }
                    continue;
                }
                _ => continue,
            };
            let members = if key.is_union() {
                key.types().to_vec()
            } else {
                vec![key]
            };
            for member in members {
                if member.flags().intersects(TypeFlags::StringLiteral)
                    && let Some(LiteralValue::String(text)) = member.as_literal_type().value()
                {
                    names.insert(text.to_string());
                }
            }
        }
    }
    names
}

/// See `KeptClasses::constructor_read`.
fn constructors_read(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
) -> HashSet<P<Symbol>> {
    let mut read = HashSet::default();
    for (_, _, inventory) in inventories {
        for &node in inventory {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let mut above = std::iter::successors(node.parent(), |parent| parent.parent());
            let reads = match node.parent().map(|parent| parent.kind()) {
                Some(Kind::TypeQuery | Kind::QualifiedName) => true,
                Some(Kind::NewExpression) => above.any(|parent| {
                    parent.kind() == Kind::ClassDeclaration
                        && inheritance::extends_expression(parent).is_some()
                }),
                _ => false,
            };
            if reads && let Some(symbol) = checker.symbol_at(node) {
                read.insert(canonical(checker, symbol));
            }
        }
    }
    read
}

fn is_super_call(node: P<Node>) -> bool {
    node.kind() == Kind::CallExpression
        && node
            .expression()
            .is_some_and(|callee| callee.kind() == Kind::SuperKeyword)
}

/// What decides which names a type-only class that stays a class needs.
struct KeptClasses {
    /// The classes another class extends.
    extended: HashSet<P<Symbol>>,
    /// The classes whose constructor parameters are read: by a type query, or by a `new` inside a
    /// class with a base, whose `super(...)` arguments and field initializers can stay.
    constructor_read: HashSet<P<Symbol>>,
    /// See `member_names_read`.
    read_members: HashSet<String>,
}

/// Whether a class without a constructor keeps its field initializers: a class with a base has
/// no constructor of its own that could throw before them.
fn keeps_initializers(class: P<Node>) -> bool {
    inheritance::extends_expression(class).is_some()
        && !class
            .members()
            .iter()
            .any(|member| member.kind() == Kind::Constructor)
}

/// Whether the types of the private members of `class` are still compared: it keeps their
/// initializers, or it is generic, where they decide how its instantiations relate. Any other class
/// settles that by its declaration alone.
fn relates_by_members(class: P<Node>) -> bool {
    keeps_initializers(class) || !class.type_parameters().is_empty()
}

/// Whether every union the type name is written in, below `holder`, joins it only with `null` and
/// `undefined`. Why no other member: emptied declarations have one shape, or a shape unlike the
/// member that stays, and a field holds neither kind of union.
fn joined_with_absence_only(name: P<Node>, holder: P<Node>) -> bool {
    let mut written = name;
    while let Some(parent) = written.parent().filter(|&parent| parent != holder) {
        if parent.kind() == Kind::UnionType
            && !parent
                .as_union_type_node()
                .types()
                .nodes()
                .iter()
                .all(|&member| {
                    member == written
                        || member.kind() == Kind::UndefinedKeyword
                        || (member.kind() == Kind::LiteralType
                            && member.as_literal_type_node().literal().kind() == Kind::NullKeyword)
                })
        {
            return false;
        }
        written = parent;
    }
    true
}

impl KeptClasses {
    fn is_read(&self, member: P<Node>) -> bool {
        member.name().is_some_and(|name| match name.kind() {
            Kind::Identifier | Kind::PrivateIdentifier => self.read_members.contains(name.text()),
            // A number and its text are one key, which the set does not relate.
            _ => true,
        })
    }

    /// Whether nothing the projection of `class` keeps asks for more of the type of `member`,
    /// written or inferred, than that the names in it resolve.
    fn leaves_unread(&self, member: P<Node>, class: P<Node>) -> bool {
        !relates_by_members(class)
            && outside_surface(member)
            // Why not a protected one: a class below may declare it again with a narrower type.
            && !member
                .modifier_flags()
                .contains(tsrs_ast::ModifierFlags::Protected)
            && !self.is_read(member)
    }

    /// Whether the projection of `class` drops `name`, or writes it where only the declaration's
    /// name has to resolve. `code` says that the name is in a body, an initializer or a
    /// decorator, which `erased_classes::dormant_class` replaces by a `throw`.
    fn erases(
        &self,
        name: P<Node>,
        member: P<Node>,
        class: P<Node>,
        owner: P<Symbol>,
        code: bool,
    ) -> bool {
        let derived = inheritance::extends_expression(class).is_some();
        if code && member.kind() == Kind::Constructor {
            // A derived constructor keeps its `super(...)`.
            return !derived
                || !std::iter::successors(name.parent(), |parent| parent.parent())
                    .take_while(|&parent| parent != member)
                    .any(is_super_call);
        }
        if code {
            return !(keeps_initializers(class) && member.kind() == Kind::PropertyDeclaration);
        }
        // The literal a declaration starts from stays, and its type is held to the written one.
        let starts_from_literal = |holder: P<Node>| {
            holder.initializer().is_some_and(|initializer| {
                !matches!(
                    initializer.kind(),
                    Kind::NullKeyword | Kind::NewExpression | Kind::CallExpression
                )
            })
        };
        match member.kind() {
            Kind::PropertyDeclaration
            | Kind::MethodDeclaration
            | Kind::GetAccessor
            | Kind::SetAccessor => {
                self.leaves_unread(member, class)
                    && !(member.kind() == Kind::PropertyDeclaration && starts_from_literal(member))
                    && needs_name_only(name, member)
                    && joined_with_absence_only(name, member)
            }
            Kind::Constructor => {
                !derived
                    && !relates_by_members(class)
                    && !self.extended.contains(&owner)
                    && !self.constructor_read.contains(&owner)
                    && std::iter::successors(name.parent(), |parent| parent.parent())
                        .find(|parent| parent.kind() == Kind::Parameter)
                        .is_some_and(|parameter| {
                            let flags = parameter.modifier_flags();
                            !flags.intersects(
                                tsrs_ast::ModifierFlags::Public
                                    | tsrs_ast::ModifierFlags::Protected,
                            ) && (flags.contains(tsrs_ast::ModifierFlags::Private)
                                || !flags.contains(tsrs_ast::ModifierFlags::Readonly))
                                && !self.is_read(parameter)
                                && !starts_from_literal(parameter)
                        })
                    && needs_name_only(name, member)
                    && joined_with_absence_only(name, member)
            }
            _ => false,
        }
    }
}

struct Unreferenced {
    symbols: HashSet<P<Symbol>>,
    helpers: HashSet<(PathBuf, SourceOffset)>,
}

/// The plain classes that type-only modules declare, each with where it is written, and those of
/// them that their module exports.
#[allow(clippy::type_complexity)]
fn helper_candidates(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    lineage: &HashSet<P<Symbol>>,
) -> (
    HashMap<P<Symbol>, (PathBuf, SourceOffset)>,
    HashSet<P<Symbol>>,
) {
    let mut helpers: HashMap<P<Symbol>, (PathBuf, SourceOffset)> = HashMap::default();
    let mut exported: HashSet<P<Symbol>> = HashSet::default();
    for (file, source, inventory) in inventories {
        if file.runtime {
            continue;
        }
        for &node in inventory {
            let flags = node.modifier_flags();
            if node.kind() != Kind::ClassDeclaration
                || node.parent() != Some(source.as_node())
                || flags.intersects(
                    tsrs_ast::ModifierFlags::Default | tsrs_ast::ModifierFlags::Decorator,
                )
            {
                continue;
            }
            if let Some(name) = node.name()
                && let Some(symbol) = checker.symbol_at(name)
                && let Some(start) = name.global_pos()
            {
                let symbol = canonical(checker, symbol);
                if flags.contains(tsrs_ast::ModifierFlags::Export) {
                    if lineage.contains(&symbol) {
                        continue;
                    }
                    exported.insert(symbol);
                }
                helpers.insert(
                    symbol,
                    (
                        file.path.clone(),
                        SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                    ),
                );
            }
        }
    }
    (helpers, exported)
}

/// Finds the helper classes of type-only modules that no retained position reaches, and gives
/// the chain bases that a retained subclass extends their type-id prefix.
#[allow(clippy::too_many_arguments)]
fn unreferenced_helpers(
    checker: &mut tsrs_checker::Checker,
    inventories: &Inventories,
    reached: &HashSet<P<Symbol>>,
    spelled_by_members: &[inferred_returns::SpelledName],
    lineage: &HashSet<P<Symbol>>,
    class_based: &HashSet<P<Symbol>>,
    error_lineage: &HashSet<P<Symbol>>,
    kept_constants: &HashSet<(PathBuf, SourceOffset)>,
    kept_enums: &HashSet<(PathBuf, SourceOffset)>,
    extending_bases: &[(P<Symbol>, P<Symbol>)],
    typed_bases: &mut HashSet<P<Symbol>>,
) -> Result<Unreferenced> {
    // A plain class of a type-only module is a helper: nothing constructs it in the linked
    // program. It is projected only when a retained position of a retained declaration names it;
    // a name inside a method body, an initializer or a decorator of a behaviour is dropped with
    // that code, so a helper that only those mention, or that only another dropped helper
    // mentions, never reaches the projection, whatever it extends. A behaviour and a default
    // export are never helpers.
    //
    // Why an exported one needs more: its module offers it to others, so it keeps its projection,
    // and the checks made on it, unless the private surface of a behaviour, or a part of another
    // class that its projection erases, is what names it.
    let (helpers, exported) = helper_candidates(checker, inventories, lineage);
    let mut named_privately: HashSet<P<Symbol>> = HashSet::default();
    let kept_class_uses = KeptClasses {
        extended: inventories
            .iter()
            .flat_map(|(_, _, inventory)| inventory)
            .filter(|node| node.kind() == Kind::ClassDeclaration)
            .filter_map(|&class| inheritance::extends_expression(class))
            .filter_map(|base| {
                checker.symbol_at(wrappers::skip_outer_expressions(base, wrappers::ANY))
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|base| canonical(checker, base))
            .collect(),
        constructor_read: constructors_read(checker, inventories),
        read_members: member_names_read(checker, inventories),
    };
    let mut reached_helpers: HashSet<P<Symbol>> = HashSet::default();
    let mut helper_edges: HashMap<P<Symbol>, Vec<P<Symbol>>> = HashMap::default();
    for (file, source, inventory) in inventories {
        let runtime = file.runtime;
        for &node in inventory {
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(symbol) = checker.symbol_at(node) else {
                continue;
            };
            let symbol = canonical(checker, symbol);
            let mut kept = true;
            let mut child = node;
            let mut statement = node;
            let mut member = node;
            while let Some(parent) = statement.parent()
                && parent != source.as_node()
            {
                member = statement;
                let initializer = matches!(
                    parent.kind(),
                    Kind::PropertyDeclaration
                        | Kind::Parameter
                        | Kind::VariableDeclaration
                        | Kind::BindingElement
                ) && parent.initializer() == Some(child);
                if matches!(parent.kind(), Kind::Block | Kind::Decorator) || initializer {
                    kept = false;
                }
                child = parent;
                statement = parent;
            }
            let owner = (statement.kind() == Kind::ClassDeclaration)
                .then(|| statement.name())
                .flatten()
                .and_then(|name| checker.symbol_at(name))
                .map(|owner| canonical(checker, owner));
            let own = owner == Some(symbol);
            // The linked source has no import or export of a project declaration: what an importer
            // does with the name says whether it is reached.
            if matches!(
                statement.kind(),
                Kind::ImportDeclaration | Kind::ExportDeclaration
            ) {
                continue;
            }
            // A type declaration that nothing retained reaches is dropped with what it names.
            let dropped_type = retained_type_declaration(checker, statement)
                && statement
                    .name()
                    .and_then(|name| checker.symbol_at(name))
                    .is_some_and(|owner| !reached.contains(&canonical(checker, owner)));
            // `erased_classes::project` decides what a class keeps: a lineage class and a class
            // with neither a nominal carrier nor a base that stays a class become an interface,
            // and any other class loses its static members.
            let erased_in_class = !runtime
                && owner.is_some_and(|owner| {
                    !lineage.contains(&owner)
                        && !error_lineage.contains(&owner)
                        && if needs_nominal_carrier(statement) || class_based.contains(&owner) {
                            kept_class_uses.erases(node, member, statement, owner, !kept)
                        } else {
                            !kept || outside_surface(member)
                        }
                });
            let class_discarded = match owner {
                // The projection to an interface writes no field that is static or not public,
                // and no caller can use a hidden method's signature, so what such a member
                // mentions is dropped with it.
                Some(owner) if lineage.contains(&owner) => {
                    !kept
                        || (outside_surface(member)
                            && (member.kind() != Kind::MethodDeclaration
                                || needs_name_only(node, member)))
                }
                Some(_) => {
                    let is_static = member.kind() == Kind::ClassStaticBlockDeclaration
                        || member
                            .modifier_flags()
                            .contains(tsrs_ast::ModifierFlags::Static);
                    is_static || erased_in_class
                }
                None => !kept,
            };
            // A declarator that `kept_constants` does not keep, and an enum that `kept_enums`
            // does not keep, are dropped with the names they mention.
            let kept_at = |name: Option<P<Node>>, kept: &HashSet<(PathBuf, SourceOffset)>| {
                name.and_then(|name| name.global_pos())
                    .is_some_and(|start| {
                        kept.contains(&(
                            file.path.clone(),
                            SourceOffset(tsrs_scanner::skip_trivia(&file.source, start)),
                        ))
                    })
            };
            let dropped_value = match statement.kind() {
                Kind::VariableStatement => {
                    let mut declaration = node;
                    while declaration.kind() != Kind::VariableDeclaration
                        && let Some(parent) = declaration.parent()
                    {
                        declaration = parent;
                    }
                    declaration.kind() == Kind::VariableDeclaration
                        && !kept_at(declaration.name(), kept_constants)
                }
                Kind::EnumDeclaration => !kept_at(statement.name(), kept_enums),
                _ => false,
            };
            let discarded = statement.kind() == Kind::FunctionDeclaration
                || dropped_type
                || dropped_value
                || class_discarded;
            if !runtime
                && (erased_in_class
                    || (class_discarded
                        && owner.is_some_and(|owner| lineage.contains(&owner))
                        && outside_surface(member)))
            {
                named_privately.insert(symbol);
            }
            if (!runtime && discarded) || own {
                continue;
            }
            match owner.filter(|owner| helpers.contains_key(owner)) {
                Some(owner) if !runtime => helper_edges.entry(owner).or_default().push(symbol),
                _ => {
                    reached_helpers.insert(symbol);
                }
            }
        }
    }
    // A projection writes the type the checker infers where the source writes none, so it
    // names that declaration although no identifier of the source does.
    for spelled in spelled_by_members {
        let owner = canonical(checker, spelled.class);
        if lineage.contains(&owner) && outside_surface(spelled.member) {
            continue;
        }
        if spelled.name_only
            && spelled
                .member
                .parent()
                .is_some_and(|class| kept_class_uses.leaves_unread(spelled.member, class))
        {
            continue;
        }
        let named = canonical(checker, spelled.named);
        if helpers.contains_key(&owner) {
            helper_edges.entry(owner).or_default().push(named);
        } else {
            reached_helpers.insert(named);
        }
    }
    // What an exported helper the private surface names holds goes with it.
    let mut pending: Vec<_> = named_privately.iter().copied().collect();
    while let Some(symbol) = pending.pop() {
        for &next in helper_edges.get(&symbol).into_iter().flatten() {
            if named_privately.insert(next) {
                pending.push(next);
            }
        }
    }
    reached_helpers.extend(exported.difference(&named_privately).copied());
    let mut pending: Vec<_> = reached_helpers.iter().copied().collect();
    while let Some(symbol) = pending.pop() {
        for &next in helper_edges.get(&symbol).into_iter().flatten() {
            if reached_helpers.insert(next) {
                pending.push(next);
            }
        }
    }
    let unreferenced_symbols: HashSet<P<Symbol>> = helpers
        .keys()
        .copied()
        .filter(|symbol| !reached_helpers.contains(symbol))
        .collect();
    // A chain base that a retained type-only class extends counts as named as a type; a class
    // that is dropped extends nothing.
    typed_bases.extend(
        extending_bases
            .iter()
            .filter(|(_, subclass)| !unreferenced_symbols.contains(subclass))
            .map(|&(base, _)| base),
    );
    let unreferenced_helpers: HashSet<(PathBuf, SourceOffset)> = helpers
        .into_iter()
        .filter(|(symbol, _)| unreferenced_symbols.contains(symbol))
        .map(|(_, home)| home)
        .collect();
    Ok(Unreferenced {
        symbols: unreferenced_symbols,
        helpers: unreferenced_helpers,
    })
}

/// The order the files are linked in: a module whose retained class extends a class of another
/// module follows it, and a type-only module that extends a runtime class follows the runtime.
fn link_order(
    checker: &mut tsrs_checker::Checker,
    graph: &load::Graph,
    mut base_edges: BaseEdges,
    mut runtime_base_edges: BaseEdges,
    kept_classes: &HashSet<(PathBuf, String)>,
    unreferenced_symbols: &HashSet<P<Symbol>>,
) -> Result<Vec<PathBuf>> {
    // A helper that is dropped leaves no class to order, so its base gives its module no place
    // after the base's: two modules whose only bases in each other belong to dropped helpers link.
    for edges in [&mut base_edges, &mut runtime_base_edges] {
        edges.retain(|(child, _, _)| !unreferenced_symbols.contains(&canonical(checker, *child)));
    }
    // A module whose retained class extends a class of another module is linked after it,
    // whatever their paths sort to. A class that is projected to an interface needs no order.
    let mut base_files: HashMap<PathBuf, Vec<PathBuf>> = HashMap::default();
    for (_, home, base_file) in &base_edges {
        if kept_classes.contains(home) {
            base_files
                .entry(home.0.clone())
                .or_default()
                .push(base_file.clone());
        }
    }
    // A type-only module whose retained class extends a class of a runtime module is linked after
    // the runtime modules, and so is a module whose retained class extends one of its classes.
    let mut late_files: HashSet<PathBuf> = runtime_base_edges
        .iter()
        .filter(|(_, home, _)| kept_classes.contains(home))
        .map(|(_, home, _)| home.0.clone())
        .collect();
    // Lateness flows from a base file to the files whose classes extend it, so it is propagated
    // along the reversed edges once rather than by rescanning every edge until nothing changes.
    let mut subclass_files: HashMap<&PathBuf, Vec<&PathBuf>> = HashMap::default();
    for (_, home, base_file) in &base_edges {
        if kept_classes.contains(home) {
            subclass_files.entry(base_file).or_default().push(&home.0);
        }
    }
    let mut pending: Vec<PathBuf> = late_files.iter().cloned().collect();
    while let Some(file) = pending.pop() {
        for subclass in subclass_files.get(&file).into_iter().flatten() {
            if late_files.insert((*subclass).clone()) {
                pending.push((*subclass).clone());
            }
        }
    }
    let mut order: Vec<PathBuf> = Vec::new();
    {
        let mut placed: HashSet<PathBuf> = HashSet::default();
        for path in graph
            .files
            .keys()
            .filter(|p| !graph.runtime.contains(*p) && !late_files.contains(*p))
        {
            place(path, &base_files, &mut placed, &mut order)?;
        }
        order.extend(graph.order.iter().cloned());
        for path in graph.files.keys().filter(|p| late_files.contains(*p)) {
            place(path, &base_files, &mut placed, &mut order)?;
        }
    }
    Ok(order)
}

/// Places `root` after every base file it reaches, depth first with an explicit stack so a long
/// inheritance chain cannot overflow the call stack. Modules are placed whole, so modules that
/// each hold a base of a class in the other cannot be ordered.
fn place(
    root: &PathBuf,
    base_files: &HashMap<PathBuf, Vec<PathBuf>>,
    placed: &mut HashSet<PathBuf>,
    order: &mut Vec<PathBuf>,
) -> Result<()> {
    if placed.contains(root) {
        return Ok(());
    }
    // `visiting` mirrors the paths on `stack`, so a cycle is found without searching the stack.
    let mut visiting: HashSet<&PathBuf> = HashSet::default();
    let mut stack: Vec<(&PathBuf, usize)> = vec![(root, 0)];
    visiting.insert(root);
    while let Some(&mut (path, ref mut next)) = stack.last_mut() {
        let bases = base_files.get(path).map_or(&[][..], Vec::as_slice);
        let Some(base) = bases.get(*next) else {
            stack.pop();
            visiting.remove(path);
            placed.insert(path.clone());
            order.push(path.clone());
            continue;
        };
        *next += 1;
        if placed.contains(base) {
            continue;
        }
        typeudon_hir::ensure_supported!(
            !visiting.contains(base),
            "{}: type-only modules that extend each other's classes cannot be ordered",
            base.display()
        );
        visiting.insert(base);
        stack.push((base, 0));
    }
    Ok(())
}

/// The resolved class tables that `file_references` reads, which no phase changes once the
/// per-file loop starts.
struct ClassTables<'a> {
    runtime_names: &'a HashMap<P<Node>, &'static str>,
    names: &'a HashMap<P<Symbol>, String>,
    types: &'a written_type::LinkedTypes<'a>,
    class_homes: &'a HashMap<P<Symbol>, (PathBuf, String)>,
    class_nodes: &'a HashMap<P<Symbol>, P<Node>>,
    projected_classes: &'a HashSet<P<Symbol>>,
    kept_classes: &'a HashSet<(PathBuf, String)>,
    error_lineage: &'a HashSet<P<Symbol>>,
    project_roots: &'a HashSet<P<Node>>,
    handle_interfaces: &'a HashSet<P<Node>>,
    erased: &'a HashSet<P<Symbol>>,
    kept_constant_symbols: &'a HashSet<P<Symbol>>,
}

struct FileReferences {
    replacements: HashMap<SourceOffset, String>,
    /// Checked names preserved across linking.
    name_edits: std::vec::Vec<(SiteRef, String)>,
    type_queries: HashMap<SourceOffset, String>,
    forbidden: HashSet<SourceOffset>,
    host_base_references: HashSet<SourceOffset>,
}

/// Resolves what every identifier of one file refers to: the spelling it is rewritten to, the
/// classes and bases it names, and the references the file may not keep.
#[allow(clippy::too_many_arguments)]
fn file_references(
    checker: &mut tsrs_checker::Checker,
    host: crate::check::HostBehaviour,
    file: &load::File,
    inventory: &[P<Node>],
    graph: &load::Graph,
    bases: &mut erased_classes::Bases,
    tables: &ClassTables<'_>,
) -> Result<FileReferences> {
    let ClassTables {
        runtime_names,
        names,
        types,
        class_homes,
        class_nodes,
        projected_classes,
        kept_classes,
        error_lineage,
        project_roots,
        handle_interfaces: _,
        erased,
        kept_constant_symbols,
    } = tables;
    let mut replacements = HashMap::default();
    let mut name_edits = std::vec::Vec::new();
    let mut forbidden = HashSet::default();
    let mut host_base_references = HashSet::default();
    for &node in inventory {
        if let Some(name) = runtime_names.get(&node) {
            let site = Site::<Expr>::of_tsrs_expr(&file.source, node)
                .context("missing callable name site")?;
            let literal = serde_json::to_string(name)?;
            name_edits.push((SiteRef::of(&site), format!("({literal} as string)")));
        }
        if node.kind() != Kind::Identifier {
            continue;
        }
        let symbol = typeudon_frontend_registration::symbol_uses::use_symbol(
            checker,
            node,
            |checker, node| checker.symbol_at(node),
        );
        let Some(symbol) = symbol else {
            continue;
        };
        let target = linked_target(checker, names, symbol);
        let start = node
            .global_pos()
            .map(|start| tsrs_scanner::skip_trivia(&file.source, start));
        if let Some(start) = start
            && host
                .type_udon_behaviour
                .is_some_and(|base| canonical(checker, symbol).declarations() == [base])
        {
            host_base_references.insert(SourceOffset(start));
        }
        // A class of another type-only module is projected too, so the interface can extend it.
        if let Some(start) = start
            && projected_classes.contains(&target)
        {
            bases.projected.insert(SourceOffset(start));
            if class_homes
                .get(&target)
                .is_some_and(|home| kept_classes.contains(home))
            {
                bases.kept.insert(SourceOffset(start));
            }
        }
        if let Some(start) = start
            && runtime_class_base(
                checker,
                target,
                class_homes,
                class_nodes,
                &graph.runtime,
                host.type_udon_behaviour,
            )
        {
            bases.runtime.insert(SourceOffset(start));
        }
        // A built-in Error constructor of the library, a class of a runtime module that extends
        // one, or a type-only class that does.
        if let Some(start) = start
            && (error_lineage.contains(&target)
                || library_error(target, project_roots)
                || runtime_error_class(
                    checker,
                    target,
                    class_homes,
                    class_nodes,
                    &graph.runtime,
                    project_roots,
                ))
        {
            bases.error.insert(SourceOffset(start));
        }
        let Some(name) = names.get(&target) else {
            continue;
        };
        let Some(start) = start else {
            continue;
        };
        let name = name.clone();
        if name != node.text()
            && let Some((site, written)) =
                crate::check::written_identifier_nameof(checker, node, &file.source)?
        {
            // The host intrinsic has result type string, not the literal type of its result.
            let literal = serde_json::to_string(&written)?;
            name_edits.push((SiteRef::of(&site), format!("({literal} as string)")));
        }
        replacements.insert(SourceOffset(start), name);
        if erased.contains(&target) && !kept_constant_symbols.contains(&target) {
            forbidden.insert(SourceOffset(start));
        }
    }
    name_edits.sort_by_key(|(site, _)| (site.start, site.end));
    ensure!(
        name_edits
            .windows(2)
            .all(|pair| pair[0].0.end <= pair[1].0.start),
        "overlapping linked names"
    );
    Ok(FileReferences {
        replacements,
        name_edits,
        type_queries: type_queries::project_erased_aliases(
            checker,
            types,
            file,
            inventory,
            erased,
            kept_constant_symbols,
            project_roots,
        ),
        forbidden,
        host_base_references,
    })
}

/// The handle interfaces, the module evaluation order and the runtime edges of the project.
struct Modules {
    handle_interfaces: HashSet<P<Node>>,
    inventory_of: HashMap<PathBuf, usize>,
}

fn resolve_modules(
    checker: &mut tsrs_checker::Checker,
    program: &tsrs_compiler::Program,
    host: crate::check::HostBehaviour,
    entry: &Path,
    graph: &mut load::Graph,
    inventories: &mut Inventories,
) -> Result<Modules> {
    // The interfaces a serialized field holds handles of are recorded as behaviour handles, and a
    // call through one reaches every implementer of it.
    let handle_interfaces = interface_handles::of_program(
        checker,
        &host.serializing(),
        host.type_udon_behaviour,
        &crate::check::behaviour_lookup_declarations(program),
        inventories,
        graph,
        entry,
    )?;
    let inventory_of: HashMap<PathBuf, usize> = inventories
        .iter()
        .enumerate()
        .map(|(index, (file, _, _))| (file.path.clone(), index))
        .collect();
    for (file, _, inventory) in inventories.iter() {
        let mut values = HashSet::default();
        for &node in inventory {
            if node.kind() == Kind::Identifier
                && let Some(symbol) = checker.symbol_at(node)
                && canonical(checker, symbol)
                    .flags()
                    .intersects(SymbolFlags::Value)
                && let Some(start) = node.global_pos()
            {
                values.insert(tsrs_scanner::skip_trivia(&file.source, start));
            }
        }
        for edge in &mut graph.files.get_mut(&file.path).unwrap().edges {
            if !edge.bindings.is_empty() {
                edge.runtime &= edge.bindings.iter().any(|s| values.contains(s));
            }
        }
    }
    graph.visit(entry)?;
    for file in graph.files.values_mut() {
        file.runtime = graph.runtime.contains(&file.path);
    }
    for (file, _, _) in inventories.iter_mut() {
        file.runtime = graph.runtime.contains(&file.path);
    }
    let mut evaluation = crate::check::module_evaluation::Evaluation::default();
    for (_, source, inventory) in inventories.iter() {
        evaluation.collect(checker, inventory, source.as_node());
    }
    for path in &graph.order {
        let (_, source, _) = &inventories[inventory_of[path]];
        evaluation
            .evaluate(checker, source.as_node())
            .map_err(|error| {
                let file = evaluation
                    .refused_in()
                    .and_then(|name| graph.files.iter().find(|(own, _)| vfs_path(own) == name));
                in_file(error, file.map_or(&graph.files[path], |(_, file)| file))
            })?;
    }
    Ok(Modules {
        handle_interfaces,
        inventory_of,
    })
}

/// Names the class that carries the readonly literal initializers of each projected class, under a
/// name no source declares.
fn carrier_names<'a>(
    next: &'a mut usize,
    reserved: &'a mut HashSet<String>,
) -> impl FnMut() -> String + 'a {
    move || loop {
        let name = format!("__tu_fresh_{next}");
        *next += 1;
        if reserved.insert(name.clone()) {
            break name;
        }
    }
}

/// The linked project before any module is added to it.
fn unlinked_project(entry: &Path) -> LinkedProject {
    LinkedProject {
        held_refusal: None,
        deferred_reason_claims: Vec::new(),
        text_forms: Default::default(),
        entry: entry.to_path_buf(),
        source: String::new(),
        origins: vec![],
        renames: Default::default(),
        entry_classes: vec![],
        identity: None,
        type_id_prefixes: Default::default(),
        original_classes: Vec::new(),
        root_classes: Default::default(),
        constructed_classes: vec![],
        ancestor_prefixes: Default::default(),
        interface_exports: Default::default(),
        behaviour_handles: Vec::new(),
        behaviour_classes: Vec::new(),
        verbatim: false,
        joined: None,
        derived: vec![],
        sub_programs: Default::default(),
    }
}

mod class_origins;
use class_origins::{NominalLineage, NominalOrigins, original_classes};

fn runtime_names(
    inventories: &Inventories,
    checker: &mut tsrs_checker::Checker,
    program: &tsrs_compiler::Program,
    host: crate::check::HostBehaviour,
) -> HashMap<P<Node>, &'static str> {
    inventories
        .iter()
        .filter(|(file, _, _)| file.runtime)
        .flat_map(|(_, _, nodes)| nodes)
        .filter_map(|&node| {
            crate::check::runtime_name_read(checker, program, host, node).map(|name| (node, name))
        })
        .collect()
}

fn bind_class_homes(
    classes: &mut [typeudon_frontend_registration::shared::BehaviourClass],
    tables: &ClassTables<'_>,
    modules: Option<Arc<typeudon_frontend_registration::shared::RemoteModules>>,
) {
    // A package need not have a public identity. Its checked declarations still have
    // unique homes, and relocating the common directory preserves their relative order.
    // Within a module put the declarations marked for export before private
    // helpers. Read the original modifier, which linking can erase.
    let mut homes: Vec<_> = tables
        .class_homes
        .iter()
        .filter_map(|(symbol, (path, name))| {
            let exported = tables.class_nodes[symbol]
                .modifier_flags()
                .contains(tsrs_ast::ModifierFlags::Export);
            Some(((path, !exported, name), tables.names.get(symbol)?))
        })
        .collect();
    homes.sort_unstable_by_key(|(home, _)| *home);
    let declaration_order: HashMap<_, _> = homes
        .into_iter()
        .enumerate()
        .map(|(rank, (_, linked))| (linked.as_str(), rank))
        .collect();
    for class in classes {
        class.declaration_order = declaration_order.get(class.name.as_str()).copied();
        class.modules = modules
            .as_ref()
            .filter(|snapshot| {
                snapshot
                    .classes
                    .iter()
                    .any(|(_, _, linked, _)| *linked == class.name)
            })
            .cloned();
    }
}

fn link_checked(
    entry: &Path,
    mut graph: load::Graph,
    checked: &Checked,
    ahead: text_facts::Ahead,
) -> Result<LinkedProject> {
    let Checked {
        ctx,
        program,
        hidden,
        deferred,
    } = checked;
    let _memo = SymbolMemo::begin();
    let root = program
        .get_source_file(&vfs_path(entry))
        .context("entry source missing from checked program")?;
    // Keep one checker arena: type/symbol handles from different pools cannot mix.
    let mut checker = program.get_type_checker_for_file(ctx, root);
    let host = crate::check::host_behaviour(program);
    let text_facts::Computed {
        certificates,
        facts,
    } = ahead.wait()?;
    let (mut inventories, mut reserved) =
        inventory_files(program, &graph, &mut checker, certificates)?;
    let Modules {
        handle_interfaces,
        inventory_of,
    } = resolve_modules(
        &mut checker,
        program,
        host,
        entry,
        &mut graph,
        &mut inventories,
    )?;
    let Declarations {
        mut names,
        mut renames,
        mut type_id_prefixes,
        root_classes,
        class_homes,
        class_nodes,
        interface_homes,
        erased,
        projected_classes,
        projected_nodes,
        constant_candidates,
        project_roots,
        enum_candidates,
        mut next,
    } = collect_declarations(entry, &inventories, &facts, &mut checker, &mut reserved)?;
    let handle_offsets = handle_spellings(
        &inventories,
        &mut checker,
        &names,
        &handle_interfaces,
        &mut type_id_prefixes,
    )?;
    let Lineage {
        lineage,
        base_edges,
        runtime_base_edges,
        lineage_homes,
        kept_classes,
        class_based,
        error_lineage,
    } = behaviour_lineage(
        &mut checker,
        host,
        &projected_nodes,
        &class_homes,
        &class_nodes,
        &graph,
        &facts,
        &inventory_of,
        &project_roots,
    );
    bind_shared_enums(
        &mut checker,
        &inventories,
        &lineage_homes,
        &graph,
        entry,
        &mut names,
        &mut renames,
    );
    let Chains {
        extends_of,
        ancestor_prefixes,
        interface_exports,
        handle_implements,
        rooted,
        chain_bases,
    } = class_chains(
        &mut checker,
        host,
        entry,
        &inventories,
        &graph,
        &projected_nodes,
        &class_homes,
        &class_nodes,
        &interface_homes,
        &handle_interfaces,
        &names,
        &mut type_id_prefixes,
    )?;
    let original_classes = original_classes(
        &mut checker,
        entry,
        &graph,
        NominalOrigins {
            homes: &class_homes,
            nodes: &class_nodes,
            names: &names,
        },
        NominalLineage {
            rooted: &rooted,
            projected: &lineage,
            ancestors: &ancestor_prefixes,
        },
    );
    let chain_members = chain_member_names(&extends_of, &rooted, &names);
    let mut extending_bases: Vec<(P<Symbol>, P<Symbol>)> = Vec::new();
    let runtime_names = runtime_names(&inventories, &mut checker, program, host);
    let BaseUses {
        mut typed_bases,
        chain_base_names,
    } = base_uses(
        &runtime_names,
        &mut checker,
        &inventories,
        &extends_of,
        &rooted,
        &chain_bases,
        &names,
    )?;
    let invocations = typeudon_frontend_registration::check::InvocationInventory::new(
        program,
        &mut checker,
        rooted
            .union(&lineage)
            .filter_map(|symbol| class_nodes.get(symbol).copied())
            .collect(),
        &handle_interfaces,
    );
    let types = written_type::LinkedTypes::new(program, &names);
    let Reachability {
        reached,
        mut inferred_returns,
        kept_types,
        kept_constant_symbols,
    } = reachability(
        &mut checker,
        &inventories,
        &graph,
        &types,
        &kept_classes,
        &constant_candidates,
        &invocations,
        hidden,
    );
    refuse_hidden_member(&mut inferred_returns)?;
    let KeptDeclarations {
        kept_enums,
        kept_constants,
    } = kept_declarations(
        &mut checker,
        &inventories,
        &chain_bases,
        &reached,
        &kept_constant_symbols,
        enum_candidates,
        constant_candidates,
        &mut typed_bases,
        &mut extending_bases,
    )?;
    let behaviour_prefix = fresh_behaviour_prefix(&mut next, &mut reserved);
    let mut fresh_carrier = carrier_names(&mut next, &mut reserved);
    // The project checker resolved each declaration to a unique linked binding. Helper
    // specializations use that mapping, whatever the class spelling or import alias.
    let helper_names = helper_names_of(&class_homes, &names);
    let sub_programs = linked_sub_programs(&graph, &helper_names)?;
    let mut output = LinkedProject {
        renames,
        type_id_prefixes,
        original_classes,
        root_classes,
        ancestor_prefixes,
        interface_exports,
        sub_programs,
        ..unlinked_project(entry)
    };
    let allocator = Allocator::default();
    let Unreferenced {
        symbols: unreferenced_symbols,
        helpers: unreferenced_helpers,
    } = unreferenced_helpers(
        &mut checker,
        &inventories,
        &reached,
        &inferred_returns.spelled_by_members,
        &lineage,
        &class_based,
        &error_lineage,
        &kept_constants,
        &kept_enums,
        &extending_bases,
        &mut typed_bases,
    )?;
    let order = link_order(
        &mut checker,
        &graph,
        base_edges,
        runtime_base_edges,
        &kept_classes,
        &unreferenced_symbols,
    )?;
    let retained = class_origins::retained_handles(
        &typed_bases,
        &names,
        &class_homes,
        &output.original_classes,
    )?;
    for (name, prefix) in retained {
        output.behaviour_handles.push(name.clone());
        output.type_id_prefixes.push((name, prefix));
    }
    let mut imports = HashMap::default();
    let modules = class_origins::remote_modules(
        (entry, &graph),
        program,
        &mut checker,
        NominalOrigins {
            homes: &class_homes,
            nodes: &class_nodes,
            names: &names,
        },
        (&lineage, &typed_bases),
        &handle_implements,
        &mut imports,
    )?;
    let tables = StatementTables {
        imports: &imports,
        unreferenced_helpers: &unreferenced_helpers,
        kept_types: &kept_types,
        kept_constants: &kept_constants,
        kept_enums: &kept_enums,
        handle_offsets: &handle_offsets,
        lineage_homes: &lineage_homes,
        helper_names: &helper_names,
        behaviour_prefix: &behaviour_prefix,
    };
    let class_tables = ClassTables {
        runtime_names: &runtime_names,
        names: &names,
        types: &types,
        class_homes: &class_homes,
        class_nodes: &class_nodes,
        projected_classes: &projected_classes,
        kept_classes: &kept_classes,
        error_lineage: &error_lineage,
        project_roots: &project_roots,
        handle_interfaces: &handle_interfaces,
        erased: &erased,
        kept_constant_symbols: &kept_constant_symbols,
    };
    let link = FileLink {
        host,
        graph: &graph,
        allocator: &allocator,
        class_tables: &class_tables,
        statements: &tables,
        chain_members: &chain_members,
        chain_base_names: &chain_base_names,
    };
    link_files(
        &link,
        &mut checker,
        order,
        (&inventories, &inventory_of),
        &mut inferred_returns,
        &mut output,
        &mut fresh_carrier,
    )?;
    bind_class_homes(&mut output.behaviour_classes, &class_tables, modules);
    if !output.behaviour_handles.is_empty() {
        class_origins::record_selections(
            &mut checker,
            &invocations,
            &link,
            &inventories,
            &mut output,
        );
    }
    relocate_deferred_reason_claims(&graph, &mut output, deferred)?;
    Ok(output)
}

/// Move only an exact unchanged checked occurrence through the linker's map.
fn relocate_deferred_reason_claims(
    graph: &load::Graph,
    output: &mut LinkedProject,
    deferred: &DeferredReasonClaims,
) -> Result<()> {
    // Use the same actual linked-text offset map as the diagnostic owner. A
    // projected or removed occurrence without an exact unchanged receipt is
    // an unproved source claim, never an admission through the reprint.
    for (path, claims) in deferred {
        let missing = || {
            typeudon_hir::Unsupported::reject(
                "a deferred rejection reason claim lost its exact linked occurrence",
            )
        };
        let file = graph.files.get(path).ok_or_else(missing)?;
        let linked = output
            .origins
            .iter()
            .find(|origin| &origin.path == path)
            .ok_or_else(missing)?;
        for claim in claims {
            let from = claim.origin();
            let origin = if output.verbatim {
                typeudon_hir::Origin {
                    start: linked
                        .linked_start
                        .checked_add(from.start)
                        .ok_or_else(missing)?,
                    end: linked
                        .linked_start
                        .checked_add(from.end)
                        .ok_or_else(missing)?,
                }
            } else {
                let joined = output.joined.as_ref().ok_or_else(missing)?;
                let written = match &file.written {
                    Some(old) => old.unchanged_range(from, false).ok_or_else(missing)?,
                    None => from,
                };
                let start = joined.written_offset(linked.linked_start);
                let range = typeudon_hir::Origin {
                    start: start.checked_add(written.start).ok_or_else(missing)?,
                    end: start.checked_add(written.end).ok_or_else(missing)?,
                };
                joined.unchanged_range(range, true).ok_or_else(missing)?
            };
            output.deferred_reason_claims.push(
                claim
                    .relocated(&file.source, &output.source, origin)
                    .ok_or_else(missing)?,
            );
        }
    }
    Ok(())
}

/// Links the files in `order` and puts the text to compile into `output`.
#[allow(clippy::too_many_arguments)]
fn link_files<'a>(
    link: &FileLink<'a>,
    checker: &mut tsrs_checker::Checker,
    order: Vec<PathBuf>,
    (inventories, inventory_of): (&Inventories, &HashMap<PathBuf, usize>),
    inferred_returns: &mut inferred_returns::Collected,
    output: &mut LinkedProject,
    fresh_carrier: &mut impl FnMut() -> String,
) -> Result<()> {
    let mut constructors: HashMap<String, constructor_checks::ChainConstructors> =
        HashMap::default();
    let mut names = as_written::FileNames::default();
    for path in order {
        let unit = &inventories[inventory_of[&path]];
        let bases = file_bases(&unit.0.path, inferred_returns);
        let edits = link_file(
            link,
            checker,
            path.clone(),
            unit,
            bases,
            &mut constructors,
            output,
            fresh_carrier,
        )?;
        names.insert(path, edits);
    }
    as_written::restore(link, &names, output)
}

/// The per-file facts the class erasure of one module starts from, taken out of the tables
/// collected for every module.
fn file_bases(
    path: &Path,
    inferred_returns: &mut inferred_returns::Collected,
) -> erased_classes::Bases {
    erased_classes::Bases {
        computed_keys: inferred_returns
            .computed_keys
            .remove(path)
            .unwrap_or_default(),
        authored_methods: inferred_returns
            .authored_methods
            .remove(path)
            .unwrap_or_default(),
        member_types: inferred_returns
            .member_types
            .remove(path)
            .unwrap_or_default(),
        ..Default::default()
    }
}

/// A source name must not collide with a generated name even after a suffix is added.
fn fresh_behaviour_prefix(next: &mut usize, reserved: &mut HashSet<String>) -> String {
    loop {
        let name = format!("{BEHAVIOUR_PREFIX}{}", *next);
        *next += 1;
        let prefix = format!("{name}_");
        if !reserved.iter().any(|written| written.starts_with(&prefix))
            && reserved.insert(name.clone())
        {
            break name;
        }
    }
}

/// The sub-behaviour programs of the graph, keyed by the linked name of their helper owner.
fn linked_sub_programs(
    graph: &load::Graph,
    helper_names: &HashMap<&(PathBuf, String), &String>,
) -> Result<Vec<(String, String, String)>> {
    graph
        .sub_programs
        .iter()
        .map(|site| {
            let field = if let Some(home) = &site.helper {
                let owner = helper_names.get(home).context(
                    "sub-behaviour helper declaration is missing from the linked project",
                )?;
                typeudon_frontend_registration::shared::helper_program_key(owner, &site.field)
            } else {
                site.field.clone()
            };
            Ok((field, site.class.clone(), site.program.clone()))
        })
        .collect()
}

/// The names of the classes that take part in a constructor chain: a rooted class and its rooted base.
fn chain_member_names(
    extends_of: &HashMap<P<Symbol>, P<Symbol>>,
    rooted: &HashSet<P<Symbol>>,
    names: &HashMap<P<Symbol>, String>,
) -> HashSet<String> {
    extends_of
        .iter()
        .filter(|(class, base)| rooted.contains(*class) && rooted.contains(*base))
        .flat_map(|(class, base)| [*class, *base])
        .filter_map(|class| names.get(&class).cloned())
        .collect()
}

/// The project checker already resolved each declaration to a unique linked binding. Use that
/// same mapping for helper specializations, including when different modules use the same class
/// spelling or a caller imports an alias.
fn helper_names_of<'a>(
    class_homes: &'a HashMap<P<Symbol>, (PathBuf, String)>,
    names: &'a HashMap<P<Symbol>, String>,
) -> HashMap<&'a (PathBuf, String), &'a String> {
    class_homes
        .iter()
        .filter_map(|(symbol, home)| names.get(symbol).map(|name| (home, name)))
        .collect()
}

/// What linking one file reads: the tables the earlier phases built, shared by every file.
struct FileLink<'a> {
    host: crate::check::HostBehaviour,
    graph: &'a load::Graph,
    allocator: &'a Allocator,
    class_tables: &'a ClassTables<'a>,
    statements: &'a StatementTables<'a>,
    chain_members: &'a HashSet<String>,
    chain_base_names: &'a HashSet<String>,
}

/// Rewrites one file of the project into the linked unit and appends it to `output`.
#[allow(clippy::too_many_arguments)]
fn link_file<'a>(
    link: &FileLink<'a>,
    checker: &mut tsrs_checker::Checker,
    path: PathBuf,
    (file, _, inventory): &(load::File, P<tsrs_ast::SourceFile>, Vec<P<Node>>),
    mut bases: erased_classes::Bases,
    constructors: &mut HashMap<String, constructor_checks::ChainConstructors>,
    output: &mut LinkedProject,
    fresh_carrier: &mut impl FnMut() -> String,
) -> Result<as_written::FileRenames> {
    let FileLink {
        host,
        graph,
        allocator,
        class_tables,
        statements,
        ..
    } = link;
    let class_typed_fields = class_typed_fields(checker, file, inventory, class_tables.class_homes);
    let readonly_keywords = readonly_keywords(file, inventory);
    let parsed = Parser::new(allocator, &file.source, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(crate::check::TypeScriptDiagnostics::new(format!(
            "{}: {:?}",
            path.display(),
            parsed.diagnostics
        ))
        .into());
    }
    let FileReferences {
        replacements,
        name_edits,
        type_queries,
        forbidden,
        host_base_references,
    } = file_references(
        checker,
        *host,
        file,
        inventory,
        graph,
        &mut bases,
        class_tables,
    )?;
    verify_name_sites(&parsed.program, &name_edits)?;
    let mut ast = parsed.program;
    record_classes(
        &ast,
        &path,
        ClassRecordContext {
            helper_names: statements.helper_names,
            lineage_homes: statements.lineage_homes,
            authored_methods: &bases.authored_methods,
            nominal: &output.original_classes,
            original_source: file
                .written
                .as_ref()
                .map_or(file.source.as_str(), |written| written.text.as_str()),
            written_offset: &|start| file.written_offset(start),
        },
        &mut output.behaviour_classes,
    );
    typeudon_hir::ensure_supported!(
        typeudon_frontend_registration::shared::directives_are_inert(&ast.directives),
        "{}: module directives unsupported",
        path.display()
    );
    let old = std::mem::replace(&mut ast.body, oxc_allocator::Vec::new_in(allocator));
    let handles = rewrite_statements(
        allocator,
        &mut ast,
        old,
        &path,
        graph,
        statements,
        &bases,
        fresh_carrier,
        output,
    )?;
    output.behaviour_handles.extend(
        handles
            .into_iter()
            .map(|(id, written)| replacements.get(&id).cloned().unwrap_or(written)),
    );
    let mut rewrite = Rewrite {
        allocator,
        replacements: &replacements,
        type_queries: &type_queries,
        forbidden: &forbidden,
        error: None,
        in_async: false,
        in_type_position: false,
        spelled_aliases: std::vec::Vec::new(),
    };
    rewrite.visit_program(&mut ast);
    // A `typeof` in a type alias is replaced by the type it stands for.
    let spelled_aliases = std::mem::take(&mut rewrite.spelled_aliases);
    if let Some((position, message)) = rewrite.error {
        let position = graph
            .files
            .get(&path)
            .map_or(position, |file| file.written_offset(position));
        typeudon_hir::bail_unsupported!("{}:{position}: {message}", path.display());
    }
    if let Some(form) = output.text_forms.get_mut(&path) {
        for (span, text) in spelled_aliases {
            form.replace(span, text);
        }
    }
    if graph.runtime.contains(&path) {
        take_constructors(
            &mut ast,
            &path,
            &ConstructorTables {
                chain_members: link.chain_members,
                chain_base_names: link.chain_base_names,
                host_base_references: &host_base_references,
                class_typed_fields: &class_typed_fields,
                readonly_keywords: &readonly_keywords,
            },
            constructors,
            output,
        )?;
    }
    // Where the file lies is known once the text to compile is put together.
    output.origins.push(SourceOrigin {
        path,
        linked_start: 0,
        linked_end: 0,
    });
    let name_edits = name_edits
        .into_iter()
        .map(|(site, text)| (Span::new(site.start, site.end), text))
        .collect();
    Ok(as_written::FileRenames {
        names: replacements,
        name_edits,
    })
}

/// Both parsers must name the same expression before the linker replaces its syntax.
fn verify_name_sites(program: &Program<'_>, calls: &[(SiteRef, String)]) -> Result<()> {
    if calls.is_empty() {
        return Ok(());
    }
    let mut wanted = [false; KINDS];
    for (site, _) in calls {
        wanted[site.kind] = true;
    }
    let index = SiteIndex::of(program, wanted);
    for (site, _) in calls {
        if !index.contains(site) {
            return Err(SiteMiss {
                table: "linked_name_edits",
                kind: site.kind_name,
                start: site.start,
                end: site.end,
            }
            .into_internal());
        }
    }
    Ok(())
}

/// What the constructor checks of one runtime file read.
struct ConstructorTables<'a> {
    chain_members: &'a HashSet<String>,
    chain_base_names: &'a HashSet<String>,
    host_base_references: &'a HashSet<SourceOffset>,
    class_typed_fields: &'a HashSet<SourceOffset>,
    readonly_keywords: &'a HashMap<SourceOffset, SourceOffset>,
}

/// Checks the behaviour constructors of one runtime file.
fn take_constructors(
    ast: &mut Program<'_>,
    path: &Path,
    tables: &ConstructorTables<'_>,
    constructors: &mut HashMap<String, constructor_checks::ChainConstructors>,
    output: &mut LinkedProject,
) -> Result<()> {
    for statement in &mut ast.body {
        if let Statement::ClassDeclaration(class) = statement
            && !class
                .id
                .as_ref()
                .is_some_and(|id| tables.chain_members.contains(id.name.as_str()))
            && class.heritage.as_ref().is_some_and(|heritage| {
                tables.host_base_references.contains(&SourceOffset(
                    heritage.expression.get_inner_expression().span().start,
                ))
            })
        {
            let none = HashSet::default();
            let context = constructor_checks::ConstructorContext {
                inherited_accessors: &none,
                derived: false,
                class_typed_fields: tables.class_typed_fields,
            };
            if take_one(class, &context, path, tables.readonly_keywords, output)?
                && let Some(id) = &class.id
            {
                output.constructed_classes.push(id.name.to_string());
            }
        }
    }
    for statement in &mut ast.body {
        if let Statement::ClassDeclaration(class) = statement
            && class
                .id
                .as_ref()
                .is_some_and(|id| tables.chain_members.contains(id.name.as_str()))
        {
            let name = class
                .id
                .as_ref()
                .map(|id| id.name.to_string())
                .unwrap_or_default();
            let base = match class
                .heritage
                .as_ref()
                .map(|heritage| heritage.expression.get_inner_expression())
            {
                Some(Expression::Identifier(base)) => constructors.get(base.name.as_str()).cloned(),
                _ => None,
            };
            let derived = base.is_some() || class.heritage.as_ref().is_some_and(|heritage| matches!(heritage.expression.get_inner_expression(), Expression::Identifier(base) if tables.chain_members.contains(base.name.as_str())));
            let base = base.unwrap_or_default();
            let context = constructor_checks::ConstructorContext {
                inherited_accessors: &base.accessors,
                derived,
                class_typed_fields: tables.class_typed_fields,
            };
            // The table keeps a constructor where it is written: lowering runs the
            // constructors of the chain once, base first, at the first event.
            let has_body = take_one(class, &context, path, tables.readonly_keywords, output)?;
            if has_body {
                output.constructed_classes.push(name.clone());
                if tables.chain_base_names.contains(name.as_str())
                    && let Some(why) =
                        typeudon_frontend_support::extended_constructor::refusal(class)
                {
                    typeudon_hir::bail_unsupported!(
                        "the behaviour constructor of {name}, which a class extends, {why}: Node runs it before the fields of the class below are initialized, and it runs here at the first event"
                    );
                }
            }
            let mut entry = base.clone();
            entry
                .accessors
                .extend(constructor_checks::accessor_names(class));
            constructors.insert(name, entry);
        }
    }
    Ok(())
}

/// Where the `readonly` of each property is, by the offset of the property's name.
fn readonly_keywords(
    file: &load::File,
    inventory: &[P<Node>],
) -> HashMap<SourceOffset, SourceOffset> {
    let start = |node: P<Node>| {
        let position = node.global_pos()?;
        Some(SourceOffset(tsrs_scanner::skip_trivia(
            &file.source,
            position,
        )))
    };
    inventory
        .iter()
        .filter(|node| node.kind() == Kind::PropertyDeclaration)
        .filter_map(|node| {
            let keyword = node
                .modifiers()?
                .nodes()
                .iter()
                .find(|modifier| modifier.kind() == Kind::ReadonlyKeyword)?;
            Some((start(node.name()?)?, start(*keyword)?))
        })
        .collect()
}

/// Checks the constructor of one class, and takes `readonly` off the fields it stores later in
/// the text of the file.
fn take_one(
    class: &Class<'_>,
    context: &constructor_checks::ConstructorContext<'_>,
    path: &Path,
    readonly_keywords: &HashMap<SourceOffset, SourceOffset>,
    output: &mut LinkedProject,
) -> Result<bool> {
    let Some(stored_later) = constructor_checks::take_constructor(class, context)
        .with_context(|| path.display().to_string())?
    else {
        return Ok(false);
    };
    for name in stored_later {
        let at = readonly_keywords
            .get(&name)
            .context("a readonly property has no `readonly` in its file")?;
        let keyword = Span::new(at.0, at.0 + "readonly".len() as u32);
        output
            .text_forms
            .entry(path.to_path_buf())
            .or_default()
            .replace(keyword, "");
    }
    Ok(true)
}

/// The fields whose declared type is an instance of a class the project declares, by the
/// offset of the field's name.
fn class_typed_fields(
    checker: &mut tsrs_checker::Checker,
    file: &load::File,
    inventory: &[P<Node>],
    class_homes: &HashMap<P<Symbol>, (PathBuf, String)>,
) -> HashSet<SourceOffset> {
    let mut class_typed_fields = HashSet::default();
    for &node in inventory {
        if node.kind() == Kind::PropertyDeclaration
            && let Some(annotation) = node.type_node()
            && let Some(start) = node
                .name()
                .and_then(|name| name.global_pos())
                .map(|start| tsrs_scanner::skip_trivia(&file.source, start))
        {
            let ty = checker.get_type_from_type_node_exported(annotation);
            if ty
                .symbol()
                .is_some_and(|symbol| class_homes.contains_key(&symbol))
            {
                class_typed_fields.insert(SourceOffset(start));
            }
        }
    }
    class_typed_fields
}

/// What the linking of the statements of a file reads, none of which it changes.
struct StatementTables<'a> {
    imports: &'a HashMap<(PathBuf, String), String>,
    unreferenced_helpers: &'a HashSet<(PathBuf, SourceOffset)>,
    kept_types: &'a HashSet<(PathBuf, SourceOffset)>,
    kept_constants: &'a HashSet<(PathBuf, SourceOffset)>,
    kept_enums: &'a HashSet<(PathBuf, SourceOffset)>,
    handle_offsets: &'a HashSet<(PathBuf, SourceOffset)>,
    lineage_homes: &'a HashSet<(PathBuf, String)>,
    helper_names: &'a HashMap<&'a (PathBuf, String), &'a String>,
    behaviour_prefix: &'a str,
}

/// Keeps, drops and projects the top-level statements of one file into `ast`.
/// Returns the declarations of the file whose values are
/// behaviour handles, by the offset and spelling of their name.
#[allow(clippy::too_many_arguments)]
fn rewrite_statements<'a>(
    allocator: &'a Allocator,
    ast: &mut Program<'a>,
    old: oxc_allocator::Vec<'a, Statement<'a>>,
    path: &PathBuf,
    graph: &load::Graph,
    tables: &StatementTables,
    bases: &erased_classes::Bases,
    fresh_carrier: &mut impl FnMut() -> String,
    output: &mut LinkedProject,
) -> Result<std::vec::Vec<(SourceOffset, String)>> {
    let StatementTables {
        unreferenced_helpers,
        kept_types,
        kept_constants,
        kept_enums,
        handle_offsets,
        lineage_homes,
        imports,
        helper_names: _,
        behaviour_prefix: _,
    } = tables;
    let mut form = TextForm::default();
    let mut handles = std::vec::Vec::new();
    for statement in old {
        let whole = statement.span();
        let declared = top_level::declared_class(&statement);
        if let Some(class) = declared
            && let Some(id) = &class.id
        {
            let home = (path.clone(), id.name.to_string());
            if lineage_homes.contains(&home) {
                // Decorators before `export` lie outside the statement span.
                for decorator in &class.decorators {
                    if decorator.span.end <= whole.start {
                        form.replace(decorator.span, "");
                    }
                }
                handles.push((SourceOffset(id.span.start), id.name.to_string()));
                if let Some(import) = imports.get(&home) {
                    form.replace(whole, import.clone());
                } else {
                    form.gone(whole);
                }
                continue;
            }
        }
        if let Some(class) = declared
            && let Some(id) = &class.id
            && unreferenced_helpers.contains(&(path.clone(), SourceOffset(id.span.start)))
        {
            // Why not nothing: a signature no caller can use may still name the helper, so
            // the name stays, with no member that could tie the program to another module.
            let type_parameters = class.type_parameters.as_deref();
            form.splice(whole, emptied_text(id.span, type_parameters));
            continue;
        }
        let statement = match statement {
            Statement::ImportDeclaration(import)
                if !load::host(
                    import
                        .source
                        .value
                        .as_str()
                        .context("invalid host module")?,
                ) =>
            {
                continue;
            }
            Statement::ExportNamedDeclaration(_) | Statement::ExportFromDeclaration(_) => {
                continue;
            }
            Statement::ExportDeclaration(export) => match export.unbox().declaration {
                Declaration::ClassDeclaration(v) => Statement::ClassDeclaration(v),
                Declaration::FunctionDeclaration(v) => Statement::FunctionDeclaration(v),
                Declaration::VariableDeclaration(v) => Statement::VariableDeclaration(v),
                Declaration::TSInterfaceDeclaration(v) => Statement::TSInterfaceDeclaration(v),
                Declaration::TSTypeAliasDeclaration(v) => Statement::TSTypeAliasDeclaration(v),
                Declaration::TSEnumDeclaration(v) => Statement::TSEnumDeclaration(v),
                Declaration::TSNamespaceDeclaration(v) => Statement::TSNamespaceDeclaration(v),
                _ => typeudon_hir::bail_unsupported!(
                    "{}: unsupported exported declaration",
                    path.display()
                ),
            },
            statement => statement,
        };
        if !graph.runtime.contains(path)
            && match &statement {
                Statement::TSInterfaceDeclaration(declaration) => {
                    !kept_types.contains(&(path.clone(), SourceOffset(declaration.id.span.start)))
                }
                Statement::TSTypeAliasDeclaration(declaration) => {
                    !kept_types.contains(&(path.clone(), SourceOffset(declaration.id.span.start)))
                }
                Statement::TSNamespaceDeclaration(declaration) => {
                    !kept_types.contains(&(path.clone(), SourceOffset(declaration.id.span.start)))
                }
                _ => false,
            }
        {
            form.gone(whole);
            continue;
        }
        if let Statement::TSInterfaceDeclaration(declaration) = &statement
            && handle_offsets.contains(&(path.clone(), SourceOffset(declaration.id.span.start)))
        {
            handles.push((
                SourceOffset(declaration.id.span.start),
                declaration.id.name.to_string(),
            ));
        }
        let statement = if !graph.runtime.contains(path) {
            match statement {
                Statement::ClassDeclaration(class) => erased_classes::project(
                    class.unbox(),
                    allocator,
                    bases,
                    &fresh_carrier(),
                    &mut form,
                )
                .with_context(|| path.display().to_string())?,
                statement => Some(statement),
            }
        } else {
            Some(statement)
        };
        // A class projected to an interface is said by its text edits alone.
        let Some(mut statement) = statement else {
            continue;
        };
        // Declarators that run code are dropped one by one; the safe ones still serve `typeof`.
        let kept_constant = match &mut statement {
            Statement::VariableDeclaration(list) if !graph.runtime.contains(path) => {
                let kept = |declarator: &VariableDeclarator<'_>| {
                    matches!(&declarator.id, BindingPattern::BindingIdentifier(id)
                        if kept_constants.contains(&(path.clone(), SourceOffset(id.span.start))))
                };
                // With none kept the statement goes as a whole.
                if list.declarations.iter().any(&kept) {
                    drop_declarators(list, kept, &mut form);
                }
                list.declarations.retain(&kept);
                !list.declarations.is_empty()
            }
            _ => false,
        };
        if !graph.runtime.contains(path)
            && !kept_constant
            && !matches!(
                statement,
                Statement::TSInterfaceDeclaration(_)
                    | Statement::TSTypeAliasDeclaration(_)
                    | Statement::ClassDeclaration(_)
                    | Statement::TSNamespaceDeclaration(_)
                    | Statement::ImportDeclaration(_)
            )
            && !matches!(&statement, Statement::TSEnumDeclaration(declaration)
                if kept_enums.contains(&(path.clone(), SourceOffset(declaration.id.span.start))))
        {
            form.gone(whole);
            continue;
        }
        ast.body.push(statement);
    }
    if !graph.runtime.contains(path) {
        output.text_forms.insert(path.clone(), form);
    }
    Ok(handles)
}

/// The text of the empty interface that stands for a class nothing refers to.
fn emptied_text(
    name: Span,
    parameters: Option<&TSTypeParameterDeclaration<'_>>,
) -> std::vec::Vec<text_form::Piece> {
    use text_form::Piece;
    let mut pieces = vec![Piece::Text("interface ".to_owned()), Piece::Source(name)];
    if let Some(list) = parameters {
        let mut separator = "<";
        for parameter in &list.params {
            pieces.push(Piece::Text(format!("{separator}{}", parameter.name.name)));
            if let Some(default) = &parameter.default {
                pieces.push(Piece::Text(" = ".to_owned()));
                pieces.push(Piece::Source(default.span()));
            }
            separator = ", ";
        }
        pieces.push(Piece::Text(">".to_owned()));
    }
    pieces.push(Piece::Text(" {}".to_owned()));
    pieces
}

/// Drops from the text the declarators of `list` that `kept` refuses, with their commas.
fn drop_declarators(
    list: &VariableDeclaration<'_>,
    kept: impl Fn(&VariableDeclarator<'_>) -> bool,
    form: &mut TextForm,
) {
    let spans: std::vec::Vec<_> = list
        .declarations
        .iter()
        .map(|declarator| (declarator.span, kept(declarator)))
        .collect();
    // The end of the last declarator kept, and whether one was dropped since.
    let mut last: Option<u32> = None;
    let mut dropped = false;
    for &(span, keep) in &spans {
        if !keep {
            dropped = true;
            continue;
        }
        if dropped {
            match last {
                Some(end) => form.replace(Span::new(end, span.start), ", "),
                None => form.replace(Span::new(spans[0].0.start, span.start), ""),
            }
        }
        last = Some(span.end);
        dropped = false;
    }
    if let (true, Some(end), Some(&(final_span, _))) = (dropped, last, spans.last()) {
        form.replace(Span::new(end, final_span.end), "");
    }
}

pub(super) struct ClassRecordContext<'a> {
    pub helper_names: &'a HashMap<&'a (PathBuf, String), &'a String>,
    pub lineage_homes: &'a HashSet<(PathBuf, String)>,
    pub authored_methods:
        &'a HashMap<SourceOffset, typeudon_frontend_registration::check::AuthoredMethod>,
    pub nominal: &'a [typeudon_frontend_registration::shared::OriginalClassDeclaration],
    pub original_source: &'a str,
    pub written_offset: &'a dyn Fn(u32) -> u32,
}

/// Records what each class of `ast` writes, before any step changes it, under the linked name.
pub(super) fn record_classes(
    ast: &Program<'_>,
    path: &Path,
    context: ClassRecordContext<'_>,
    classes: &mut std::vec::Vec<typeudon_frontend_registration::shared::BehaviourClass>,
) {
    use sha2::{Digest, Sha256};
    let ClassRecordContext {
        helper_names,
        lineage_homes,
        authored_methods,
        nominal,
        original_source,
        written_offset,
    } = context;
    let mut revision = None;
    for statement in &ast.body {
        let Some(class) = top_level::declared_class(statement) else {
            continue;
        };
        let Some(id) = &class.id else {
            continue;
        };
        let name = helper_names
            .get(&(path.to_path_buf(), id.name.to_string()))
            .map_or_else(|| id.name.to_string(), |name| (*name).clone());
        let site = typeudon_frontend_registration::shared::BehaviourClassSite {
            declaration_start: written_offset(id.span.start),
            revision: *revision
                .get_or_insert_with(|| Sha256::digest(original_source.as_bytes()).into()),
        };
        // Tie the written class occurrence to the original checked nominal declaration.
        let origin = nominal
            .iter()
            .find(|class| {
                class.linked_name == name
                    && class.declaration_start == written_offset(id.span.start)
            })
            .map(|class| typeudon_hir::BehaviourClassOrigin {
                prefix: class.prefix.text(),
                declaration_start: class.declaration_start,
                revision: site.revision,
            });
        // A signature without a body beside an implementation of its name is an overload's and
        // names nothing. Alone it is a declared or abstract method, which callers call.
        let written: std::vec::Vec<_> = class
            .body
            .body
            .iter()
            .filter_map(|element| {
                let (mut method, has_body) = written_method(authored_methods, element)?;
                let ClassElement::MethodDefinition(definition) = element else {
                    return None;
                };
                method.key_start = written_offset(definition.key.span().start);
                method.origin = origin
                    .as_ref()
                    .map(|class| typeudon_hir::BehaviourMemberOrigin {
                        class: class.clone(),
                        key_start: method.key_start,
                        name: method.name.clone(),
                        is_static: method.is_static,
                    });
                Some((method, has_body))
            })
            .collect();
        let mut occurrences = HashMap::default();
        for (method, _) in &written {
            *occurrences
                .entry((method.is_static, method.name.clone()))
                .or_insert(0usize) += 1;
        }
        let implemented: HashSet<_> = written
            .iter()
            .filter(|(_, has_body)| *has_body)
            .map(|(method, _)| (method.is_static, method.name.clone()))
            .collect();
        // A behaviour exports no static member of a base, and a caller may hold the base alone.
        let base = class.decorators.is_empty()
            && lineage_homes.contains(&(path.to_path_buf(), id.name.to_string()));
        let methods = written
            .into_iter()
            .filter(|(method, has_body)| {
                !(base && method.is_static)
                    && (*has_body
                        || !implemented.contains(&(method.is_static, method.name.clone())))
            })
            .map(|(mut method, _)| {
                if occurrences[&(method.is_static, method.name.clone())] != 1 {
                    method.origin = None;
                }
                method
            })
            .collect();
        classes.push(typeudon_frontend_registration::shared::BehaviourClass {
            declaration_order: None,
            name,
            modules: None,
            methods,
            site,
            selections: Default::default(),
            origin,
        });
    }
}

fn written_method(
    authored_methods: &HashMap<SourceOffset, typeudon_frontend_registration::check::AuthoredMethod>,
    element: &ClassElement<'_>,
) -> Option<(typeudon_frontend_registration::shared::WrittenMethod, bool)> {
    let ClassElement::MethodDefinition(method) = element else {
        return None;
    };
    if method.kind != MethodDefinitionKind::Method || method.computed || method.value.generator {
        return None;
    }
    let name = match &method.key {
        PropertyKey::StaticIdentifier(name) => name.name.to_string(),
        PropertyKey::PrivateIdentifier(name) => format!("#{}", name.name),
        PropertyKey::StringLiteral(name) => name.value.as_str()?.to_string(),
        _ => return None,
    };
    let params = &method.value.params;
    let rest = params.rest.as_ref();
    let parameters = params
        .items
        .iter()
        .map(|parameter| &parameter.pattern)
        .chain(rest.map(|rest| &rest.rest.argument))
        .map(|pattern| match pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        })
        .collect();
    let checked = authored_methods.get(&SourceOffset(method.key.span().start));
    let written = typeudon_frontend_registration::shared::WrittenMethod {
        key_start: method.key.span().start,
        origin: None,
        name,
        is_static: method.r#static,
        invocation: checked.and_then(|method| method.invocation.clone()),
        result_slot: match &method.key {
            // Static and private-identifier methods reserve no instance result. Both written
            // identifier and string-literal method names may be normalized to an instance name.
            PropertyKey::StaticIdentifier(_) | PropertyKey::StringLiteral(_)
                if !method.r#static =>
            {
                checked.map(|method| method.result_slot)
            }
            _ => Some(false),
        },
        parameters,
        defaulted: params
            .items
            .iter()
            .any(|parameter| parameter.initializer.is_some()),
        rest: rest.is_some(),
    };
    Some((written, method.value.body.is_some()))
}

struct Rewrite<'a, 'b> {
    allocator: &'a Allocator,
    replacements: &'b HashMap<SourceOffset, String>,
    type_queries: &'b HashMap<SourceOffset, String>,
    forbidden: &'b HashSet<SourceOffset>,
    error: Option<(u32, &'static str)>,
    in_async: bool,
    /// A name in a type position, and a `typeof` there, names the declaration's type, not its
    /// erased value; one symbol can be both when a constant and a type share a name.
    in_type_position: bool,
    /// The type aliases given another type, by the range of the one they had.
    spelled_aliases: std::vec::Vec<(Span, String)>,
}
impl<'a> VisitMut<'a> for Rewrite<'a, '_> {
    fn visit_ts_type_alias_declaration(&mut self, node: &mut TSTypeAliasDeclaration<'a>) {
        if let Some(text) = self.type_queries.get(&SourceOffset(node.id.span.start)) {
            self.spelled_aliases
                .push((node.type_annotation.span(), text.clone()));
            // The text of the file no longer says what the alias had.
            return;
        }
        walk_mut::walk_ts_type_alias_declaration(self, node);
    }

    fn visit_identifier_reference(&mut self, node: &mut IdentifierReference<'a>) {
        if !self.in_type_position && self.forbidden.contains(&SourceOffset(node.span.start)) {
            self.error = Some((
                node.span.start,
                "type-only dependency requires an erased runtime declaration",
            ));
        }
        if let Some(name) = self.replacements.get(&SourceOffset(node.span.start)) {
            node.name = self.allocator.alloc_str(name).into();
        }
    }
    fn visit_ts_type_query(&mut self, node: &mut TSTypeQuery<'a>) {
        let previous = std::mem::replace(&mut self.in_type_position, true);
        walk_mut::walk_ts_type_query(self, node);
        self.in_type_position = previous;
    }
    fn visit_ts_type_name(&mut self, node: &mut TSTypeName<'a>) {
        let previous = std::mem::replace(&mut self.in_type_position, true);
        walk_mut::walk_ts_type_name(self, node);
        self.in_type_position = previous;
    }
    fn visit_binding_identifier(&mut self, node: &mut BindingIdentifier<'a>) {
        if let Some(name) = self.replacements.get(&SourceOffset(node.span.start)) {
            node.name = self.allocator.alloc_str(name).into();
        }
    }
    fn visit_assignment_target_property_identifier(
        &mut self,
        node: &mut AssignmentTargetPropertyIdentifier<'a>,
    ) {
        if self
            .replacements
            .contains_key(&SourceOffset(node.binding.span.start))
        {
            self.error = Some((
                node.span.start,
                "module binding shorthand assignment unsupported",
            ));
        }
        walk_mut::walk_assignment_target_property_identifier(self, node);
    }
    fn visit_import_expression(&mut self, node: &mut ImportExpression<'a>) {
        self.error = Some((node.span.start, "dynamic imports unsupported"));
    }
    fn visit_function(&mut self, node: &mut Function<'a>, flags: ScopeFlags) {
        let previous = self.in_async;
        self.in_async = node.r#async;
        walk_mut::walk_function(self, node, flags);
        self.in_async = previous;
    }
    fn visit_arrow_function_expression(&mut self, node: &mut ArrowFunctionExpression<'a>) {
        let previous = self.in_async;
        self.in_async = node.r#async;
        walk_mut::walk_arrow_function_expression(self, node);
        self.in_async = previous;
    }
    fn visit_await_expression(&mut self, node: &mut AwaitExpression<'a>) {
        if !self.in_async {
            self.error = Some((
                node.span.start,
                "project await outside an async function unsupported",
            ));
        }
        walk_mut::walk_await_expression(self, node);
    }
    fn visit_import_meta(&mut self, node: &mut ImportMeta) {
        self.error = Some((node.span.start, "project meta properties unsupported"));
    }
}
