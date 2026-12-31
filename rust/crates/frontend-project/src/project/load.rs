use super::*;
use oxc_ast::ast::*;
use oxc_semantic::SemanticBuilder;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use typeudon_frontend_registration::top_level;
use typeudon_frontend_support::syntax_effects::is_constant;
use typeudon_hir::HashSet;

mod derive;
mod embed;
mod implementers;
mod sub_behaviour;
pub use embed::{declared_roots, roots_of};

#[derive(Clone)]
pub(super) struct Edge {
    pub target: PathBuf,
    pub runtime: bool,
    /// `verbatimModuleSyntax` keeps the declaration whether or not a binding of it is used.
    pub kept: bool,
    pub bindings: Vec<u32>,
}
#[derive(Clone)]
pub(super) struct File {
    pub path: PathBuf,
    /// The file's text after `method_interfaces`, which keeps every line of the text as written.
    pub source: String,
    /// The text as written when `method_interfaces` rewrote it, which diagnostic locations are
    /// computed from.
    pub written: Option<crate::project::JoinedText>,
    pub edges: Vec<Edge>,
    /// Whether a statement of the file itself can have an observable effect when it is loaded.
    effects: bool,
    /// Whether `Graph::runtime` holds the file, set once the linker has visited the entry. Why a flag: the linker asks
    /// it for every node, and hashing a path costs more than the rest of a visit.
    pub runtime: bool,
}
impl File {
    /// The offset in the file as written of an offset into `source`.
    pub(super) fn written_offset(&self, offset: u32) -> u32 {
        self.written
            .as_ref()
            .map_or(offset, |written| written.written_offset(offset))
    }
}
/// The targets of one `paths` pattern and the directory they are relative to: the `baseUrl`, or
/// the directory of the file that wrote `paths` when there is none. A path, not text, so a
/// directory that is not UTF-8 resolves as it does without `extends`.
pub(super) struct Alias {
    pub directory: PathBuf,
    pub targets: Vec<String>,
}
/// Constructor specialization for one declaration. A helper site is still named
/// by its source module and declaring class at this stage, not by an owner slot.
#[derive(PartialEq, Eq)]
pub(super) struct SubProgram {
    pub helper: Option<(PathBuf, String)>,
    pub field: String,
    pub class: String,
    pub program: String,
}

pub(super) struct Graph {
    /// `compilerOptions.verbatimModuleSyntax` of the project.
    verbatim_imports: bool,
    pub files: BTreeMap<PathBuf, File>,
    pub order: Vec<PathBuf>,
    /// The names the compiler's helper sources declare or read from the global scope.
    pub taken: std::collections::HashSet<String>,
    pub runtime: HashSet<PathBuf>,
    /// The classes `@SubBehaviour` fields build, as the module that writes the import, its specifier
    /// and the imported name.
    sub_behaviours: Vec<(PathBuf, String, String)>,
    /// The `@SubBehaviour` fields built with arguments, by the file that writes them.
    argument_sites: Vec<(PathBuf, sub_behaviour::ArgumentSite)>,
    /// What naming `@SubBehaviour` array slots has read of base classes' modules.
    base_walk: std::cell::Cell<sub_behaviour::Walked>,
    /// The programs those fields need, and the program each field's slot names.
    pub derived: Vec<crate::project::DerivedProgram>,
    pub sub_programs: Vec<SubProgram>,
    pub aliases: BTreeMap<String, Alias>,
    pub base: PathBuf,
    pub libs: Vec<String>,
    /// The project boundary: the nearest ancestor of the entry with a `tsconfig.json`, `.git` or
    /// `package.json`, else the entry's own directory. No import may resolve outside it.
    root: PathBuf,
    total_bytes: u64,
    /// The files in the order they were collected, so that a refused candidate can be taken back.
    collected: Vec<PathBuf>,
    /// The bytes of files read and then taken back, still counted against the total budget.
    discarded: u64,
    /// The scan candidates that were taken back; they are not read again.
    unlinkable: HashSet<PathBuf>,
    /// The scan candidates left out as no behaviour.
    left_out: HashSet<PathBuf>,
    /// The uncommitted decorated candidates, with their text. Later rounds may hold another
    /// interface, so they are asked again without rereading for screening. The text is also the
    /// snapshot admission loads: a load reads a candidate once, so an edit made after its screening
    /// is not seen by this load. It is dropped once the attempt can no longer be undone.
    screened: BTreeMap<PathBuf, String>,
    /// What each declared interface requires of a class (see `implementers`).
    shapes: implementers::Shapes,
    /// The files read and not held (left out, or dropped with a taken-back attempt), with their
    /// sizes: charged in `discarded` until an import loads the file, which then charges it as a
    /// live file instead, so that no file is counted twice.
    charged: BTreeMap<PathBuf, u64>,
    /// The names of the interfaces the collected files declare and of the types their decorated
    /// properties hold, with an imported name taken as the declaration's (see `interface_files`).
    interfaces: HashSet<String>,
    fields: Vec<DecoratedField>,
    /// The name each `export { A as B }` gives `A`, so a barrel's rename resolves to the declaration.
    renames: BTreeMap<String, BTreeSet<String>>,
    /// The text read for a file in place of its own (the entry of a `DerivedProgram`).
    entry_text: Option<(PathBuf, String)>,
    /// The files `prefetch` read and analysed, by path, until `collect` takes them.
    prefetched: std::collections::HashMap<PathBuf, Ahead>,
}

/// Limits on what one compile may read, so a request cannot make the loader consume without bound.
const MAX_FILES: usize = 10_000;
pub(super) const MAX_FILE_BYTES: u64 = 8 << 20;
const MAX_TOTAL_BYTES: u64 = 128 << 20;
pub(super) const MAX_CONFIG_BYTES: u64 = 1 << 20;

/// Reads a text file, refusing one longer than `limit` without ever holding more than
/// `limit + 1` bytes, even if the file grows while it is being read.
pub(super) fn read_limited(path: &Path, limit: u64, what: &str) -> Result<String> {
    use std::io::Read;
    let mut bytes = Vec::new();
    let file = std::fs::File::open(path).inspect_err(|_error| {
        #[cfg(feature = "project-input-trace")]
        input::failed_open(path, _error);
    });
    let read = file
        .with_context(|| path.display().to_string())?
        .take(limit + 1)
        .read_to_end(&mut bytes);
    #[cfg(feature = "project-input-trace")]
    input::read(path, &read, &bytes);
    read.with_context(|| path.display().to_string())?;
    // Decoding first would fail on a multibyte character cut at `limit + 1` and report an
    // oversized file as invalid data.
    typeudon_hir::ensure_project!(
        bytes.len() as u64 <= limit,
        "{}: larger than the {limit}-byte limit for {what}",
        path.display()
    );
    // TypeScript drops a leading byte order mark when it reads a file, and its diagnostic offsets
    // are counted without it; every later stage must see the same text to report the same site.
    let bytes = bytes.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(&bytes);
    String::from_utf8(bytes.to_vec())
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))
        .with_context(|| path.display().to_string())
}
/// Whether `directory` holds the `package.json` of the package `specifier` names or reaches into.
fn is_package_root(directory: &Path, specifier: &str) -> bool {
    let Ok(text) = read_limited(
        &directory.join("package.json"),
        MAX_FILE_BYTES,
        "a package manifest",
    ) else {
        return false;
    };
    let Ok(serde_json::Value::Object(manifest)) = serde_json::from_str(&text) else {
        return false;
    };
    manifest
        .get("name")
        .and_then(|name| name.as_str())
        .is_some_and(|name| {
            specifier == name
                || specifier
                    .strip_prefix(name)
                    .is_some_and(|rest| rest.starts_with('/'))
        })
}
pub use crate::check::host;
/// The `compilerOptions` of a configuration with those it extends applied under it, and the
/// directory of the configuration that set each option. TypeScript resolves a relative `baseUrl`
/// and a `paths` without one against the file that wrote them, so an option can not be read
/// without knowing where it came from.
#[derive(Clone)]
struct ConfigOptions {
    options: serde_json::Map<String, serde_json::Value>,
    origin: std::collections::HashMap<String, PathBuf>,
}

/// How far `extends` may nest. A cycle is refused by name; this bounds a long chain of distinct files.
const MAX_EXTENDS_DEPTH: usize = 16;
/// How many distinct configurations one project may read, and how many names one `extends` may list.
/// A configuration is read once however many files name it, so these bound what a small untrusted
/// project can make the loader read.
const MAX_EXTENDS_FILES: usize = 64;

fn read_config(path: &Path) -> Result<serde_json::Value> {
    serde_json::from_str(&strip_jsonc(&read_limited(
        path,
        MAX_CONFIG_BYTES,
        "a project configuration",
    )?)?)
    .with_context(|| {
        format!(
            "{}: project configuration is not valid JSON with comments",
            path.display()
        )
    })
}

/// The file a relative `extends` names. TypeScript adds `.json` when the name has none, and reads a
/// package name (`@tsconfig/node20`) from `node_modules`, which this loader does not.
fn extended_config(from: &Path, name: &str) -> Result<PathBuf> {
    // TypeScript reads a backslash as a separator before it decides whether a name is relative.
    let normalized = name.replace('\\', "/");
    let name = normalized.as_str();
    typeudon_hir::ensure_project!(
        name.starts_with("./")
            || name.starts_with("../")
            || name.starts_with('/')
            || Path::new(name).is_absolute(),
        "{}: extending the package configuration {name:?} is not supported; extend a file by a relative path",
        from.display()
    );
    let named = from.parent().unwrap().join(name);
    // TypeScript adds `.json` only to a name that does not end in it, so `./base.json` that is absent
    // is an error and not a reason to read `base.json.json`.
    let mut candidates = vec![named.clone()];
    if !name.ends_with(".json") {
        let mut text = named.into_os_string();
        text.push(".json");
        candidates.push(PathBuf::from(text));
    }
    for candidate in candidates {
        // `Path::is_file` reports every metadata error as absence, which would turn an unreadable
        // ancestor into a missing file instead of the I/O error it is.
        if metadata_probe::is_file(&candidate).with_context(|| candidate.display().to_string())? {
            return Ok(candidate);
        }
    }
    typeudon_hir::bail_project!("{}: extends {name:?}, which does not exist", from.display())
}

/// `path` with `.` and `..` removed by reading it as text, not by asking the file system, so a
/// symbolic link in it keeps the place its name gives it, as it does for TypeScript.
/// `canonicalize` without the `\\?\` form Windows gives it: the type checker's file system
/// refuses a verbatim path, and every other path of the project is spelled without it.
pub fn real_path(path: &Path) -> std::io::Result<PathBuf> {
    let real = input::canonicalize(path)?;
    match real.to_str().and_then(drive_path) {
        Some(plain) => Ok(PathBuf::from(plain)),
        None => Ok(real),
    }
}

/// The `C:\dir` spelling of `\\?\C:\dir`; a verbatim UNC path has no such spelling.
fn drive_path(verbatim: &str) -> Option<&str> {
    let rest = verbatim.strip_prefix(r"\\?\")?;
    let bytes = rest.as_bytes();
    (bytes.len() >= 3 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' && bytes[2] == b'\\')
        .then_some(rest)
}

fn lexical(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut normal = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if !normal.pop() && !normal.has_root() {
                    normal.push("..");
                }
            }
            other => normal.push(other.as_os_str()),
        }
    }
    normal
}

fn config_options(
    named: &Path,
    chain: &mut Vec<PathBuf>,
    read: &mut std::collections::HashMap<PathBuf, ConfigOptions>,
) -> Result<ConfigOptions> {
    // The name locates the options (`baseUrl` and `paths` are relative to the directory the file is
    // named in) and keys the cache and the limit; the canonical path tells a file that extends
    // itself under another name from one that does not.
    let named = lexical(&std::path::absolute(named)?);
    let path = real_path(&named)?;
    typeudon_hir::ensure_project!(
        !chain.contains(&path),
        "{}: the configuration extends itself through {}",
        path.display(),
        chain
            .last()
            .map_or(path.as_path(), |last| last.as_path())
            .display()
    );
    typeudon_hir::ensure_project!(
        chain.len() < MAX_EXTENDS_DEPTH,
        "{}: more than {MAX_EXTENDS_DEPTH} configurations extend one another",
        path.display()
    );
    // Read once per name, not per file: two names of one file give its relative options two
    // directories, so the first name's result is not the second's.
    if let Some(done) = read.get(&named) {
        return Ok(done.clone());
    }
    // The files being read count too: a long chain below many finished siblings is not exempt.
    typeudon_hir::ensure_project!(
        read.len() + chain.len() < MAX_EXTENDS_FILES,
        "{}: more than {MAX_EXTENDS_FILES} configurations are extended",
        path.display()
    );
    let config = read_config(&named)?;
    chain.push(path.clone());
    let mut merged = ConfigOptions {
        options: serde_json::Map::new(),
        origin: std::collections::HashMap::new(),
    };
    // `extends` is one name, or an array whose later entries override earlier ones; the
    // configuration itself overrides all of them.
    let names: Vec<&str> = match config.get("extends") {
        None => Vec::new(),
        Some(serde_json::Value::String(name)) => vec![name.as_str()],
        Some(serde_json::Value::Array(names)) => {
            let mut strings = Vec::with_capacity(names.len());
            for name in names {
                match name.as_str() {
                    Some(name) => strings.push(name),
                    None => typeudon_hir::bail_project!(
                        "{}: extends requires a string or an array of strings",
                        path.display()
                    ),
                }
            }
            strings
        }
        Some(_) => {
            typeudon_hir::bail_project!("{}: extends requires a string or an array", path.display())
        }
    };
    typeudon_hir::ensure_project!(
        names.len() <= MAX_EXTENDS_FILES,
        "{}: extends lists more than {MAX_EXTENDS_FILES} configurations",
        path.display()
    );
    for name in names {
        let parent = config_options(&extended_config(&named, name)?, chain, read)?;
        merged.options.extend(parent.options);
        merged.origin.extend(parent.origin);
    }
    chain.pop();
    if let Some(own) = config.get("compilerOptions").and_then(|o| o.as_object()) {
        let directory = named.parent().unwrap();
        for (key, value) in own {
            merged.options.insert(key.clone(), value.clone());
            merged.origin.insert(key.clone(), directory.to_owned());
        }
    }
    read.insert(named, merged.clone());
    Ok(merged)
}

impl Graph {
    fn configured(entry: &Path, entry_text: Option<&str>) -> Result<Self> {
        let mut graph = Self {
            entry_text: entry_text.map(|text| (entry.to_owned(), text.to_owned())),
            files: BTreeMap::new(),
            order: vec![],
            taken: Default::default(),
            runtime: HashSet::default(),
            sub_behaviours: Vec::new(),
            argument_sites: Vec::new(),
            base_walk: Default::default(),
            derived: Vec::new(),
            sub_programs: Vec::new(),
            aliases: BTreeMap::new(),
            verbatim_imports: false,
            base: entry.parent().unwrap().to_owned(),
            // Not `check::default_libs()`: `link_checked` erases the runtime statements of a module
            // imported only for types, so the post-link check never sees an esnext-only API there
            // and a narrower default here would reject a program that compiles.
            libs: vec!["lib.esnext.d.ts".into()],
            root: entry.parent().unwrap().to_owned(),
            total_bytes: 0,
            collected: Vec::new(),
            discarded: 0,
            unlinkable: HashSet::default(),
            left_out: HashSet::default(),
            screened: BTreeMap::new(),
            shapes: BTreeMap::new(),
            charged: BTreeMap::new(),
            interfaces: HashSet::default(),
            fields: Vec::new(),
            renames: BTreeMap::new(),
            prefetched: Default::default(),
        };
        // The search stops at the project boundary, so a `tsconfig.json` planted in a directory
        // above the project cannot change its `paths`, `lib` or `baseUrl`.
        for parent in entry.ancestors().skip(1) {
            let config = parent.join("tsconfig.json");
            if !input::metadata(&config).is_ok_and(|m| m.is_file())
                && (input::metadata(parent.join(".git").as_path()).is_ok()
                    || input::metadata(parent.join("package.json").as_path())
                        .is_ok_and(|m| m.is_file()))
            {
                graph.root = parent.to_owned();
                break;
            }
            if input::metadata(&config).is_ok_and(|m| m.is_file()) {
                graph.root = parent.to_owned();
                // A symlinked configuration would otherwise bring in the file the boundary excludes.
                typeudon_hir::ensure_project!(
                    real_path(&config)?.starts_with(parent),
                    "{}: the project configuration resolves outside the project root {}",
                    config.display(),
                    parent.display()
                );
                let configured = config_options(
                    &config,
                    &mut Vec::new(),
                    &mut std::collections::HashMap::new(),
                )?;
                let options = &serde_json::Value::Object(configured.options.clone());
                graph.verbatim_imports = options["verbatimModuleSyntax"] == true;
                for removed in ["preserveValueImports", "importsNotUsedAsValues"] {
                    let value = &options[removed];
                    typeudon_hir::ensure_supported!(
                        value.is_null() || *value == false,
                        "{}: compilerOptions.{removed} is unsupported (TypeScript removed it); remove it, or use verbatimModuleSyntax",
                        config.display()
                    );
                }
                // TypeScript reads a null option as unset.
                if let Some(libs) = options.get("lib").filter(|libs| !libs.is_null()) {
                    graph.libs = libs
                        .as_array()
                        .ok_or_else(|| typeudon_hir::ProjectLimit::reject("compilerOptions.lib requires an array"))?
                        .iter()
                        .map(|value| {
                            let name = value
                                .as_str()
                                .ok_or_else(|| typeudon_hir::ProjectLimit::reject("compilerOptions.lib requires strings"))?;
                            // A name that no bundled library answers to would otherwise be handed
                            // on as a path and surface as an unrelated missing global type.
                            // `get_lib_file_name` also accepts a bundled file name such as `lib.es5.d.ts`, which
                            // TypeScript rejects as a `lib` value, so the name list is checked first.
                            let lowered = name.to_ascii_lowercase();
                            let Some(file) = tsrs_tsoptions::LIBS
                                .contains(&lowered.as_str())
                                .then(|| tsrs_tsoptions::get_lib_file_name(&lowered))
                                .flatten()
                            else {
                                typeudon_hir::bail_project!(
                                    "{}: compilerOptions.lib names {name:?}, which is not a library TypeScript bundles",
                                    config.display()
                                );
                            };
                            Ok(file)
                        })
                        .collect::<Result<Vec<_>>>()?;
                }
                // TypeScript reads a null option as unset.
                let base_url = match options.get("baseUrl") {
                    None | Some(serde_json::Value::Null) => None,
                    Some(value) => Some(value.as_str().ok_or_else(|| {
                        typeudon_hir::ProjectLimit::reject(
                            "compilerOptions.baseUrl requires a string",
                        )
                    })?),
                };
                graph.base = configured
                    .origin
                    .get("baseUrl")
                    .map_or(parent, |directory| directory.as_path())
                    .join(base_url.unwrap_or("."));
                if let Some(paths) = options.get("paths").filter(|paths| !paths.is_null()) {
                    let paths = paths.as_object().ok_or_else(|| {
                        typeudon_hir::ProjectLimit::reject(
                            "compilerOptions.paths requires an object",
                        )
                    })?;
                    for (name, values) in paths {
                        typeudon_hir::ensure_supported!(
                            name.matches('*').count() <= 1,
                            "unsupported paths pattern {name}"
                        );
                        let values = values
                            .as_array()
                            .ok_or_else(|| {
                                typeudon_hir::ProjectLimit::reject("paths mappings require arrays")
                            })?
                            .iter()
                            .map(|v| {
                                v.as_str().map(str::to_owned).ok_or_else(|| {
                                    typeudon_hir::ProjectLimit::reject(
                                        "paths mapping requires strings",
                                    )
                                })
                            })
                            .collect::<Result<Vec<_>>>()?;
                        typeudon_hir::ensure_project!(
                            values.iter().all(|target| target.matches('*').count() <= 1),
                            "paths mapping for {name} has more than one *"
                        );
                        // Without a `baseUrl` a mapping is relative to the file that wrote `paths`.
                        let directory = match base_url {
                            Some(_) => graph.base.clone(),
                            None => configured.origin["paths"].clone(),
                        };
                        graph.aliases.insert(
                            name.clone(),
                            Alias {
                                directory,
                                targets: values,
                            },
                        );
                    }
                }
                break;
            }
        }
        Ok(graph)
    }

    pub fn load(entry: &Path, entry_text: Option<&str>) -> Result<Self> {
        let mut graph = Self::configured(entry, entry_text)?;
        let ahead = graph.prefetch(&[entry.to_owned()], None);
        graph.prefetched.extend(ahead);
        graph.collect(entry.to_owned())?;
        graph.prefetched = Default::default();
        graph.collect_implementers()?;
        graph.prefetched = Default::default();
        graph.embed_constructed_behaviours(entry)?;
        let sites = std::mem::take(&mut graph.argument_sites);
        graph.derive_sub_behaviours(sites)?;

        Ok(graph)
    }
    /// Read the modules that may supply a class's base or a re-export of it, for the checker's
    /// binding queries only. Other imports may be unresolvable or use forms the Udon compiler
    /// rejects; they cannot establish ancestry. Missing named modules remain absent from the
    /// checker's graph, so a lineage through one cannot establish a declaration. A missing
    /// wildcard re-export, however, might make a name resolved through another export ambiguous.
    pub(super) fn lineage(entry: &Path, source: &str) -> Result<Self> {
        let mut graph = Self::configured(entry, None)?;
        let mut pending = vec![entry.to_owned()];
        let mut seen = HashSet::default();
        while let Some(path) = pending.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            typeudon_hir::ensure_project!(
                seen.len() <= MAX_FILES,
                "class lineage exceeds the source file limit"
            );
            let source = if path == entry {
                source.to_owned()
            } else {
                read_limited(&path, MAX_FILE_BYTES, "one source file")?
            };
            graph.total_bytes += source.len() as u64;
            typeudon_hir::ensure_project!(
                graph.total_bytes <= MAX_TOTAL_BYTES,
                "class lineage exceeds the source byte limit"
            );
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, &source, SourceType::ts()).parse();
            ensure!(parsed.diagnostics.is_empty(), "unparsed class lineage");
            crate::nesting::ensure_shallow(&parsed.program)?;
            let program = &parsed.program;
            let mut names: HashSet<String> = top_level::classes_with_default(program)
                .filter_map(|class| {
                    match &class.heritage.as_ref()?.expression.get_inner_expression() {
                        Expression::Identifier(name) => Some(name.name.to_string()),
                        _ => None,
                    }
                })
                .collect();
            // A barrel may import a base and then export it under a different name.
            for statement in &program.body {
                if let Statement::ExportNamedDeclaration(export) = statement {
                    names.extend(export.specifiers.iter().map(|s| s.local.name().to_string()));
                }
            }
            for statement in &program.body {
                let specifier = match statement {
                    Statement::ImportDeclaration(import)
                        if import.specifiers.iter().flatten().any(|specifier| {
                            let local = match specifier {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => &s.local,
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => &s.local,
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => &s.local,
                            };
                            names.contains(local.name.as_str())
                        }) =>
                    {
                        import.source.value.as_str()
                    }
                    Statement::ExportFromDeclaration(export) => export.source.value.as_str(),
                    Statement::ExportAllDeclaration(export) => export.source.value.as_str(),
                    _ => None,
                };
                if let Some(specifier) = specifier.filter(|s| !host(s)) {
                    match graph.resolve(&path, specifier) {
                        Ok(target) => pending.push(target),
                        // A missing named import or re-export cannot establish a class
                        // declaration. Do not reject a proven, unrelated lineage for it.
                        Err(error)
                            if error.is::<NoSuchModule>()
                                && !matches!(statement, Statement::ExportAllDeclaration(_)) => {}
                        Err(error) => return Err(error),
                    }
                }
            }
            graph.files.insert(
                path.clone(),
                File {
                    path,
                    source,
                    written: None,
                    edges: vec![],
                    effects: false,
                    runtime: false,
                },
            );
        }
        Ok(graph)
    }

    fn resolve(&self, from: &Path, specifier: &str) -> Result<PathBuf> {
        self.resolver().resolve(from, specifier)
    }

    fn resolver(&self) -> Resolver<'_> {
        Resolver {
            aliases: &self.aliases,
            root: &self.root,
            verbatim_imports: self.verbatim_imports,
        }
    }

    fn collect(&mut self, path: PathBuf) -> Result<()> {
        if self.files.contains_key(&path) {
            return Ok(());
        }
        typeudon_hir::ensure_project!(
            self.files.len() < MAX_FILES,
            "the project has more than {MAX_FILES} source files"
        );
        let (source, ahead) = match self.prefetched.remove(&path) {
            Some(ahead) => (ahead.source?, ahead.analysis),
            None => (
                match &self.entry_text {
                    Some((entry, text)) if *entry == path => text.clone(),
                    _ => match self.screened.get(&path) {
                        Some(text) => text.clone(),
                        None => read_limited(&path, MAX_FILE_BYTES, "one source file")?,
                    },
                },
                None,
            ),
        };
        typeudon_frontend_registration::unsafe_syntax::refuse(&source)
            .and_then(|()| crate::unproven_assertions::refuse(&source))
            .map_err(|error| {
                let site = crate::FileSite::in_written(&path, &source, &error);
                error.context(site)
            })?;
        self.total_bytes += source.len() as u64;
        // A base class's module is read ahead of its collection only for the names it declares;
        // one that cannot be read is reported when its import is collected.
        let base = |from: &Path, specifier: &str| {
            let module = self.resolve(from, specifier).ok()?;
            let text = match self.screened.get(&module) {
                Some(text) => text.clone(),
                None => read_limited(&module, MAX_FILE_BYTES, "one source file").ok()?,
            };
            Some((module, text))
        };
        let rewritten = sub_behaviour::rewrite_source(&path, source, &base, &self.base_walk)
            .with_context(|| path.display().to_string())?;
        let source = rewritten.text;
        self.sub_behaviours.extend(
            rewritten
                .built
                .into_iter()
                .map(|(specifier, name)| (path.clone(), specifier, name)),
        );
        self.argument_sites.extend(
            rewritten
                .with_arguments
                .into_iter()
                .map(|site| (path.clone(), site)),
        );
        if let Some(charged) = self.charged.remove(&path) {
            self.discarded = self.discarded.saturating_sub(charged);
        }
        typeudon_hir::ensure_project!(
            self.total_bytes + self.discarded <= MAX_TOTAL_BYTES,
            "the project sources exceed {MAX_TOTAL_BYTES} bytes in total"
        );
        let analysis = match ahead {
            Some(analysis) => analysis,
            None => analyze_shared(&self.resolver(), &path, &source),
        };
        let Records {
            interfaces,
            fields,
            renames,
            shapes,
        } = analysis.records;
        self.interfaces.extend(interfaces);
        self.fields.extend(fields);
        for (name, locals) in renames {
            self.renames.entry(name).or_default().extend(locals);
        }
        for (name, declared) in shapes {
            self.shapes.entry(name).or_default().extend(declared);
        }
        let Parts {
            source,
            written,
            edges,
            effects,
        } = analysis.rest?;
        self.collected.push(path.clone());
        self.files.insert(
            path.clone(),
            File {
                path,
                source,
                written,
                edges: edges.clone(),
                effects,
                runtime: false,
            },
        );
        for edge in edges {
            self.collect(edge.target)?;
        }
        Ok(())
    }
    /// Reads every file of the project when a serialized field holds handles of an interface
    ///. A call through such a field may reach any implementer, directly, through another
    /// interface or through a superclass, and the caller does not import them, so the call graph
    /// of the cycle check would miss them otherwise. The files are those of the nearest
    /// `tsconfig.json` (`files`, `include` and `exclude`, with `extends`, as plain paths or ending
    /// in `/*` or `/**/*`). Why not only the files that say `implements`: an indirect implementer
    /// need not spell the interface, and which classes implement it is known only to the checker.
    fn collect_implementers(&mut self) -> Result<()> {
        // The files of the tsconfig, listed once: the confirming rounds read the same directories.
        let mut listed: Option<Vec<PathBuf>> = None;
        loop {
            let held = holds_interface(&self.fields, &self.interfaces, &self.renames);
            if !held {
                return Ok(());
            }
            let before = self.files.len();
            let wanted = implementers::held_members(
                &self.fields,
                &self.interfaces,
                &self.renames,
                &self.shapes,
            );
            let paths = match &listed {
                Some(paths) => paths.clone(),
                None => listed.insert(interface_files(&self.root)?).clone(),
            };
            let mut screened = self.screen_ahead(&paths);
            let kept: Vec<PathBuf> = paths
                .iter()
                .filter(|path| !self.unlinkable.contains(*path))
                .filter(|path| match screened.get(*path) {
                    Some(Ok((text, screen))) => screen.kept(text, wanted.as_deref()),
                    Some(Err(_)) => false,
                    None => self.screened.get(*path).is_some_and(|text| {
                        wanted
                            .as_deref()
                            .is_none_or(|wanted| implementers::may_implement(text, wanted))
                    }),
                })
                .cloned()
                .collect();
            // The text screening read is what admission loads: handing it to the read-ahead
            // keeps each kept file to the one read.
            // Read-ahead can also borrow candidates held since earlier rounds, so an import
            // cannot read a second generation of a screened candidate.
            let ahead = self.prefetch(&kept, Some(&screened));
            self.prefetched.extend(ahead);
            for path in paths {
                // Why a file the loader cannot follow is left out: a module form it does not
                // read (a default or namespace import, `export *`) or an import that resolves to
                // nothing (a Node-side script or module, the package's own barrel), here or in a
                // file it reaches, means the file cannot be built as a program, so no cycle can
                // run through it; its own compilation reports why. A file refused for another
                // reason (a syntax error, a limit) is still an error of this entry. What the
                // attempt had brought in is dropped with it, so that no edge points at a file
                // that is missing, and its bytes stay charged (`discarded`) so that the reading
                // stays bounded by the same budget.
                if self.unlinkable.contains(&path)
                    || !self.may_declare_behaviour(
                        &path,
                        wanted.as_deref(),
                        screened.remove(&path),
                    )?
                {
                    continue;
                }
                let (mark, bytes) = (self.collected.len(), self.total_bytes);
                match self.collect(path.clone()) {
                    Err(error) if error.is::<UnreadableForm>() || error.is::<NoSuchModule>() => {
                        self.screened.remove(&path);
                        for dropped in self.collected.drain(mark..) {
                            if let Some(file) = self.files.remove(&dropped) {
                                let read = file
                                    .written
                                    .as_ref()
                                    .map_or(file.source.len(), |written| written.text.len());
                                self.charged.insert(dropped, read as u64);
                            }
                        }
                        self.discarded += self.total_bytes - bytes;
                        self.total_bytes = bytes;
                        self.unlinkable.insert(path);
                    }
                    Ok(()) => {
                        // This attempt has committed; only later attempts can now be taken back.
                        // Retain the screened generation until here: a dependency might already
                        // have been inserted when a later edge forces this attempt to roll back.
                        for adopted in &self.collected[mark..] {
                            self.screened.remove(adopted);
                            screened.remove(adopted);
                        }
                    }
                    Err(error) => return Err(error),
                }
            }
            if self.files.len() == before {
                return Ok(());
            }
        }
    }
    /// Whether the scan has to load `path`: a file with a decorated class, a declaration file or
    /// script (global declarations), one the entry already reached, or one that does not parse
    /// (the load then reports it). Why only these: a run-time handle is a `UdonBehaviour` component, and a
    /// program exists only for a class that carries a decorator (`record_behaviour_classes`; decorated
    /// classes are matched whatever name a barrel re-exports the decorator under), so
    /// a class in any other file is a helper object that no handle can hold; the interface check already refuses
    /// the program that assigns such a helper to a slot of the handle interface, naming both
    /// sites, when that program is linked. The bytes of a file left out stay charged to the
    /// source budget until an import loads it.
    fn may_declare_behaviour(
        &mut self,
        path: &Path,
        wanted: Option<&[BTreeSet<String>]>,
        ahead: Option<Result<(String, Screen)>>,
    ) -> Result<bool> {
        if self.files.contains_key(path) {
            return Ok(true);
        }
        if let Some(text) = self.screened.get(path) {
            return Ok(wanted.is_none_or(|wanted| implementers::may_implement(text, wanted)));
        }
        if self.left_out.contains(path) {
            return Ok(false);
        }
        let (text, screen) = match ahead {
            Some(read) => read?,
            None => {
                let text = read_limited(path, MAX_FILE_BYTES, "one source file")?;
                let screen = Screen::of(path, &text);
                (text, screen)
            }
        };
        let Screen {
            decorated_class,
            global,
            clean,
            unspelled,
        } = screen;
        if decorated_class
            && !global
            && clean
            && let Some(wanted) = wanted
            && !unspelled
        {
            // Charged like a file left out, until an import or a later round loads it.
            self.discarded += text.len() as u64;
            typeudon_hir::ensure_project!(
                self.total_bytes + self.discarded <= MAX_TOTAL_BYTES,
                "the project sources exceed {MAX_TOTAL_BYTES} bytes in total"
            );
            self.charged.insert(path.to_owned(), text.len() as u64);
            let keep = implementers::may_implement(&text, wanted);
            self.screened.insert(path.to_owned(), text);
            return Ok(keep);
        }
        if decorated_class || global || !clean {
            // Admission loads this text instead of reading the file again.
            self.screened.insert(path.to_owned(), text);
            return Ok(true);
        }
        self.discarded += text.len() as u64;
        typeudon_hir::ensure_project!(
            self.total_bytes + self.discarded <= MAX_TOTAL_BYTES,
            "the project sources exceed {MAX_TOTAL_BYTES} bytes in total"
        );
        self.left_out.insert(path.to_owned());
        self.charged.insert(path.to_owned(), text.len() as u64);
        Ok(false)
    }
    pub fn visit(&mut self, path: &Path) -> Result<()> {
        if !self.runtime.insert(path.to_owned()) {
            return Ok(());
        }
        for edge in self.files[path].edges.clone() {
            if edge.runtime || (edge.kept && self.has_effects(&edge.target)) {
                self.visit(&edge.target)?;
            }
        }
        self.order.push(path.to_owned());
        Ok(())
    }

    /// Whether loading the module can be observed, through what it loads in turn. An import that
    /// only `verbatimModuleSyntax` keeps matters only then: linking a module without effects would
    /// make its classes values of this program for nothing.
    fn has_effects(&self, target: &Path) -> bool {
        let mut seen: HashSet<&Path> = HashSet::default();
        let mut reached = vec![target];
        while let Some(path) = reached.pop() {
            let Some(file) = self.files.get(path) else {
                continue;
            };
            if !seen.insert(path) {
                continue;
            }
            if file.effects {
                return true;
            }
            reached.extend(
                file.edges
                    .iter()
                    .filter(|edge| edge.runtime || edge.kept)
                    .map(|edge| edge.target.as_path()),
            );
        }
        false
    }
}

/// What resolving an import reads of the graph: the `paths` aliases and the project boundary.
/// Why a type of its own: the per-file steps run on other threads, and the graph is not `Sync`.
pub(super) struct Resolver<'a> {
    aliases: &'a BTreeMap<String, Alias>,
    root: &'a Path,
    /// `verbatimModuleSyntax`: an import stays unless the declaration itself says `type`.
    verbatim_imports: bool,
}

impl Resolver<'_> {
    fn resolve(&self, from: &Path, specifier: &str) -> Result<PathBuf> {
        let candidates = if specifier.starts_with('.') {
            vec![from.parent().unwrap().join(specifier)]
        } else {
            let mut matches: Vec<_> = self
                .aliases
                .iter()
                .filter_map(|(pattern, alias)| {
                    let captured = if let Some((prefix, suffix)) = pattern.split_once('*') {
                        specifier.strip_prefix(prefix)?.strip_suffix(suffix)?
                    } else if pattern == specifier {
                        ""
                    } else {
                        return None;
                    };
                    Some((
                        pattern.find('*').unwrap_or(usize::MAX),
                        alias
                            .targets
                            .iter()
                            .map(|target| alias.directory.join(target.replace('*', captured)))
                            .collect::<Vec<_>>(),
                    ))
                })
                .collect();
            matches.sort_by_key(|(specificity, _)| std::cmp::Reverse(*specificity));
            typeudon_hir::ensure_project!(
                matches.len() < 2 || matches[0].0 != matches[1].0,
                "{}: ambiguous equally specific paths mappings for {specifier:?}",
                from.display()
            );
            matches
                .into_iter()
                .next()
                .map(|(_, targets)| targets)
                .ok_or_else(|| {
                    typeudon_hir::ProjectLimit::reject(format!(
                        "{}: unsupported package import {specifier:?}",
                        from.display()
                    ))
                    .context(NoSuchModule)
                })?
        };
        for candidate in candidates {
            // TypeScript tries the implementation before the declaration file.
            let candidates = match candidate.extension().and_then(|s| s.to_str()) {
                Some("ts") => vec![candidate],
                Some("js") => vec![
                    candidate.with_extension("ts"),
                    candidate.with_extension("d.ts"),
                ],
                None => vec![
                    candidate.with_extension("ts"),
                    candidate.with_extension("d.ts"),
                    candidate.join("index.ts"),
                    candidate.join("index.d.ts"),
                ],
                // Extensions TypeScript replaces (`./foo.tsx` finds `foo.ts`) that this loader does
                // not support stay unresolved; the arbitrary-extension order below would instead
                // pick `foo.tsx.ts` and so a different module.
                Some("tsx" | "jsx" | "mts" | "cts" | "mjs" | "cjs" | "json") => vec![],
                // The last segment only looks like an extension (`./math.utils`): TypeScript
                // appends to it, so `with_extension` would replace part of the name.
                _ => {
                    let appended = |suffix: &str| {
                        let mut name = candidate.clone().into_os_string();
                        name.push(suffix);
                        PathBuf::from(name)
                    };
                    // TypeScript tries the declaration companion `math.d.utils.ts` of an
                    // arbitrary extension before it appends `.ts`.
                    let companion = candidate.extension().map(|extension| {
                        let mut name = candidate.with_extension("").into_os_string();
                        name.push(".d.");
                        name.push(extension);
                        name.push(".ts");
                        PathBuf::from(name)
                    });
                    companion
                        .into_iter()
                        .chain([
                            appended(".ts"),
                            appended(".d.ts"),
                            candidate.join("index.ts"),
                            candidate.join("index.d.ts"),
                        ])
                        .collect()
                }
            };
            for path in candidates {
                // `Path::is_file` reports every metadata error as absence, which would turn an
                // unreadable ancestor into a project refusal instead of an I/O error.
                if metadata_probe::is_file(&path)? {
                    // Canonical, so a symlink cannot lead out of the root either.
                    let resolved = real_path(&path)?;
                    typeudon_hir::ensure_project!(
                        resolved.starts_with(self.root),
                        "{}: import {specifier:?} resolves outside the project root {}; \
                         put a tsconfig.json, package.json or .git at the root of the project",
                        from.display(),
                        self.root.display()
                    );
                    return Ok(resolved);
                }
            }
        }
        Err(typeudon_hir::ProjectLimit::reject(format!(
            "{}: unresolved project import {specifier:?}",
            from.display()
        ))
        .context(NoSuchModule))
    }
}

/// Marks the refusal of an import that names no module of the project.
#[derive(Debug)]
struct NoSuchModule;
impl std::fmt::Display for NoSuchModule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the import names no project module")
    }
}
/// Marks the refusal of a module form the loader does not read (default or namespace import,
/// `export *`, `export default`).
#[derive(Debug)]
struct UnreadableForm;
impl std::fmt::Display for UnreadableForm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the module uses a form the loader does not read")
    }
}

/// A decorated property: the names its decorators were imported under, and the names its type is
/// written with (`I`, `I | null` and arrays of either, an imported name as the one it was exported
/// under).
#[derive(Clone)]
pub(super) struct DecoratedField {
    decorators: Vec<String>,
    types: HashSet<String>,
}

/// Whether some spelling `name` may stand for, through barrel renames and type aliases, satisfies
/// `wanted`. Why every spelling: modules may export unrelated declarations under one name, and
/// telling them apart needs the module binding; reading more files than needed is the safe side.
fn reaches(
    name: &String,
    renames: &BTreeMap<String, BTreeSet<String>>,
    wanted: impl Fn(&String) -> bool,
) -> bool {
    let mut seen = BTreeSet::from([name]);
    let mut pending = vec![name];
    while let Some(name) = pending.pop() {
        if wanted(name) {
            return true;
        }
        for original in renames.get(name).into_iter().flatten() {
            if seen.insert(original) {
                pending.push(original);
            }
        }
    }
    false
}

/// Whether a property the Inspector assigns (`@SerializeField`, which the checker later resolves
/// by declaration identity) is typed by an interface the modules declare.
pub(super) fn holds_interface(
    fields: &[DecoratedField],
    interfaces: &HashSet<String>,
    renames: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    fields.iter().any(|field| {
        field
            .decorators
            .iter()
            .any(|decorator| reaches(decorator, renames, |name| name == "SerializeField"))
            && field
                .types
                .iter()
                .any(|name| reaches(name, renames, |name| interfaces.contains(name)))
    })
}

/// The names of the interfaces a module declares and of the types its decorated properties are
/// written with: `I`, `I | null` and arrays of either. An imported name stands for the name it was
/// exported under, so a local alias of the interface still matches its declaration.
pub(super) fn record_interfaces(
    program: &Program<'_>,
    interfaces: &mut HashSet<String>,
    fields: &mut Vec<DecoratedField>,
    renames: &mut BTreeMap<String, BTreeSet<String>>,
) {
    fn names(ty: &TSType<'_>, imports: &BTreeMap<String, String>, out: &mut HashSet<String>) {
        match ty {
            TSType::TSTypeReference(reference) if reference.type_arguments.is_none() => {
                if let TSTypeName::IdentifierReference(name) = &reference.type_name {
                    let local = name.name.to_string();
                    out.insert(imports.get(&local).cloned().unwrap_or(local));
                }
            }
            TSType::TSUnionType(union) => union.types.iter().for_each(|ty| names(ty, imports, out)),
            TSType::TSArrayType(array) => names(&array.element_type, imports, out),
            TSType::TSParenthesizedType(inner) => names(&inner.type_annotation, imports, out),
            _ => {}
        }
    }
    let mut imports = BTreeMap::new();
    for statement in &program.body {
        if let Statement::ImportDeclaration(import) = statement {
            for specifier in import.specifiers.iter().flatten() {
                if let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier {
                    imports.insert(
                        specifier.local.name.to_string(),
                        specifier.imported.name().to_string(),
                    );
                }
            }
        }
    }
    for statement in &program.body {
        let declaration = match statement {
            Statement::ExportDeclaration(export) => Some(&export.declaration),
            _ => None,
        };
        match (statement, declaration) {
            (Statement::TSTypeAliasDeclaration(alias), _)
            | (_, Some(Declaration::TSTypeAliasDeclaration(alias)))
                if alias.type_parameters.is_none() =>
            {
                // The alias becomes an interface (`method_interfaces`), which the handle rules
                // and the file scan of `collect_implementers` are stated for.
                if crate::method_interfaces::is_method_alias(alias) {
                    interfaces.insert(alias.id.name.to_string());
                }
                // An alias stands for the names its body is written with.
                let mut targets = HashSet::default();
                names(&alias.type_annotation, &imports, &mut targets);
                renames
                    .entry(alias.id.name.to_string())
                    .or_default()
                    .extend(targets);
            }
            (Statement::TSInterfaceDeclaration(interface), _)
            | (_, Some(Declaration::TSInterfaceDeclaration(interface))) => {
                interfaces.insert(interface.id.name.to_string());
            }
            (Statement::ClassDeclaration(class), _)
            | (_, Some(Declaration::ClassDeclaration(class))) => {
                for element in &class.body.body {
                    if let ClassElement::PropertyDefinition(field) = element
                        && let Some(annotation) = &field.type_annotation
                    {
                        let decorators: Vec<String> = field
                            .decorators
                            .iter()
                            .filter_map(|decorator| match &decorator.expression {
                                Expression::Identifier(name) => {
                                    let local = name.name.to_string();
                                    Some(imports.get(&local).cloned().unwrap_or(local))
                                }
                                _ => None,
                            })
                            .collect();
                        let mut types = HashSet::default();
                        names(&annotation.type_annotation, &imports, &mut types);
                        if !decorators.is_empty() {
                            fields.push(DecoratedField { decorators, types });
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// The entry point gives the project root its real path. An absolute configuration can
/// name that same root through a symlink. Keep the suffix lexical: it may not exist yet,
/// and resolving links below the root would change which paths an exclusion matches.
fn file_set_path(root: &Path, path: &Path) -> PathBuf {
    let path = lexical(path);
    if !path.starts_with(root) {
        let mut prefix = PathBuf::new();
        let mut rest = path.components();
        while let Some(part) = rest.next() {
            prefix.push(part);
            if real_path(&prefix).is_ok_and(|real| real == root) {
                return root.join(rest.as_path());
            }
        }
    }
    path
}

/// The `files`, `include` and `exclude` of a `tsconfig.json`, each as the paths it lists.
#[derive(Default, Clone)]
struct FileSet {
    files: Option<Vec<PathBuf>>,
    /// Each path with whether it ended in `/*`, which names the files directly inside it.
    include: Option<Vec<(PathBuf, bool)>>,
    exclude: Option<Vec<PathBuf>>,
}

/// The file set `config` states, over the one it extends: a key the file writes replaces the
/// inherited one, and each path is relative to the file that wrote it, as TypeScript reads it.
fn read_file_set(
    config: &Path,
    root: &Path,
    depth: usize,
    read: &mut std::collections::HashMap<PathBuf, FileSet>,
) -> Result<FileSet> {
    // The chain is as long as `config_options` admits, and an over-long one is refused rather than
    // cut short, because a base left unread could list the implementer that closes a cycle.
    typeudon_hir::ensure_project!(
        depth < MAX_EXTENDS_DEPTH,
        "{}: more than {MAX_EXTENDS_DEPTH} configurations extend one another",
        config.display()
    );
    if let Some(done) = read.get(config) {
        return Ok(done.clone());
    }
    let json = read_config(config)?;
    let directory = config.parent().unwrap_or(root);
    let mut set = FileSet::default();
    // `extends` is one path or an array of them, the later ones over the earlier.
    let bases: Vec<&str> = match json.get("extends") {
        Some(serde_json::Value::String(base)) => vec![base.as_str()],
        Some(serde_json::Value::Array(bases)) => {
            bases.iter().filter_map(|base| base.as_str()).collect()
        }
        _ => Vec::new(),
    };
    for base in bases {
        let inherited = read_file_set(&extended_config(config, base)?, root, depth + 1, read)?;
        set.files = inherited.files.or(set.files);
        set.include = inherited.include.or(set.include);
        set.exclude = inherited.exclude.or(set.exclude);
    }
    let listed = |key: &str| -> Result<Option<Vec<(PathBuf, bool)>>> {
        let Some(entries) = json.get(key).filter(|entries| !entries.is_null()) else {
            return Ok(None);
        };
        entries
            .as_array()
            .ok_or_else(|| typeudon_hir::ProjectLimit::reject("tsconfig files, include and exclude require arrays"))?
            .iter()
            .map(|entry| {
                let entry = entry
                    .as_str()
                    .ok_or_else(|| typeudon_hir::ProjectLimit::reject("tsconfig files, include and exclude require strings"))?;
                // A plain path, or one that ends in `/**/*` or `/*`, names a directory or a file;
                // any other wildcard is not read, because guessing would leave an implementer out
                // of the cycle check.
                let shallow = !entry.ends_with("/**/*") && entry.ends_with("/*");
                let plain = entry
                    .strip_suffix("/**/*")
                    .or_else(|| entry.strip_suffix("/*"))
                    .unwrap_or(entry);
                typeudon_hir::ensure_supported!(
                    !plain.contains(['*', '?']),
                    "{}: the pattern {entry:?} is unsupported when a program calls through an interface: write directories or files",
                    config.display()
                );
                let path = file_set_path(root, &directory.join(plain));
                typeudon_hir::ensure_project!(
                    path.starts_with(root),
                    "{}: {entry:?} is outside the project root {}",
                    config.display(),
                    root.display()
                );
                Ok((path, shallow))
            })
            .collect::<Result<_>>()
            .map(Some)
    };
    let paths = |entries: Vec<(PathBuf, bool)>| entries.into_iter().map(|(path, _)| path).collect();
    if let Some(entries) = listed("files")? {
        set.files = Some(paths(entries));
    }
    if let Some(entries) = listed("include")? {
        set.include = Some(entries);
    }
    if let Some(entries) = listed("exclude")? {
        set.exclude = Some(paths(entries));
    }
    read.insert(config.to_owned(), set.clone());
    Ok(set)
}

/// The `.ts` files (declaration files included) the `tsconfig.json` in `root` covers.
fn interface_files(root: &Path) -> Result<Vec<PathBuf>> {
    let config = root.join("tsconfig.json");
    let set = if input::metadata(&config).is_ok_and(|m| m.is_file()) {
        read_file_set(&config, root, 0, &mut std::collections::HashMap::new())?
    } else {
        FileSet::default()
    };
    // TypeScript keeps every file `files` lists whatever `exclude` says; `exclude` only filters
    // what `include` expands to.
    // Each entry is the path, whether `files` listed it, and whether only the files directly inside
    // it count (`include: [\"src/*\"]`).
    let explicit_exclude = set.exclude.clone();
    let mut pending: Vec<(PathBuf, bool, bool)> = set
        .files
        .iter()
        .flatten()
        .map(|path| (path.clone(), true, false))
        .collect();
    match (&set.files, set.include) {
        (None, None) => pending.push((root.to_owned(), false, false)),
        (_, include) => pending.extend(
            include
                .into_iter()
                .flatten()
                .map(|(path, shallow)| (path, false, shallow)),
        ),
    }
    // Without an `exclude`, TypeScript leaves out the output directory. Package directories are
    // skipped below when a walk meets one, never when `include` names one.
    let mut exclude = explicit_exclude.clone().unwrap_or_default();
    if explicit_exclude.is_none() && input::metadata(&config).is_ok_and(|m| m.is_file()) {
        let configured = config_options(
            &config,
            &mut Vec::new(),
            &mut std::collections::HashMap::new(),
        )?;
        if let Some(out_dir) = configured
            .options
            .get("outDir")
            .and_then(|dir| dir.as_str())
        {
            let base = configured
                .origin
                .get("outDir")
                .map_or(root, |dir| dir.as_path());
            exclude.push(file_set_path(root, &base.join(out_dir)));
        }
    }
    let canonical_root = real_path(root)?;
    let mut found = Vec::new();
    let mut visited = 0usize;
    while let Some((path, listed, shallow)) = pending.pop() {
        visited += 1;
        // Every directory entry counts, not only the source files, so that a tree of other files
        // cannot make the walk unbounded.
        typeudon_hir::ensure_project!(
            visited <= MAX_FILES * 10,
            "the project has more than {} files and directories to scan for implementers",
            MAX_FILES * 10
        );
        if (!listed && exclude.iter().any(|excluded| path.starts_with(excluded)))
            || input::metadata(&path).is_err()
        {
            continue;
        }
        // An explicitly listed link could lead out of the project, which no import may do.
        typeudon_hir::ensure_project!(
            real_path(&path)?.starts_with(&canonical_root),
            "{}: resolves outside the project root {}",
            path.display(),
            root.display()
        );
        if input::metadata(&path).is_ok_and(|m| m.is_dir()) {
            for entry in input::read_dir(&path)? {
                let entry = entry?.path();
                let hidden = entry
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with('.'));
                let package = entry.file_name().is_some_and(|name| {
                    ["node_modules", "bower_components", "jspm_packages"]
                        .iter()
                        .any(|package| name == *package)
                });
                if !hidden
                    && !package
                    && !input::symlink_metadata(&entry).is_ok_and(|m| m.is_symlink())
                    && !(shallow && input::metadata(&entry).is_ok_and(|m| m.is_dir()))
                {
                    pending.push((entry, false, false));
                }
            }
        } else if path.to_str().is_some_and(|name| name.ends_with(".ts")) {
            // Declaration files stay: the implementers may rely on the globals they declare.
            found.push(path);
            typeudon_hir::ensure_project!(
                found.len() <= MAX_FILES,
                "the project has more than {MAX_FILES} source files"
            );
        }
    }
    found.sort();
    found.dedup();
    Ok(found)
}

/// A declaration file only describes types; a value it declares (`declare const`, a function or a
/// class) has no implementation here for the program to run, so Node would find nothing where the
/// compiled program would be told one exists. Only type declarations are admitted.
fn reject_declared_values(path: &Path, program: &Program<'_>) -> Result<()> {
    fn value(declaration: &Declaration<'_>) -> bool {
        matches!(
            declaration,
            Declaration::VariableDeclaration(_)
                | Declaration::FunctionDeclaration(_)
                | Declaration::ClassDeclaration(_)
                | Declaration::TSEnumDeclaration(_)
        )
    }
    // A class that extends another class is the declaration of a hand-written behaviour
    // (a hand-written UdonSharp behaviour): no code of it runs here, and a caller reaches it only
    // through the events and variables its program exports. The base is checked where the
    // projection is made.
    fn declared_behaviour(declaration: &Declaration<'_>) -> bool {
        matches!(declaration, Declaration::ClassDeclaration(class)
            if class.declare && class.heritage.is_some())
    }
    for statement in &program.body {
        let declares_value = match statement {
            Statement::ClassDeclaration(class) => !(class.declare && class.heritage.is_some()),
            Statement::VariableDeclaration(_)
            | Statement::FunctionDeclaration(_)
            | Statement::TSEnumDeclaration(_) => true,
            Statement::ExportDeclaration(export) => {
                value(&export.declaration) && !declared_behaviour(&export.declaration)
            }
            _ => false,
        };
        typeudon_hir::ensure_supported!(
            !declares_value,
            "{}: a declaration file may declare only types, not values",
            path.display()
        );
    }
    Ok(())
}

/// `/// <reference path="..." />` makes the file part of the program without an import, so the
/// loader would not know to read it and the checker would report it missing. Say that it is
/// unsupported rather than let it read as a missing file. A directive is a `///` line comment
/// before the first statement; the same text inside a block comment, or after code, is not one.
pub(super) fn reject_reference_directives(
    path: &Path,
    source: &str,
    program: &Program<'_>,
) -> Result<()> {
    // A prologue such as "use strict" is kept apart from the body and also ends the header.
    let prologue = program
        .directives
        .first()
        .map(|directive| directive.span.start);
    let body = program
        .body
        .first()
        .map(|statement| oxc_span::GetSpan::span(statement).start);
    let first_statement = prologue.or(body).unwrap_or(u32::MAX);
    let directive = program.comments.iter().find(|comment| {
        comment.span.start < first_statement
            && source
                .get(comment.span.start as usize..comment.span.end as usize)
                .and_then(|text| text.strip_prefix("///"))
                // As the checker reads it: only spaces and tabs before the tag, whose whole name
                // is compared without regard to case.
                .is_some_and(|rest| {
                    rest.trim_start_matches([' ', '\t'])
                        .to_ascii_lowercase()
                        .strip_prefix("<reference")
                        .is_some_and(|after| {
                            !after
                                .starts_with(|next: char| next.is_ascii_alphabetic() || next == '-')
                        })
                })
    });
    typeudon_hir::ensure_supported!(
        directive.is_none(),
        "{}: triple-slash reference directives are unsupported; import the file instead",
        path.display()
    );
    Ok(())
}

/// Removes comments and trailing commas so that a `tsconfig.json`, which TypeScript reads as
/// JSONC, parses as JSON. String contents are left untouched. An unterminated block comment is an
/// error, and a comma is dropped only when a value precedes it and a closing bracket follows.
fn strip_jsonc(text: &str) -> Result<String> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut uncommented = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    let mut in_string = false;
    while let Some(c) = chars.next() {
        if in_string {
            uncommented.push(c);
            match c {
                '\\' => uncommented.extend(chars.next()),
                '"' => in_string = false,
                _ => {}
            }
            continue;
        }
        match (c, chars.peek()) {
            ('"', _) => {
                in_string = true;
                uncommented.push(c);
            }
            ('/', Some('/')) => {
                // The line terminators TypeScript recognizes, including a bare carriage return.
                while chars
                    .next_if(|next| !matches!(next, '\n' | '\r' | '\u{2028}' | '\u{2029}'))
                    .is_some()
                {}
            }
            ('/', Some('*')) => {
                chars.next();
                let mut previous = ' ';
                let mut closed = false;
                for next in chars.by_ref() {
                    if previous == '*' && next == '/' {
                        closed = true;
                        break;
                    }
                    previous = next;
                }
                ensure!(closed, "unterminated block comment");
                uncommented.push(' ');
            }
            // TypeScript's JSON scanner accepts these as whitespace; strict JSON does not.
            (c, _)
                if c == '\u{feff}'
                    || (c.is_whitespace() && !matches!(c, ' ' | '\t' | '\n' | '\r')) =>
            {
                uncommented.push(' ');
            }
            _ => uncommented.push(c),
        }
    }
    let characters: Vec<char> = uncommented.chars().collect();
    let mut result = String::with_capacity(characters.len());
    let mut in_string = false;
    let mut previous_significant = None;
    let mut index = 0;
    while index < characters.len() {
        let c = characters[index];
        if in_string {
            result.push(c);
            if c == '\\' {
                index += 1;
                result.extend(characters.get(index));
            } else if c == '"' {
                in_string = false;
            }
        } else if c == ',' {
            let next = characters[index + 1..]
                .iter()
                .find(|candidate| !candidate.is_whitespace());
            // `{,}`, `[,]`, `{"a":,}` and `[1,,]` have no value before the comma and stay errors.
            let trailing = matches!(next, Some('}' | ']'))
                && previous_significant
                    .is_some_and(|before| !matches!(before, '{' | '[' | ',' | ':'));
            if !trailing {
                result.push(c);
                previous_significant = Some(c);
            }
        } else {
            in_string = c == '"';
            result.push(c);
            if !c.is_whitespace() {
                previous_significant = Some(c);
            }
        }
        index += 1;
    }
    Ok(result)
}

/// What reading one file adds to the graph's tables, whatever the rest of the file does.
/// Why kept apart from `Parts`: a file refused at its imports (a form the loader does not read, an
/// import that resolves to nothing) has still recorded its interfaces and shapes, and the loader
/// that leaves such a file out keeps them.
#[derive(Clone, Default)]
pub(super) struct Records {
    interfaces: HashSet<String>,
    fields: Vec<DecoratedField>,
    renames: BTreeMap<String, BTreeSet<String>>,
    shapes: implementers::Shapes,
}

/// What a file contributes to the graph once its text is read.
#[derive(Clone)]
pub(super) struct Parts {
    source: String,
    written: Option<crate::project::JoinedText>,
    edges: Vec<Edge>,
    effects: bool,
}

pub(super) struct Analysis {
    records: Records,
    rest: Result<Parts>,
}

/// The per-file step of `Graph::collect`: it reads the text of one file and nothing else of the
/// graph, so files can be analysed on any thread, and in any order.
fn analyze(resolver: &Resolver<'_>, path: &Path, source: &str) -> Analysis {
    let mut records = Records::default();
    let rest = analyze_into(resolver, path, source, &mut records);
    Analysis { records, rest }
}

fn analyze_into(
    resolver: &Resolver<'_>,
    path: &Path,
    source: &str,
    records: &mut Records,
) -> Result<Parts> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        let span = parsed.diagnostics.errors().next().and_then(|diagnostic| {
            crate::location::offending_span(
                diagnostic
                    .labels
                    .iter()
                    .map(|label| (label.primary(), label.offset(), label.len())),
            )
        });
        return Err(crate::check::TypeScriptDiagnostics::with_location(
            span.and_then(|span| crate::Location::new(path.to_owned(), source, span)),
            format!(
                "{}: {}",
                path.display(),
                crate::location::diagnostic_messages(parsed.diagnostics.iter())
            ),
        )
        .into());
    }
    crate::nesting::ensure_shallow(&parsed.program).with_context(|| path.display().to_string())?;
    reject_reference_directives(path, source, &parsed.program)?;
    if path.to_string_lossy().ends_with(".d.ts") {
        reject_declared_values(path, &parsed.program)?;
    }
    let semantic = SemanticBuilder::new()
        .with_check_syntax_error(true)
        .build(&parsed.program);
    if !semantic.diagnostics.is_empty() {
        let span = semantic.diagnostics.first().and_then(|diagnostic| {
            crate::location::offending_span(
                diagnostic
                    .labels
                    .iter()
                    .map(|label| (label.primary(), label.offset(), label.len())),
            )
        });
        return Err(crate::check::TypeScriptDiagnostics::with_location(
            span.and_then(|span| crate::Location::new(path.to_owned(), source, span)),
            format!(
                "{}: {}",
                path.display(),
                crate::location::diagnostic_messages(semantic.diagnostics.iter())
            ),
        )
        .into());
    }
    let scoping = semantic.semantic.scoping();
    record_interfaces(
        &parsed.program,
        &mut records.interfaces,
        &mut records.fields,
        &mut records.renames,
    );
    implementers::record_shapes(&parsed.program, &mut records.shapes);
    for statement in &parsed.program.body {
        let specifiers = match statement {
            Statement::ExportNamedDeclaration(export) => Some(&export.specifiers),
            Statement::ExportFromDeclaration(export) => Some(&export.specifiers),
            _ => None,
        };
        for specifier in specifiers.into_iter().flatten() {
            records
                .renames
                .entry(specifier.exported.name().to_string())
                .or_default()
                .insert(specifier.local.name().to_string());
        }
    }
    let mut edges = Vec::new();
    for statement in &parsed.program.body {
        let edge = match statement {
            Statement::ImportDeclaration(import) => {
                typeudon_hir::ensure_supported!(
                    import.with_clause.is_none() && import.phase.is_none(),
                    "{}: import attributes/phases unsupported",
                    path.display()
                );
                let mut runtime = import.specifiers.is_none();
                let mut bindings = Vec::new();
                if let Some(specifiers) = &import.specifiers {
                    for specifier in specifiers {
                        let ImportDeclarationSpecifier::ImportSpecifier(specifier) = specifier
                        else {
                            return Err(typeudon_hir::Unsupported::reject(format!(
                                "{}: only named project imports are supported",
                                path.display()
                            ))
                            .context(UnreadableForm));
                        };
                        if specifier.import_kind == ImportOrExportKind::Value {
                            let symbol = specifier
                                .local
                                .symbol_id
                                .get()
                                .context("import binding lacks semantic identity")?;
                            ensure!(
                                !scoping
                                    .get_resolved_references(symbol)
                                    .any(|r| r.is_write()),
                                "{}:{}: imported bindings are readonly",
                                path.display(),
                                specifier.local.span.start
                            );
                            if scoping
                                .get_resolved_references(symbol)
                                .any(|r| r.flags().is_value() && !r.flags().is_value_as_type())
                            {
                                runtime = true;
                                bindings.push(specifier.local.span.start);
                            }
                        }
                    }
                }
                Some((
                    import
                        .source
                        .value
                        .as_str()
                        .context("invalid import text")?,
                    runtime && import.import_kind == ImportOrExportKind::Value,
                    import.import_kind == ImportOrExportKind::Value,
                    bindings,
                ))
            }
            Statement::ExportFromDeclaration(export) => {
                typeudon_hir::ensure_supported!(
                    export.with_clause.is_none(),
                    "{}: reexport attributes unsupported",
                    path.display()
                );
                Some((
                    export
                        .source
                        .value
                        .as_str()
                        .context("invalid reexport text")?,
                    export.export_kind == ImportOrExportKind::Value
                        && export
                            .specifiers
                            .iter()
                            .any(|s| s.export_kind == ImportOrExportKind::Value),
                    export.export_kind == ImportOrExportKind::Value,
                    export
                        .specifiers
                        .iter()
                        .filter(|s| s.export_kind == ImportOrExportKind::Value)
                        .map(|s| oxc_span::GetSpan::span(&s.exported).start)
                        .collect(),
                ))
            }
            Statement::ExportAllDeclaration(_)
            | Statement::ExportDefaultDeclaration(_)
            | Statement::TSImportEqualsDeclaration(_)
            | Statement::TSExportAssignment(_)
            | Statement::TSNamespaceExportDeclaration(_) => {
                return Err(typeudon_hir::Unsupported::reject(format!(
                    "{}: unsupported module export/import form",
                    path.display()
                ))
                .context(UnreadableForm));
            }
            _ => None,
        };
        if let Some((specifier, runtime, declared_value, bindings)) = edge {
            if host(specifier) {
                // Project paths cannot replace a fixed host ABI declaration, unless the
                // project is that package: its own checkout maps the package name to its
                // sources, and the host declarations still win there.
                ensure!(
                    !resolver.aliases.iter().any(|(pattern, alias)| {
                        let matches = if let Some((prefix, suffix)) = pattern.split_once('*') {
                            specifier
                                .strip_prefix(prefix)
                                .and_then(|rest| rest.strip_suffix(suffix))
                                .is_some()
                        } else {
                            pattern == specifier
                        };
                        matches && !is_package_root(&alias.directory, specifier)
                    }),
                    "{}: paths alias overrides trusted host module {specifier:?}",
                    path.display()
                );
            } else {
                let kept = resolver.verbatim_imports && declared_value;
                let target = resolver.resolve(path, specifier)?;
                // A declaration file has no implementation, so a runtime edge to one would be
                // dropped although Node loads a module there (or finds none).
                typeudon_hir::ensure_project!(
                    !((runtime || kept) && target.to_string_lossy().ends_with(".d.ts")),
                    "{}: {specifier:?} resolves to a declaration file, which cannot satisfy a runtime import; \
                         if only types are meant, write `import type` or `export type`",
                    path.display()
                );
                edges.push(Edge {
                    target,
                    runtime,
                    kept,
                    bindings,
                });
            }
        }
    }
    let host_names: HashSet<&str> = parsed
        .program
        .body
        .iter()
        .filter_map(|statement| match statement {
            Statement::ImportDeclaration(import)
                if import.source.value.as_str().is_some_and(host) =>
            {
                import.specifiers.as_ref()
            }
            _ => None,
        })
        .flatten()
        .map(|specifier| match specifier {
            ImportDeclarationSpecifier::ImportSpecifier(s) => s.local.name.as_str(),
            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => s.local.name.as_str(),
            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => s.local.name.as_str(),
        })
        .collect();
    let effects = parsed
        .program
        .body
        .iter()
        .any(|statement| has_load_effect(statement, &host_names));
    drop(host_names);
    drop(semantic);
    drop(parsed);
    // The arena must not stay alive while the dependencies are collected, or peak memory is
    // the sum of the arenas along the whole import chain.
    drop(allocator);
    let (source, written) = match crate::project::JoinedText::method_interfaces(source) {
        Some((rewritten, written)) => {
            // The linker compares these offsets with those of the rewritten text.
            for binding in edges.iter_mut().flat_map(|edge| &mut edge.bindings) {
                *binding = written.compiled_offset(*binding);
            }
            (rewritten, Some(written))
        }
        None => (source.to_owned(), None),
    };
    Ok(Parts {
        source,
        written,
        edges,
        effects,
    })
}

/// Whether loading a module can observe this statement of it. Anything not plainly a declaration
/// counts: a wrong yes only links a module that would otherwise be left out. `host_names` are the
/// names imported from the host modules, whose decorators run nothing.
fn has_load_effect(statement: &Statement<'_>, host_names: &HashSet<&str>) -> bool {
    use oxc_ast::ast::{
        Class, ClassElement, Declaration, Decorator, Expression, TSEnumDeclaration,
        VariableDeclaration,
    };
    // Creating a function runs none of it.
    fn inert(expression: &Expression<'_>) -> bool {
        is_constant(expression)
            || matches!(
                expression,
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
            )
    }
    // An argument of a host decorator: a constant written out, or read from a host declaration.
    fn constant(expression: &Expression<'_>, host_names: &HashSet<&str>) -> bool {
        match expression {
            Expression::ObjectExpression(object) => object.properties.iter().all(|property| {
                matches!(property, oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p)
                    if !p.computed && constant(&p.value, host_names))
            }),
            Expression::StaticMemberExpression(member) => {
                matches!(&member.object, Expression::Identifier(name)
                    if host_names.contains(name.name.as_str()))
            }
            _ => inert(expression),
        }
    }
    let host_name = |expression: &Expression<'_>| matches!(expression, Expression::Identifier(name) if host_names.contains(name.name.as_str()));
    let host_decorator = |decorator: &Decorator<'_>| match &decorator.expression {
        Expression::CallExpression(call) => {
            host_name(&call.callee)
                && call.arguments.iter().all(|argument| {
                    argument
                        .as_expression()
                        .is_some_and(|argument| constant(argument, host_names))
                })
        }
        other => host_name(other),
    };
    let decorated = |decorators: &[Decorator<'_>]| !decorators.iter().all(host_decorator);
    let field = |computed: bool, is_static: bool, value: Option<&Expression<'_>>| {
        computed || (is_static && value.is_some_and(|value| !inert(value)))
    };
    let class = |class: &Class<'_>| {
        let heritage = class
            .heritage
            .as_ref()
            .is_some_and(|heritage| !matches!(heritage.expression, Expression::Identifier(_)));
        heritage
            || decorated(&class.decorators)
            || class.body.body.iter().any(|element| match element {
                ClassElement::StaticBlock(_) => true,
                ClassElement::PropertyDefinition(p) => {
                    decorated(&p.decorators) || field(p.computed, p.r#static, p.value.as_ref())
                }
                ClassElement::AccessorProperty(p) => {
                    decorated(&p.decorators) || field(p.computed, p.r#static, p.value.as_ref())
                }
                ClassElement::MethodDefinition(method) => {
                    method.computed
                        || decorated(&method.decorators)
                        || method
                            .value
                            .params
                            .items
                            .iter()
                            .any(|parameter| decorated(&parameter.decorators))
                        || method
                            .value
                            .params
                            .rest
                            .as_ref()
                            .is_some_and(|rest| decorated(&rest.decorators))
                }
                _ => false,
            })
    };
    let variables = |list: &VariableDeclaration<'_>| {
        !list.declare
            && list
                .declarations
                .iter()
                .any(|d| d.init.as_ref().is_some_and(|init| !inert(init)))
    };
    let enumeration = |declared: &TSEnumDeclaration<'_>| {
        declared
            .body
            .members
            .iter()
            .any(|member| member.initializer.as_ref().is_some_and(|init| !inert(init)))
    };
    match statement {
        Statement::ImportDeclaration(_)
        | Statement::ExportFromDeclaration(_)
        | Statement::ExportNamedDeclaration(_)
        | Statement::FunctionDeclaration(_)
        | Statement::TSTypeAliasDeclaration(_)
        | Statement::TSInterfaceDeclaration(_) => false,
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::FunctionDeclaration(_)
            | Declaration::TSTypeAliasDeclaration(_)
            | Declaration::TSInterfaceDeclaration(_) => false,
            Declaration::ClassDeclaration(declared) => class(declared),
            Declaration::VariableDeclaration(list) => variables(list),
            Declaration::TSEnumDeclaration(declared) => enumeration(declared),
            _ => true,
        },
        Statement::ClassDeclaration(declared) => class(declared),
        Statement::VariableDeclaration(list) => variables(list),
        Statement::TSEnumDeclaration(declared) => enumeration(declared),
        _ => true,
    }
}

/// A file read, and analysed when its text is no `@SubBehaviour` rewrite's to change, ahead of the
/// order in which `collect` reaches it.
pub(super) struct Ahead {
    source: Result<String>,
    analysis: Option<Analysis>,
}

/// Why a pool of its own: a parse recurses as deep as the file nests, so the threads need the
/// stack of a compile thread, which the global pool does not give.
const POOL_STACK_BYTES: usize = 256 << 20;

/// Takes `bytes` from `remaining` unless fewer are left.
fn reserve(remaining: &std::sync::atomic::AtomicU64, bytes: u64) -> bool {
    use std::sync::atomic::Ordering::SeqCst;
    remaining
        .try_update(SeqCst, SeqCst, |left| left.checked_sub(bytes))
        .is_ok()
}

/// Reads a file ahead of the walk, or not at all when its size is not left in `remaining`.
/// Why the size is reserved before the read: checking the total between batches of reads lets
/// every read of a batch hold a whole file at once; a file left unread is read by the walk itself,
/// which charges and refuses it in order.
fn read_reserved(path: &Path, remaining: &std::sync::atomic::AtomicU64) -> Option<Result<String>> {
    let size = input::metadata(path).map_or(0, |meta| meta.len().min(MAX_FILE_BYTES + 1));
    reserve(remaining, size).then(|| read_limited(path, MAX_FILE_BYTES, "one source file"))
}

pub(super) fn pool() -> Option<&'static rayon::ThreadPool> {
    static POOL: std::sync::OnceLock<Option<rayon::ThreadPool>> = std::sync::OnceLock::new();
    POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .stack_size(POOL_STACK_BYTES)
            .thread_name(|index| format!("link-{index}"))
            .build()
            .ok()
    })
    .as_ref()
}

type AnalysisKey = (PathBuf, u64, u64, usize);

/// A map of what a batch shares, held to a cap of weight by dropping the oldest entry first.
/// Why a cap: the caches live for the whole batch, and projects that share no file would otherwise
/// keep every entry of every project.
struct Capped<K, V> {
    map: std::collections::HashMap<K, (V, usize)>,
    order: std::collections::VecDeque<K>,
    weight: usize,
}

impl<K, V> Default for Capped<K, V> {
    fn default() -> Self {
        Capped {
            map: Default::default(),
            order: Default::default(),
            weight: 0,
        }
    }
}

impl<K: std::hash::Hash + Eq + Clone, V: Clone> Capped<K, V> {
    fn get(&self, key: &K) -> Option<V> {
        self.map.get(key).map(|(value, _)| value.clone())
    }

    fn insert(&mut self, key: K, value: V, weight: usize, cap: usize) {
        if weight > cap || self.map.contains_key(&key) {
            return;
        }
        while self.weight + weight > cap
            && let Some(oldest) = self.order.pop_front()
        {
            if let Some((_, dropped)) = self.map.remove(&oldest) {
                self.weight -= dropped;
            }
        }
        self.weight += weight;
        self.order.push_back(key.clone());
        self.map.insert(key, (value, weight));
    }
}

/// An analysis weighs the length of its source text.
type Analyses = Capped<AnalysisKey, std::sync::Arc<(Records, Parts)>>;

/// What the two caches may keep together, in the weight of their entries: the batch's `Cache`
/// allowance, set when sharing begins. Why a fixed half for each: the caches then never depend on
/// each other, so what one holds cannot change with the order of the other's entries.
static CACHE_BYTES: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(4 * MAX_TOTAL_BYTES as usize);

fn analyses_cap() -> usize {
    CACHE_BYTES.load(std::sync::atomic::Ordering::SeqCst) / 2
}

fn remembered_cap() -> usize {
    CACHE_BYTES.load(std::sync::atomic::Ordering::SeqCst) / 2
}

/// A remembered answer weighs this many times the length of its text.
const REMEMBERED_WEIGHT_PER_BYTE: usize = 3;

static ANALYSES: std::sync::Mutex<Option<Analyses>> = std::sync::Mutex::new(None);
static SHARING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Keeps the analyses of files for the entries that follow, until every guard is dropped.
pub(super) struct Sharing(());

impl Sharing {
    pub(super) fn begin(cache_bytes: usize) -> Self {
        CACHE_BYTES.store(cache_bytes, std::sync::atomic::Ordering::SeqCst);
        SHARING.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Sharing(())
    }
}

impl Drop for Sharing {
    fn drop(&mut self) {
        if SHARING.fetch_sub(1, std::sync::atomic::Ordering::SeqCst) == 1 {
            *ANALYSES
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = None;
            *REMEMBERED
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = None;
        }
    }
}

fn analysis_key(resolver: &Resolver<'_>, path: &Path, source: &str) -> AnalysisKey {
    use std::hash::{Hash, Hasher};
    let hash = |salt: u8| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        salt.hash(&mut hasher);
        source.hash(&mut hasher);
        for (pattern, alias) in resolver.aliases {
            pattern.hash(&mut hasher);
            alias.directory.hash(&mut hasher);
            alias.targets.hash(&mut hasher);
        }
        resolver.root.hash(&mut hasher);
        resolver.verbatim_imports.hash(&mut hasher);
        hasher.finish()
    };
    (path.to_owned(), hash(1), hash(2), source.len())
}

/// `analyze`, remembered while a batch shares its work: the behaviours of a batch import mostly the
/// same files, and what a file adds to the graph is decided by its text and the project's paths.
/// A refused file is analysed again, so that the error is the caller's own.
fn analyze_shared(resolver: &Resolver<'_>, path: &Path, source: &str) -> Analysis {
    if SHARING.load(std::sync::atomic::Ordering::SeqCst) == 0 {
        return analyze(resolver, path, source);
    }
    let key = analysis_key(resolver, path, source);
    let known = ANALYSES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .as_ref()
        .and_then(|cache| cache.get(&key));
    if let Some(known) = known {
        return Analysis {
            records: known.0.clone(),
            rest: Ok(known.1.clone()),
        };
    }
    let analysis = analyze(resolver, path, source);
    if let Ok(parts) = &analysis.rest
        && SHARING.load(std::sync::atomic::Ordering::SeqCst) != 0
    {
        ANALYSES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get_or_insert_with(Default::default)
            .insert(
                key.clone(),
                std::sync::Arc::new((analysis.records.clone(), parts.clone())),
                key.3,
                analyses_cap(),
            );
    }
    analysis
}

type ScreenedFiles = HashMap<PathBuf, Result<(String, Screen)>>;

/// Current-round text is available to read-ahead only for selected roots. Earlier candidates
/// remain available to imports regardless of whether the current round has selected them.
fn screened_text<'a>(
    path: &Path,
    roots: &[PathBuf],
    current: Option<&'a ScreenedFiles>,
    earlier: &'a BTreeMap<PathBuf, String>,
) -> Option<&'a String> {
    current
        .and_then(|files| files.get(path))
        .and_then(|read| {
            let (text, _) = read.as_ref().ok()?;
            // These roots are a stable filter of the sorted, deduplicated interface file list.
            roots
                .binary_search_by(|root| root.as_path().cmp(path))
                .is_ok()
                .then_some(text)
        })
        .or_else(|| earlier.get(path))
}

impl Graph {
    /// Reads and analyses the files the entry reaches, a level of the import graph at a time on the
    /// pool, so that `collect` finds them done. Why `collect` still walks the graph itself: the order
    /// of its walk decides the order of files, tables and errors, and it decides which error comes first.
    fn prefetch(
        &self,
        roots: &[PathBuf],
        current: Option<&ScreenedFiles>,
    ) -> HashMap<PathBuf, Ahead> {
        let Some(pool) = pool() else {
            return HashMap::new();
        };
        let earlier = &self.screened;
        let resolver = self.resolver();
        let entry_text = self.entry_text.clone();
        let mut ahead: std::collections::HashMap<PathBuf, Ahead> = Default::default();
        let mut seen: HashSet<PathBuf> = self.files.keys().cloned().collect();
        seen.extend(self.prefetched.keys().cloned());
        let mut frontier: Vec<PathBuf> = roots
            .iter()
            .filter(|root| seen.insert((*root).clone()))
            .cloned()
            .collect();
        let remaining = std::sync::atomic::AtomicU64::new(MAX_TOTAL_BYTES);
        while !frontier.is_empty()
            && seen.len() <= MAX_FILES
            && remaining.load(std::sync::atomic::Ordering::SeqCst) > 0
        {
            let mut next = Vec::new();
            let level: Vec<(PathBuf, Ahead)> = pool.install(|| {
                use rayon::prelude::*;
                frontier
                    .par_iter()
                    .filter_map(|path| {
                        let source = match &entry_text {
                            Some((entry, text)) if entry == path => {
                                reserve(&remaining, text.len() as u64).then(|| Ok(text.clone()))?
                            }
                            _ => match screened_text(path, roots, current, earlier) {
                                Some(text) => reserve(&remaining, text.len() as u64)
                                    .then(|| Ok(text.clone()))?,
                                None => read_reserved(path, &remaining)?,
                            },
                        };
                        // A file that names `SubBehaviour` is rewritten first, by a step that
                        // keeps state between files, so `collect` analyses it itself.
                        let analysis = match &source {
                            Ok(source)
                                if !typeudon_frontend_registration::spelled_names::may_spell(
                                    source,
                                    "SubBehaviour",
                                ) =>
                            {
                                Some(analyze_shared(&resolver, path, source))
                            }
                            _ => None,
                        };
                        Some((path.clone(), Ahead { source, analysis }))
                    })
                    .collect()
            });
            for (path, file) in level {
                if let Some(Analysis {
                    rest: Ok(parts), ..
                }) = &file.analysis
                {
                    for edge in &parts.edges {
                        if seen.insert(edge.target.clone()) {
                            next.push(edge.target.clone());
                        }
                    }
                }
                ahead.insert(path, file);
            }
            frontier = next;
        }
        ahead
    }
}

/// What deciding whether a file may declare a behaviour reads of its text.
pub(super) struct Screen {
    decorated_class: bool,
    global: bool,
    /// Whether the text parses without a diagnostic.
    clean: bool,
    /// Whether a member of a class is not spelled by name; only read of a file a handle may reach.
    unspelled: bool,
}

impl Screen {
    /// Whether the scan loads the file: what `may_declare_behaviour` answers for its text.
    fn kept(&self, text: &str, wanted: Option<&[BTreeSet<String>]>) -> bool {
        match wanted {
            Some(wanted)
                if self.decorated_class && !self.global && self.clean && !self.unspelled =>
            {
                implementers::may_implement(text, wanted)
            }
            _ => self.decorated_class || self.global || !self.clean,
        }
    }

    fn of(path: &Path, text: &str) -> Self {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, text, SourceType::ts()).parse();
        let decorated_class = parsed.program.body.iter().any(|statement| {
            let Some(class) = top_level::declared_class(statement) else {
                return false;
            };
            !class.decorators.is_empty()
        });
        // A declaration file or a script (no import or export) adds its declarations to the
        // global scope of the check, so the checker needs it as a root whoever imports it.
        let global = path.to_string_lossy().ends_with(".d.ts")
            || !parsed.program.body.iter().any(|statement| {
                matches!(
                    statement,
                    Statement::ImportDeclaration(_)
                        | Statement::ExportDeclaration(_)
                        | Statement::ExportNamedDeclaration(_)
                        | Statement::ExportAllDeclaration(_)
                        | Statement::ExportDefaultDeclaration(_)
                        | Statement::TSExportAssignment(_)
                        | Statement::TSNamespaceExportDeclaration(_)
                        | Statement::TSImportEqualsDeclaration(_)
                )
            });
        let clean = parsed.diagnostics.is_empty();
        let unspelled = decorated_class
            && !global
            && clean
            && implementers::has_unspelled_members(&parsed.program);
        Screen {
            decorated_class,
            global,
            clean,
            unspelled,
        }
    }
}

impl Graph {
    /// Reads and screens, on the pool, the files of `paths` that the scan has not decided yet.
    /// Why here and not inside the scan: the scan reads every file of the project, and each read
    /// and parse stands alone, while its charges to the byte budget and its errors have to come in
    /// the order of the paths, which the scan still keeps.
    fn screen_ahead(&self, paths: &[PathBuf]) -> ScreenedFiles {
        let Some(pool) = pool() else {
            return Default::default();
        };
        let todo: Vec<&PathBuf> = paths
            .iter()
            .filter(|path| {
                !self.files.contains_key(*path)
                    && !self.screened.contains_key(*path)
                    && !self.left_out.contains(*path)
                    && !self.unlinkable.contains(*path)
            })
            .collect();
        let remaining = std::sync::atomic::AtomicU64::new(MAX_TOTAL_BYTES);
        pool.install(|| {
            use rayon::prelude::*;
            todo.par_iter()
                .filter_map(|path| {
                    let read = read_reserved(path, &remaining)?.map(|text| {
                        let screen = Screen::of(path, &text);
                        (text, screen)
                    });
                    Some(((*path).clone(), read))
                })
                .collect()
        })
    }
}

/// `map` over `items` on the pool, in the order of the items; one after the other without a pool.
pub(super) fn par_map<T: Sync, R: Send>(
    items: &[T],
    map: impl Fn(&T) -> R + Sync + Send,
) -> Vec<R> {
    match pool() {
        Some(pool) => pool.install(|| {
            use rayon::prelude::*;
            items.par_iter().map(&map).collect()
        }),
        None => items.iter().map(map).collect(),
    }
}

/// Measured on large behaviours, the certificates and the facts of a text each take at
/// most 1.25 times its length, which `REMEMBERED_WEIGHT_PER_BYTE` covers with a margin.
type Remembered = Capped<(u8, u64, u64, usize), std::sync::Arc<dyn std::any::Any + Send + Sync>>;
static REMEMBERED: std::sync::Mutex<Option<Remembered>> = std::sync::Mutex::new(None);

fn text_key(kind: u8, source: &str) -> (u8, u64, u64, usize) {
    use std::hash::{Hash, Hasher};
    let hash = |salt: u8| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        salt.hash(&mut hasher);
        source.hash(&mut hasher);
        hasher.finish()
    };
    (kind, hash(1), hash(2), source.len())
}

/// What `compute` says of `source`, kept while a batch shares its work. `kind` names the question,
/// so that two questions of one text do not meet.
pub(super) fn remembered<T: Send + Sync + 'static>(
    kind: u8,
    source: &str,
    compute: impl FnOnce() -> T,
) -> std::sync::Arc<T> {
    if SHARING.load(std::sync::atomic::Ordering::SeqCst) == 0 {
        return std::sync::Arc::new(compute());
    }
    let key = text_key(kind, source);
    let known = REMEMBERED
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .as_ref()
        .and_then(|map| map.get(&key));
    if let Some(known) = known.and_then(|known| known.downcast::<T>().ok()) {
        return known;
    }
    let made = std::sync::Arc::new(compute());
    // Checked again: the batch may have ended while this was computed, and what is kept then
    // would never be freed.
    if SHARING.load(std::sync::atomic::Ordering::SeqCst) != 0 {
        REMEMBERED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get_or_insert_with(Default::default)
            .insert(
                key,
                made.clone(),
                key.3 * REMEMBERED_WEIGHT_PER_BYTE,
                remembered_cap(),
            );
    }
    made
}

/// `remembered` of a question that can fail: only an answer is kept.
pub(super) fn remembered_result<T: Send + Sync + 'static>(
    kind: u8,
    source: &str,
    compute: impl FnOnce() -> Result<T>,
) -> Result<std::sync::Arc<T>> {
    if SHARING.load(std::sync::atomic::Ordering::SeqCst) != 0 {
        let key = text_key(kind, source);
        let known = REMEMBERED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .and_then(|map| map.get(&key));
        if let Some(known) = known.and_then(|known| known.downcast::<T>().ok()) {
            return Ok(known);
        }
    }
    let made = std::sync::Arc::new(compute()?);
    if SHARING.load(std::sync::atomic::Ordering::SeqCst) != 0 {
        REMEMBERED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get_or_insert_with(Default::default)
            .insert(
                text_key(kind, source),
                made.clone(),
                source.len() * REMEMBERED_WEIGHT_PER_BYTE,
                remembered_cap(),
            );
    }
    Ok(made)
}
