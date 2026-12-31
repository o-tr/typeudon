//! TypeScript-to-Udon compiler pipeline.
//!
//! `compile_file` / `compile_with_options` run these stages in order. Each stage names what it
//! guarantees and which parses and type checks it repeats, so a repeated one has a reason:
//!
//! 1. `project::link` (file input only): one Oxc parse of the entry file to decide whether it
//!    imports project modules. For a project it parses and type-checks **every file once**
//!    (`project::normalize`: `check::validate_source_types`, `initialization::prove` and
//!    `initialization::validate` per file) and concatenates them into one source. A single file
//!    passes through unchanged.
//! 2. `generics`: without a generic template the source is unchanged. With one,
//!    `program_copies` builds the per-instance AST copy plan for generic functions, classes,
//!    interfaces and methods; copies are instantiated on the checked tree, not emitted as text.
//! 3. `check::check` (tsrs type check of the source, host stub registration, `CheckedSource`) and
//!    `initialization::prove` plus `certify`: the checks on the source that the backend relies on.
//!    The registration records the constant member names, parser aliases, `Object.values` calls,
//!    conversion references and callback identities the post-check normalization lowers.
//! 4. A second Oxc parse and semantic build, now to rewrite the tree: `tsnormalize` (behaviour
//!    preserving TypeScript-to-TypeScript passes, decision criterion 4, including the
//!    constant-member access, callback, `Object.values` and parser-alias rewrite after the
//!    check), `frontend::lower` (typed HIR) and the Oxc transform that erases types for the
//!    JavaScript output.
//! 5. `typeudon_backend::emit`: HIR analyses (`ProgramFacts`), contract collection, instruction emission and
//!    the instruction passes. It never sees the AST or the checker; `CheckedSource` is dropped first.
//!
//! The parse in stage 4 cannot reuse stage 3 because the checker's program owns its own syntax
//! tree; the type check in stage 3 cannot be skipped after stages 1 to 2 because those stages
//! change or merge the text.
//!
//! The parse in stage 5 cannot reuse stage 4 because the checker's program owns its own syntax
//! tree; the type check in stage 3 cannot be skipped after stages 1 to 2 because those stages
//! change or merge the text.

pub mod batch;
mod behaviour_abi;
mod extern_capabilities;
pub mod files;
mod module_state;
mod uncaught_warnings;
pub use extern_capabilities::ExternCapabilities;
mod realign;
mod sha256;
pub mod source_map;

/// SHA-256 of `bytes` as lowercase hexadecimal, the form of the manifest's `tasmSha256`, so a
/// caller can check a program file against it.
pub use sha256::hex_digest as sha256_hex;

use anyhow::Result;
use serde::Serialize;
use std::path::{Path, PathBuf};

pub use typeudon_backend::{Artifact, HeapEntry, StringChoices, SubBehaviour, Warning};
pub use typeudon_frontend::project::DerivedProgram;
pub use typeudon_frontend::{CompileOptions, Location};
pub use typeudon_hir::EntrySelection;

/// The HIR and type observations from the successful file-driver attempt, with the text
/// indexed by the HIR's origins (linked or reprinted, not necessarily the file as written).
#[doc(hidden)]
#[cfg(feature = "type-audit")]
pub struct ProjectTypeAudit {
    pub source: String,
    pub program: typeudon_hir::Program,
    pub types: typeudon_backend::TypeAudit,
}

pub struct Compilation {
    pub artifact: Artifact,
    #[cfg(feature = "type-audit")]
    type_audit: Option<ProjectTypeAudit>,
    /// Where each `EXTERN` of the program is called in the author's files; empty for a program
    /// compiled from text with no file.
    pub source_map: source_map::SourceMap,
    pub javascript: String,
    pub normalized_typescript: String,
    pub selection: EntrySelection,
    /// The programs this one needs beside its own (`DerivedProgram`). Only a file compile
    /// reports them; the batch driver compiles them and embeds the reachable programs in each root.
    pub derived: Vec<DerivedProgram>,
    /// The optimizations the compile declined, with the reason and the place in the author's
    /// files, when `CompileOptions::why` is set (`--why`).
    pub missed: Vec<MissedSite>,
    /// The declines in the text the locator reads, before they have a file and line.
    pending_missed: Vec<typeudon_hir::missed::Missed>,
    slice_trace: Option<typeudon_backend::SliceTraceReport>,
    /// The census rows, when `CompileOptions::census` is set and the build has the `census` feature.
    pub census: Vec<typeudon_hir::census::Row>,
    pub(crate) abi_calls: Vec<behaviour_abi::CallSite>,
    pub(crate) owner_raw_program_write: bool,
    /// The module variables the program uses, before they have a file and line.
    module_state: Vec<module_state::Used>,
    /// The same with their files and lines, which a batch compares across its programs.
    pub(crate) module_sites: Vec<module_state::Site>,
    /// Errors that can leave the program uncaught, before they have a file and line.
    uncaught: Vec<typeudon_analysis::uncaught::Uncaught>,
    /// The same with their files and lines, which a batch merges across its programs.
    uncaught_sites: Vec<uncaught_warnings::Site>,
    pub(crate) export_abi: Option<typeudon_hir::BehaviourExportAbi>,
    pub(crate) declaration_prefix: Option<String>,
}

/// An optimization declined at a place in an author's file: `source` is the path as the source
/// map names it, `line` is 1-based and `column` is in UTF-16 units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissedSite {
    pub source: String,
    pub line: u32,
    pub column: u32,
    pub pass: &'static str,
    pub reason: String,
    /// The file, line and column of the construct the reason names.
    pub because: Option<(String, u32, u32)>,
}

impl Compilation {
    /// For the single-file CLI's existing explanation switch. Unlike missed
    /// optimizations, these observations have no source coordinates or stable site ID.
    #[doc(hidden)]
    pub fn slice_explanation(&self) -> impl std::fmt::Display + '_ {
        SliceExplanation(self.slice_trace.as_ref())
    }

    /// The `.tasm` document, followed by the source map section when `source_map` is set.
    pub fn tasm(&self, source_map: bool) -> String {
        self.tasm_frame(source_map)
            .sections(&self.artifact.assembly)
            .concat()
    }

    pub fn write_tasm(&self, path: &std::path::Path, source_map: bool) -> std::io::Result<()> {
        let frame = self.tasm_frame(source_map);
        files::write_atomic_parts(path, frame.sections(&self.artifact.assembly))
    }

    fn tasm_frame(&self, source_map: bool) -> typeudon_backend::TasmFrame {
        let mut frame = self.artifact.tasm_frame();
        if source_map {
            self.source_map.append_section(&mut frame.trailer);
        }
        frame
    }
}

struct SliceExplanation<'a>(Option<&'a typeudon_backend::SliceTraceReport>);

impl std::fmt::Display for SliceExplanation<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            Some(report) => std::fmt::Display::fmt(report, f),
            None => Ok(()),
        }
    }
}

/// Compiles `source` under the default options.
pub fn compile(source: &str) -> Result<Compilation> {
    compile_with_options(
        source,
        &CompileOptions {
            ..CompileOptions::default()
        },
    )
}

/// The pipeline stage a file compilation failed in. An offset in linked or normalized text is
/// not a position in the author's file unless it can be carried back to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Stage {
    Link,
    Frontend,
    Backend,
}

/// The diagnostic code of a failure. Uncoded are a helper module, a request that no change to
/// the source answers, and what the loader reports untyped before the program is compiled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Code {
    /// The source is invalid TypeScript: a syntax, binding or type error.
    #[serde(rename = "TYPESCRIPT_DIAGNOSTIC")]
    TypeScriptDiagnostic,
    /// The environment failed, not the source: a file could not be read or written.
    #[serde(rename = "IO_ERROR")]
    Io,
    /// Valid TypeScript that the compiler refuses to compile, raised as `hir::Unsupported`.
    #[serde(rename = "UNSUPPORTED")]
    Unsupported,
    /// The project cannot be loaded as given: it exceeds a size limit, reaches outside the project
    /// root, imports a module that does not resolve, or uses a configuration feature the loader
    /// does not read. Retrying with the same project cannot succeed, unlike `IO_ERROR`, and the
    /// TypeScript in it is not at fault, unlike `UNSUPPORTED`.
    #[serde(rename = "PROJECT_LIMIT")]
    ProjectLimit,
    /// The program needs more memory, work or generated nodes than the compilation budget allows,
    /// or the compilation was cancelled. TypeScript in it is not at fault, unlike `UNSUPPORTED`.
    #[serde(rename = "BUDGET_EXCEEDED")]
    BudgetExceeded,
    /// The compiler panicked, reported a typed invariant failure, or failed in a way nothing
    /// classified (`program_code`).
    #[serde(rename = "INTERNAL_ERROR")]
    Internal,
}

/// Error context naming the failing stage and the project file the failure was attributed to,
/// recoverable with `downcast_ref` because the error text is rebuilt from strings.
#[derive(Debug)]
pub struct Attribution {
    pub stage: Stage,
    pub code: Option<Code>,
    /// The authored file when a location was recovered. Without one, the file named in the
    /// message is a hint from the linked text or the entry file.
    label: Option<PathBuf>,
    /// The file known to contain the failure: a located authored position or a single-file
    /// input. Other link failures name a module only inside their message.
    pub path: Option<PathBuf>,
    pub location: Option<Location>,
    /// The source declares no behaviour class named after it, so it is a helper module rather
    /// than a failure.
    pub helper: bool,
}

impl std::fmt::Display for Attribution {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.label {
            Some(path) => write!(f, "compile project source {}", path.display()),
            None => write!(f, "compile project sources"),
        }
    }
}

fn code_of(error: &anyhow::Error) -> Option<Code> {
    if error
        .downcast_ref::<typeudon_hir::InternalError>()
        .is_some()
    {
        Some(Code::Internal)
    } else if error
        .downcast_ref::<typeudon_frontend::TypeScriptDiagnostics>()
        .is_some()
    {
        Some(Code::TypeScriptDiagnostic)
    } else if error.chain().any(|cause| cause.is::<std::io::Error>()) {
        Some(Code::Io)
    } else if error.downcast_ref::<typeudon_hir::Unsupported>().is_some() {
        Some(Code::Unsupported)
    } else if error.downcast_ref::<typeudon_hir::ProjectLimit>().is_some() {
        Some(Code::ProjectLimit)
    } else if error
        .downcast_ref::<typeudon_hir::budget::BudgetError>()
        .is_some()
    {
        Some(Code::BudgetExceeded)
    } else {
        None
    }
}

/// `code_of` for a failure of compiling a program. A refusal says so where it is raised
/// (`hir::Unsupported`), so what no class claims is a broken invariant of the compiler. Why not a
/// refusal: a defect that ends in an ordinary error would pass as a program refused on purpose.
/// Uncoded are a helper module, which is no failure, and a request that no change to the source
/// answers.
fn program_code(error: &anyhow::Error) -> Option<Code> {
    code_of(error).or_else(|| {
        let not_the_program = error
            .downcast_ref::<typeudon_frontend::NoBehaviourClass>()
            .is_some()
            || error.downcast_ref::<typeudon_hir::RequestError>().is_some();
        (!not_the_program).then_some(Code::Internal)
    })
}

/// Every stage recurses on the native stack, and the main thread's stack is as small as 1 MiB on
/// Windows. The compile runs on a thread with this much reserved (address space only; pages are
/// committed as they are touched), enough for the nesting `MAX_NESTING` admits in a debug build.
pub const COMPILE_STACK_BYTES: usize = 256 << 20;

pub(crate) fn on_compile_stack<R: Send>(work: impl FnOnce() -> R + Send) -> Result<R> {
    std::thread::scope(|scope| {
        match std::thread::Builder::new()
            .name("typeudon-compile".to_owned())
            .stack_size(COMPILE_STACK_BYTES)
            .spawn_scoped(scope, work)
        {
            Ok(thread) => Ok(thread
                .join()
                .unwrap_or_else(|payload| std::panic::resume_unwind(payload))),
            Err(error) => Err(anyhow::Error::new(error).context("start the compile thread")),
        }
    })
}

fn timings_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("TYPEUDON_TIMINGS").is_some())
}

/// A line that names why the driver compiles again, so that the cost of an attempt can be read
/// against what it changed.
fn timing_note(note: &str) {
    if timings_enabled() {
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr(), "typeudon-timing retry {note}");
    }
}

/// Prints how long `work` took to stderr when `TYPEUDON_TIMINGS` is set, so a slow compile can be
/// attributed to a stage without a profiler. Why not a CLI flag: the stages run inside the
/// batch driver and the single-file command alike, and the Node wrapper launches the binary
/// with a fixed argument list; the Node wrapper forwards these lines when the variable is set.
fn timed<R>(
    stage: &str,
    budget: &typeudon_hir::budget::CompilationBudget,
    work: impl FnOnce() -> R,
) -> R {
    if !timings_enabled() {
        return work();
    }
    use std::io::Write as _;
    let started = std::time::Instant::now();
    let result = work();
    // A closed stderr must not fail a compile that would otherwise succeed, which `eprintln!` would.
    let _ = writeln!(
        std::io::stderr(),
        "typeudon-timing {stage} {:.1}ms",
        started.elapsed().as_secs_f64() * 1000.0
    );
    typeudon_hir::cost::boundary(stage, budget);
    result
}

pub fn compile_file(path: &Path, options: &CompileOptions<'_>) -> Result<Compilation> {
    compile_file_with_source_map(path, options, true)
}

/// Like `compile_file`, but callers that do not need a source map or raw extern sites can
/// explicitly decline them. Diagnostics and optimization explanations are independent of this.
pub fn compile_file_with_source_map(
    path: &Path,
    options: &CompileOptions<'_>,
    source_map: bool,
) -> Result<Compilation> {
    compile_file_with_diagnostics(path, options, DiagnosticRequest::ordinary(source_map))
}

/// Internal entry for the single-file driver, which owns the human slice explanation. Ordinary
/// library and batch callers of the existing diagnostic switch do not request this collector.
#[doc(hidden)]
pub fn compile_single_file_with_explanation(
    path: &Path,
    options: &CompileOptions<'_>,
    source_map: bool,
) -> Result<Compilation> {
    compile_file_with_diagnostics(
        path,
        options,
        DiagnosticRequest {
            single_file_slice_explanation: true,
            ..DiagnosticRequest::ordinary(source_map)
        },
    )
}

/// Run the single-source file compiler with its ordinary project resolution and retry logic,
/// auditing only the attempt it actually returns. Not a compiler CLI switch.
#[doc(hidden)]
#[cfg(feature = "type-audit")]
pub fn compile_file_with_type_audit(
    path: &Path,
    options: &CompileOptions<'_>,
    source_map: bool,
) -> Result<(Compilation, ProjectTypeAudit)> {
    let mut compiled = compile_file_with_diagnostics(
        path,
        options,
        DiagnosticRequest {
            type_audit: true,
            ..DiagnosticRequest::ordinary(source_map)
        },
    )?;
    let audit = compiled
        .type_audit
        .take()
        .expect("the successful file-driver attempt produced its requested type audit");
    Ok((compiled, audit))
}

#[derive(Clone, Copy)]
struct DiagnosticRequest {
    extern_sites: bool,
    batch_result_contracts: bool,
    single_file_slice_explanation: bool,
    #[cfg(feature = "type-audit")]
    type_audit: bool,
}

impl DiagnosticRequest {
    const fn ordinary(extern_sites: bool) -> Self {
        Self {
            extern_sites,
            batch_result_contracts: false,
            single_file_slice_explanation: false,
            #[cfg(feature = "type-audit")]
            type_audit: false,
        }
    }

    fn wants_slice_explanation(self, options: &CompileOptions<'_>) -> bool {
        self.single_file_slice_explanation && options.why && options.slice_budget.is_some()
    }
}

fn compile_file_with_diagnostics(
    path: &Path,
    options: &CompileOptions<'_>,
    request: DiagnosticRequest,
) -> Result<Compilation> {
    with_own_budget(options, |options| {
        on_compile_stack(|| compile_file_on_this_thread(path, options, request))
            .and_then(|result| result)
    })
}

/// Runs `compile` with the budget of the caller, or with one of the standard limits when the caller
/// set none. Why a budget made here and not a shared default: the counters of a shared one would add
/// up over every compile of the process.
fn with_own_budget<R>(
    options: &CompileOptions<'_>,
    compile: impl FnOnce(&CompileOptions<'_>) -> R,
) -> R {
    if options.budget.is_unlimited_default() {
        let own = options.budget.sibling();
        compile(&CompileOptions {
            budget: &own,
            ..*options
        })
    } else {
        compile(options)
    }
}

/// `options` for the program `linked` links: what the link says about the project's classes.
fn linked_options<'a>(
    linked: &'a typeudon_frontend::project::LinkedProject,
    entry: &'a str,
    options: &CompileOptions<'a>,
) -> CompileOptions<'a> {
    CompileOptions {
        entry_name: Some(entry),
        identity: linked.identity.as_deref(),
        type_id_prefixes: &linked.type_id_prefixes,
        original_classes: &linked.original_classes,
        module_renames: &linked.renames,
        root_classes: &linked.root_classes,
        constructed_classes: &linked.constructed_classes,
        sub_programs: &linked.sub_programs,
        ancestor_prefixes: &linked.ancestor_prefixes,
        interface_exports: &linked.interface_exports,
        behaviour_handles: &linked.behaviour_handles,
        behaviour_classes: &linked.behaviour_classes,
        deferred_reason_claims: &linked.deferred_reason_claims,
        entry_classes: (linked.origins.len() > 1).then_some(linked.entry_classes.as_slice()),
        ..*options
    }
}

/// The compilation of one source of a batch, on the batch's own compile thread.
pub(crate) fn compile_batch_source(
    path: &Path,
    options: &CompileOptions<'_>,
    source_map: bool,
) -> Result<Compilation> {
    compile_file_on_this_thread(
        path,
        options,
        DiagnosticRequest {
            batch_result_contracts: true,
            ..DiagnosticRequest::ordinary(source_map)
        },
    )
}

fn compile_file_on_this_thread(
    path: &Path,
    options: &CompileOptions<'_>,
    request: DiagnosticRequest,
) -> Result<Compilation> {
    typeudon_hir::cost::begin();
    let compile_region = tsrs_core::arena::Region::new_scratch(1 << 20);
    let _compile_scope = compile_region.enter();
    let linked = link_program(path, options)?;
    let resume = typeudon_frontend::Resume::new();
    let compilation = compile_linked(path, linked, resume, options, request)?;
    Ok(compilation)
}

fn link_program(
    path: &Path,
    options: &CompileOptions<'_>,
) -> Result<typeudon_frontend::project::LinkedProject> {
    timed("link", options.budget, || {
        typeudon_frontend::project::link_text(path, options.entry_text)
    })
    .map_err(|error| at_link(error, path))
}

/// The position of a refusal that names no construct: the start of the compiled file.
fn whole_program(entry: &Path) -> Location {
    Location {
        source_path: entry.to_path_buf(),
        start: 0,
        length: 0,
        line: 1,
        column: 1,
    }
}

/// `error` of a check of the text as written, attributed to the link.
fn at_link(error: anyhow::Error, entry: &Path) -> anyhow::Error {
    let code = program_code(&error);
    // The loader and the project checker read each file as the author wrote it, so a position
    // they resolved names that file exactly.
    let location = error
        .downcast_ref::<typeudon_frontend::TypeScriptDiagnostics>()
        .and_then(|diagnostics| diagnostics.located.clone())
        .or_else(|| {
            error
                .downcast_ref::<typeudon_frontend::FileSite>()
                .and_then(|site| site.location.clone())
        })
        .or_else(|| (code == Some(Code::Unsupported)).then(|| whole_program(entry)));
    error.context(Attribution {
        stage: Stage::Link,
        code,
        label: None,
        path: location
            .as_ref()
            .map(|location| location.source_path.clone()),
        location,
        helper: false,
    })
}

/// The program is the class named after the file, the file the linker read: a link named otherwise
/// still holds the class its target is named after. Why not resolve the path again here: the link
/// could be retargeted in between, naming a file the program is not from. A name that is not text
/// names no class, so the file is a helper.
fn entry_name(linked: &typeudon_frontend::project::LinkedProject) -> &str {
    linked
        .entry
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or_default()
}

fn compile_linked(
    path: &Path,
    mut linked: typeudon_frontend::project::LinkedProject,
    resume: typeudon_frontend::Resume,
    options: &CompileOptions<'_>,
    request: DiagnosticRequest,
) -> Result<Compilation> {
    let held_refusal = linked.held_refusal.take();
    let options = &linked_options(&linked, entry_name(&linked), options);
    let compilation = compile_with_helpers(&linked.source, options, resume, request);
    let compilation = compilation.map_err(|(stage, error)| {
        let code = program_code(&error);
        // A checker diagnostic carries its own span. A lowering or backend failure names the
        // construct it came from, but only when that construct's span still indexes the author's
        // text, which a reprint by an earlier stage breaks.
        let span = error
            .downcast_ref::<typeudon_frontend::TypeScriptDiagnostics>()
            .and_then(|diagnostics| diagnostics.span)
            .or_else(|| {
                if error
                    .downcast_ref::<typeudon_frontend::Reprinted>()
                    .is_some()
                {
                    return None;
                }
                typeudon_hir::innermost_span(&error)
                    .map(|origin| (origin.start, origin.end - origin.start))
            });
        let helper = error
            .downcast_ref::<typeudon_frontend::NoBehaviourClass>()
            .is_some();
        let located = diagnostic_location(&linked, &error, span);
        let named_start = match &located {
            Some((_, offset)) => Some(*offset),
            None => typeudon_hir::innermost_span(&error).map(|named| named.start),
        };
        let origin = named_start.and_then(|named| {
            linked
                .origins
                .iter()
                .find(|origin| origin.linked_start <= named && named < origin.linked_end)
        });
        // Each of several checker diagnostics gets its own position, as each located message does.
        let listed = error
            .downcast_ref::<typeudon_frontend::TypeScriptDiagnostics>()
            .and_then(|diagnostics| {
                let located = diagnostics.describe(|offset| {
                    linked.location((offset, 0)).map(|at| (at.line, at.column))
                })?;
                Some((diagnostics.to_string(), located))
            });
        // A construct that no file holds is quoted from the compiled text.
        let quoted = if span.is_some_and(|span| linked.location(span).is_none())
            && error
                .downcast_ref::<typeudon_frontend::Reprinted>()
                .is_none()
        {
            typeudon_frontend::quote_construct(&error, &linked.source)
        } else {
            None
        };
        // The word the innermost construct adds says nothing beside the position.
        let construct = error
            .downcast_ref::<typeudon_hir::At>()
            .map(ToString::to_string);
        let mut layers: Vec<String> = quoted
            .into_iter()
            .chain(
                error
                    .chain()
                    .map(|layer| layer.to_string())
                    .filter(|layer| construct.as_ref() != Some(layer)),
            )
            .map(|text| {
                let text = match listed.iter().find(|(plain, _)| *plain == text) {
                    Some((_, located)) => located.clone(),
                    None => text,
                };
                restore_names(&text, &linked.renames)
            })
            .collect();
        let mut rebuilt = anyhow::anyhow!(layers.pop().unwrap_or_default());
        while let Some(layer) = layers.pop() {
            rebuilt = rebuilt.context(layer);
        }
        let authored = located
            .as_ref()
            .map(|(location, _)| location.source_path.clone());
        // A refusal of the program as a whole, or of a construct whose position was lost, is
        // placed at the start of the compiled file, so that every refusal has a position.
        let location = located
            .map(|(location, _)| location)
            .or_else(|| (code == Some(Code::Unsupported)).then(|| whole_program(&linked.entry)));
        rebuilt.context(Attribution {
            stage,
            code,
            label: Some(authored.clone().unwrap_or_else(|| {
                origin
                    .map_or(path, |origin| origin.path.as_path())
                    .to_path_buf()
            })),
            path: authored.or_else(|| match linked.origins.as_slice() {
                [only] => Some(only.path.clone()),
                _ => None,
            }),
            location,
            helper,
        })
    })?;
    if let Some(refusal) = held_refusal {
        return Err(at_link(refusal, &linked.entry));
    }
    let mut compilation = compilation;
    compilation.derived = linked.derived.clone();
    for warning in &mut compilation.artifact.warnings {
        warning.message = restore_names(&warning.message, &linked.renames);
    }
    compilation.module_sites =
        module_state::locate(&linked, std::mem::take(&mut compilation.module_state));
    compilation.artifact.warnings.extend(
        compilation
            .module_sites
            .iter()
            .filter_map(module_state::Site::warning),
    );
    behaviour_abi::locate(&linked, &mut compilation.abi_calls);
    compilation.uncaught_sites =
        uncaught_warnings::locate(&linked, std::mem::take(&mut compilation.uncaught));
    compilation.artifact.warnings.extend(
        compilation
            .uncaught_sites
            .iter()
            .map(uncaught_warnings::Site::warning),
    );
    if let Some(report) = &mut compilation.slice_trace
        && let [only] = linked.origins.as_slice()
        && let Some(locator) = linked.locator()
    {
        let source = source_map::section_name(&only.path);
        report.locate_anchors(|start| {
            let (file, line, column) = locator.position(start)?;
            (file == 0).then(|| format!("{source}:{line}:{column}"))
        });
    }
    (compilation.source_map, compilation.missed) = source_map::resolve_outputs(
        &linked,
        &compilation.artifact.extern_sites,
        std::mem::take(&mut compilation.pending_missed),
    );
    Ok(compilation)
}

/// Resolve the author's position for a failure, returning its original offset in the linked
/// text too. Only an additional frontend reprint needs token alignment.
fn diagnostic_location(
    linked: &typeudon_frontend::project::LinkedProject,
    error: &anyhow::Error,
    linked_span: Option<(u32, u32)>,
) -> Option<(Location, u32)> {
    let reprinted = if let Some(reprinted) = error
        .downcast_ref::<typeudon_frontend::TypeScriptDiagnostics>()
        .and_then(|diagnostics| diagnostics.reprinted.as_ref())
    {
        Some((reprinted.text.as_ref(), reprinted.span.0))
    } else if let Some(reprinted) = error.downcast_ref::<typeudon_frontend::Reprinted>() {
        let named = reprinted
            .origin
            .or_else(|| typeudon_hir::innermost_span(error))?;
        Some((reprinted.text.as_ref(), named.start))
    } else {
        None
    };
    let (offset, length) = match reprinted {
        Some((text, start)) => (
            realign::Alignment::new(&linked.source, text).original(start)?,
            0,
        ),
        None => linked_span?,
    };
    Some((linked.location((offset, length))?, offset))
}

/// Linker-generated names (`__tu_module_N`) mean nothing to the author of the project files.
fn restore_names(message: &str, renames: &[(String, String)]) -> String {
    const PREFIX: &str = "__tu_module_";
    let identifier = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut result = String::with_capacity(message.len());
    let mut rest = message;
    let mut previous = None::<char>;
    while let Some(at) = rest.find(PREFIX) {
        result.push_str(&rest[..at]);
        previous = rest[..at].chars().next_back().or(previous);
        let tail = &rest[at..];
        let digits = tail[PREFIX.len()..]
            .find(|c: char| !c.is_ascii_digit())
            .map_or(tail.len(), |digits| PREFIX.len() + digits);
        let complete = !previous.is_some_and(identifier)
            && !tail[digits..].chars().next().is_some_and(identifier);
        let generated = &tail[..digits];
        let original = renames
            .iter()
            .find(|(name, _)| complete && name == generated)
            .map_or(generated, |(_, original)| original);
        result.push_str(original);
        previous = original.chars().next_back();
        rest = &tail[digits..];
    }
    result.push_str(rest);
    result
}

pub fn compile_with_options(source: &str, options: &CompileOptions<'_>) -> Result<Compilation> {
    with_own_budget(options, |options| {
        on_compile_stack(|| {
            typeudon_hir::cost::begin();
            let compile_region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _compile_scope = compile_region.enter();
            typeudon_frontend::ensure_source_shallow(source)?;
            typeudon_frontend_registration::unsafe_syntax::refuse(source)?;
            typeudon_frontend::unproven_assertions::refuse(source)?;
            let mut deferred_reason_claims = Vec::new();
            let held_refusal =
                typeudon_frontend_registration::check::refuse_unchecked_index_access_with_claims(
                    source,
                    None,
                    Some(&mut deferred_reason_claims),
                )?;
            let options = &CompileOptions {
                deferred_reason_claims: &deferred_reason_claims,
                ..*options
            };
            let resume = typeudon_frontend::Resume::new();
            let compilation =
                compile_with_helpers(source, options, resume, DiagnosticRequest::ordinary(true))
                    .map_err(|(_, error)| error)?;
            held_refusal.map_or(Ok(compilation), Err)
        })
        .and_then(|result| result)
    })
}

/// Keeps the calls the program as written needs an answer of a provider for. Why: the optimizer may
/// drop the reader of a result, and the verdict that rested on the provider stays.
fn retain_written_result_demands(emitted: &mut Emitted, written: Vec<behaviour_abi::CallSite>) {
    for call in written
        .into_iter()
        .filter(|call| call.abi.requires_result_presence)
    {
        let same = |other: &behaviour_abi::CallSite| {
            other.origin == call.origin
                && other.targets == call.targets
                && other.receiver_inputs == call.receiver_inputs
                && other.owner_origins == call.owner_origins
                && other.owner_transfers == call.owner_transfers
                && other.abi.same_wire_requirement(&call.abi)
                && other.abi.nominal == call.abi.nominal
                && other.abi.own_handle_arguments == call.abi.own_handle_arguments
        };
        if emitted.abi_calls.iter().any(same) {
            continue;
        }
        if !emitted
            .artifact
            .calls
            .iter()
            .any(|other| other.same_wire_requirement(&call.abi))
        {
            emitted.artifact.calls.push(call.abi.clone());
        }
        emitted.abi_calls.push(call);
    }
}

/// Compiles the linked source.
fn compile_with_helpers(
    source: &str,
    options: &CompileOptions<'_>,
    mut resume: typeudon_frontend::Resume,
    request: DiagnosticRequest,
) -> Result<Compilation, (Stage, anyhow::Error)> {
    // Why not link the helpers into every program: most programs print only numbers whose text is
    // proved and do no bigint arithmetic, and each helper source is hundreds of instructions they
    // would carry unused. A rejection that names a missing helper adds that source and compiles
    // again; one program can need both.
    let mut helpers = typeudon_hir::HelperSet::default();
    // The refusal that had reads typed as declared.
    let mut outdated = None;
    loop {
        let attempt = CompileOptions {
            number_printer: helpers.number_printer,
            number_integer_text: helpers.number_integer_text,
            bigint_helpers: helpers.bigint,
            string_helpers: helpers.strings,
            ask_printer_for_conversions: true,
            ..*options
        };
        let (stage, error) = match compile_unprinted(source, &attempt, &mut resume, request) {
            Err((stage, error)) => match error.downcast::<OutdatedReads>() {
                Ok(OutdatedReads(refusal)) => {
                    timing_note(&format!("reads typed as declared after {stage:?}"));
                    outdated.get_or_insert((stage, refusal));
                    continue;
                }
                Err(error) => (stage, error),
            },
            compiled => return compiled,
        };
        if add_requested_helpers(&error, &mut helpers) {
            timing_note(&format!(
                "helpers printer={} bigint={} strings={} after {stage:?}",
                helpers.number_printer, helpers.bigint, helpers.strings,
            ));
            continue;
        }
        // Why the first one: the types of the later attempt are not those the author sees, so
        // what it was refused for names no fault of the program as written.
        return Err(match outdated {
            Some(first)
                if matches!(
                    code_of(&error),
                    Some(Code::Unsupported | Code::TypeScriptDiagnostic)
                ) =>
            {
                first
            }
            _ => (stage, error),
        });
    }
}

/// A refusal of reads whose narrowing may no longer hold, which the next attempt types as
/// declared (`Resume::declare_reads`).
#[derive(Debug)]
struct OutdatedReads(anyhow::Error);

impl std::fmt::Display for OutdatedReads {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl std::error::Error for OutdatedReads {}

fn linked_helpers(options: &CompileOptions<'_>) -> typeudon_hir::HelperSet {
    typeudon_hir::HelperSet {
        number_printer: options.number_printer,
        number_integer_text: options.number_integer_text,
        bigint: options.bigint_helpers,
        strings: options.string_helpers,
    }
}

/// Every helper the refusal names is linked in one attempt, in both the
/// ordinary and speculative paths.
fn add_requested_helpers(error: &anyhow::Error, helpers: &mut typeudon_hir::HelperSet) -> bool {
    helpers.merge(typeudon_hir::requested_helpers(error))
}

#[derive(Default)]
struct NodeCount {
    expressions: u64,
    statements: u64,
}

/// The nodes the frontend produced, which the budget's `Expansion` counts. Why the caller skips the
/// walk without an expansion limit: nothing reads the count then but the timing line.
impl typeudon_hir::visit::Visit for NodeCount {
    fn expr(&mut self, expr: &typeudon_hir::Expr) {
        self.expressions += 1;
        typeudon_hir::visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &typeudon_hir::Stmt) {
        self.statements += 1;
        typeudon_hir::visit::walk_stmt(self, stmt);
    }
}

fn count_nodes(program: &typeudon_hir::Program) -> NodeCount {
    let mut count = NodeCount::default();
    typeudon_hir::visit::program(&mut count, program);
    count
}

/// One `typeudon-timing size` line per pass: the program's node count after it, so that the
/// compound expansion of the passes can be read pass by pass. The same boundary reports the
/// pass's cost attribution when the cost tracer is built in.
fn note_size(
    pass: &str,
    program: &typeudon_hir::Program,
    budget: &typeudon_hir::budget::CompilationBudget,
) {
    if timings_enabled() {
        use std::io::Write as _;
        let nodes = count_nodes(program);
        let _ = writeln!(
            std::io::stderr(),
            "typeudon-timing size {pass} functions={} nodes={}",
            program.functions.len(),
            nodes.expressions + nodes.statements
        );
        typeudon_hir::cost::boundary(pass, budget);
    }
}

/// The program as the passes before optimisation leave it.
fn lower_prepared(
    source: &str,
    options: &CompileOptions<'_>,
    resume: &mut typeudon_frontend::Resume,
) -> Result<typeudon_frontend::Lowered, (Stage, anyhow::Error)> {
    let mut lowered = timed("frontend", options.budget, || {
        typeudon_frontend::lower_source_resumable(source, options, resume)
    })
    .map_err(|error| (Stage::Frontend, error))?;
    // Why here and not in the lowering: the passes that lift promise handlers make a caught value
    // out of a handler parameter after the lowering, so the program is judged once it is whole.
    if options.ask_printer_for_conversions
        && lowered.ir.number_text.is_none()
        && (lowered.ir.number_of_bigint
            || typeudon_hir::caught_text::converts_caught_value(&lowered.ir))
    {
        return Err((
            Stage::Frontend,
            typeudon_hir::Unsupported::ask(typeudon_hir::DYNAMIC_NUMBER_TEXT),
        ));
    }
    let nodes = if options.budget.limits().expansion.is_some() || timings_enabled() {
        count_nodes(&lowered.ir)
    } else {
        NodeCount::default()
    };
    options
        .budget
        .charge(
            typeudon_hir::budget::Resource::Expansion,
            nodes.expressions + nodes.statements,
        )
        .map_err(|error| (Stage::Frontend, error.into()))?;
    if timings_enabled() {
        use std::io::Write as _;
        let _ = writeln!(
            std::io::stderr(),
            "typeudon-timing helper-hir functions={} helpers={} expressions={} statements={}",
            lowered.ir.functions.len(),
            lowered.helper_functions.len(),
            nodes.expressions,
            nodes.statements
        );
    }
    note_size("lowered", &lowered.ir, options.budget);
    let mut note_size = |pass: &str, program: &typeudon_hir::Program| {
        note_size(pass, program, options.budget);
    };
    typeudon_backend::pipeline::prepare(&mut lowered.ir, &lowered.helper_functions, &mut note_size)
        .map_err(|error| {
            let refusal = lowered.backend_diagnostic(error);
            let retried = resume.declare_reads(&lowered.ir.literals.outdated);
            let error = if retried {
                anyhow::Error::new(OutdatedReads(refusal))
            } else {
                refusal
            };
            (Stage::Backend, error)
        })?;
    Ok(lowered)
}

/// The options of the passes and of the backend where a program is emitted or judged.
fn emit_options<'a>(
    options: &CompileOptions<'a>,
    optimize: bool,
    budget: &'a typeudon_hir::budget::CompilationBudget,
    diagnostics: &'a typeudon_hir::diagnostics::Diagnostics,
) -> typeudon_backend::EmitOptions<'a> {
    typeudon_backend::EmitOptions {
        slice_budget: options.slice_budget,
        slice_time_ms: options.slice_time_ms,
        observe_return: options.observe_return,
        optimize,
        extern_supported: options.extern_supported,
        no_fold: options.no_fold,
        budget,
        diagnostics,
        relation_effort: options.relation_effort,
    }
}

/// Runs the passes between lowering and code generation on `ir`.
fn run_passes(
    ir: &mut typeudon_hir::Program,
    helpers: &typeudon_hir::HashSet<typeudon_hir::FunctionId>,
    options: &CompileOptions<'_>,
    optimize: bool,
) -> anyhow::Result<()> {
    typeudon_backend::pipeline::optimise(
        ir,
        helpers,
        typeudon_backend::pipeline::Options {
            optimize,
            slice_callees: options.slice_callees && options.slice_budget.is_some(),
            slice_budget: options.slice_budget,
            budget: options.budget,
        },
        &mut |pass, program| note_size(pass, program, options.budget),
    )?;
    // Analyses key nodes by their identity and decline what they cannot tell apart, so a pass that
    // copies an identity costs optimizations and nothing else would report it.
    debug_assert_eq!(
        typeudon_hir::flow::Index::build(ir).repeated(),
        [],
        "a pass repeated an identity"
    );
    Ok(())
}

/// The code of one program, with what is known of that program and not of the author's.
struct Emitted {
    artifact: typeudon_backend::Artifact,
    diagnostics: typeudon_hir::diagnostics::Diagnostics,
    slice_trace: Option<typeudon_backend::SliceTraceReport>,
    abi_calls: Vec<behaviour_abi::CallSite>,
    uncaught: Vec<typeudon_analysis::uncaught::Uncaught>,
    #[cfg(feature = "type-audit")]
    type_observations: Option<typeudon_backend::TypeAudit>,
}

fn emit(
    ir: &typeudon_hir::Program,
    options: &CompileOptions<'_>,
    optimize: bool,
    request: DiagnosticRequest,
    mut abi_calls: Vec<behaviour_abi::CallSite>,
) -> anyhow::Result<Emitted> {
    // Why one per emission: one that is refused after its analyses ran leaves records of a
    // program that never became output.
    let mut diagnostics = typeudon_hir::diagnostics::Diagnostics::new(options.why, options.census);
    diagnostics.claims = options.claims;
    let mut slice_trace = request
        .wants_slice_explanation(options)
        .then(typeudon_backend::SliceTraceReport::default);
    #[cfg(feature = "type-audit")]
    let mut type_observations = None;
    let artifact = timed("backend", options.budget, || {
        let emit = emit_options(options, optimize, options.budget, &diagnostics);
        #[cfg(feature = "type-audit")]
        if request.type_audit {
            let (artifact, observations) =
                typeudon_backend::emit_with_type_audit_at_sites(ir, &emit, request.extern_sites)?;
            type_observations = Some(observations);
            return Ok(artifact);
        }
        let emit_scoped = if request.batch_result_contracts {
            typeudon_backend::emit_batch_with_slice_trace
        } else {
            typeudon_backend::emit_with_slice_trace
        };
        emit_scoped(ir, &emit, request.extern_sites, slice_trace.as_mut())
    })
    .map_err(|error| diagnostics.explain(error))?;
    behaviour_abi::apply_wire_contracts(ir, &mut abi_calls, &artifact.wire_contracts)?;
    Ok(Emitted {
        artifact,
        diagnostics,
        slice_trace,
        abi_calls,
        uncaught: typeudon_analysis::uncaught::check(ir),
        #[cfg(feature = "type-audit")]
        type_observations,
    })
}

/// Judges the lowered program as written and emits it once, optimized where `options` asks for it.
///
/// Why the program as written is judged, and before the optimizer: the optimizer expands calls,
/// copies callees for their constants and drops the branches that leaves dead, so what it hands on
/// no longer holds all that the author wrote. The verdict must not depend on `--optimize`.
///
/// A coded refusal of the optimized program is not one of the author's program. Why the program as
/// written is emitted then: the copies and expansions of the optimizer hold less about an array
/// than the program they were made from. Every other failure (an internal error, an exceeded
/// budget) stays one, and so does a refusal that asks for a helper that is not linked yet.
fn judge_and_emit(
    lowered: &mut typeudon_frontend::Lowered,
    options: &CompileOptions<'_>,
    request: DiagnosticRequest,
    abi_calls: Vec<behaviour_abi::CallSite>,
) -> anyhow::Result<Emitted> {
    let helpers = &lowered.helper_functions;
    if !options.optimize {
        run_passes(&mut lowered.ir, helpers, options, false)?;
        return emit(&lowered.ir, options, false, request, abi_calls);
    }
    let mut written = lowered.ir.clone();
    run_passes(&mut written, helpers, options, false)?;
    let mut written_calls = abi_calls.clone();
    // Why a budget of its own: the limit is the size of one program.
    let own = options.budget.attempt();
    let diagnostics = typeudon_hir::diagnostics::Diagnostics::new(false, false);
    let contracts = timed("admission", &own, || {
        typeudon_backend::admit(
            &written,
            &emit_options(options, false, &own, &diagnostics),
            request.batch_result_contracts,
        )
    })
    .map_err(|error| diagnostics.explain(error))?;
    behaviour_abi::apply_wire_contracts(&written, &mut written_calls, &contracts)?;
    let optimized = run_passes(&mut lowered.ir, helpers, options, true)
        .and_then(|()| emit(&lowered.ir, options, true, request, abi_calls.clone()));
    let mut emitted = match optimized {
        Err(refusal)
            if program_code(&refusal) == Some(Code::Unsupported)
                && !add_requested_helpers(&refusal, &mut linked_helpers(options)) =>
        {
            let own = options.budget.attempt();
            let options = CompileOptions {
                budget: &own,
                ..*options
            };
            lowered.ir = written;
            let mut emitted = emit(&lowered.ir, &options, false, request, abi_calls)?;
            emitted.artifact.warnings.push(typeudon_backend::Warning {
                code: "optimizer/not-applied".to_owned(),
                message: format!(
                    "the program was compiled without the optimizer, because the optimized program was refused: {}",
                    refusal.root_cause()
                ),
            });
            emitted
        }
        emitted => emitted?,
    };
    retain_written_result_demands(&mut emitted, written_calls);
    Ok(emitted)
}

/// One attempt. Why it compiles on a budget of its own (`CompilationBudget::attempt`): the attempts
/// of one compile (helper links) each lower the program
/// again, and the limit is the size of a program, not that size times the number of attempts.
fn compile_unprinted(
    source: &str,
    options: &CompileOptions<'_>,
    resume: &mut typeudon_frontend::Resume,
    request: DiagnosticRequest,
) -> Result<Compilation, (Stage, anyhow::Error)> {
    let own = options.budget.attempt();
    let options = CompileOptions {
        budget: &own,
        ..*options
    };
    typeudon_hir::cost::watch_budget(&own);
    compile_attempt(source, &options, resume, request)
}

fn compile_attempt(
    source: &str,
    options: &CompileOptions<'_>,
    resume: &mut typeudon_frontend::Resume,
    request: DiagnosticRequest,
) -> Result<Compilation, (Stage, anyhow::Error)> {
    let mut lowered = lower_prepared(source, options, resume)?;
    let behaviour_abi::Collected {
        calls: abi_calls,
        raw_program_write: owner_raw_program_write,
    } = behaviour_abi::collect(&lowered.ir, options, request.batch_result_contracts);
    let module_state = module_state::collect(&lowered.ir, options.budget);
    let Emitted {
        mut artifact,
        diagnostics,
        mut slice_trace,
        mut abi_calls,
        uncaught,
        #[cfg(feature = "type-audit")]
        type_observations,
    } = judge_and_emit(&mut lowered, options, request, abi_calls)
        .map_err(|error| (Stage::Backend, lowered.backend_diagnostic(error)))?;
    // A span of a reprinted text is no position in the author's file until it is carried back.
    let mut pending_missed = diagnostics.missed.take();
    if (!pending_missed.is_empty()
        || !artifact.extern_sites.is_empty()
        || !abi_calls.is_empty()
        || slice_trace
            .as_ref()
            .is_some_and(typeudon_backend::SliceTraceReport::has_following_origins))
        && let Some(reprinted) = &lowered.reprinted_source
    {
        let alignment = timed("realign", options.budget, || {
            realign::Alignment::new(source, reprinted)
        });
        if let Some(slice_trace) = &mut slice_trace {
            slice_trace.remap_following_origins(|start| alignment.original(start));
        }
        // Both spans of a decline are positions in the reprinted text. One that does not map back
        // is dropped, as an extern site is: a wrong line would mislead more than none.
        let carry = |origin: typeudon_hir::Origin| {
            alignment
                .original(origin.start)
                .map(|start| typeudon_hir::Origin { start, end: start })
        };
        for call in &mut abi_calls {
            call.origin = call.origin.and_then(carry);
        }
        pending_missed.retain_mut(|site| {
            let Some(origin) = carry(site.origin) else {
                return false;
            };
            site.origin = origin;
            site.because = site.because.and_then(carry);
            true
        });
        artifact.extern_sites.retain_mut(|(_, origin)| {
            let Some(start) = alignment.original(origin.start) else {
                return false;
            };
            *origin = typeudon_hir::Origin { start, end: start };
            true
        });
    }
    if options.links_number_source() && options.reference_outputs && !artifact.number_helpers_called
    {
        // The printer was linked for conversions whose text a proof named, and no code of the
        // program calls it. Why print again and not keep the texts: they hold the printer's
        // source, and the program is the one Node runs without it. The artifact needs no second
        // attempt, because the printer's body was never emitted.
        let unlinked = CompileOptions {
            number_printer: false,
            number_integer_text: false,
            ask_printer_for_conversions: false,
            ..*options
        };
        if let Ok(plain) = timed("frontend without the printer", options.budget, || {
            typeudon_frontend::lower_source_resumable(source, &unlinked, resume)
        }) {
            lowered.javascript = plain.javascript;
            lowered.normalized_typescript = plain.normalized_typescript;
        }
    }
    let declaration_prefix = options
        .identity
        .map(|identity| format!("{identity}#{}(", lowered.ir.selection.class_name));
    #[cfg(feature = "type-audit")]
    let (selection, export_abi, type_audit) = match type_observations {
        Some(types) => (
            lowered.ir.selection.clone(),
            lowered.ir.behaviour_export_abi.clone(),
            Some(ProjectTypeAudit {
                source: lowered
                    .reprinted_source
                    .unwrap_or_else(|| source.to_owned()),
                program: lowered.ir,
                types,
            }),
        ),
        None => (lowered.ir.selection, lowered.ir.behaviour_export_abi, None),
    };
    #[cfg(not(feature = "type-audit"))]
    let (selection, export_abi) = (lowered.ir.selection, lowered.ir.behaviour_export_abi);
    let mut export_abi = export_abi;
    let result_signatures = artifact.result_presence_signatures();
    for method in export_abi.iter_mut().flat_map(|export| &mut export.methods) {
        if artifact.hole_free_exports.contains(&method.signature) {
            method.signature = typeudon_hir::hole_free_signature(&method.signature);
        }
        method.result_presence = result_signatures.binary_search(&method.signature).is_ok();
    }
    Ok(Compilation {
        artifact,
        #[cfg(feature = "type-audit")]
        type_audit,
        source_map: source_map::SourceMap::default(),
        selection,
        javascript: lowered.javascript,
        normalized_typescript: lowered.normalized_typescript,
        derived: Vec::new(),
        missed: Vec::new(),
        pending_missed,
        slice_trace,
        census: diagnostics.census.take(),
        abi_calls,
        owner_raw_program_write,
        module_state,
        module_sites: Vec::new(),
        uncaught,
        uncaught_sites: Vec::new(),
        export_abi,
        declaration_prefix,
    })
}
