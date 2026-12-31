//! Compiling several project entry files in one process. Each source holds one behaviour class, so
//! a batch is a list of independent compilations whose results and failures are reported together.
mod abi_index;
mod accounting;
mod bundle;
mod entries;
mod handle_origins;
mod owner_origins;
use crate::files::{StagedWrite, StagingDirectory};
use crate::{
    Attribution, Code, Compilation, CompileOptions, DerivedProgram, Location, Stage, Warning,
};
use accounting::{
    AccountedBatch, Accounting, DerivedJobOrigin, DerivedPrograms, ProgramOrigin, SkippedProgram,
};
use anyhow::{Context, Result, ensure};
use entries::{FileJobOrigin, FileOutcome, InitialEntries};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet, VecDeque},
    fs, io,
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError},
};
use typeudon_hir::budget::{CompilationBudget, Resource};

pub use crate::behaviour_abi::WiringCall;

pub const SCHEMA_VERSION: &str = "typeudon-batch/v1";
pub const RECEIPT_SCHEMA_VERSION: &str = "typeudon-batch/v2";

#[derive(Serialize)]
pub struct Output {
    #[serde(serialize_with = "typeudon_frontend::serialize_path_lossy")]
    pub source: PathBuf,
    #[serde(rename = "className")]
    pub class_name: String,
    /// The class this program is a variant of, when it is a `DerivedProgram`: `class_name` is then
    /// the program's own name, which differs from the class, and `source` is the file that holds
    /// the class (no input of the batch need be that file). Absent for a program compiled from
    /// its own file, whose `class_name` is its class.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub specializes: Option<String>,
    /// The C# namespace the behaviour declares, which is part of the output's file name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub namespace: Option<String>,
    #[serde(
        rename = "tasmPath",
        serialize_with = "typeudon_frontend::serialize_path_lossy"
    )]
    pub tasm_path: PathBuf,
    /// SHA-256 of the bytes written to `tasm_path`; the Node wrapper hashes the file it reads and
    /// rejects the output when the two differ (`tasmSha256` in `src/transpiler/compiler.ts`).
    #[serde(rename = "tasmSha256")]
    pub tasm_sha256: String,
    /// Diagnostics that do not prevent publishing the program.
    /// Always present, also when there is nothing to report: the wrapper rejects an output without it.
    pub warnings: Vec<Warning>,
    /// Merged into `warnings` once the programs of the batch are known.
    #[serde(skip)]
    uncaught: Vec<crate::uncaught_warnings::Site>,
    /// Optional editor preflight evidence for the caller identified by tasmSha256.
    #[serde(rename = "abiCalls")]
    pub abi_calls: Vec<WiringCall>,
}

#[derive(Serialize)]
pub struct Failure {
    #[serde(serialize_with = "typeudon_frontend::serialize_path_lossy")]
    pub source: PathBuf,
    pub error: String,
    /// Absent for failures that happen after compilation, such as a duplicate class name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stage: Option<Stage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<Code>,
    /// The file the failure is known to be in: a single-file source, or a syntax or type error
    /// that the loader or the project checker found while reading that file's own text. Otherwise
    /// absent, because in a multi-file project spans cannot be mapped back to a module reliably.
    #[serde(
        rename = "sourcePath",
        skip_serializing_if = "Option::is_none",
        serialize_with = "optional_path_lossy"
    )]
    pub source_path: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub location: Option<Location>,
}

fn optional_path_lossy<S: serde::Serializer>(
    path: &Option<PathBuf>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    match path {
        Some(path) => serializer.serialize_str(&path.to_string_lossy()),
        None => serializer.serialize_none(),
    }
}

fn paths_lossy<S: serde::Serializer>(paths: &[PathBuf], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(paths.iter().map(|path| path.to_string_lossy()))
}

/// A Windows device name cannot be a file name there, whatever its extension, so a class named
/// like one is reported instead of being written (the Node wrapper refuses the same names). The
/// reserved names are `CON`, `PRN`, `AUX` and `NUL`, and `COM` and `LPT` followed by a digit from 1
/// to 9; `COM0` and `LPT0` are not in Microsoft's list. Windows also reads a superscript 1, 2 or 3
/// after them as a device, and the wrapper refuses those; a class name is a TypeScript identifier
/// and cannot hold one, so this need not. A derived program's name is made by the compiler
/// from such a name, so it holds none either.
fn is_windows_device_name(class_name: &str) -> bool {
    let stem = class_name.split('.').next().unwrap_or(class_name);
    let upper = stem.to_ascii_uppercase();
    matches!(upper.as_str(), "CON" | "PRN" | "AUX" | "NUL")
        || (upper.len() == 4
            && (upper.starts_with("COM") || upper.starts_with("LPT"))
            && upper.as_bytes()[3].is_ascii_digit()
            && upper.as_bytes()[3] != b'0')
}

impl Failure {
    fn new(source: &Path, error: String) -> Self {
        Self {
            source: source.to_path_buf(),
            error,
            stage: None,
            code: None,
            source_path: None,
            location: None,
        }
    }
}

/// A panic caught while compiling one source. Unwinding past `compile_file` would abort the
/// process and discard the other sources' results.
#[derive(Debug)]
struct InternalPanic(String);

impl std::fmt::Display for InternalPanic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "internal compiler error: {}", self.0)
    }
}

impl std::error::Error for InternalPanic {}

/// Neither the normalized TypeScript nor the JavaScript is a batch output.
fn release_unpublished_text(compilation: &mut Compilation) {
    compilation.javascript = String::new();
    compilation.normalized_typescript = String::new();
}

pub(crate) fn guarded<T>(
    source: &Path,
    original: bool,
    compile: impl FnOnce() -> Result<T>,
) -> Result<Option<T>> {
    catch_unwind(AssertUnwindSafe(|| {
        if original {
            let region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _scope = region.enter();
            if typeudon_frontend::project::definitely_helper(source) {
                return Ok(None);
            }
        }
        compile().map(Some)
    }))
    .unwrap_or_else(|payload| {
        let message = payload
            .downcast_ref::<&str>()
            .map(|message| (*message).to_owned())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic with a non-string payload".to_owned());
        Err(InternalPanic(message).into())
    })
}

fn failure(source: &Path, error: &anyhow::Error, derived: Option<&str>) -> Failure {
    let attribution = error.downcast_ref::<Attribution>();
    let message = match derived {
        Some(name) => format!("program {name}: {error:#}"),
        None => format!("{error:#}"),
    };
    Failure {
        stage: attribution.map(|a| a.stage),
        code: attribution
            .and_then(|a| a.code)
            .or_else(|| error.is::<InternalPanic>().then_some(Code::Internal)),
        source_path: attribution.and_then(|a| a.path.clone()),
        location: attribution.and_then(|a| a.location.clone()),
        ..Failure::new(source, message)
    }
}

#[derive(Serialize)]
pub struct Manifest {
    #[serde(rename = "schemaVersion")]
    pub schema_version: &'static str,
    pub outputs: Vec<Output>,
    /// Sources that declare no behaviour class. They are helper modules reached through their
    /// importers, so they have no program of their own and are not failures.
    #[serde(serialize_with = "paths_lossy")]
    pub skipped: Vec<PathBuf>,
    pub failures: Vec<Failure>,
}

/// The CLI's versioned wire surface. V1 remains byte-identical and has no
/// completeness assertion. V2 carries actual producer-owned dispositions.
#[derive(Serialize)]
pub struct BatchReport {
    #[serde(flatten)]
    manifest: Manifest,
    #[serde(skip)]
    version: BatchWireVersion,
    #[serde(skip_serializing_if = "Option::is_none")]
    receipt: Option<accounting::BatchReceipt>,
    #[serde(rename = "receiptError", skip_serializing_if = "Option::is_none")]
    receipt_error: Option<String>,
}

impl BatchReport {
    pub fn failure_count(&self) -> usize {
        self.manifest.failures.len()
    }

    pub fn missing_required_receipt(&self) -> bool {
        matches!(self.version, BatchWireVersion::Receipt)
            && self
                .receipt
                .as_ref()
                .is_none_or(|receipt| !receipt.complete)
    }
}

/// Compiles every source, writing one `<ClassName>.tasm` bundle per root into `directory`. A failing source is
/// recorded and does not stop the others; two sources that name the same class both fail rather
/// than letting the later one overwrite the earlier.
pub fn compile_batch(
    sources: &[PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
) -> Result<Manifest> {
    let compile = |path: &Path, options: &CompileOptions<'_>| {
        crate::compile_batch_source(path, options, false)
    };
    run(sources, options, directory, 1, false, compile, &|_| {})
}

/// What a batch reports while it runs, so that a caller that has to stop it keeps what is known.
pub enum Progress<'a> {
    /// The source about to be compiled. The earliest one started and not finished is where a
    /// stopped batch was.
    Started(&'a Path),
    /// A source whose compilation ended, whatever its result.
    Finished(&'a Path),
    /// A source whose compilation failed.
    Failed(&'a Failure),
    /// The optimizations a compiled source declined, when `--why` asked for them. Why a progress
    /// event and not a field of the manifest: the manifest is the stable output of `--batch`, and
    /// the reasons are a diagnostic that is read as the batch runs.
    Missed(&'a [crate::MissedSite]),
}

/// `compile_batch` that reports its progress as it goes, writing each program's source map
/// section when `source_maps` is set.
pub fn compile_batch_reporting(
    sources: &[PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    jobs: usize,
    source_maps: bool,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> Result<Manifest> {
    Ok(
        compile_batch_accounted_reporting(sources, options, directory, jobs, source_maps, report)?
            .into_legacy(),
    )
}

fn compile_batch_accounted_reporting<'a>(
    sources: &'a [PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    jobs: usize,
    source_maps: bool,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> Result<AccountedBatch<'a>> {
    run_accounted(
        sources,
        options,
        directory,
        jobs,
        source_maps,
        |path, options| crate::compile_batch_source(path, options, source_maps),
        report,
    )
}

/// CLI protocol negotiation uses the same actual accounted batch in both modes.
#[derive(Clone, Copy)]
pub enum BatchWireVersion {
    Legacy,
    Receipt,
}

pub fn compile_batch_wire_reporting(
    sources: &[PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    jobs: usize,
    source_maps: bool,
    report: &(dyn Fn(Progress<'_>) + Sync),
    version: BatchWireVersion,
) -> Result<BatchReport> {
    if matches!(version, BatchWireVersion::Receipt) {
        ensure!(
            directory.to_str().is_some() && sources.iter().all(|source| source.to_str().is_some()),
            "batch receipt paths must be valid UTF-8"
        );
    }
    let batch =
        compile_batch_accounted_reporting(sources, options, directory, jobs, source_maps, report)?;
    Ok(match version {
        BatchWireVersion::Legacy => BatchReport {
            manifest: batch.into_legacy(),
            version: BatchWireVersion::Legacy,
            receipt: None,
            receipt_error: None,
        },
        BatchWireVersion::Receipt => batch.into_versioned(),
    })
}

/// `compile_batch` over an arbitrary per-source compiler, so a test can make one source panic.
pub fn compile_batch_using<F>(
    sources: &[PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    compile: F,
) -> Result<Manifest>
where
    F: Fn(&Path, &CompileOptions<'_>) -> Result<Compilation> + Sync,
{
    run(sources, options, directory, 1, false, compile, &|_| {})
}

/// What `Job::key` tells compilations apart by.
type JobKey = (PathBuf, Option<String>, Option<Arc<str>>);

/// One compilation of the batch: an input file, or a program derived from the compilation of
/// another (`text` replaces the file's text and `name` names the program).
#[derive(Clone)]
struct Job {
    source: PathBuf,
    text: Option<Arc<str>>,
    name: Option<String>,
    initial: Option<usize>,
    derived: Option<usize>,
}

impl Job {
    fn file(source: &Path, ordinal: usize) -> Self {
        Self {
            source: source.to_path_buf(),
            text: None,
            name: None,
            initial: Some(ordinal),
            derived: None,
        }
    }

    fn derived(program: DerivedProgram) -> Self {
        Self {
            source: program.path,
            text: Some(program.text.into()),
            name: Some(program.name),
            initial: None,
            derived: None,
        }
    }

    fn key(&self) -> JobKey {
        (self.source.clone(), self.name.clone(), self.text.clone())
    }

    fn complete(self, outcome: Outcome) -> (JobKey, CompletedJob) {
        let key = self.key();
        let (origin, derived_origin) = match self.initial {
            Some(ordinal) => (Some(FileJobOrigin::new(ordinal, self.source)), None),
            None => (
                None,
                Some(DerivedJobOrigin {
                    key: (self.source, self.name, self.text),
                    ordinal: self.derived,
                }),
            ),
        };
        (
            key,
            CompletedJob {
                origin,
                derived_origin,
                outcome,
            },
        )
    }
}

/// What became of one source: a program, a helper module, or a failure.
enum Outcome {
    Compiled(Box<PreparedProgram>),
    Helper,
    Failed(Failure),
    /// A failure that stands only if no derived program is made from the same file.
    NeedsArguments(Failure),
}

/// Preserve the actual producing file job even when two unresolved path spellings
/// share the same ahead key. The legacy key and pop order are unchanged.
struct CompletedJob {
    origin: Option<FileJobOrigin>,
    derived_origin: Option<DerivedJobOrigin>,
    outcome: Outcome,
}

/// All that survives a successful compilation: manifest metadata, unpublished bytes on disk,
/// and the requests for the next derivation round. A failed stage still participates in the
/// duplicate check and requests its derived programs, just like a later write failure did.
struct PreparedProgram {
    work: Option<Box<typeudon_backend::BundleWork>>,
    owner: Option<typeudon_backend::OwnerField>,
    output: Output,
    stem: String,
    sub_behaviour: bool,
    children: Vec<(String, String)>,
    type_id_prefix: Option<String>,
    staged: io::Result<StagedWrite>,
    derived: Vec<DerivedProgram>,
    abi_calls: Vec<crate::behaviour_abi::CallSite>,
    owner_raw_program_write: bool,
    export_abi: Option<typeudon_hir::BehaviourExportAbi>,
    module_sites: Vec<crate::module_state::Site>,
}

impl PreparedProgram {
    fn into_bundle_program(self, origin: ProgramOrigin) -> Result<bundle::Program, Failure> {
        let staged = self.staged.map_err(|error| Failure {
            code: Some(Code::Io),
            ..Failure::new(
                &self.output.source,
                format!("write {}: {error}", self.output.tasm_path.display()),
            )
        })?;
        Ok(bundle::Program {
            work: self.work,
            owner: self.owner,
            origin,
            output: self.output,
            stem: self.stem,
            sub_behaviour: self.sub_behaviour,
            children: self.children,
            type_id_prefix: self.type_id_prefix,
            abi_calls: self.abi_calls,
            staged: Some(staged),
        })
    }

    fn new(
        job: &Job,
        mut result: Compilation,
        directory: &Path,
        staging: &io::Result<StagingDirectory>,
        source_maps: bool,
    ) -> Self {
        release_unpublished_text(&mut result);
        let specializes = job
            .name
            .as_ref()
            .map(|_| result.selection.class_name.clone());
        if specializes.is_some() {
            result.artifact.specializes.clone_from(&specializes);
        }
        let class_name = job
            .name
            .clone()
            .unwrap_or_else(|| result.selection.class_name.clone());
        let namespace = result.artifact.behaviour_namespace.clone();
        let stem = match &namespace {
            Some(namespace) => format!("{class_name}.{namespace}"),
            None => class_name.clone(),
        };
        let tasm_path = directory.join(format!("{stem}.tasm"));
        let frame = result.tasm_frame(source_maps);
        let assembly = std::mem::take(&mut result.artifact.assembly);
        let sub_behaviour = result.artifact.sub_behaviour;
        let children = result
            .artifact
            .children
            .iter()
            .map(|child| (child.class.clone(), child.type_id_prefix.clone()))
            .collect();
        let derived = std::mem::take(&mut result.derived);
        let work = result.artifact.bundle_work.take();
        let owner = result.artifact.owner.take();
        let warnings = std::mem::take(&mut result.artifact.warnings);
        let uncaught = std::mem::take(&mut result.uncaught_sites);
        let abi_calls = std::mem::take(&mut result.abi_calls);
        let owner_raw_program_write = result.owner_raw_program_write;
        let wiring_calls = crate::behaviour_abi::wiring_calls(&abi_calls);
        let export_abi = result.export_abi.take();
        let module_sites = std::mem::take(&mut result.module_sites);
        let type_id_prefix = result.declaration_prefix.take();
        // Keep only the output sections alive during staging.
        drop(result);
        let staged = match staging {
            Ok(staging) => staging.stage_with(&tasm_path, |file| {
                let mut digest = crate::sha256::Sha256::new();
                for section in frame.sections(&assembly) {
                    file.write_all(section.as_bytes())?;
                    digest.update(section.as_bytes());
                }
                Ok(digest.finish())
            }),
            Err(error) => Err(io::Error::new(error.kind(), error.to_string())),
        };
        let (staged, tasm_sha256) = match staged {
            Ok((file, digest)) => (Ok(file), digest),
            Err(error) => (Err(error), String::new()),
        };
        Self {
            work,
            owner,
            output: Output {
                source: job.source.clone(),
                class_name,
                specializes,
                namespace,
                tasm_path,
                tasm_sha256,
                warnings,
                uncaught,
                abi_calls: wiring_calls,
            },
            stem,
            sub_behaviour,
            children,
            type_id_prefix,
            staged,
            derived,
            abi_calls,
            owner_raw_program_write,
            export_abi,
            module_sites,
        }
    }
}

/// Whether a program that failed with `error` may have failed only because it was being sliced.
/// An error of the source itself, or of the environment, is the same without slicing.
fn may_fall_back(options: &CompileOptions<'_>, error: &anyhow::Error) -> bool {
    let attribution = error.downcast_ref::<Attribution>();
    options.slice_fallback
        && options.slice_budget.is_some()
        && !attribution.is_some_and(|attribution| {
            attribution.helper
                || matches!(
                    attribution.code,
                    Some(Code::TypeScriptDiagnostic | Code::Io | Code::ProjectLimit)
                )
        })
        && !error.is::<typeudon_frontend::project::RequiredConstructorParameter>()
}

fn unsliced<'a>(options: &CompileOptions<'a>) -> CompileOptions<'a> {
    CompileOptions {
        slice_budget: None,
        slice_time_ms: None,
        slice_callees: false,
        slice_fallback: false,
        ..*options
    }
}

fn warn_unsliced(compilation: &mut Compilation, refusal: &str) {
    compilation.artifact.warnings.push(Warning {
        code: "SLICING_UNAVAILABLE".to_owned(),
        message: format!(
            "Async code was compiled without frame slicing because the compiler could not slice this program: {refusal}. Turn slicing off (--no-slice) to stop trying."
        ),
    });
}

/// Runs `worker` on at most `count` compile threads; `Err` when not one can be started.
fn on_compile_threads(count: usize, cache_bytes: usize, worker: &(dyn Fn() + Sync)) -> Result<()> {
    // Each worker is one compile thread for all of its sources, so that the entries it takes that
    // import the same files share one checked program (`project::share_checks`).
    let worker = || {
        let _sharing = typeudon_frontend::project::share_checks(cache_bytes);
        worker();
    };
    std::thread::scope(|scope| {
        let spawn = || {
            std::thread::Builder::new()
                .name("typeudon-compile".to_owned())
                .stack_size(crate::COMPILE_STACK_BYTES)
                .spawn_scoped(scope, worker)
        };
        let mut started = 0;
        for _ in 0..count.max(1) {
            // Why a refused thread is not an error: the others work through the whole list, so a
            // batch that cannot start every worker only runs slower.
            started += usize::from(spawn().is_ok());
        }
        if started > 0 {
            return Ok(());
        }
        // Why not compile on the calling thread: its stack may be too small for the nesting that
        // is admitted, so a refused compile stack fails the batch as `compile_file` does.
        crate::on_compile_stack(worker)
    })
}

/// The jobs the first pass over a batch has still to start.
struct Queue {
    /// Each job with the number of derivations that led to it.
    pending: VecDeque<(Job, u64)>,
    /// Jobs taken whose calls and derived programs are not recorded yet.
    running: usize,
    /// The derived programs queued so far. Why not by name: two programs may derive one name
    /// with different text, and the rounds pick one by list order, not by which was seen first.
    asked: HashSet<JobKey>,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Gives a taken job back when its calls are recorded, or when its worker panics: the others wait
/// until no job is running.
struct Running<'a>(&'a Mutex<Queue>, &'a Condvar);

impl Drop for Running<'_> {
    fn drop(&mut self) {
        lock(self.0).running -= 1;
        self.1.notify_all();
    }
}

/// What `compile_ahead` has compiled and `run` has not yet read.
struct Ahead {
    /// Counts the derived programs compiled ahead. Why apart from the batch's: the rounds charge
    /// the same programs again when they queue them.
    counted: CompilationBudget,
    /// Why a list: a path that cannot be resolved may be listed twice.
    outcomes: HashMap<JobKey, Vec<CompletedJob>>,
}

impl Ahead {
    fn new(budget: &CompilationBudget) -> Self {
        Self {
            counted: budget.apart(),
            outcomes: HashMap::new(),
        }
    }

    fn take(&mut self, job: &Job) -> Option<CompletedJob> {
        self.outcomes.get_mut(&job.key())?.pop()
    }
}

/// Compiles `sources` and the programs derived from them into `ahead`.
#[allow(clippy::too_many_arguments)]
fn compile_ahead<F>(
    sources: &[Job],
    ahead: &mut Ahead,
    options: &CompileOptions<'_>,
    cache_bytes: usize,
    jobs: usize,
    output: &BatchOutput<'_>,
    compile: &F,
    report: &(dyn Fn(Progress<'_>) + Sync),
) where
    F: Fn(&Path, &CompileOptions<'_>) -> Result<Compilation> + Sync,
{
    let queue = Mutex::new(Queue {
        pending: sources.iter().map(|job| (job.clone(), 0)).collect(),
        running: 0,
        asked: HashSet::new(),
    });
    let changed = Condvar::new();
    let outcomes = Mutex::new(std::mem::take(&mut ahead.outcomes));
    let publish = |job: Job, outcome: Outcome| {
        let (key, completed) = job.complete(outcome);
        lock(&outcomes).entry(key).or_default().push(completed);
    };
    // The limits are those of the rounds of `run`, which report what exceeds them.
    let batch = &ahead.counted;
    let take = || {
        let mut queue = lock(&queue);
        loop {
            if let Some(job) = queue.pending.pop_front() {
                queue.running += 1;
                return Some(job);
            }
            if queue.running == 0 {
                return None;
            }
            queue = changed.wait(queue).unwrap_or_else(PoisonError::into_inner);
        }
    };
    // Why the derived programs too: a class whose constructor needs arguments links only as the
    // program of a field that passes them.
    let record = |derived: &[DerivedProgram], depth: u64| {
        let mut queue = lock(&queue);
        if batch
            .limits()
            .rounds
            .is_some_and(|limit| depth + 1 >= limit)
        {
            return;
        }
        for program in derived {
            let job = Job::derived(program.clone());
            if queue.asked.insert(job.key())
                && batch.try_charge(Resource::Programs, 1)
                && batch.try_charge(Resource::DerivedText, program.text.len() as u64)
            {
                queue.pending.push_back((job, depth + 1));
            }
        }
    };
    let worker = || {
        while let Some((job, depth)) = take() {
            let _running = Running(&queue, &changed);
            let source = job.source.as_path();
            report(Progress::Started(source));
            // Why a budget of its own for each source: the limits are those of one compilation,
            // and the sources of a batch compile one after another or in parallel.
            let budget = options.budget.sibling();
            let options = CompileOptions {
                entry_text: job.text.as_deref(),
                budget: &budget,
                ..*options
            };
            let mut result = guarded(source, job.name.is_none(), || compile(source, &options));
            // A program that failed only because it was sliced is compiled without slicing.
            let spare = options.budget.sibling();
            if let Err(error) = &result
                && may_fall_back(&options, error)
            {
                let refusal = format!("{error:#}");
                let options = CompileOptions {
                    budget: &spare,
                    ..unsliced(&options)
                };
                result = guarded(source, job.name.is_none(), || compile(source, &options));
                if let Ok(Some(compilation)) = &mut result {
                    warn_unsliced(compilation, &refusal);
                }
            }
            let outcome = settle(&job, result, output, report);
            if let Outcome::Compiled(program) = &outcome {
                record(&program.derived, depth);
            }
            report(Progress::Finished(source));
            publish(job, outcome);
        }
    };
    if let Err(error) = on_compile_threads(jobs, cache_bytes, &worker) {
        for job in sources {
            let source = job.source.as_path();
            report(Progress::Started(source));
            let failed = failure(source, &error, job.name.as_deref());
            report(Progress::Failed(&failed));
            report(Progress::Finished(source));
            publish(job.clone(), Outcome::Failed(failed));
        }
    }
    ahead.outcomes = outcomes
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
}

/// What the compilation of `job` came to.
fn settle(
    job: &Job,
    result: Result<Option<Compilation>>,
    output: &BatchOutput<'_>,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> Outcome {
    let source = job.source.as_path();
    match result {
        Ok(None) => Outcome::Helper,
        Ok(Some(result)) => {
            if !result.missed.is_empty() {
                report(Progress::Missed(&result.missed));
            }
            Outcome::Compiled(Box::new(PreparedProgram::new(
                job,
                result,
                output.directory,
                output.staging,
                output.source_maps,
            )))
        }
        // A source without a behaviour class named after it is a helper. A derived program is
        // made from a class, so one without it is a failure of the program that asked.
        Err(error)
            if job.name.is_none()
                && error
                    .downcast_ref::<Attribution>()
                    .is_some_and(|attribution| attribution.helper) =>
        {
            Outcome::Helper
        }
        // A class whose constructor needs arguments is a program only as the program of a
        // `@SubBehaviour` field that passes them, which the batch finds out later. It is reported
        // then, when no such field exists.
        Err(error)
            if job.name.is_none()
                && error
                    .downcast_ref::<typeudon_frontend::project::RequiredConstructorParameter>()
                    .is_some() =>
        {
            Outcome::NeedsArguments(failure(source, &error, None))
        }
        Err(error) => {
            let failed = failure(source, &error, job.name.as_deref());
            report(Progress::Failed(&failed));
            Outcome::Failed(failed)
        }
    }
}

/// Shared staging context for the worker pool. The directory's guard outlives every outcome.
struct BatchOutput<'a> {
    directory: &'a Path,
    staging: &'a io::Result<StagingDirectory>,
    source_maps: bool,
}

/// Compiles the batch. Why the outcomes are not handled as they finish: the manifest, the files and
/// the duplicate-class check depend on the order of the list, which a caller of `--batch` can rely
/// on. A failure is reported as soon as its source ends, so a batch that is stopped later keeps it.
fn run<F>(
    sources: &[PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    jobs: usize,
    source_maps: bool,
    compile: F,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> Result<Manifest>
where
    F: Fn(&Path, &CompileOptions<'_>) -> Result<Compilation> + Sync,
{
    run_accounted(
        sources,
        options,
        directory,
        jobs,
        source_maps,
        compile,
        report,
    )
    .map(AccountedBatch::into_legacy)
}

fn run_accounted<'a, F>(
    sources: &'a [PathBuf],
    options: &CompileOptions<'_>,
    directory: &Path,
    jobs: usize,
    source_maps: bool,
    compile: F,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> Result<AccountedBatch<'a>>
where
    F: Fn(&Path, &CompileOptions<'_>) -> Result<Compilation> + Sync,
{
    ensure!(!sources.is_empty(), "a batch requires at least one source");
    fs::create_dir_all(directory)
        .with_context(|| format!("create batch directory {}", directory.display()))?;
    let staging = StagingDirectory::new(directory);
    let output = BatchOutput {
        directory,
        staging: &staging,
        source_maps,
    };
    let mut compiled = Vec::new();
    let mut failures = Vec::new();
    let mut skipped = Vec::new();
    let mut skipped_programs = Vec::new();
    let mut entries = InitialEntries::new(sources);
    let mut round = entries.jobs();
    // The derived programs asked for so far, by name: two compilations that ask for one name must
    // agree on the program, and it is compiled once.
    let mut derived = DerivedPrograms::default();
    let mut held = Vec::new();
    // Why a budget for the batch besides the one of each source: the derived programs, their text,
    // the rounds and the process-wide caches count across all sources. They are charged here, in
    // the order the sources finished, which is the order of `round`, whatever the thread count.
    let batch = options.budget.sibling();
    let cache_bytes = batch.limits().cache.map_or(usize::MAX, |bytes| {
        usize::try_from(bytes).unwrap_or(usize::MAX)
    });
    let mut ahead = Ahead::new(options.budget);
    compile_ahead(
        &round,
        &mut ahead,
        options,
        cache_bytes,
        jobs,
        &output,
        &compile,
        report,
    );
    while !round.is_empty() {
        if !batch.try_charge(Resource::Rounds, 1) {
            let job = &round[0];
            let limit = batch.limits().rounds.unwrap_or_default();
            failures.push(Failure {
                code: Some(Code::ProjectLimit),
                ..Failure::new(
                    &job.source,
                    format!(
                        "programs derived from programs derived from programs nest more than {limit} deep"
                    ),
                )
            });
            break;
        }
        let mut outcomes: Vec<Option<CompletedJob>> =
            round.iter().map(|job| ahead.take(job)).collect();
        // The first pass compiles what these rounds ask for unless a limit or two derived
        // programs of one name made it choose otherwise, which the rounds report.
        let missing: Vec<Job> = round
            .iter()
            .zip(&outcomes)
            .filter(|(_, outcome)| outcome.is_none())
            .map(|(job, _)| job.clone())
            .collect();
        if !missing.is_empty() {
            compile_ahead(
                &missing,
                &mut ahead,
                options,
                cache_bytes,
                jobs,
                &output,
                &compile,
                report,
            );
            for (job, outcome) in round.iter().zip(&mut outcomes) {
                if outcome.is_none() {
                    *outcome = ahead.take(job);
                }
            }
        }
        let mut next = Vec::new();
        for (job, result) in round.into_iter().zip(outcomes) {
            let CompletedJob {
                origin,
                derived_origin,
                outcome,
            } = result.expect("every job of the round is compiled");
            let program = match (origin.as_ref(), derived_origin.as_ref()) {
                (Some(initial), None) => ProgramOrigin::Initial(initial.ordinal()),
                (None, Some(actual)) => derived.authorize(&job, actual)?,
                _ => anyhow::bail!("a completed batch job must retain its origin"),
            };
            match outcome {
                Outcome::Compiled(mut result) => {
                    entries.record(origin.as_ref(), FileOutcome::Compiled)?;
                    queue_derived(
                        &mut result,
                        &job.source,
                        &batch,
                        &mut derived,
                        program,
                        &mut failures,
                        &mut next,
                    );
                    compiled.push((program, *result));
                }
                Outcome::Helper => {
                    entries.record(origin.as_ref(), FileOutcome::Helper)?;
                    skipped_programs.push(SkippedProgram {
                        skip: skipped.len(),
                        origin: program,
                    });
                    skipped.push(job.source);
                }
                Outcome::Failed(failed) => {
                    entries.record(origin.as_ref(), FileOutcome::Failed)?;
                    failures.push(failed);
                }
                Outcome::NeedsArguments(failed) => {
                    entries.record(origin.as_ref(), FileOutcome::NeedsArguments)?;
                    held.push(failed);
                }
            }
        }
        round = next;
    }
    for failed in held {
        // A derived path and a source may be spelled differently (`\\?\` prefixes, short names),
        // so both go through the same canonicalization before they are compared.
        let own = file_identity(&failed.source);
        if !derived.requested_identity(&own) {
            report(Progress::Failed(&failed));
            failures.push(failed);
        }
    }
    if failures.is_empty() {
        entries.verify_file_jobs()?;
    }
    // File names are compared case-insensitively so `Foo` and `foo` cannot share a file on
    // case-insensitive filesystems.
    let key = |name: &str| name.to_lowercase();
    // The namespace is part of the identity, so one class name can exist in two namespaces. A
    // derived program is named by its own name, not by the class it was made from.
    let mut seen = HashSet::new();
    let duplicated: HashSet<_> = compiled
        .iter()
        .map(|(_, result)| key(&result.stem))
        .filter(|name| !seen.insert(name.clone()))
        .collect();
    // All available export manifests are collected before publishing any program. A missing
    // manifest is not evidence of incompatibility: independent and dynamically wired programs
    // still use the runtime guard.
    let exports: Vec<_> = compiled
        .iter_mut()
        .filter(|(_, program)| {
            !duplicated.contains(&key(&program.stem))
                && !is_windows_device_name(&program.output.class_name)
                && program.staged.is_ok()
        })
        .filter_map(|(_, program)| Some((program.stem.clone(), program.export_abi.take()?)))
        .collect();
    owner_origins::resolve(&mut compiled, &exports);
    handle_origins::resolve(&mut compiled, &exports);
    let mut sharing: HashMap<usize, String> = crate::module_state::check(
        &compiled
            .iter()
            .map(|(_, program)| (program.stem.as_str(), program.module_sites.as_slice()))
            .collect::<Vec<_>>(),
    )
    .into_iter()
    .collect();
    // Batches with no eligible ABI calls do not need a lookup at all.
    let export_index = std::cell::OnceCell::new();
    let mut ready = Vec::new();
    for (position, (origin, program)) in compiled.into_iter().enumerate() {
        let output = &program.output;
        let stem = &program.stem;
        let source = output.source.as_path();
        let class_name = &output.class_name;
        // The refusal is one and the same: the program is not published for a reason only the
        // batch can see.
        if let Some(message) = sharing.remove(&position) {
            let failed = failure(source, &crate::module_state::refusal(source, message), None);
            report(Progress::Failed(&failed));
            failures.push(failed);
            continue;
        }
        if duplicated.contains(&key(stem)) {
            failures.push(Failure {
                code: Some(Code::ProjectLimit),
                ..Failure::new(
                    source,
                    format!(
                        "another source in the batch defines class {stem} or one that differs only in case"
                    ),
                )
            });
            continue;
        }
        if is_windows_device_name(class_name) {
            failures.push(Failure {
                code: Some(Code::ProjectLimit),
                ..Failure::new(
                    source,
                    format!(
                        "class {class_name} names a Windows device, so it cannot be a file name"
                    ),
                )
            });
            continue;
        }
        let incompatible = check_abi_calls(
            &program.abi_calls,
            program.staged.is_ok(),
            &export_index,
            &exports,
            stem,
            output,
            &mut failures,
            report,
        );
        if incompatible {
            continue;
        }
        match program.into_bundle_program(origin) {
            Ok(program) => ready.push(program),
            Err(failed) => failures.push(failed),
        }
    }
    let bundle::Published {
        mut outputs,
        committed,
    } = bundle::publish(
        ready,
        &staging,
        &mut failures,
        &mut skipped,
        &mut skipped_programs,
        entries.identities(),
        &exports,
    );
    crate::uncaught_warnings::merge(
        outputs
            .iter_mut()
            .map(|output| (output.uncaught.as_slice(), &mut output.warnings)),
    );
    let accounting = Accounting::new(entries, derived, committed, skipped_programs, &skipped);
    Ok(AccountedBatch {
        manifest: Manifest {
            schema_version: SCHEMA_VERSION,
            outputs,
            skipped,
            failures,
        },
        accounting,
    })
}

/// Queues the programs a compilation derived, charging the batch budget, and fails the ones the
/// limits or a name clash refuse.
fn queue_derived(
    result: &mut PreparedProgram,
    source: &Path,
    batch: &typeudon_hir::budget::CompilationBudget,
    derived: &mut DerivedPrograms,
    requester: ProgramOrigin,
    failures: &mut Vec<Failure>,
    next: &mut Vec<Job>,
) {
    for program in std::mem::take(&mut result.derived) {
        match derived.ordinal(&program.name) {
            None if !batch.try_charge(Resource::Programs, 1) => {
                failures.push(Failure {
                    code: Some(Code::ProjectLimit),
                    ..Failure::new(
                        source,
                        format!(
                            "the batch derives more than {} programs",
                            batch.limits().programs.unwrap_or_default()
                        ),
                    )
                });
                break;
            }
            None if !batch.try_charge(Resource::DerivedText, program.text.len() as u64) => {
                batch.release(Resource::Programs, 1);
                failures.push(Failure {
                    code: Some(Code::ProjectLimit),
                    ..Failure::new(
                        source,
                        format!(
                            "the batch derives more than {} bytes of program source",
                            batch.limits().derived_text.unwrap_or_default()
                        ),
                    )
                });
                break;
            }
            None => next.push(derived.insert(program, requester)),
            Some(ordinal) if derived.matches(ordinal, &program) => {
                derived.request(ordinal, requester);
            }
            Some(_) => failures.push(Failure {
                code: Some(Code::ProjectLimit),
                ..Failure::new(
                    source,
                    format!(
                        "two derived programs are both named {} but differ",
                        program.name
                    ),
                )
            }),
        }
    }
}

/// Compares every ABI call of a program with the exports of the batch; whether one is incompatible.
#[allow(clippy::too_many_arguments)]
fn check_abi_calls<'a>(
    abi_calls: &[crate::behaviour_abi::CallSite],
    staged_ok: bool,
    export_index: &std::cell::OnceCell<abi_index::ExportIndex<'a>>,
    exports: &'a [(String, typeudon_hir::BehaviourExportAbi)],
    stem: &str,
    output: &Output,
    failures: &mut Vec<Failure>,
    report: &(dyn Fn(Progress<'_>) + Sync),
) -> bool {
    let source = output.source.clone();
    let source = source.as_path();
    let mut incompatible = false;
    for call in abi_calls.iter().filter(|_| staged_ok) {
        // Why every target that cannot take the call rejects it, also beside one that can: the
        // caller is built with one spelling, so a behaviour wired or reached that does not list it
        // throws at run time, which the author did not write. A warning in the manifest went
        // unread and broke real clients.
        let has_open_origin = call.has_open_origin();
        let mut mismatches = Vec::new();
        let index = export_index.get_or_init(|| abi_index::ExportIndex::new(exports));
        for (target, export) in index.candidates(stem, call, has_open_origin) {
            if let Some(mismatch) = crate::behaviour_abi::incompatibility(call, export) {
                mismatches.push((target, mismatch));
            }
        }
        if mismatches.is_empty() {
            continue;
        }
        let single_owned = call.targets.as_ref().is_some_and(|targets| {
            targets.len() == 1
                && matches!(
                    targets.first(),
                    Some(crate::behaviour_abi::StaticTarget::Owned(_))
                )
        });
        let kind = if single_owned {
            "owned child "
        } else if has_open_origin {
            ""
        } else {
            "statically resolved target "
        };
        let messages = mismatches
            .iter()
            .map(|(target, mismatch)| format!("{kind}{target}: {}", mismatch.message))
            .collect::<Vec<_>>()
            .join("; ");
        let lead = if !has_open_origin {
            ""
        } else if mismatches.iter().all(|(_, mismatch)| mismatch.left_out) {
            "a program of this batch that can be wired here does not export the called method: "
        } else {
            "a program of this batch that can be wired here cannot take this call: "
        };
        let failed = Failure {
            code: Some(Code::Unsupported),
            source_path: call.position.as_ref().map(|(path, ..)| path.clone()),
            location: call.location.clone(),
            ..Failure::new(source, format!("{}{lead}{messages}", call.place()))
        };
        report(Progress::Failed(&failed));
        failures.push(failed);
        incompatible = true;
    }
    incompatible
}

/// The path in one canonical form; a path that cannot be resolved stands for itself.
fn file_identity(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}
