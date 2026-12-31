#![cfg_attr(feature = "cost-trace", allow(unsafe_code))]
use anyhow::{Context, Result, bail, ensure};
use std::{
    env, fs,
    path::{Path, PathBuf},
    sync::OnceLock,
};
use typeudon_rust_spike::{Attribution, Code, ExternCapabilities, files};

static EXTERN_CAPABILITIES: OnceLock<ExternCapabilities> = OnceLock::new();

fn read_extern_capabilities(path: &std::ffi::OsStr) -> Result<fn(&str) -> bool> {
    let text = files::read_regular_text(Path::new(path)).with_context(|| {
        format!(
            "reading extern capabilities {}",
            PathBuf::from(path).display()
        )
    })?;
    let capabilities = ExternCapabilities::parse(&text)?;
    ensure!(
        EXTERN_CAPABILITIES.set(capabilities).is_ok(),
        "duplicate --extern-capabilities option"
    );
    Ok(|signature| {
        EXTERN_CAPABILITIES
            .get()
            .is_some_and(|capabilities| capabilities.supports(signature))
    })
}

/// `--batch <out-dir> [--optimize true|false] [--slice-budget <n>] [--slice-time-ms <n>] [--slice-callees] [--slice-fallback] [--jobs <n>]
/// [--sources-from <list>]
/// [--source-maps] <input.ts>...`: compile each input into `<out-dir>/<ClassName>.tasm`, with its
/// source map section after the UASM under `--source-maps`, and print the manifest. Exits nonzero if any failed.
/// Writes `--why` reasons to stderr, one line per declined optimization.
fn print_missed(sites: &[typeudon_rust_spike::MissedSite]) {
    for site in sites {
        let because = site
            .because
            .as_ref()
            .map(|(source, line, column)| {
                if *source == site.source {
                    format!(" (at {line}:{column})")
                } else {
                    format!(" (at {source}:{line}:{column})")
                }
            })
            .unwrap_or_default();
        eprintln!(
            "why[{}]: {}:{}:{}: {}{because}",
            site.pass, site.source, site.line, site.column, site.reason
        );
    }
}

/// The milliseconds of `--slice-time-ms`. Zero is allowed: every reading of the clock then ends
/// the slice, which is what a budget alone does.
fn slice_time(value: Option<&std::ffi::OsString>) -> Result<u32> {
    value
        .and_then(|value| value.to_str())
        .and_then(|value| value.parse::<u32>().ok())
        .context("--slice-time-ms requires a u32 number of milliseconds")
}

/// Why not a reading at every guard: a clock read is an extern call, dearer than the counter the
/// guards already keep. With no `--slice-budget`, a timed slice reads the clock after this many
/// instructions.
const CLOCK_INTERVAL: u32 = 2048;

fn clock_interval(options: &mut typeudon_rust_spike::CompileOptions) {
    if options.slice_time_ms.is_some() {
        options.slice_budget.get_or_insert(CLOCK_INTERVAL);
    }
}

fn run_batch(args: &[std::ffi::OsString]) -> Result<()> {
    let directory = args
        .get(1)
        .context("--batch requires an output directory")?;
    // An option here is a misplaced option; a directory that really starts with `--` is written
    // `./--name`.
    ensure!(
        !directory.to_string_lossy().starts_with("--"),
        "--batch requires an output directory before any option, found {}; write ./{} for a directory of that name",
        directory.to_string_lossy(),
        directory.to_string_lossy()
    );
    let directory = PathBuf::from(directory);
    let budget =
        typeudon_hir::budget::CompilationBudget::new(typeudon_hir::budget::Limits::standard());
    let mut options = typeudon_rust_spike::CompileOptions {
        budget: &budget,
        all_events: true,
        reference_outputs: false,
        ..Default::default()
    };
    let mut sources = Vec::new();
    // Why a cap on the default: each compilation holds a whole type-checked program, and how much
    // memory that is for a large project has not been measured, so a many-core machine is not
    // assumed to have room for one per core.
    let mut jobs = std::thread::available_parallelism().map_or(1, |cores| cores.get().min(8));
    let mut why = false;
    let mut seen: Vec<&str> = Vec::new();
    let mut source_maps = false;
    let mut receipt_v2 = false;
    let mut index = 2;
    while index < args.len() {
        // A single-valued option given twice would silently keep the last one; the single-file
        // form refuses it, so the batch form does too. `--sources-from` may repeat: each list adds
        // its paths.
        if let Some(flag @ ("--optimize" | "--slice-budget" | "--slice-time-ms" | "--jobs")) =
            args[index].to_str()
        {
            ensure!(!seen.contains(&flag), "duplicate {flag} option");
            seen.push(flag);
        }
        match args[index].to_str() {
            Some("--optimize") => {
                options.optimize = match args.get(index + 1).and_then(|value| value.to_str()) {
                    Some("true") => true,
                    Some("false") => false,
                    _ => bail!("--optimize requires exactly true or false"),
                };
                index += 2;
            }
            Some("--slice-callees") => {
                options.slice_callees = true;
                index += 1;
            }
            Some("--slice-fallback") => {
                options.slice_fallback = true;
                index += 1;
            }
            Some("--slice-budget") => {
                let budget = args
                    .get(index + 1)
                    .and_then(|value| value.to_str())
                    .and_then(|value| value.parse::<u32>().ok())
                    .filter(|budget| *budget > 0)
                    .context("--slice-budget requires a positive u32")?;
                options.slice_budget = Some(budget);
                index += 2;
            }
            Some("--slice-time-ms") => {
                options.slice_time_ms = Some(slice_time(args.get(index + 1))?);
                index += 2;
            }
            Some("--jobs") => {
                jobs = args
                    .get(index + 1)
                    .and_then(|value| value.to_str())
                    .and_then(|value| value.parse::<usize>().ok())
                    .filter(|jobs| *jobs > 0)
                    .context("--jobs requires a positive integer")?;
                index += 2;
            }
            Some("--sources-from") => {
                // One path per line, for a project too large for the argument limit.
                let list = args
                    .get(index + 1)
                    .context("--sources-from requires a file")?;
                let text = files::read_regular_text(Path::new(list)).with_context(|| {
                    format!("read source list {}", PathBuf::from(list).display())
                })?;
                // A byte-order mark is an encoding signature some editors prepend, never part of
                // a path. Trailing spaces are kept: a file name may end in one.
                let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
                for (number, line) in text.lines().enumerate() {
                    if line.is_empty() {
                        continue;
                    }
                    ensure!(
                        !line.trim().is_empty(),
                        "{}:{}: a source list line holds only whitespace",
                        PathBuf::from(list).display(),
                        number + 1
                    );
                    sources.push(PathBuf::from(line));
                }
                index += 2;
            }
            Some("--extern-capabilities") => {
                ensure!(
                    options.extern_supported.is_none(),
                    "duplicate --extern-capabilities option"
                );
                let path = args
                    .get(index + 1)
                    .context("--extern-capabilities requires a file")?;
                options.extern_supported = Some(read_extern_capabilities(path)?);
                index += 2;
            }
            Some("--no-fold") => {
                ensure!(!options.no_fold, "duplicate --no-fold option");
                options.no_fold = true;
                index += 1;
            }
            Some("--why") => {
                ensure!(!why, "duplicate --why option");
                why = true;
                index += 1;
            }
            Some("--claims") => {
                ensure!(!options.claims, "duplicate --claims option");
                options.claims = true;
                index += 1;
            }
            Some("--source-maps") => {
                ensure!(!source_maps, "duplicate --source-maps option");
                source_maps = true;
                index += 1;
            }
            Some("--batch-receipt-v2") => {
                ensure!(!receipt_v2, "duplicate --batch-receipt-v2 option");
                receipt_v2 = true;
                index += 1;
            }
            Some(flag) if flag.starts_with("--") => bail!("unknown batch option {flag}"),
            _ => {
                sources.push(PathBuf::from(&args[index]));
                index += 1;
            }
        }
    }
    clock_interval(&mut options);
    options.why = why;
    // One line per event on stderr, so that a caller that stops a slow batch still knows which
    // source it was in and which sources had failed. The manifest is written once, at the end.
    let report = |progress: typeudon_rust_spike::batch::Progress<'_>| {
        use typeudon_rust_spike::batch::Progress;
        let line = match progress {
            Progress::Started(source) => serde_json::json!({
                "event": "started",
                "source": source.to_string_lossy(),
            }),
            Progress::Finished(source) => serde_json::json!({
                "event": "finished",
                "source": source.to_string_lossy(),
            }),
            Progress::Failed(failure) => serde_json::json!({
                "event": "failed",
                "failure": failure,
            }),
            Progress::Missed(sites) => {
                print_missed(sites);
                return;
            }
        };
        eprintln!("{PROGRESS_PREFIX}{line}");
    };
    // Tells the Node wrapper that sources may compile at once, so that `started` and `finished`
    // events pair up. Without it the wrapper takes the source started last as where a stopped
    // batch was.
    eprintln!(
        "{PROGRESS_PREFIX}{}",
        serde_json::json!({ "event": "jobs", "jobs": jobs })
    );
    use typeudon_rust_spike::batch::{BatchWireVersion, compile_batch_wire_reporting};
    let manifest = compile_batch_wire_reporting(
        &sources,
        &options,
        &directory,
        jobs,
        source_maps,
        &report,
        if receipt_v2 {
            BatchWireVersion::Receipt
        } else {
            BatchWireVersion::Legacy
        },
    )?;
    println!("{}", serde_json::to_string_pretty(&manifest)?);
    if manifest.failure_count() != 0 {
        bail!(
            "{} of {} sources failed",
            manifest.failure_count(),
            sources.len()
        );
    }
    ensure!(
        !manifest.missing_required_receipt(),
        "batch did not produce a complete receipt"
    );
    Ok(())
}

/// The start of each progress line `--batch` writes to stderr; `src/transpiler/compiler.ts` reads it.
const PROGRESS_PREFIX: &str = "typeudon-batch-progress/v1 ";

/// Why mimalloc: the compiler allocates and frees small vectors, sets and strings at a rate where
/// the system allocator took about a fifth of a large behaviour's backend time.
#[cfg(not(feature = "cost-trace"))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Counts every allocation for `TYPEUDON_TIMINGS` cost attribution. Why not the default
/// allocator: the atomics cost several percent of compile time and the shipped compiler carries
/// no measurement state.
#[cfg(feature = "cost-trace")]
#[global_allocator]
static ALLOCATOR: CostAllocator = CostAllocator;

#[cfg(feature = "cost-trace")]
struct CostAllocator;

#[cfg(feature = "cost-trace")]
// SAFETY: every operation forwards unchanged to `MiMalloc`; the counters only add atomics.
unsafe impl std::alloc::GlobalAlloc for CostAllocator {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        let pointer = unsafe { mimalloc::MiMalloc.alloc(layout) };
        if !pointer.is_null() {
            typeudon_hir::cost::record_alloc(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: std::alloc::Layout) {
        typeudon_hir::cost::record_dealloc(layout.size());
        unsafe { mimalloc::MiMalloc.dealloc(pointer, layout) };
    }

    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        let pointer = unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) };
        if !pointer.is_null() {
            typeudon_hir::cost::record_alloc(layout.size());
        }
        pointer
    }

    unsafe fn realloc(
        &self,
        pointer: *mut u8,
        layout: std::alloc::Layout,
        new_size: usize,
    ) -> *mut u8 {
        let result = unsafe { mimalloc::MiMalloc.realloc(pointer, layout, new_size) };
        if !result.is_null() {
            typeudon_hir::cost::record_dealloc(layout.size());
            typeudon_hir::cost::record_alloc(new_size);
        }
        result
    }
}

/// Keeps freed memory from staying resident, which was more than half of the peak of a large
/// compile.
///
/// Transparent huge pages are turned off for the process, because a partly used 2 MiB page stays
/// resident whole. Why not mimalloc's `no_thp` feature: it only drops mimalloc's own hint, which
/// does nothing on a kernel set to give huge pages to every mapping.
///
/// Freed pages go back to the system after 100 ms instead of mimalloc's one second, within which
/// the next compile stage had already allocated its own. Why not at once (0 ms): that re-faults
/// the pages the next allocation takes straight back. `MIMALLOC_PURGE_DELAY` still wins.
#[allow(unsafe_code)]
fn return_freed_memory_early() {
    /// `mi_option_purge_delay` of `mimalloc.h` (v3), which the Rust bindings do not name.
    const PURGE_DELAY: std::ffi::c_int = 15;
    unsafe extern "C" {
        fn mi_option_set_default(option: std::ffi::c_int, value: std::ffi::c_long);
    }
    // SAFETY: stores one integer in mimalloc's option table.
    unsafe { mi_option_set_default(PURGE_DELAY, 100) };

    #[cfg(target_os = "linux")]
    {
        const PR_SET_THP_DISABLE: std::ffi::c_int = 41;
        unsafe extern "C" {
            fn prctl(option: std::ffi::c_int, ...) -> std::ffi::c_int;
        }
        let (one, zero): (std::ffi::c_ulong, std::ffi::c_ulong) = (1, 0);
        // SAFETY: takes integers only and changes how the kernel backs this process's memory.
        // A kernel that refuses it leaves huge pages on, which costs memory and nothing else.
        unsafe { prctl(PR_SET_THP_DISABLE, one, zero, zero, zero) };
    }
}

const SINGLE_OUTCOME_SCHEMA: &str = "typeudon-single-outcome/v1";

#[cfg(feature = "cost-trace")]
struct CostTotal;

#[cfg(feature = "cost-trace")]
impl Drop for CostTotal {
    fn drop(&mut self) {
        if typeudon_hir::cost::is_enabled() {
            use std::io::Write as _;
            let (allocated, peak_live, live) = typeudon_hir::cost::totals();
            let _ = writeln!(
                std::io::stderr(),
                "typeudon-timing cost-total allocated={allocated} peak_live={peak_live} live={live}"
            );
        }
    }
}

fn main() -> Result<()> {
    return_freed_memory_early();
    #[cfg(feature = "cost-trace")]
    let _cost_total = {
        typeudon_hir::cost::instrument();
        CostTotal
    };
    let args: Vec<_> = env::args_os().skip(1).collect();
    match args.first().and_then(|flag| flag.to_str()) {
        Some("--census-capability") => {
            ensure!(args.len() == 1, "--census-capability takes no arguments");
            let status = if typeudon_hir::census::available() {
                "available"
            } else {
                "unavailable"
            };
            println!("typeudon-storage-census/v1\t{status}");
            Ok(())
        }
        Some("--batch") => run_batch(&args),
        Some("--single-outcome") => {
            #[cfg(feature = "project-input-trace")]
            if args.len() == 4 && env::var_os("TYPEUDON_TRACE_PROJECT_INPUTS").is_some() {
                typeudon_frontend::project::input::begin();
            }
            let result = run_single(&args[1..], true);
            #[cfg(feature = "project-input-trace")]
            if let Some(trace) = typeudon_frontend::project::input::report() {
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "typeudon-project-inputs/v1 {trace}");
            }
            if let Err(error) = &result {
                print_single_failure(error);
            }
            result
        }
        _ => run_single(&args, false),
    }
}

fn print_single_failure(error: &anyhow::Error) {
    // Attribution preserves the original typed error code when a compiler stage
    // reprints its diagnostics. I/O outside the pipeline still has a typed cause.
    let attribution = error.downcast_ref::<Attribution>();
    let code = if error.chain().any(|cause| cause.is::<std::io::Error>()) {
        Some(Code::Io)
    } else {
        attribution.and_then(|at| at.code)
    };
    let (status, wire_code) = match code {
        Some(Code::TypeScriptDiagnostic | Code::Unsupported) => {
            ("refused", serde_json::json!(code))
        }
        // The frontend proved there is no eligible class in the input for the
        // requested file entry. A method/request or loader failure is not absence.
        None if attribution.is_some_and(|at| at.helper) => {
            ("skipped", serde_json::json!("NO_BEHAVIOUR_CLASS"))
        }
        _ => ("failed", serde_json::json!(code)),
    };
    println!(
        "{}",
        serde_json::json!({
            "schemaVersion": SINGLE_OUTCOME_SCHEMA,
            "status": status,
            "code": wire_code,
            "diagnostic": format!("{error:#}"),
        })
    );
}

fn run_single(args: &[std::ffi::OsString], machine_outcome: bool) -> Result<()> {
    let first_option = if machine_outcome { 3 } else { 2 };
    if args.len() < first_option {
        bail!(
            "usage: typeudon-rust-spike --batch <out-dir> [--optimize true|false] [--slice-budget <positive-u32>] [--slice-time-ms <u32>] [--slice-callees] [--slice-fallback] [--jobs <positive-int>] [--sources-from <list>] [--source-maps] [--batch-receipt-v2] [--claims] [--why] [--extern-capabilities <file>] [--no-fold] <input.ts>... | typeudon-rust-spike <input.ts> <output.tasm> [--method <name>] [--observe-return] [--optimize true|false] [--emit-normalized-ts <path>] [--slice-budget <positive-u32>] [--slice-time-ms <u32>] [--slice-callees] [--source-map] [--claims] [--why] [--census] [--extern-capabilities <file>] [--no-fold] | typeudon-rust-spike --single-outcome <output.tasm> -- <input.ts> [single-file options]"
        );
    }
    let budget =
        typeudon_hir::budget::CompilationBudget::new(typeudon_hir::budget::Limits::standard());
    let mut options = typeudon_rust_spike::CompileOptions {
        budget: &budget,
        ..Default::default()
    };
    let mut optimize_seen = false;
    let mut normalized_output = None;
    let mut source_map = false;
    let mut why = false;
    let mut census = false;
    if machine_outcome {
        ensure!(
            args[1] == "--",
            "--single-outcome requires -- after its output path"
        );
    }
    let mut index = first_option;
    while index < args.len() {
        match args[index].to_str() {
            Some("--slice-callees") => {
                options.slice_callees = true;
                index += 1;
            }
            Some("--slice-budget") => {
                let budget = args
                    .get(index + 1)
                    .and_then(|value| value.to_str())
                    .context("--slice-budget requires a positive u32")?
                    .parse::<u32>()
                    .context("--slice-budget requires a positive u32")?;
                if budget == 0 || options.slice_budget.replace(budget).is_some() {
                    bail!("--slice-budget must occur once with a positive u32");
                }
                index += 2;
            }
            Some("--slice-time-ms") => {
                let time = slice_time(args.get(index + 1))?;
                if options.slice_time_ms.replace(time).is_some() {
                    bail!("--slice-time-ms must occur once");
                }
                index += 2;
            }
            Some("--emit-normalized-ts") => {
                let path = args
                    .get(index + 1)
                    .context("--emit-normalized-ts requires an output path")?;
                if path.is_empty() || path.to_str().is_some_and(|path| path.starts_with("--")) {
                    bail!("--emit-normalized-ts requires an output path");
                }
                if normalized_output.replace(PathBuf::from(path)).is_some() {
                    bail!("duplicate --emit-normalized-ts option");
                }
                index += 2;
            }
            Some("--extern-capabilities") => {
                ensure!(
                    options.extern_supported.is_none(),
                    "duplicate --extern-capabilities option"
                );
                let path = args
                    .get(index + 1)
                    .context("--extern-capabilities requires a file")?;
                options.extern_supported = Some(read_extern_capabilities(path)?);
                index += 2;
            }
            Some("--no-fold") => {
                if options.no_fold {
                    bail!("duplicate --no-fold option");
                }
                options.no_fold = true;
                index += 1;
            }
            Some("--method") => {
                let name = args
                    .get(index + 1)
                    .context("--method requires a name")?
                    .to_str()
                    .context("--method name must be UTF-8")?;
                if name.is_empty() || name.starts_with("--") {
                    bail!("--method requires a nonempty name");
                }
                if options.method_name.replace(name).is_some() {
                    bail!("duplicate --method option");
                }
                index += 2;
            }
            // Why not ignore it: a caller that still names a class would compile another one
            // without noticing, or nothing at all.
            Some("--class") => bail!(
                "--class was removed: the program is the class named after the file, declared with @UdonBehaviour() and extending TypeUdonBehaviour; rename the file or the class and drop the option"
            ),
            // Why not ignore it: a caller that still names its events would not learn that the
            // program now answers every event the class declares, including ones it left out.
            Some("--event") => bail!(
                "--event was removed: every event the behaviour class declares is exported; drop the option"
            ),
            Some("--why") => {
                if why {
                    bail!("duplicate --why option");
                }
                why = true;
                options.why = true;
                index += 1;
            }
            Some("--census") => {
                if census {
                    bail!("duplicate --census option");
                }
                ensure!(
                    typeudon_hir::census::available(),
                    "--census needs a build with the census feature (cargo build --features census)"
                );
                census = true;
                options.census = true;
                index += 1;
            }
            Some("--claims") => {
                ensure!(!options.claims, "duplicate --claims option");
                options.claims = true;
                index += 1;
            }
            Some("--source-map") => {
                if source_map {
                    bail!("duplicate --source-map option");
                }
                source_map = true;
                index += 1;
            }
            Some("--observe-return") => {
                if options.observe_return {
                    bail!("duplicate --observe-return option");
                }
                options.observe_return = true;
                index += 1;
            }
            Some("--optimize") => {
                if optimize_seen {
                    bail!("duplicate --optimize option");
                }
                options.optimize = match args.get(index + 1).and_then(|value| value.to_str()) {
                    Some("true") => true,
                    Some("false") => false,
                    _ => bail!("--optimize requires exactly true or false"),
                };
                optimize_seen = true;
                index += 2;
            }
            _ => bail!("unknown compiler option"),
        }
    }
    clock_interval(&mut options);
    // An UdonBehaviour answers whatever events the host raises, so without a `--method` the
    // program exports every declared event, as `--batch` does.
    options.all_events = options.method_name.is_none();
    options.reference_outputs = normalized_output.is_some();
    // Put the scratch output first in machine mode. If a caller accidentally
    // launches an old CLI, its second positional item can never be the source.
    let (input_at, output_at) = if machine_outcome { (2, 0) } else { (0, 1) };
    let input = PathBuf::from(&args[input_at]);
    let output = PathBuf::from(&args[output_at]);
    // Spellings and links are resolved first: `./a.ts` and a link to it are the same file, and
    // writing the output there would overwrite the source.
    if typeudon_rust_spike::files::same_file(&input, &output) {
        bail!("input and output must differ");
    }
    if normalized_output.as_ref().is_some_and(|path| {
        typeudon_rust_spike::files::same_file(path, &input)
            || typeudon_rust_spike::files::same_file(path, &output)
    }) {
        bail!("normalized TypeScript output must differ from input and TASM output");
    }
    let result = if why {
        typeudon_rust_spike::compile_single_file_with_explanation(&input, &options, source_map)?
    } else {
        typeudon_rust_spike::compile_file_with_source_map(&input, &options, source_map)?
    };
    if census {
        for row in &result.census {
            eprintln!(
                "census\t{}\t{}\t{}\t{}",
                row.module, row.locus, row.cell, row.count
            );
        }
    }
    // Why not write them beside the output: a program's file name is the name its owner's header
    // gives, and only the batch checks those names against each other.
    anyhow::ensure!(
        result.derived.is_empty() && result.artifact.children.is_empty(),
        "this program holds @SubBehaviour fields; compile the root and its dependencies with --batch"
    );
    anyhow::ensure!(
        !result.artifact.sub_behaviour,
        "a sub-behaviour must be held by a @SubBehaviour field, not attached as a root; compile its owner with --batch"
    );
    if let Some(parent) = output.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .with_context(|| format!("create output directory {}", parent.display()))?;
    }
    result
        .write_tasm(&output, source_map)
        .with_context(|| format!("write output {}", output.display()))?;
    if let Some(path) = normalized_output {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).with_context(|| {
                format!(
                    "create normalized TypeScript directory {}",
                    parent.display()
                )
            })?;
        }
        typeudon_rust_spike::files::write_atomic(&path, &result.normalized_typescript)
            .with_context(|| format!("write normalized TypeScript {}", path.display()))?;
    }
    let report = if machine_outcome {
        serde_json::json!({
            "schemaVersion": SINGLE_OUTCOME_SCHEMA,
            "status": "ok",
            "selection": result.selection,
        })
    } else {
        serde_json::json!({
            "schemaVersion": "typeudon-rust-selection/v1", "selection": result.selection,
        })
    };
    println!("{report}");
    for warning in &result.artifact.warnings {
        eprintln!("warning[{}]: {}", warning.code, warning.message);
    }
    print_missed(&result.missed);
    if why {
        // Keep human-only layout observations out of machine stdout and out of
        // why[pass]'s source-location grammar. No synthetic source coordinates.
        eprint!("{}", result.slice_explanation());
    }
    eprintln!("tsrs check + Oxc transform -> {}", output.display());
    Ok(())
}
