//! The frontend: project linking, generic monomorphization, type checking, TypeScript-level
//! normalization and the lowering to HIR. It depends on the HIR only; nothing downstream can
//! be reached from here.
pub use check::TypeScriptDiagnostics;
pub(crate) use typeudon_frontend_lower::frontend;
pub(crate) use typeudon_frontend_normalize::tsnormalize;
pub use typeudon_frontend_registration::shared::*;
pub use typeudon_frontend_registration::{FileSite, LineIndex, Location, serialize_path_lossy};
pub(crate) use typeudon_frontend_registration::{check, class_values, location, shared_parse};
/// `typeudon_frontend_project::project`, told the names of the helper sources.
pub mod project {
    pub use typeudon_frontend_project::project::*;

    pub fn link(entry: &std::path::Path) -> anyhow::Result<LinkedProject> {
        link_text(entry, None)
    }

    pub fn link_text(entry: &std::path::Path, text: Option<&str>) -> anyhow::Result<LinkedProject> {
        link_text_naming(entry, text, crate::helper_sources::taken())
    }
}
pub(crate) use typeudon_frontend_regexp::{
    regexp_code, regexp_lower, regexp_properties, regexp_value,
};
pub(crate) use typeudon_frontend_rewrites::{
    bare_parentheses, class_expressions, class_literals, computed_binding_keys, const_arrays,
    held_javascript, literal_keys, loop_targets, namespaces, settled_chains,
};
use typeudon_frontend_support::tsnormalize::integer_keys;
pub use typeudon_frontend_support::unproven_assertions;
pub(crate) use typeudon_frontend_support::{generics, initialization, nesting};

pub use frontend::NoBehaviourClass;
pub use frontend::number_slots;

mod helper_demand;
mod helper_sources;
mod syntax_phase;

pub const NUMBER_TEXT_SOURCE: &str = include_str!("number_text.ts");
pub const BIGINT_TEXT_SOURCE: &str = include_str!("bigint_text.ts");
pub const STRING_TEXT_SOURCE: &str = concat!(
    include_str!("string_text.ts"),
    "\n",
    include_str!("math_text.ts")
);
#[cfg(feature = "program-counter")]
pub use typeudon_frontend_registration::tsrs_session::live_programs;
pub(crate) use typeudon_hir as hir;
mod list_alias;
mod post_lowering;
mod runtime_field_calls;

use anyhow::{Result, ensure};
use oxc_allocator::{Allocator, CloneIn};
use oxc_codegen::Codegen;
use oxc_parser::Parser;
use oxc_span::SourceType;
use oxc_transformer::{TransformOptions, Transformer};
use std::path::Path;

/// What the frontend hands to the backend, plus the JavaScript and normalized TypeScript views.
pub struct Lowered {
    pub ir: hir::Program,
    pub javascript: String,
    pub normalized_typescript: String,
    /// Whether an earlier stage reprinted the text the spans in `ir` index, so that they no longer
    /// point into what the author wrote.
    pub rewritten: bool,
    /// The text the spans in `ir` index, kept only when an earlier stage reprinted it: the
    /// backend quotes a rejected construct from it, and the author's file has no such text.
    pub reprinted_source: Option<String>,
    /// The text the generic copies index when no earlier stage reprinted the program.
    copy_diagnostic_source: Option<String>,
    copy_origins: generics::CopyOrigins,
    /// The functions of `ir` that the driver's helper sources declare, not the author.
    pub helper_functions: hir::HashSet<hir::FunctionId>,
}

impl Lowered {
    /// An emitting failure can still name a relocated generic span. Use the same authenticated
    /// declaration witness as lowering errors, without interpreting an unregistered offset.
    pub fn backend_diagnostic(&self, error: anyhow::Error) -> anyhow::Error {
        if let Some(source) = self
            .reprinted_source
            .as_deref()
            .or(self.copy_diagnostic_source.as_deref())
        {
            diagnostic_in_lowered_source(error, source, self.rewritten, &self.copy_origins)
        } else {
            error
        }
    }
}

/// Reports the node count of `program` when the compile was asked for timings.
fn count_ast_nodes(program: &oxc_ast::ast::Program<'_>) {
    struct Count(usize);
    impl<'a> oxc_ast_visit::Visit<'a> for Count {
        fn enter_node(&mut self, _: oxc_ast::AstKind<'a>) {
            self.0 += 1;
        }
    }
    let mut count = Count(0);
    oxc_ast_visit::Visit::visit_program(&mut count, program);
    use std::io::Write as _;
    let _ = writeln!(
        std::io::stderr(),
        "typeudon-timing helper-ast nodes={}",
        count.0
    );
}

/// Evaluates the static blocks and computed member names of the checked `program`, rebuilding
/// its scopes when the class members changed.
fn evaluate_classes<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut oxc_ast::ast::Program<'a>,
    scoping: oxc_semantic::Scoping,
    checked: &mut check::CheckedSource,
    namespace_names: Option<&std::collections::HashMap<String, String>>,
    copy_origins: &generics::CopyOrigins,
) -> Result<(oxc_semantic::Scoping, bool, Option<String>)> {
    let rewritten = tsnormalize::class_evaluation::normalize(
        allocator,
        source,
        program,
        &scoping,
        checked,
        copy_origins,
    )?;
    let scoping = if rewritten {
        checked
            .argument_literals
            .rebuild_semantic(allocator, program)?
    } else {
        scoping
    };
    let class_value = class_values::find(program, &scoping, checked).map(|class| {
        namespace_names
            .and_then(|names| names.get(&class))
            .cloned()
            .unwrap_or(class)
    });
    Ok((scoping, rewritten, class_value))
}

/// The normalized TypeScript and JavaScript of `program` before the representation-only erasure
/// of `behaviour_owner`: Node runs the program in which a helper still holds the behaviour.
#[allow(clippy::too_many_arguments)]
fn normalize_held_program<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut oxc_ast::ast::Program<'a>,
    checked: &mut check::CheckedSource,
    options: &CompileOptions<'_>,
    class_rewritten: bool,
    copies: Option<&generics::ProgramCopies>,
    copy_origins: Option<&generics::CopyOrigins>,
) -> Result<(String, String)> {
    let scoping = checked
        .argument_literals
        .rebuild_semantic(allocator, program)?;
    let erased = tsnormalize::behaviour_self::normalize(allocator, program, scoping, checked)?;
    if erased.rewritten {
        tsnormalize::behaviour_self::keep_members_in_program(checked);
    }
    let scoping = erased.scoping;
    let defaults = default_facts(source, program, options.method_name);
    let mut normalized = tsnormalize::normalize_printable(
        allocator,
        program,
        scoping,
        checked,
        &defaults,
        class_rewritten,
        tsnormalize::ProgramInstantiation {
            copies,
            origins: copy_origins,
        },
    )?;
    normalized.scoping =
        integer_keys::restore(allocator, program, std::mem::take(&mut normalized.scoping));
    let output_scopes_changed =
        tsnormalize::output::restore(allocator, program, &normalized.bindings)?;
    if let Some(copies) = copies.filter(|copies| !copies.correlated_uses.is_empty()) {
        generics::dispatch_correlated_calls(allocator, program, copies);
        // The switches are new nodes, which the transform below finds in a new analysis only.
        normalized.scoping = checked
            .argument_literals
            .rebuild_semantic(allocator, program)?;
    } else if output_scopes_changed {
        normalized.scoping = checked
            .argument_literals
            .rebuild_semantic(allocator, program)?;
    }
    let typescript = tsnormalize::output::held_typescript(program, &normalized.bindings)?;
    let javascript = held_javascript::javascript(
        allocator,
        program,
        normalized.scoping,
        checked,
        &normalized.bindings,
    )?;
    Ok((typescript, javascript))
}

fn print_transformed_javascript<'a>(
    allocator: &'a Allocator,
    program: &mut oxc_ast::ast::Program<'a>,
    scoping: oxc_semantic::Scoping,
    bindings: &tsnormalize::Bindings,
    copies: &generics::ProgramCopies,
) -> Result<String> {
    integer_keys::restore(allocator, program, scoping);
    tsnormalize::output::restore(allocator, program, bindings)?;
    generics::dispatch_correlated_calls(allocator, program, copies);
    tsnormalize::output::print_final(allocator, program, bindings)
}

/// The boundary of a stage whose rewrite would hide an error of the text as written: the text
/// is held to TypeScript's rules before the stage's output replaces it. `source` may already be
/// reprinted by an earlier stage, so a diagnostic keeps its span only together with that text,
/// for the caller to carry back to the author's.
fn diagnostic_as_written(result: Result<()>, source: &str) -> Result<()> {
    result.map_err(|error| {
        if error.downcast_ref::<TypeScriptDiagnostics>().is_some() {
            in_reprinted_check(error, source)
        } else {
            error
        }
    })
}

/// Charges one text stage's pass over `text` to the compilation budget, in bytes of the text
/// the stage is given. Why bytes: a stage parses, walks and copies its input, so its cost is
/// the input's size on every run, whatever the machine; a stage that runs several such passes
/// (a checker-backed one, a restart loop) charges per pass inside itself instead. A charge
/// past the limit refuses the compile, and a cancelled budget stops the next stage, so no
/// stage runs on a budget that is already spent.
fn charge_stage_work(budget: &typeudon_hir::budget::CompilationBudget, text: &str) -> Result<()> {
    budget.charge(typeudon_hir::budget::Resource::Work, text.len() as u64)?;
    Ok(())
}

/// `error` of the checker on `source`, which an earlier stage reprinted. A TypeScript diagnostic
/// carries a span of that text, which is no position in the author's file; any other failure
/// names the construct it came from.
fn in_reprinted_check(mut error: anyhow::Error, source: &str) -> anyhow::Error {
    match error.downcast_mut::<TypeScriptDiagnostics>() {
        Some(diagnostics) => {
            if let Some(span) = diagnostics.span.take() {
                diagnostics.reprinted = Some(check::ReprintedSpan {
                    text: source.into(),
                    span,
                });
            }
            error
        }
        None => in_reprinted(error, source),
    }
}

/// The helper text the stages read for `source`: every helper source the author's names leave
/// free, whichever the attempt links (`helper_sources::text`). The lowering drops the
/// declarations of the sources `options` does not link (`helper_sources::unlinked`) from it. An
/// attempt that links a source the author's names collide with is refused here.
fn helper_text(source: &str, options: &CompileOptions<'_>) -> Result<helper_sources::Text> {
    helper_sources::text(source, options).map_err(|name| {
        typeudon_hir::Unsupported::reject(format!(
            "`{name}` is a name the compiler reserves for its own helper functions; rename the declaration"
        ))
    })
}

/// The name of the function that stands where the helper sources go while the stages that do not
/// read them run. Why a name longer than any spelling: the name must occur nowhere in the author's text, or a search for
/// the slot could land in a string or in the author's own function. Why the decoded names too: an
/// identifier written with an escape is the same name once a stage reprints the program.
fn helper_slot_name(source: &str) -> String {
    const PREFIX: &str = "__typeudon_helper_slot";
    let mut taken: std::collections::HashSet<String> = Default::default();
    if source.contains(PREFIX) || source.contains("\\u") {
        shared_parse::with(source, |syntax| {
            if let Some(scoping) = syntax.and_then(|syntax| syntax.scoping()) {
                taken.extend(
                    scoping
                        .symbol_names()
                        .chain(
                            scoping
                                .root_unresolved_references()
                                .keys()
                                .map(|n| n.as_str()),
                        )
                        .filter(|name| name.starts_with(PREFIX))
                        .map(str::to_owned),
                );
            }
        });
    }
    // One pass: a run of zeros longer than any run of digits that follows a spelling of the prefix
    // cannot equal any name of the program, whatever those digits are.
    let digits = |name: &str| {
        name[PREFIX.len()..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count()
    };
    let raw = source
        .match_indices(PREFIX)
        .map(|(at, _)| digits(&source[at..]))
        .max()
        .unwrap_or(0);
    let decoded = taken.iter().map(|name| digits(name)).max().unwrap_or(0);
    format!("{PREFIX}{}", "0".repeat(raw.max(decoded) + 1))
}

/// The slot as written, with a spaced brace pair: a stage that reprints the program prints it as
/// `{}`, which tells the helpers were reprinted with the rest.
fn helper_slot(name: &str) -> String {
    format!("function {name}(): void {{ }}")
}

/// `source` without the slot declaration at `start..end` and the line break that set it apart.
/// Why the break goes with it: a program that no helper was linked into must read as it did before
/// the slot was added, so that its offsets and its reprint are unchanged.
fn without_slot(source: &str, start: usize, end: usize) -> String {
    let (start, end) = match source[end..].strip_prefix('\n') {
        Some(_) => (start, end + 1),
        None => (
            start.saturating_sub(usize::from(source[..start].ends_with('\n'))),
            end,
        ),
    };
    format!("{}{}", &source[..start], &source[end..])
}

/// `source` with `helpers` where the stages left the slot, or at its end when none kept it.
/// Why the helpers are printed when the slot was: a program is reprinted whole, so the helpers
/// the driver used to append were printed with it, and their offsets and layout are part of what
/// the later stages and the emitted text show.
fn fill_helper_slot(source: &str, slot_name: &str, helpers: &str) -> String {
    let helpers = helpers.strip_prefix('\n').unwrap_or(helpers);
    // Why the declaration is found in the parsed program and not by searching the text: a string
    // or a comment of the author's can spell the placeholder, and a reprint decodes its escapes.
    let found = {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
        parsed
            .program
            .body
            .iter()
            .find_map(|statement| match statement {
                oxc_ast::ast::Statement::FunctionDeclaration(function)
                    if function
                        .id
                        .as_ref()
                        .is_some_and(|name| name.name == slot_name) =>
                {
                    Some((function.span.start as usize, function.span.end as usize))
                }
                _ => None,
            })
    };
    let Some((start, end)) = found else {
        return if helpers.is_empty() {
            source.to_owned()
        } else {
            format!("{source}\n{helpers}")
        };
    };
    if helpers.is_empty() {
        return without_slot(source, start, end);
    }
    let filled = if source[start..end] == helper_slot(slot_name) {
        helpers.to_owned()
    } else {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, helpers, SourceType::ts()).parse();
        Codegen::new()
            .build(&parsed.program)
            .code
            .trim_end_matches('\n')
            .to_owned()
    };
    format!("{}{filled}{}", &source[..start], &source[end..])
}

/// The facts about `source` that the pass which starts proved `!` array and list fields from an
/// empty value needs: the class each such field's written type stands for.
fn default_facts(
    source: &str,
    program: &oxc_ast::ast::Program<'_>,
    entry: Option<&str>,
) -> tsnormalize::DefaultFacts {
    let fields: Vec<u32> = typeudon_frontend_registration::top_level::classes(program)
        .flat_map(|class| &class.body.body)
        .filter_map(|element| match element {
            oxc_ast::ast::ClassElement::PropertyDefinition(field) if field.definite => {
                // An instance copy of a class keeps the offsets of the authored field.
                Some(typeudon_frontend_registration::site::text_offset(
                    oxc_span::GetSpan::span(&field.key).start,
                ))
            }
            _ => None,
        })
        .collect();
    tsnormalize::DefaultFacts {
        entry: entry.map(str::to_owned),
        // Only a program with a `!` field reads the classes, so only then does the checker answer.
        field_classes: if fields.is_empty() {
            Default::default()
        } else {
            check::library_identity::declared_field_classes(source, &fields)
        },
    }
}

/// Lowers `source`, the author's program; the helper sources `options` names are added to it
/// here.
pub fn lower_source(source: &str, options: &CompileOptions<'_>) -> Result<Lowered> {
    lower_source_resumable(source, options, &mut Resume::new())
}

fn ensure_prefix<'a>(
    source: &str,
    options: &CompileOptions<'_>,
    kept: &'a mut Option<Box<Prefix>>,
) -> Result<&'a Prefix> {
    if kept.is_none() {
        *kept = Some(Box::new(rewrite_prefix(source, options)?));
    }
    Ok(kept.as_deref().expect("the prefix was just made"))
}

struct ReleaseProgram;

impl Drop for ReleaseProgram {
    fn drop(&mut self) {
        shared_parse::release();
        check::release_input_program();
    }
}

/// `lower_source` that keeps in `resume` what the stages before the helpers are linked leave, so
/// that the next call for the same `source` and the same options but for the helpers and the
/// options of the lowering starts from there.
pub fn lower_source_resumable(
    source: &str,
    options: &CompileOptions<'_>,
    resume: &mut Resume,
) -> Result<Lowered> {
    let _modules = check::ModuleScope::enter(options.behaviour_classes);
    let _release = ReleaseProgram;
    charge_stage_work(options.budget, source)?;
    let mut class_value = None;
    let lowered = lower_rewritten(source, options, resume, &mut class_value);
    lowered.map_err(|error| {
        // The failure of a program that uses a class as a value is that use, whichever stage
        // was the first to have no form for it.
        if let Some(name) = class_value.or_else(|| {
            error
                .downcast_ref::<typeudon_frontend_registration::ClassValueUse>()
                .map(|class| class.0.clone())
        }) {
            let name = resume
                .prefix
                .as_ref()
                .and_then(|prefix| prefix.namespace_names.as_ref()?.get(&name).cloned())
                .unwrap_or(name);
            return class_values::rejection(&name);
        }
        error
    })
}

/// What the stages before the helper slot is filled leave, which a retry of the same program with
/// other helpers linked or other options asks for again. Why it is kept: those stages read the
/// author's text and the slot, never a helper, so they give the same answer on each attempt and
/// are most of what a retry would redo.
pub struct Resume {
    prefix: Option<Box<Prefix>>,
    staged: Option<(StageKey, Staged)>,
    /// The reads an attempt found outdated, for the next ones to type as declared.
    declared: std::rc::Rc<check::declared_reads::DeclaredReads>,
    regexp_programs: typeudon_frontend_regexp::regexp_program::Programs,
}

impl Resume {
    /// Has the next attempts type `reads`, found outdated in the program of the last one, as
    /// declared. False where they already were.
    pub fn declare_reads(&mut self, reads: &[typeudon_hir::Origin]) -> bool {
        use typeudon_frontend_registration::site::text_offset;
        let Some((_, staged)) = &self.staged else {
            return false;
        };
        // Why without the instance: a copy of a generic body has the offsets of the text.
        let spans = reads
            .iter()
            .map(|read| (text_offset(read.start), text_offset(read.end)));
        let Some(declared) = self.declared.with(&staged.source, spans) else {
            return false;
        };
        self.declared = std::rc::Rc::new(declared);
        true
    }

    pub fn new() -> Self {
        Self {
            prefix: None,
            staged: None,
            declared: Default::default(),
            regexp_programs: Default::default(),
        }
    }
}

impl Default for Resume {
    fn default() -> Self {
        Self::new()
    }
}

struct Prefix {
    /// The rewritten text, with the helper slot where the helpers go.
    text: String,
    slot_name: String,
    matcher: Option<String>,
    /// The helper prefix when the program takes the typed RegExp lowering instead of the
    /// pre-check text stages.
    regexp_prefix: Option<String>,
    /// Whether a stage before the slot is filled changed the text.
    rewritten: bool,
    /// The written name of each flattened namespace member, when the file declared namespaces.
    namespace_names: Option<std::collections::HashMap<String, String>>,
    /// The flattened members of each namespace, by the names they were given.
    namespace_members: Vec<Vec<String>>,
    /// Each flattened member's own name, by the name it was given.
    namespace_member_names: std::collections::HashMap<String, String>,
}

/// `class_value` receives the class that the program uses as a value,
/// by the name it was written by.
fn lower_rewritten(
    source: &str,
    options: &CompileOptions<'_>,
    resume: &mut Resume,
    class_value: &mut Option<String>,
) -> Result<Lowered> {
    let _programs =
        typeudon_frontend_regexp::regexp_program::Scope::enter(&mut resume.regexp_programs);
    let helpers = helper_text(source, options)?;
    let prefix = ensure_prefix(source, options, &mut resume.prefix)?;
    // The syntax phase also has same-width edits that deliberately keep
    // positions. Deferred source claims do not borrow those edits' source
    // identity: require the exact original linked bytes before the helper slot.
    typeudon_hir::ensure_supported!(
        options.deferred_reason_claims.is_empty() || prefix.text.starts_with(source),
        "a deferred rejection reason claim lost its exact source occurrence in a rewrite"
    );
    let declared = std::rc::Rc::clone(&resume.declared);
    check::declared_reads::typing(&declared, || {
        let staged = &mut resume.staged;
        lower_suffix(prefix, staged, &declared, options, &helpers, class_value)
    })
}

/// The prefix, with the checks of the texts as written made beside it. Why the failure of a
/// check replaces whatever the stages after it gave: run one after the other, the first of them
/// to fail ends the prefix.
fn rewrite_prefix(source: &str, options: &CompileOptions<'_>) -> Result<Prefix> {
    let mut checks = WrittenChecks::default();
    let built = rewrite_prefix_checking(source, options, &mut checks);
    match checks.first_failure(options.budget) {
        Some(failure) => Err(failure),
        None => built,
    }
}

/// The checks that hold a text as written to TypeScript's rules while the stages go on, in the
/// order they were asked.
#[derive(Default)]
struct WrittenChecks {
    held: Vec<std::sync::mpsc::Receiver<Result<()>>>,
}

type SideJob = Box<dyn FnOnce() + Send>;

/// The thread the checks run on, which keeps the libraries the checker loads between checks.
/// Why a thread of its own and not the link pool: the checker keeps its programs in thread-local
/// tables, and one thread keeps one set of libraries; the stack is that of the link pool.
fn side_checker() -> Option<&'static std::sync::mpsc::Sender<SideJob>> {
    static SENDER: std::sync::OnceLock<Option<std::sync::mpsc::Sender<SideJob>>> =
        std::sync::OnceLock::new();
    SENDER
        .get_or_init(|| {
            let (sender, jobs) = std::sync::mpsc::channel::<SideJob>();
            std::thread::Builder::new()
                .name("check-written".to_owned())
                .stack_size(256 << 20)
                .spawn(move || {
                    for job in jobs {
                        let _release = ReleaseProgram;
                        job();
                    }
                })
                .ok()
                .map(|_| sender)
        })
        .as_ref()
}

impl WrittenChecks {
    fn hold_answer(&mut self) -> std::sync::mpsc::Sender<Result<()>> {
        let (answer, verdict) = std::sync::mpsc::channel();
        self.held.push(verdict);
        answer
    }

    /// Asks for `source` to be checked as written. Why not at once: the answer decides nothing
    /// the following stages read, and a check is a whole program.
    fn hold(&mut self, source: &str, context: check::WrittenContext) {
        let answer = self.hold_answer();
        let text = source.to_owned();
        let job: SideJob = Box::new(move || {
            let _ = answer.send(diagnostic_as_written(context.diagnose(&text), &text));
        });
        Self::send(job);
    }

    /// `hold` for a check with every declaration typed as written.
    fn hold_as_written(&mut self, source: &str, context: check::WrittenContext) {
        let answer = self.hold_answer();
        let text = source.to_owned();
        Self::send(Box::new(move || {
            let _ = answer.send(diagnostic_as_written(
                context.diagnose_as_written(&text),
                &text,
            ));
        }));
    }

    fn send(job: SideJob) {
        let Some(sender) = side_checker() else {
            // No second thread: the check is made here, and its answer waits like the others.
            job();
            return;
        };
        if let Err(unsent) = sender.send(job) {
            (unsent.0)();
        }
    }

    fn first_failure(
        self,
        budget: &typeudon_hir::budget::CompilationBudget,
    ) -> Option<anyhow::Error> {
        // A cancelled compile does not wait for the held checks: their verdicts decide
        // nothing the next charge would let through, and the side thread finishes the
        // checks it has into dropped channels.
        if let Err(error) = budget.check_cancelled() {
            return Some(error.into());
        }
        for verdict in self.held {
            // Why a panic and not a pass: the sender is dropped unanswered only when the check
            // panicked, which ended the compile of this source before the check was held back.
            let answer = verdict
                .recv()
                .expect("a check of the text as written panicked");
            if let Err(error) = answer {
                return Some(error);
            }
        }
        None
    }
}

fn rewrite_prefix_checking(
    source: &str,
    options: &CompileOptions<'_>,
    checks: &mut WrittenChecks,
) -> Result<Prefix> {
    let regexp_prefix = regexp_lower::lowerable_prefix(source).map(|(prefix, _)| prefix);
    let slot_name = helper_slot_name(source);
    let slotted = format!("{source}\n{}", helper_slot(&slot_name));
    let source = slotted.as_str();
    // Before any rewrite, so the span of the refusal indexes the text the linker wrote.
    charge_stage_work(options.budget, source)?;
    check::validate_syntax(source)?;
    charge_stage_work(options.budget, source)?;
    let (flattened, members) = namespaces::normalize(source)?.unzip();
    let (namespace_names, namespace_members, namespace_member_names) = match members {
        Some(members) => (
            Some(members.written),
            Some(members.namespaces),
            members.member_names,
        ),
        None => Default::default(),
    };
    let source = flattened.as_deref().unwrap_or(source);
    charge_stage_work(options.budget, source)?;
    // The same pending library lowerings apply to every check here, not just the
    // first one: an unrelated annotation can make the next stage hold the text again.
    let context = check::WrittenContext::BeforeLibraryLowering;
    let phase = syntax_phase::apply(source);
    if phase.hides_errors {
        // The phase drops an annotation, and with it what it forbids (a write to a `readonly`
        // member) and the members the literal must have, or replaces a key expression by its
        // name; the text as written is held to TypeScript's rules first.
        checks.hold(source, context);
    }
    let source = phase.text().unwrap_or(source);
    charge_stage_work(options.budget, source)?;
    let class_expressions = class_expressions::normalize(source);
    if class_expressions.is_some() {
        checks.hold(source, context);
    }
    let source = class_expressions.as_deref().unwrap_or(source);
    let decorated = check::normalize_class_decorators(source);
    if decorated.is_some() {
        checks.hold(source, context);
    }
    let source = decorated.as_deref().unwrap_or(source);
    charge_stage_work(options.budget, source)?;
    // A synchronized `string[]` is typed as the array that can hold the CLR `null` it may
    // receive, so storing `null` in it, which the author did not allow, is only an error as written.
    if check::synced_strings::declares(source) {
        checks.hold_as_written(source, context);
    }
    // A class used as a value is refused only when the program then fails to compile: the use
    // may be in code that is never lowered (a function nothing names, a member of a class nothing
    // constructs), which compiled before this check and reads no class when the program runs.
    // `class_evaluation` and the class-value scan run on the checked tree; a class that reaches a
    // later stage as a value has no form there, so the failure is reported as that use.
    // No class hierarchy is written out as text: the checker facts keyed by source offsets stay
    // valid and the class table admits or refuses each hierarchy.
    charge_stage_work(options.budget, source)?;
    class_values::refuse_private_in(source)?;
    charge_stage_work(options.budget, source)?;
    let matcher = regexp_prefix.clone();
    let keyed = phase.hides_errors;
    charge_stage_work(options.budget, source)?;
    // An equal-width replacement can still move the constructs inside it.
    let others_rewritten = decorated.is_some()
        || flattened.is_some()
        || class_expressions.is_some()
        || phase.hides_errors;
    let rewritten = keyed || others_rewritten;
    Ok(Prefix {
        text: source.into(),
        namespace_names,
        namespace_member_names,
        namespace_members: namespace_members.unwrap_or_default(),
        slot_name,
        matcher,
        regexp_prefix,
        rewritten,
    })
}

/// What an attempt can change among what `Staged` is made of: the helpers it links, and the reads
/// typed as declared. Why not the other options: the stages and the check read no other option that an
/// attempt of one compile changes.
#[derive(PartialEq)]
struct StageKey {
    helpers: String,
    declared: std::rc::Rc<check::declared_reads::DeclaredReads>,
}

/// What the stages that read the helpers and the check leave, which an attempt that links the same
/// helpers and widens the same records asks for again. Why it is kept: the check is most of what
/// such an attempt would redo, and the lowering that follows changes the facts it reads.
#[derive(Clone)]
struct Staged {
    /// The text the check read.
    source: String,
    rewritten: bool,
    checked: check::CheckedSource,
    /// The generic declarations the text still contains, one copy per instance: the lowering
    /// makes each on the syntax tree, and `checked` holds the facts registered for it.
    copies: generics::ProgramCopies,
}

/// The stages that read the helpers, and the check, for one set of helpers and one record widening.
fn stage_suffix(
    prefix: &Prefix,
    options: &CompileOptions<'_>,
    helpers: &helper_sources::Text,
) -> Result<Staged> {
    let source = prefix.text.as_str();
    let matcher = prefix.matcher.as_deref();
    let slot_name = prefix.slot_name.as_str();
    // The stages above rewrite the author's program and leave a helper source as it is, so they are
    // not run over it. Why a slot rather than appending the helpers here: a stage appends the
    // functions it writes, and they follow the helpers in the order the driver used to link them.
    let helped = fill_helper_slot(source, slot_name, &helpers.text);
    let source = helped.as_str();
    // The handle interfaces by the linked name of their declaration, which the linker made
    // unique in the linked text (a `&` type id is that of an interface a serialized field holds).
    let handle_names: std::collections::HashSet<&str> = options
        .type_id_prefixes
        .iter()
        .filter(|(_, prefix)| prefix.kind == TypeIdKind::Interface)
        .map(|(name, _)| name.as_str())
        .collect();
    // The generated declarations of this text, as the steps that wrote them recorded them: the
    // linker recorded the behaviour marker and the behaviour methods in the options. The stages
    // below rewrite the text but keep those names.
    let may_hold = tsnormalize::behaviour_owner::may_hold(source);
    let regexp_names = prefix
        .regexp_prefix
        .as_deref()
        .map(regexp_lower::helper_names);
    let mut generated = check::GeneratedNames {
        deferred_reason_claims: Vec::new(),
        bound_factories: Default::default(),
        mixed_iterable_carriers: Default::default(),
        local_evaluation_initializers: Default::default(),
        empty_instance_literals: Default::default(),
        linked_project: options.entry_classes.is_some(),
        original_classes: options.original_classes.to_vec(),
        linked_bindings: options
            .module_renames
            .iter()
            .map(|(name, _)| name.clone())
            .collect(),
        behaviour_handles: options.behaviour_handles.iter().cloned().collect(),
        behaviour_classes: options
            .behaviour_classes
            .iter()
            .map(|class| (class.name.clone(), class.clone()))
            .collect(),
        record_behaviour_bindings: may_hold,
        handle_interfaces: handle_names.iter().map(|name| (*name).to_owned()).collect(),
        regexp_prefix: prefix.regexp_prefix.clone(),
        namespace_members: prefix.namespace_members.clone(),
        written_names: prefix
            .namespace_member_names
            .iter()
            .map(|(generated, name)| (generated.clone(), name.clone()))
            .collect(),
        regexp_matchers: helpers.regexp_matchers().iter().cloned().collect(),
        helper_declarations: helpers.declared_names(),
        whole_program: true,
        entry_behaviour: options
            .entry_name
            .filter(|name| {
                options
                    .entry_classes
                    .is_none_or(|classes| classes.iter().any(|class| class == name))
            })
            .map(str::to_owned),
        regexp_test: regexp_names.as_ref().map(|names| names[0].clone()),
        regexp_test_groups: regexp_names.as_ref().map(|names| names[1].clone()),
        regexp_at_start: regexp_names.as_ref().map(|names| names[2].clone()),
        regexp_match: regexp_names.as_ref().map(|names| names[3].clone()),
        regexp_match_groups: regexp_names.as_ref().map(|names| names[4].clone()),
        regexp_match_at_start: regexp_names.as_ref().map(|names| names[5].clone()),
        regexp_held: regexp_names.as_ref().map(|names| names[20].clone()),
        regexp_match_first: regexp_names.as_ref().map(|names| names[6].clone()),
        regexp_match_first_optional: regexp_names.as_ref().map(|names| names[7].clone()),
        regexp_match_all: regexp_names.as_ref().map(|names| names[16].clone()),
        regexp_match_all_optional: regexp_names.as_ref().map(|names| names[17].clone()),
        regexp_match_all_starts: regexp_names.as_ref().map(|names| names[18].clone()),
        regexp_search: regexp_names.as_ref().map(|names| names[8].clone()),
        regexp_search_groups: regexp_names.as_ref().map(|names| names[9].clone()),
        regexp_replace: regexp_names.as_ref().map(|names| names[10].clone()),
        regexp_replace_groups: regexp_names.as_ref().map(|names| names[11].clone()),
        regexp_split: regexp_names.as_ref().map(|names| names[12].clone()),
        regexp_split_groups: regexp_names.as_ref().map(|names| names[13].clone()),
        regexp_replace_at_start: regexp_names.as_ref().map(|names| names[14].clone()),
        regexp_split_optional: regexp_names.as_ref().map(|names| names[15].clone()),
        regexp_find_all: regexp_names.as_ref().map(|names| names[19].clone()),
        regexp_value_class: helpers.regexp_value_class().map(str::to_owned),
        regexp_value_test: helpers
            .regexp_value_class()
            .map(|_| regexp_lower::VALUE_TEST_METHOD.to_owned()),
        regexp_value_exec: helpers
            .regexp_value_class()
            .map(|_| regexp_lower::VALUE_EXEC_METHOD.to_owned()),
        regexp_value_exec_index: helpers
            .regexp_value_class()
            .map(|_| regexp_lower::VALUE_EXEC_INDEX_METHOD.to_owned()),
        regexp_value_replace_fn: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_replace_fn")),
        regexp_value_replace_all_fn: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_replace_all_fn")),
        regexp_value_last_index_write: helpers
            .regexp_value_class()
            .map(|_| regexp_lower::VALUE_LAST_INDEX_WRITE_METHOD.to_owned()),
        regexp_value_replace: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_replace")),
        regexp_value_replace_all: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_replace_all")),
        regexp_value_split: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_split")),
        regexp_value_match: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_match")),
        regexp_value_match_global: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_match_global")),
        regexp_value_match_all: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_match_all")),
        regexp_value_search: prefix
            .regexp_prefix
            .as_deref()
            .filter(|_| helpers.regexp_value_class().is_some())
            .map(|prefix| format!("{prefix}_value_search")),
        regexp_declarations: helpers.regexp_declarations().iter().cloned().collect(),
    };
    // Before the forwarding of `this`, which reads the forwarding classes as helpers.
    charge_stage_work(options.budget, source)?;
    // A class expression has no general constructor-value storage. Prove
    // lexical slots against the authored symbols before choosing storage.
    let local = class_values::local_environments(source);
    if let Some(local) = &local {
        generated
            .local_evaluation_initializers
            .extend(local.instance_environment_spans.iter().copied());
        generated
            .empty_instance_literals
            .extend(local.empty_instance_literals.iter().copied());
    }
    let mut stage = check_stage(
        local
            .as_ref()
            .map(|local| local.source.as_str())
            .unwrap_or(source),
        prefix.rewritten || local.is_some(),
        options,
        &generated,
        matcher,
    )?;
    if local.is_none()
        && let Some(projected) = stage.checked.project_calls.projected_source.take()
    {
        // A comparison valid on the declared view can be ill-typed on a
        // constrained type parameter. Only the authored program owns TS
        // diagnostics. Its ordinary layout checks still apply in that case.
        generated
            .mixed_iterable_carriers
            .clone_from(&stage.checked.generated.mixed_iterable_carriers);
        return match check_stage(&projected, true, options, &generated, matcher) {
            Err(error) if error.is::<TypeScriptDiagnostics>() => Ok(stage),
            result => result,
        };
    }
    Ok(stage)
}

fn check_stage(
    source: &str,
    rewritten: bool,
    options: &CompileOptions<'_>,
    generated: &check::GeneratedNames,
    matcher: Option<&str>,
) -> Result<Staged> {
    // Separating callers may reveal different carriers at a forwarded
    // parameter. Each pass consumes copy capacity and the stage work budget.
    let mut remaining = typeudon_frontend_registration::site::MAX_INSTANCES;
    let mut generated = std::borrow::Cow::Borrowed(generated);
    let mut text = None;
    loop {
        let attempt = check_once(
            text.as_deref().unwrap_or(source),
            rewritten || text.is_some(),
            options,
            &generated,
            matcher,
        );
        let request = match attempt {
            Err(error) => error.downcast::<check::SeparateCalls>()?,
            Ok(stage) => return Ok(stage),
        };
        remaining = remaining.checked_sub(request.copies).ok_or_else(|| {
            typeudon_hir::Unsupported::reject("too many distinct iterable call layouts".to_owned())
        })?;
        if !request.bound_factories.is_empty() {
            generated
                .to_mut()
                .bound_factories
                .extend(request.bound_factories);
        }
        if !request.mixed_iterable_carriers.is_empty() {
            generated
                .to_mut()
                .mixed_iterable_carriers
                .extend(request.mixed_iterable_carriers);
        }
        text = Some(request.text);
    }
}

fn check_once(
    source: &str,
    rewritten: bool,
    options: &CompileOptions<'_>,
    generated: &check::GeneratedNames,
    matcher: Option<&str>,
) -> Result<Staged> {
    typeudon_hir::ensure_supported!(
        !rewritten || options.deferred_reason_claims.is_empty(),
        "a deferred rejection reason claim lost its exact source occurrence in a rewrite"
    );
    charge_stage_work(options.budget, source)?;
    // The whole check of the final text, with the callback and view facts it synthesizes.
    charge_stage_work(options.budget, source)?;
    let program_copies = if generics::has_template_source(source) {
        Some(generics::program_copies(source).map_err(|error| {
            if rewritten {
                in_reprinted_check(error, source)
            } else {
                error
            }
        })?)
    } else {
        None
    };
    let empty_environment = check::InstanceEnvironment::default();
    let environment = program_copies
        .as_ref()
        .map(|copies| &copies.environment)
        .unwrap_or(&empty_environment);
    let mut registration = std::borrow::Cow::Borrowed(generated);
    if !options.deferred_reason_claims.is_empty() {
        registration.to_mut().deferred_reason_claims = options.deferred_reason_claims.to_vec();
    }
    let mut checked =
        check::check_with_callbacks_environment(source, &[], &registration, environment).map_err(
            |mut error| {
                if let Some(diagnostics) = error.downcast_mut::<TypeScriptDiagnostics>() {
                    if let Some(prefix) = matcher {
                        diagnostics.reword(|message| regexp_value::explain(message, prefix));
                    }
                    diagnostics.reword(regexp_value::explain_match_array_members);
                    diagnostics.reword(regexp_value::explain_regexp_name);
                }
                if rewritten {
                    // A construct the checker's metadata rejects carries a span of the rewritten text too.
                    in_reprinted_check(error, source)
                } else {
                    error
                }
            },
        )?;
    // The outstanding source claims authorize only that exact validation;
    // later stages consume the registered callback/binding obligations below.
    checked.generated.deferred_reason_claims.clear();
    let copies = program_copies.unwrap_or_default();
    checked.project_calls.correlated_calls = copies.environment.correlated_uses.clone();
    register_generic_copies(
        source,
        &copies,
        &[],
        generated,
        options.budget,
        &mut checked,
    )
    .map_err(|error| {
        if rewritten {
            in_reprinted_check(error, source)
        } else {
            error
        }
    })?;
    if !options.deferred_reason_claims.is_empty() {
        let requests: hir::HashMap<_, _> = options
            .deferred_reason_claims
            .iter()
            .map(|claim| ((claim.origin().start, claim.origin().end), claim.ty()))
            .collect();
        typeudon_hir::ensure_supported!(
            requests.len() == options.deferred_reason_claims.len(),
            "ambiguous checked source rejection reason claims"
        );
        let mut found = hir::HashSet::default();
        for site in checked.host_calls.promise_callbacks.keys() {
            let span = (site.start(), site.end());
            if let Some(&ty) = requests.get(&span) {
                found.insert(span);
                checked.deferred_reason_claims.insert(*site, ty);
            }
        }
        typeudon_hir::ensure_supported!(
            found.len() == requests.len(),
            "a deferred rejection reason claim lacks its exact checked callback occurrence"
        );
    }
    if !generated.local_evaluation_initializers.is_empty() {
        // The producer's actual emitted initializer must survive checker
        // registration, including certified declaration instances. Never
        // fall back to an unchecked held layout if that receipt was lost.
        let actual: std::collections::HashSet<_> = checked
            .locals
            .local_evaluation_environments
            .values()
            .map(|span| (span.start, span.end))
            .collect();
        typeudon_hir::ensure_supported!(
            actual.len() == generated.local_evaluation_initializers.len()
                && generated
                    .local_evaluation_initializers
                    .iter()
                    .all(|span| actual.contains(span)),
            "a proved local class evaluation lost its checked environment receipt"
        );
    }
    charge_stage_work(options.budget, source)?;
    let certificates = initialization::prove(source)?;
    initialization::certify(&mut checked, &certificates)?;
    Ok(Staged {
        source: source.to_owned(),
        rewritten,
        checked,
        copies,
    })
}
/// Registers every generic declaration instance with a checker of its own (see
/// `check_instances`) and merges the facts it found into `checked`.
fn register_generic_copies(
    source: &str,
    copies: &generics::ProgramCopies,
    held: &[u32],
    generated: &check::GeneratedNames,
    budget: &typeudon_hir::budget::CompilationBudget,
    checked: &mut check::CheckedSource,
) -> Result<()> {
    if copies.requests.is_empty() {
        return Ok(());
    }
    for _ in &copies.requests {
        charge_stage_work(budget, source)?;
    }
    let seed = checked.object_facts.record_seed.clone().unwrap_or_default();
    let registered = check::check_instances(
        source,
        held,
        generated,
        &copies.requests,
        &seed,
        &copies.source,
        &copies.numbers,
        &copies.environment,
    )?;
    for instance in &registered {
        typeudon_hir::ensure_supported!(
            checked.merge_shapes(instance),
            "a record of a generic declaration's body flows into a type of the text, whose layout the body's records would widen"
        );
        checked.merge_instance(instance);
        checked.merge_arm_layouts(instance)?;
    }
    checked.finish_inherited_signatures()?;
    // After every instance is merged: a call inside the body of one copy is a fact that copy's
    // registration made.
    for copy in &copies.functions {
        let from_text = copy.calls.iter().map(|call| (0, *call));
        for (within, call) in from_text.chain(copy.within.iter().copied()) {
            typeudon_hir::ensure_supported!(
                checked.redirect_call(within, call, copy.declaration, copy.name_start()),
                "a call of a generic function that the checker does not resolve to its declaration"
            );
        }
    }
    Ok(())
}

/// Removes from `calls` what the declarations at `dropped` contributed to the facts that read the
/// whole program. Why: the check reads every helper source, and a helper that shrinks an array
/// (the bigint source pops) would otherwise make every array of the author's program one that may
/// shrink, though the declaration is gone before the lowering.
fn forget_dropped_calls(calls: &mut check::HostCalls, dropped: &[oxc_span::Span]) {
    use typeudon_frontend_registration::site::InstancePosition;
    let ranges: Vec<_> = dropped
        .iter()
        .map(|span| InstancePosition::from_oxc(span.start)..InstancePosition::from_oxc(span.end))
        .collect();
    calls.forget_within(&|position| ranges.iter().any(|range| range.contains(&position)));
}

fn timings_enabled() -> bool {
    static TIMINGS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TIMINGS.get_or_init(|| std::env::var_os("TYPEUDON_TIMINGS").is_some())
}

fn ensure_staged_suffix(
    prefix: &Prefix,
    kept: &mut Option<(StageKey, Staged)>,
    declared: &std::rc::Rc<check::declared_reads::DeclaredReads>,
    options: &CompileOptions<'_>,
    helpers: &helper_sources::Text,
) -> Result<()> {
    let key = StageKey {
        helpers: helpers.text.clone(),
        declared: std::rc::Rc::clone(declared),
    };
    if kept.as_ref().is_none_or(|(known, _)| *known != key) {
        // Before the new one is made, so that two checks are never alive together.
        *kept = None;
        if timings_enabled() {
            use std::io::Write as _;
            let _ = writeln!(std::io::stderr(), "typeudon-timing helper-check");
        }
        let staged = stage_suffix(prefix, options, helpers)?;
        *kept = Some((key, staged));
    }
    // The following lowering reads the owned staged facts and parses a mutable
    // tree of its own. The read-only tree is no longer needed; release it before
    // cloning the facts or allocating that second tree. This also covers a hit,
    // since the helper selection reads the author's text on each attempt.
    shared_parse::release();
    Ok(())
}

/// Removes the helper declarations of the sources this attempt did not link, keeping the text
/// before their first declaration as a candidate for the printed normalized TypeScript.
fn strip_unlinked_helpers(
    program: &mut oxc_ast::ast::Program<'_>,
    source: &str,
    helpers: &helper_sources::Text,
    options: &CompileOptions<'_>,
    checked: &mut check::CheckedSource,
) -> Option<String> {
    let unlinked = helper_sources::unlinked(helpers, options);
    if unlinked.is_empty() {
        return None;
    }
    let mut dropped = Vec::new();
    let mut stripped = String::with_capacity(source.len());
    let mut copied = 0;
    let mut previous_end = 0;
    program.body.retain(|statement| {
        let span = oxc_span::GetSpan::span(statement);
        let drop = helper_sources::declared_by(statement, &unlinked);
        if drop {
            // The trivia before a declaration goes with it: a family's header comment
            // belongs to the family.
            stripped.push_str(&source[copied..previous_end]);
            copied = span.end as usize;
            dropped.push(span);
        }
        // A copy of a generic function has its spans moved out of the text's range.
        previous_end = typeudon_frontend_registration::site::text_offset(span.end) as usize;
        !drop
    });
    // Only whitespace after the last declaration belongs to the sources dropped with it.
    if !source[copied..].trim().is_empty() {
        stripped.push_str(&source[copied..]);
    }
    forget_dropped_calls(&mut checked.host_calls, &dropped);
    forget_dropped_conversions(checked, &dropped);
    Some(stripped)
}

/// Takes the declarations that the check found unreached out of the program, and returns their
/// spans.
fn drop_unreached_declarations(
    program: &mut oxc_ast::ast::Program<'_>,
    checked: &check::CheckedSource,
) -> Vec<oxc_span::Span> {
    use typeudon_frontend_registration::top_level;
    let unreached = |name: Option<&oxc_ast::ast::BindingIdentifier<'_>>| {
        name.is_some_and(|name| {
            checked.erased.unreached_declarations.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_binding(name),
            )
        })
    };
    let mut dropped = Vec::new();
    program.body.retain(|statement| {
        let name = top_level::declared_class(statement)
            .map(|class| class.id.as_ref())
            .or_else(|| {
                top_level::declared_function(statement).map(|function| function.id.as_ref())
            });
        let drop = name.is_some_and(unreached);
        if drop {
            dropped.push(oxc_span::GetSpan::span(statement));
        }
        !drop
    });
    dropped
}

/// Remove numeric operand facts only for declarations dropped from this copy.
fn forget_dropped_conversions(checked: &mut check::CheckedSource, dropped: &[oxc_span::Span]) {
    let dropped: Vec<_> = dropped
        .iter()
        .copied()
        .filter_map(typeudon_frontend_registration::site::InstanceSpan::from_oxc)
        .collect();
    for operands in [
        &mut checked.pending_number_text_operands,
        &mut checked.number_element_keys,
        &mut checked.number_text_operands,
        &mut checked.strict_number_text_operands,
        &mut checked.nullable_number_text_operands,
        &mut checked.mixed_number_text_operands,
        &mut checked.bigint_text_receivers,
    ] {
        operands.retain(|operand| {
            !dropped.iter().any(|span| {
                span.start.instance == operand.start.instance
                    && (span.start.offset..span.end).contains(&operand.start.offset)
                    && operand.end <= span.end
            })
        });
    }
}

/// Asks for the Number printer before the program is lowered, when the lowering would ask at its
/// first number-to-text conversion and be thrown away.
///
/// Why only a conversion in a body that is certain to be lowered counts: asking for one that is
/// never lowered would link a printer that the program does not use. A conversion missed here is
/// still asked for by the lowering.
fn ask_printer_before_lowering(
    program: &oxc_ast::ast::Program<'_>,
    checked: &check::CheckedSource,
    helpers: &helper_sources::Text,
    options: &CompileOptions<'_>,
) -> Result<()> {
    if !options.ask_printer_for_conversions || options.number_printer || !helpers.holds_number() {
        return Ok(());
    }
    let mut operands: Vec<_> = [
        &checked.number_text_operands,
        &checked.strict_number_text_operands,
        &checked.nullable_number_text_operands,
        &checked.mixed_number_text_operands,
    ]
    .into_iter()
    .flatten()
    .map(|operand| operand.start)
    .collect();
    operands.sort_unstable();
    let converts = |span: oxc_span::Span| {
        typeudon_frontend_registration::site::InstanceSpan::from_oxc(span).is_some_and(|body| {
            operands
                .get(operands.partition_point(|&start| start < body.start))
                .is_some_and(|start| {
                    start.instance == body.start.instance && start.offset < body.end
                })
        })
    };
    if lowered_bodies(program, checked, options).any(converts) {
        return Err(typeudon_hir::Unsupported::ask(
            typeudon_hir::DYNAMIC_NUMBER_TEXT,
        ));
    }
    Ok(())
}

/// The spans of the bodies that every lowering of the program lowers: its functions, the static
/// methods of its helper classes, and every method of the entry's behaviour and of the classes
/// that have instances.
fn lowered_bodies<'p>(
    program: &'p oxc_ast::ast::Program<'_>,
    checked: &'p check::CheckedSource,
    options: &'p CompileOptions<'_>,
) -> impl Iterator<Item = oxc_span::Span> + 'p {
    use oxc_ast::ast::{ClassElement, Statement};
    let entry = frontend::entry_name(program, checked, options);
    program.body.iter().flat_map(move |statement| {
        let mut bodies = Vec::new();
        match statement {
            Statement::FunctionDeclaration(function) => bodies.push(function.span),
            Statement::ClassDeclaration(class) => {
                let class: &oxc_ast::ast::Class<'_> = class;
                let behaviour = tsnormalize::host::is_declared_behaviour(class, checked);
                let entry = behaviour
                    && class
                        .id
                        .as_ref()
                        .is_some_and(|id| entry == Some(id.name.as_str()));
                let every =
                    entry || (!behaviour && tsnormalize::host::is_object_helper(class, checked));
                for element in &class.body.body {
                    if let ClassElement::MethodDefinition(method) = element
                        && (every || (!behaviour && method.r#static))
                    {
                        bodies.push(method.span);
                    }
                }
            }
            _ => {}
        }
        bodies
    })
}

/// The linked prefix and shifted generic copies for the initial normalization passes.
struct InitialNormalizationContext<'a> {
    prefix: &'a Prefix,
    copy_origins: &'a generics::CopyOrigins,
}

/// Evaluates class declarations and applies the passes before the held-behaviour AST passes.
fn normalize_initial_ast<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut oxc_ast::ast::Program<'a>,
    scoping: oxc_semantic::Scoping,
    checked: &mut check::CheckedSource,
    context: &InitialNormalizationContext<'a>,
    source_reads: &tsnormalize::ordinary_scalar_reads::SourceReads<'a>,
) -> Result<(oxc_semantic::Scoping, bool, Option<String>, bool)> {
    let (scoping, class_rewritten, class_used) = evaluate_classes(
        allocator,
        source,
        program,
        scoping,
        checked,
        context.prefix.namespace_names.as_ref(),
        context.copy_origins,
    )?;
    // Before anything reads a member name: a `#name` is an ordinary private member from here on.
    let scoping = tsnormalize::private_names::normalize(allocator, program, scoping, checked);
    let scoping = integer_keys::normalize(allocator, program, scoping, checked);
    // Before the callback rewrites of this pass, which read the function written as the argument.
    tsnormalize::wrapped_functions::normalize(allocator, program);
    let present_optional_rewritten =
        tsnormalize::elide_proven_present_optional_members(allocator, program, &scoping);
    let literal_keys_rewritten =
        tsnormalize::literal_keys::normalize(allocator, program, &scoping, checked, |read| {
            source_reads.undefined_read(read)
        })? || present_optional_rewritten;
    let scoping = if literal_keys_rewritten {
        checked
            .argument_literals
            .rebuild_semantic(allocator, program)?
    } else {
        scoping
    };
    Ok((scoping, class_rewritten, class_used, literal_keys_rewritten))
}

/// The reference outputs before the held-behaviour erasure, run on a clone of the checked program.
#[allow(clippy::too_many_arguments)]
fn held_reference_outputs<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut oxc_ast::ast::Program<'a>,
    scoping: &oxc_semantic::Scoping,
    checked: &mut check::CheckedSource,
    options: &CompileOptions<'_>,
    class_rewritten: bool,
    copies: Option<&generics::ProgramCopies>,
    copy_origins: Option<&generics::CopyOrigins>,
) -> Result<Option<(String, String)>> {
    if !(options.reference_outputs
        && (!checked.references.error_presence.is_empty()
            || !checked.project_calls.error_dispatch.is_empty()
            || checked.generated.record_behaviour_bindings
            || checked
                .behaviour_views
                .iter()
                .any(|plan| !plan.sites.is_empty())
            || tsnormalize::needs_printable_held_iterator_owner(program, scoping, checked)))
    {
        return Ok(None);
    }
    let mut held_program = program.clone_in(allocator);
    let mut held_checked = checked.clone();
    normalize_held_program(
        allocator,
        source,
        &mut held_program,
        &mut held_checked,
        options,
        class_rewritten,
        copies,
        copy_origins,
    )
    .map(Some)
}

type HeldAst = (oxc_semantic::Scoping, bool, Option<(String, String)>);

#[allow(clippy::too_many_arguments)]
fn normalize_held_ast<'a>(
    allocator: &'a Allocator,
    source: &str,
    program: &mut oxc_ast::ast::Program<'a>,
    scoping: oxc_semantic::Scoping,
    checked: &mut check::CheckedSource,
    options: &CompileOptions<'_>,
    class_rewritten: bool,
    copies: Option<&generics::ProgramCopies>,
    copy_origins: Option<&generics::CopyOrigins>,
) -> Result<HeldAst> {
    let (scoping, sub_behaviour_rewritten) =
        tsnormalize::sub_behaviour_helpers::normalize(allocator, program, scoping, checked)?;
    let views_rewritten = checked
        .behaviour_views
        .iter()
        .any(|plan| !plan.sites.is_empty());
    let scoping = tsnormalize::behaviour_views::normalize(allocator, program, scoping, checked)?;
    let ast_rewritten = sub_behaviour_rewritten || views_rewritten;
    tsnormalize::host::reject_captured_behaviour_this(program, checked)?;
    let held = held_reference_outputs(
        allocator,
        source,
        program,
        &scoping,
        checked,
        options,
        class_rewritten,
        copies,
        copy_origins,
    )?;
    Ok((scoping, ast_rewritten, held))
}

fn diagnostic_in_lowered_source(
    error: anyhow::Error,
    source: &str,
    rewritten: bool,
    copies: &generics::CopyOrigins,
) -> anyhow::Error {
    let original = typeudon_hir::innermost_span(&error).and_then(|origin| copies.original(origin));
    if rewritten || original.is_some() {
        in_reprinted_with_origin(error, source, original)
    } else {
        error
    }
}

fn lower_suffix(
    prefix: &Prefix,
    kept: &mut Option<(StageKey, Staged)>,
    declared: &std::rc::Rc<check::declared_reads::DeclaredReads>,
    options: &CompileOptions<'_>,
    helpers: &helper_sources::Text,
    class_value: &mut Option<String>,
) -> Result<Lowered> {
    *class_value = None;
    ensure_staged_suffix(prefix, kept, declared, options, helpers)?;
    let Staged {
        source: staged_source,
        mut rewritten,
        mut checked,
        copies,
    } = kept
        .as_ref()
        .map(|(_, staged)| staged.clone())
        .expect("the stages were just run");
    let resolved_sub_programs = checked
        .sub_behaviour_helpers
        .as_ref()
        .map(|plan| plan.programs(options.entry_name, options.sub_programs));
    let options = &CompileOptions {
        sub_programs: resolved_sub_programs
            .as_deref()
            .unwrap_or(options.sub_programs),
        ..*options
    };
    // Why decided here and not by a retry: the operations the program does on bigints are known
    // from the check, and the refusal that asks for the helpers comes from the backend after all
    // of its analyses. Only for a family the check read: one that `helper_demand` left out has no
    // declarations to link, and the backend's refusal asks for it if an operation needs it.
    let promoted;
    let options =
        if checked.has_bigint_operations && !options.bigint_helpers && helpers.holds_bigint() {
            promoted = CompileOptions {
                bigint_helpers: true,
                ..*options
            };
            &promoted
        } else {
            options
        };
    let source = staged_source.as_str();
    // The normalization and lowering of the final text, sized by the text they read. The
    // nodes they produce are charged again as `Expansion` by the driver once lowering ends;
    // this charge bounds the work of producing them, which the node count cannot.
    charge_stage_work(options.budget, source)?;
    let (ir, javascript, normalized_typescript, helper_functions, copy_origins) = {
        let allocator = Allocator::default();
        let parsed = typeudon_frontend_registration::files::parse_input(&allocator, source);
        if !parsed.diagnostics.is_empty() {
            return Err(crate::check::TypeScriptDiagnostics::new(format!(
                "syntax error: {}",
                location::diagnostic_messages(parsed.diagnostics.iter())
            ))
            .into());
        }
        let mut program = parsed.program;
        let ordinary_scalar_reads =
            tsnormalize::ordinary_scalar_reads::SourceReads::capture(&program, &mut checked);
        regexp_lower::inline_replacer_callbacks(&allocator, &mut program, &checked);
        if timings_enabled() {
            count_ast_nodes(&program);
        }
        // Before any pass mutates the tree or drops a helper: the facts still name its nodes.
        checked
            .verify_sites(&program)
            .map_err(typeudon_frontend_registration::site::SiteMiss::into_internal)?;
        // After the verification, which the copies' spans would not pass, and before the semantic
        // analysis, which gives each copy the scopes and bindings of a function of its own.
        // Before the copies, so each copy of a class has the methods, and before anything reads
        // the class members.
        tsnormalize::method_fields::normalize(&allocator, &mut program, &checked);
        rewritten |= tsnormalize::method_fields::slots(&allocator, &mut program, &checked);
        // Before the copies, which refuse a generic class that no reached code instantiates.
        let discarded = drop_unreached_declarations(&mut program, &checked);
        checked.argument_literals =
            generics::instantiate_copies(&allocator, &mut program, &copies)?;
        tsnormalize::host::validate_serialized_scopes(&program, &checked)?;
        tsnormalize::host::record_behaviour_classes(&program, &mut checked);
        let copy_origins = generics::shift_copies(&mut program, &copies);
        let scoping = if copy_origins.is_empty() {
            typeudon_frontend_registration::site::check_semantic(&program)?
        } else {
            checked
                .argument_literals
                .rebuild_semantic(&allocator, &mut program)?
        };
        regexp_properties::validate(&program, &scoping, &checked, source).map_err(|error| {
            diagnostic_in_lowered_source(error, source, rewritten, &copy_origins)
        })?;
        forget_dropped_conversions(&mut checked, &discarded);
        let unlinked_source =
            strip_unlinked_helpers(&mut program, source, helpers, options, &mut checked);
        ask_printer_before_lowering(&program, &checked, helpers, options)?;
        let initial_context = InitialNormalizationContext {
            prefix,
            copy_origins: &copy_origins,
        };
        let (scoping, class_rewritten, class_used, literal_keys_rewritten) = normalize_initial_ast(
            &allocator,
            source,
            &mut program,
            scoping,
            &mut checked,
            &initial_context,
            &ordinary_scalar_reads,
        )
        .map_err(|error| diagnostic_in_lowered_source(error, source, rewritten, &copy_origins))?;
        *class_value = class_used;
        rewritten |= literal_keys_rewritten;
        let (scoping, ast_rewritten, held_outputs) = normalize_held_ast(
            &allocator,
            source,
            &mut program,
            scoping,
            &mut checked,
            options,
            class_rewritten,
            Some(&copies),
            Some(&copy_origins),
        )
        .map_err(|error| diagnostic_in_lowered_source(error, source, rewritten, &copy_origins))?;
        let (held_normalized, held_javascript) = match held_outputs {
            Some((typescript, javascript)) => (Some(typescript), Some(javascript)),
            None => (None, None),
        };
        // Before the stage below, which reads the same member targets of the checker.
        let owner_erased = tsnormalize::behaviour_owner::normalize(
            &allocator,
            &mut program,
            scoping,
            &mut checked,
        )?;
        let erased = tsnormalize::behaviour_self::normalize(
            &allocator,
            &mut program,
            owner_erased.scoping,
            &mut checked,
        )?;
        if erased.rewritten || owner_erased.rewritten || !checked.erased.behaviour_owners.is_empty()
        {
            tsnormalize::behaviour_self::keep_members_in_program(&mut checked);
            rewritten = true;
        }
        let scoping = erased.scoping;
        let defaults = default_facts(source, &program, options.method_name);
        let mut normalized = tsnormalize::normalize(
            &allocator,
            &mut program,
            scoping,
            &mut checked,
            &defaults,
            class_rewritten,
            Some(&copies),
            Some(&copy_origins),
            Some(&ordinary_scalar_reads),
        )?;
        let normalized_typescript = if let Some(held) = held_normalized {
            held
        } else if normalized.bindings.is_empty()
            && !erased.rewritten
            && !literal_keys_rewritten
            && !ast_rewritten
            && checked.erased.unreached_declarations.is_empty()
            && copies.requests.is_empty()
        {
            unlinked_source.unwrap_or_else(|| source.to_owned())
        } else {
            // The lowering below reads the renamed keys, and a print has no spelling for them.
            normalized.scoping = integer_keys::restore(
                &allocator,
                &mut program,
                std::mem::take(&mut normalized.scoping),
            );
            let text = if copies.correlated_uses.is_empty() {
                tsnormalize::output::typescript(&program, &normalized.bindings)?
            } else {
                let mut printed = program.clone_in(&allocator);
                generics::dispatch_correlated_calls(&allocator, &mut printed, &copies);
                tsnormalize::output::typescript(&printed, &normalized.bindings)?
            };
            normalized.scoping = integer_keys::normalize(
                &allocator,
                &mut program,
                std::mem::take(&mut normalized.scoping),
                &checked,
            );
            text
        };
        // After the normalized text is printed, which must stay valid TypeScript.
        tsnormalize::prepare_javascript(&allocator, &mut program, &checked).map_err(|error| {
            diagnostic_in_lowered_source(error, source, rewritten, &copy_origins)
        })?;
        tsnormalize::const_table_keys::normalize(&allocator, &mut program, &checked);
        let declared_options = tsnormalize::host::normalize(&allocator, &mut program, &checked)
            .map_err(|error| {
                diagnostic_in_lowered_source(error, source, rewritten, &copy_origins)
            })?;
        frontend::retain_entry_class(&mut program, &mut checked, &normalized.scoping, options)?;
        frontend::check_behaviour_owners(&program, &checked, options)?;
        let behaviour_options = frontend::retained_behaviour_options(&program, &declared_options);
        let behaviour_sync_mode = behaviour_options.sync_mode;
        let optional_parameters = frontend::optional_parameter_spans(&program);
        normalized.retain_ordinary_scalar_reads(ordinary_scalar_reads, &program);
        // Build the owned IR before TypeScript erasure so modifiers and type
        // arguments cannot disappear before admission checks inspect them.
        let mut helper_functions =
            helper_sources::linked(&program, options, &checked.generated.regexp_declarations);
        let mut ir = frontend::lower(
            &program,
            &checked,
            options,
            &optional_parameters,
            &normalized,
            behaviour_sync_mode,
            &post_lowering::Stage::new(options.budget),
        )
        .map_err(|error| diagnostic_in_lowered_source(error, source, rewritten, &copy_origins))?;
        ir.behaviour_sync_mode = behaviour_sync_mode;
        ir.number_helpers = helper_sources::linked_number(&program, options);
        ir.behaviour_namespace = behaviour_options.namespace;
        frontend::check_synced_fields(&ir.fields, behaviour_sync_mode)?;
        tsnormalize::host::erase_serialized_fields(&mut program);
        hir::catch_mutations::validate(&ir)?;
        helper_sources::linked_object_methods(
            &program,
            &ir,
            checked.generated.regexp_value_class.as_deref(),
            &mut helper_functions,
        );
        // First, so that every later pass and analysis sees one name for one constant.
        typeudon_hir_passes::constant_copies::resolve(&mut ir, false);
        let errors = typeudon_analysis::exception_flow::error_only_catches(&ir, options.budget);
        typeudon_hir_passes::fold_caught_errors::fold(&mut ir, &errors);
        typeudon_hir_passes::inline_module_constants::inline(&mut ir);
        typeudon_hir_passes::hoist_invariants::hoist(&mut ir)?;
        typeudon_hir_passes::expose_getter_places::expose(&mut ir);
        if typeudon_hir_passes::lower_map_loops::applies(&ir) {
            let effects = {
                let index = hir::flow::Index::build(&ir);
                typeudon_analysis::effects::Analysis::new_with_budget(&ir, &index, options.budget)
            };
            typeudon_hir_passes::lower_map_loops::lower(&mut ir, &|body| effects.map_changes(body))
                .map_err(|error| {
                    diagnostic_in_lowered_source(error, source, rewritten, &copy_origins)
                })?;
        }
        let transform_options = TransformOptions::default();
        let transformed = Transformer::new(&allocator, Path::new("input.ts"), &transform_options)
            .build_with_scoping(normalized.scoping, &mut program);
        ensure!(
            transformed.diagnostics.is_empty(),
            "Oxc transform: {:?}",
            transformed.diagnostics
        );
        // Node runs the program in which the helper still holds the behaviour; the erased program
        // reads a member the helper no longer has.
        let javascript = match &held_javascript {
            Some(held) => held.clone(),
            None => print_transformed_javascript(
                &allocator,
                &mut program,
                transformed.scoping,
                &normalized.bindings,
                &copies,
            )?,
        };
        (
            ir,
            javascript,
            normalized_typescript,
            helper_functions,
            copy_origins,
        )
    };
    // Retain the *same* staged text the copy's witness indexes, not a new read of the author's
    // file. Move it out of this lowering attempt; the ordinary no-copy output need not keep it.
    let (reprinted_source, copy_diagnostic_source) = if rewritten {
        (Some(staged_source), None)
    } else if !copy_origins.is_empty() {
        (None, Some(staged_source))
    } else {
        (None, None)
    };
    // The backend has no access to the AST arena or checker metadata.
    drop(checked);
    Ok(Lowered {
        ir,
        javascript,
        normalized_typescript,
        rewritten,
        reprinted_source,
        copy_diagnostic_source,
        copy_origins,
        helper_functions,
    })
}

/// Rejects a source string nested deeper than the compiler can recurse; see `nesting`.
pub fn ensure_source_shallow(source: &str) -> anyhow::Result<()> {
    nesting::ensure_source_shallow(source)
}
