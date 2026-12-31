//! The reads that the checker types as declared, whatever a test or an assignment narrowed them
//! to: those whose place may have changed since, as `analysis::stale_narrowings` found in an
//! earlier attempt at the same program. What follows from such a read (a parameter it is given to,
//! a template, a copy, a generic call) is then typed by the checker from what the place may hold.
use super::*;
use crate::files::GlobalPosition as _;
use tsrs_compiler::Program;

/// The reads, each by its offsets in the text it was found in and by what it spells. Why the
/// spelling and not the whole text: an instance of a generic declaration is checked from that text
/// with statements blanked or appended, and has to see the same types. Where another text has the
/// same spelling at those offsets, its read is typed as declared too, which is true of it as well.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct DeclaredReads {
    reads: std::collections::BTreeMap<(u32, u32, String), Extent>,
}

/// How much of a read is typed as declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extent {
    /// The place read, on the receiver as it is narrowed there.
    Place,
    /// Its receivers too: a test of `a.b.kind` narrows `a.b`, and `a.b.kind` is then declared
    /// narrower. Why not at once: a member that only the arm left has is lost with it.
    Receivers,
}

impl DeclaredReads {
    /// These and the reads at `spans` of `text`, or `None` where it adds none. A read found
    /// outdated again is typed as declared with its receivers. Why none is ever dropped: the types
    /// decide the text that the stages make, and two texts that forget each other's reads would
    /// alternate for good.
    #[must_use]
    pub fn with(&self, text: &str, spans: impl IntoIterator<Item = (u32, u32)>) -> Option<Self> {
        let mut reads = self.reads.clone();
        for (start, end) in spans {
            let Some(spelled) = text.get(start as usize..end as usize) else {
                continue;
            };
            let read = (start, end, spelled.to_owned());
            let extent = match self.reads.get(&read) {
                None => Extent::Place,
                Some(Extent::Place | Extent::Receivers) => Extent::Receivers,
            };
            reads.insert(read, extent);
        }
        (reads != self.reads).then_some(Self { reads })
    }

    /// How the read at `span` of `text` is typed as declared, if it is.
    fn extent(&self, text: &str, (start, end): (u32, u32)) -> Option<Extent> {
        let spelled = text.get(start as usize..end as usize)?;
        // Why a range and not a key: a key owns its text.
        self.reads
            .range((start, end, String::new())..(start, end + 1, String::new()))
            .find(|((_, _, known), _)| known == spelled)
            .map(|(_, &extent)| extent)
    }
}

thread_local! {
    // Why not a parameter: every stage of a compile asks for the program of a text by the text
    // alone, and each has to see the same types.
    static ACTIVE: std::cell::RefCell<Rc<DeclaredReads>> = std::cell::RefCell::default();
}

/// Runs `work` with every checker typing `reads` as declared.
pub fn typing<R>(reads: &Rc<DeclaredReads>, work: impl FnOnce() -> R) -> R {
    struct Restore(Rc<DeclaredReads>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.set(std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(ACTIVE.replace(Rc::clone(reads)));
    work()
}

pub(super) fn active() -> Rc<DeclaredReads> {
    ACTIVE.with_borrow(Rc::clone)
}

pub(super) fn active_is(reads: &Rc<DeclaredReads>) -> bool {
    ACTIVE.with_borrow(|active| active == reads)
}

/// Makes `checker` type the active reads as declared. Every checker of the
/// program needs it, as each narrows for itself.
pub(crate) fn declare(checker: &mut Checker, program: &Program) {
    let reads = active();
    if reads.reads.is_empty() {
        return;
    }
    let Some(file) = program.get_source_file(&input_path()) else {
        return;
    };
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let mut expanded = HashSet::default();
    for node in nodes {
        let span = super::views::offset(node, file.text())
            .ok()
            .zip(node.global_end());
        let Some(extent) = span.and_then(|span| reads.extent(file.text(), span)) else {
            continue;
        };
        checker.declared_references.insert(node);
        if extent == Extent::Receivers {
            let mut sources = vec![node];
            while let Some(place) = sources.pop() {
                // A place can already have its own read receipt without its
                // sources having been visited. Keep traversal separate.
                if !expanded.insert(place) {
                    continue;
                }
                if let Some(receiver) = receiver(place) {
                    checker.declared_references.insert(receiver);
                    sources.push(receiver);
                } else if let Some(operands) = super::value_flow::answered_operands(place) {
                    for (operand, _) in operands {
                        checker.declared_references.insert(operand);
                        sources.push(operand);
                    }
                }
            }
        }
    }
}

/// Judges `source` with the active reads typed as declared by the checks that the authored text
/// passed with its narrowed types (`refuse_unchecked_index_access`): whether an element that may
/// miss is used as present, and whether a type assertion claims more than its operand's type says.
pub fn refuse_unproved_uses(source: &str, extra_libs: &[&str]) -> Result<()> {
    if active().reads.is_empty() {
        return Ok(());
    }
    let declared = faults(source, extra_libs);
    if declared.is_empty() {
        return Ok(());
    }
    // Why compared with the narrowed types: the stages and the helper sources use element reads
    // that they prove by other means, and those are faults here whatever the reads are typed as.
    let narrowed = typing(&Rc::default(), || faults(source, extra_libs));
    // Why the message too: a type that takes in `undefined` can fail where it failed before.
    match declared.into_iter().find(|fault| !narrowed.contains(fault)) {
        None => Ok(()),
        Some((start, message)) => Err(typeudon_hir::Unsupported::reject_at(
            typeudon_hir::Origin { start, end: start },
            message,
        )),
    }
}

/// What the program of `source` with `noUncheckedIndexedAccess` is refused for, and where.
fn faults(source: &str, extra_libs: &[&str]) -> Vec<(u32, String)> {
    let program = judged_program(source, extra_libs);
    let verdict = verdict(&program);
    let mut faults: Vec<_> = verdict
        .offsets
        .iter()
        .copied()
        .zip(verdict.messages.iter().cloned())
        .collect();
    // Why before another program is built: the checker is asked about a program that gave
    // diagnostics only while no other program has been checked since.
    if let Some(file) = program.get_source_file(&input_path()) {
        let mut checker = program.get_type_checker_for_file(&program.context, file);
        let refusals = crate::unsafe_assertions::refusals(
            &program,
            &mut checker,
            file.as_node(),
            source,
            HOST_FILE,
            !verdict.messages.is_empty(),
        );
        faults.extend(refusals.iter().map(|refusal| {
            let start = typeudon_hir::innermost_span(refusal).map_or(0, |at| at.start);
            (start, format!("{refusal:#}"))
        }));
    }
    faults
}

thread_local! {
    // Why kept until the stage's program is released: freeing one while that is alive leaves its
    // checker reading freed memory.
    static JUDGED: std::cell::RefCell<Vec<Rc<InputProgram>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Frees the programs that `refuse_unproved_uses` built.
pub(super) fn release() {
    // `try_with`: this also runs from a guard's drop while the thread exits.
    drop(JUDGED.try_with(|kept| kept.take()));
}

/// The program of `source` with `noUncheckedIndexedAccess`.
fn judged_program(source: &str, extra_libs: &[&str]) -> Rc<InputProgram> {
    let program = Rc::new(typed_program(build_program(
        &[(&input_path(), source, 0)],
        extra_libs,
        may_use_object_values(source),
        Tristate::True,
    )));
    JUDGED.with_borrow_mut(|kept| kept.push(Rc::clone(&program)));
    program
}

/// What the member or element `place` is read of.
fn receiver(place: P<Node>) -> Option<P<Node>> {
    tsrs_ast::is_access_expression(place)
        .then(|| place.expression())
        .flatten()
        .map(tsrs_ast::skip_parentheses)
}
