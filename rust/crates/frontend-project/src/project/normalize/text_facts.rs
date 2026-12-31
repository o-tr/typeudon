//! What the linker reads of one file's text alone, computed for every file at once on the pool.
//!
//! Why apart from the walks that use them: those walks ask the checker about nodes, which one
//! thread does, but each parse below stands alone, and a batch's behaviours link mostly the same
//! files, so the answers are kept for the next behaviour while the batch shares its work.
use super::erased_classes;
use anyhow::Result;
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_span::SourceType;
use std::sync::Arc;

/// What the parse of a module says about its classes: the constructors that do nothing or build
/// (read of a module that runs), and the classes it keeps (read of one that is only types).
pub(super) struct TextFacts {
    pub kept_classes: Vec<String>,
    /// The classes that carry a decorator (`load::declared_roots`).
    pub roots: Vec<String>,
}

fn facts_of(source: &str) -> TextFacts {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::ts()).parse();
    let mut facts = TextFacts {
        kept_classes: Vec::new(),
        roots: super::load::roots_of(&parsed.program),
    };
    facts.kept_classes = erased_classes::kept_class_names(&parsed.program);
    facts
}

/// What `start` computes.
pub(super) struct Computed {
    /// `initialization::prove` of each text, in the order of the files. A refusal is the caller's
    /// own error, so it is not kept.
    pub certificates: Vec<Result<Arc<crate::initialization::Certificates>>>,
    pub facts: Vec<Arc<TextFacts>>,
}

fn compute(sources: &[String]) -> Computed {
    let certificates = super::load::par_map(sources, |source| {
        super::load::remembered_result(2, source, || crate::initialization::prove(source))
    });
    let facts = super::load::par_map(sources, |source| {
        super::load::remembered(1, source, || facts_of(source))
    });
    Computed {
        certificates,
        facts,
    }
}

/// The texts' facts, being computed on the pool while the caller type checks them.
pub(super) enum Ahead {
    Pending(std::sync::mpsc::Receiver<std::thread::Result<Computed>>),
    Later(Vec<String>),
}

pub(super) fn start(sources: Vec<String>) -> Ahead {
    let Some(pool) = super::load::pool() else {
        return Ahead::Later(sources);
    };
    let (sender, receiver) = std::sync::mpsc::channel();
    pool.spawn(move || {
        // The receiver is gone when the check refused the project.
        // A panic would abort the process from a spawned task, where the compile thread's own
        // guard turns it into the failure of one file, so it is carried back to `wait`.
        let _ = sender.send(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || compute(&sources),
        )));
    });
    Ahead::Pending(receiver)
}

impl Ahead {
    pub(super) fn wait(self) -> Result<Computed> {
        match self {
            Ahead::Pending(receiver) => match receiver.recv() {
                Ok(Ok(computed)) => Ok(computed),
                Ok(Err(panic)) => std::panic::resume_unwind(panic),
                Err(_) => Err(anyhow::anyhow!("the per-file facts were not computed")),
            },
            Ahead::Later(sources) => Ok(compute(&sources)),
        }
    }
}
