//! Decides only whether a refused emission gets another range-search effort.
//! The caller still owns emission, the refusal and the retained solve state.
use typeudon_hir::effort::Effort;

pub(super) struct Retry {
    effort: Effort,
}

impl Retry {
    pub(super) fn new(initial: Option<Effort>) -> Self {
        Self {
            effort: initial.unwrap_or_default(),
        }
    }

    pub(super) fn effort(&self) -> Effort {
        self.effort
    }

    /// Whether to emit again. This does not consume or replace the diagnostic.
    /// Why straight to the full search: a refusal does not name the loop whose relation would
    /// clear it, and an attempt that searches only some more loops repeats the whole emission.
    /// `narrowed` is whether a solve of the refused emission kept a loop from searching its
    /// relations: where none did, the full search repeats that emission and its refusal.
    pub(super) fn after_refusal(&mut self, narrowed: bool) -> bool {
        let follows = may_follow(&self.effort, narrowed);
        if follows {
            self.effort = Effort::Full;
        }
        follows
    }
}

/// Whether a refusal of an emission at `effort` gets another one.
pub(super) fn may_follow(effort: &Effort, narrowed: bool) -> bool {
    narrowed && *effort != Effort::Full
}

/// What the emissions of one attempt report back.
pub(super) struct Attempt {
    pub(super) trace: Option<Trace>,
    /// Whether a solve kept a loop from searching its relations, the input of `after_refusal`.
    pub(super) narrowed: bool,
}

/// Opt-in observations of the refusal/replacement path.
/// These observations never supply a proof or feed the retry policy.
#[derive(Clone, Copy)]
pub(super) struct Trace {
    emission: u64,
    round: usize,
    replacement: bool,
}

impl Trace {
    pub(super) fn start() -> Option<Self> {
        use std::sync::{OnceLock, atomic::AtomicU64, atomic::Ordering::Relaxed};
        static ENABLED: OnceLock<bool> = OnceLock::new();
        static NEXT: AtomicU64 = AtomicU64::new(1);
        ENABLED
            .get_or_init(|| std::env::var_os("TYPEUDON_RANGE_RETRY_TRACE").is_some())
            .then(|| Self {
                emission: NEXT.fetch_add(1, Relaxed),
                round: 1,
                replacement: false,
            })
    }

    pub(super) fn printer_replacement(self) -> Self {
        Self {
            replacement: true,
            ..self
        }
    }

    pub(super) fn note_pass<T>(self, general_printer: bool, result: &anyhow::Result<T>) {
        let _ = self.write_pass(&mut std::io::stderr().lock(), general_printer, result);
    }

    fn write_pass<T>(
        self,
        out: &mut impl std::io::Write,
        general_printer: bool,
        result: &anyhow::Result<T>,
    ) -> std::io::Result<()> {
        use typeudon_hir as hir;
        let (kind, helpers) = match result {
            Ok(_) => ("emitted", hir::HelperSet::default()),
            Err(error) if error.root_cause().is::<super::ImplicitPrinter>() => {
                ("replace_printer", hir::HelperSet::default())
            }
            Err(error) => {
                let kind = if error.downcast_ref::<hir::budget::BudgetError>().is_some() {
                    "budget_error"
                } else if error.downcast_ref::<hir::Unsupported>().is_some() {
                    "unsupported"
                } else {
                    "other_error"
                };
                (kind, hir::requested_helpers(error))
            }
        };
        let (emission, round, replacement) = (self.emission, self.round, self.replacement);
        writeln!(
            out,
            "typeudon-range-retry pass emission={emission} round={round} replacement={replacement} \
             general_printer={general_printer} result={kind} \
             helpers={}/{}/{}",
            helpers.links_number_source(),
            helpers.bigint,
            helpers.strings,
        )
    }

    pub(super) fn note_retry(&mut self, again: bool) {
        let _ = self.write_retry(&mut std::io::stderr().lock(), again);
        if again {
            self.round += 1;
        }
    }

    fn write_retry(self, out: &mut impl std::io::Write, again: bool) -> std::io::Result<()> {
        let decision = if again { "full" } else { "stop" };
        writeln!(
            out,
            "typeudon-range-retry decision emission={} round={} next={decision}",
            self.emission, self.round,
        )
    }
}
