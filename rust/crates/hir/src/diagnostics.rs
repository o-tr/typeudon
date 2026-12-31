//! What one compile attempt reports besides its program: the optimizations it declined (`--why`)
//! and its census rows (`--census`). A compile makes its own and hands `&Diagnostics` to the
//! passes that report, so that compiles running at once, in a batch or in a library caller, each
//! keep their own. Why not one context object for everything a compile needs: these two
//! collectors are all that the passes below the driver have no other way to reach.
use crate::{census::Census, missed::Sink};
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Debug)]
pub struct Diagnostics {
    pub missed: Sink,
    pub census: Census,
    /// Record what the analyses proved, for a test run to check.
    pub claims: bool,
    /// Whether the range analysis dropped a relation at its limit, which a refusal then says.
    dropped_relations: AtomicBool,
}

static DISABLED: Diagnostics = Diagnostics::new(false, false);

impl Diagnostics {
    pub const fn new(why: bool, census: bool) -> Self {
        Self {
            missed: Sink::new(why),
            census: Census::new(census),
            claims: false,
            dropped_relations: AtomicBool::new(false),
        }
    }

    pub fn note_dropped_relations(&self) {
        self.dropped_relations.store(true, Ordering::Relaxed);
    }

    /// `error`, a refusal of this compile, with the limit that may be its cause.
    pub fn explain(&self, error: anyhow::Error) -> anyhow::Error {
        if self.dropped_relations.load(Ordering::Relaxed)
            && error.downcast_ref::<crate::Unsupported>().is_some()
        {
            error.context(
                "one function relates more array positions than the compiler keeps track of; if \
                 this is about an array position or element, smaller functions may compile",
            )
        } else {
            error
        }
    }

    /// Collectors that record nothing, shared by every caller that asks for no report.
    pub fn disabled() -> &'static Self {
        &DISABLED
    }
}
