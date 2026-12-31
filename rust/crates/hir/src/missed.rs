//! Reasons an optimization was declined, for `--why`. An analysis that gives up on a fact the
//! author could have had (an Int32 array family, say) records where and why; the CLI prints them.
//! Nothing here feeds back into compilation: the output of a compile is the same whether or not
//! the collector is on, and an analysis checks `enabled` before it builds a message so that a
//! compile without `--why` pays one load.
//!
//! A `Sink` belongs to one compile attempt (`Diagnostics`), so compiles that run at once, with
//! `--why` on in one and off in another, each see only their own records.
use crate::Origin;
use std::fmt::{self, Debug, Write};
use std::sync::Mutex;

/// The records of one compile attempt.
#[derive(Debug)]
pub struct Sink {
    enabled: bool,
    sites: Mutex<Vec<Missed>>,
}

/// An optimization that was not applied, at a span of the linked text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Missed {
    /// The optimization, as the name of the analysis that declined it (`int32-array`).
    pub pass: &'static str,
    pub origin: Origin,
    pub reason: String,
    /// The construct the reason names, when it is not the site itself.
    pub because: Option<Origin>,
    /// Which emitted copy of the source construct the record is about (0 for any), so that an
    /// analysis can retract the record of one copy of an inlined construct and keep the others.
    /// `take` clears it: copies of one construct are reported once.
    pub copy: usize,
}

impl Sink {
    pub const fn new(enabled: bool) -> Self {
        Self {
            enabled,
            sites: Mutex::new(Vec::new()),
        }
    }

    pub const fn enabled(&self) -> bool {
        self.enabled
    }

    /// Records a missed optimization. Callers guard the construction of `reason` with `enabled`.
    pub fn record(
        &self,
        pass: &'static str,
        origin: Origin,
        reason: String,
        because: Option<Origin>,
    ) {
        self.record_copy(pass, origin, reason, because, 0);
    }

    /// `record` for one emitted copy of the construct at `origin`.
    pub fn record_copy(
        &self,
        pass: &'static str,
        origin: Origin,
        reason: String,
        because: Option<Origin>,
        copy: usize,
    ) {
        if !self.enabled {
            return;
        }
        let mut sites = self
            .sites
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        sites.push(Missed {
            pass,
            origin,
            reason,
            because,
            copy,
        });
    }

    /// How many records there are now, to bound `retract` to the records made before this point.
    pub fn mark(&self) -> usize {
        self.sites
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .len()
    }

    /// Forgets the records of `pass` for `copies` (origin and copy) among the first `before` records (see `mark`).
    /// Why bounded: an analysis that declines per round can still apply the optimization in a later
    /// one, and the earlier decline then reports work the output does not have; a decline made in the
    /// same round as the change still holds, as the change may have moved the work only partway.
    pub fn retract(&self, pass: &str, copies: &crate::HashSet<(Origin, usize)>, before: usize) {
        if !self.enabled || copies.is_empty() {
            return;
        }
        let mut sites = self
            .sites
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let mut index = 0;
        sites.retain(|site| {
            index += 1;
            index > before || site.pass != pass || !copies.contains(&(site.origin, site.copy))
        });
    }

    /// Forgets the records of `pass` for every copy of the constructs at `origins`. Why not per copy:
    /// a pass that peels the first iteration of a loop emits a second copy of its body that runs once
    /// and is left alone, and its decline reports work the loop around it no longer has.
    pub fn retract_origins(&self, pass: &str, origins: &crate::HashSet<Origin>) {
        if !self.enabled || origins.is_empty() {
            return;
        }
        self.sites
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .retain(|site| site.pass != pass || !origins.contains(&site.origin));
    }

    /// The records so far, without repeats, ordered by position then pass. Why without repeats: a
    /// compile that retries analyses on the same program reports a decline once per attempt.
    pub fn take(&self) -> Vec<Missed> {
        let mut sites = std::mem::take(
            &mut *self
                .sites
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner()),
        );
        let key = |site: &Missed| {
            (
                site.origin.start,
                site.origin.end,
                site.pass,
                site.reason.clone(),
                site.because.map(|at| (at.start, at.end)),
            )
        };
        sites.sort_by_key(key);
        for site in &mut sites {
            site.copy = 0;
        }
        sites.dedup();
        sites
    }
}

/// The variant name of a `Debug` value (`Call` for `Call { .. }`), without formatting the rest:
/// the writer stops the formatter at the first character after the name.
pub fn variant_name(value: &dyn Debug) -> String {
    struct Name(String);
    impl Write for Name {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            for c in text.chars() {
                if c.is_alphanumeric() || c == '_' {
                    self.0.push(c);
                } else {
                    return Err(fmt::Error);
                }
            }
            Ok(())
        }
    }
    let mut name = Name(String::new());
    let _ = write!(name, "{value:?}");
    name.0
}
