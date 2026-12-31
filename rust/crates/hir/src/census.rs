//! Which module put each Number locus in which cell. The counters exist only with the `census`
//! feature, which the root crate's `census` feature enables, so a shipped compiler carries no
//! state for them. The census is a measurement and nothing reads it back: a compile produces the
//! same output with it on or off.
//!
//! A row is `(module, locus, cell)`: the module that decided (`none` when no module took the
//! locus and it keeps the Double of its declared type), the kind of locus it decided for, and the
//! cell kind it chose. A `Census` belongs to one compile attempt (`Diagnostics`), so an attempt
//! that is retried is not counted twice.

/// One tallied row.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Row {
    pub module: &'static str,
    pub locus: &'static str,
    pub cell: &'static str,
    pub count: usize,
}

/// The rows of one compile attempt.
#[derive(Debug)]
pub struct Census {
    #[cfg(feature = "census")]
    enabled: bool,
    #[cfg(feature = "census")]
    rows: std::sync::Mutex<
        std::collections::BTreeMap<(&'static str, &'static str, &'static str), usize>,
    >,
}

impl Census {
    /// A census that counts when `enabled` and the build has the `census` feature.
    pub const fn new(enabled: bool) -> Self {
        #[cfg(not(feature = "census"))]
        let _ = enabled;
        Self {
            #[cfg(feature = "census")]
            enabled,
            #[cfg(feature = "census")]
            rows: std::sync::Mutex::new(std::collections::BTreeMap::new()),
        }
    }

    /// Whether this census counts: callers skip the walk that finds the loci otherwise.
    pub const fn enabled(&self) -> bool {
        cfg!(feature = "census") && self.enabled_flag()
    }

    #[cfg(feature = "census")]
    const fn enabled_flag(&self) -> bool {
        self.enabled
    }

    #[cfg(not(feature = "census"))]
    const fn enabled_flag(&self) -> bool {
        false
    }

    /// Counts `count` loci of kind `locus` that `module` put in a `cell`.
    #[cfg(feature = "census")]
    pub fn record(
        &self,
        module: &'static str,
        locus: &'static str,
        cell: &'static str,
        count: usize,
    ) {
        if self.enabled {
            *self
                .rows
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .entry((module, locus, cell))
                .or_default() += count;
        }
    }

    #[cfg(not(feature = "census"))]
    pub fn record(&self, _: &'static str, _: &'static str, _: &'static str, _: usize) {}

    /// The rows so far, ordered by module, locus and cell.
    #[cfg(feature = "census")]
    pub fn take(&self) -> Vec<Row> {
        std::mem::take(
            &mut *self
                .rows
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner()),
        )
        .into_iter()
        .map(|((module, locus, cell), count)| Row {
            module,
            locus,
            cell,
            count,
        })
        .collect()
    }

    #[cfg(not(feature = "census"))]
    pub fn take(&self) -> Vec<Row> {
        Vec::new()
    }
}

/// Whether this build can count at all.
pub const fn available() -> bool {
    cfg!(feature = "census")
}
