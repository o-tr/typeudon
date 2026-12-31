//! Index only available exports; the ABI check still owns compatibility and diagnostics.
use crate::behaviour_abi::{CallSite, StaticTarget, candidate_prefixes};
use std::collections::HashMap;
use typeudon_hir::BehaviourExportAbi;

pub(super) struct ExportIndex<'a> {
    exports: &'a [(String, BehaviourExportAbi)],
    by_stem: HashMap<&'a str, usize>,
    by_prefix: HashMap<&'a str, Vec<usize>>,
}

impl<'a> ExportIndex<'a> {
    pub(super) fn new(exports: &'a [(String, BehaviourExportAbi)]) -> Self {
        let mut by_stem = HashMap::with_capacity(exports.len());
        let mut by_prefix: HashMap<&str, Vec<usize>> = HashMap::new();
        // Availability has already excluded duplicate stems (even case variants). These keys
        // locate the declaration evidence; they are not evidence of ABI compatibility.
        for (ordinal, (stem, export)) in exports.iter().enumerate() {
            by_stem.insert(stem.as_str(), ordinal);
            for prefix in candidate_prefixes(export) {
                let candidates = by_prefix.entry(prefix).or_default();
                if candidates.last() != Some(&ordinal) {
                    candidates.push(ordinal);
                }
            }
        }
        Self {
            exports,
            by_stem,
            by_prefix,
        }
    }

    /// One entry per possible export in the original advertised order.
    pub(super) fn candidates(
        &self,
        caller: &str,
        call: &CallSite,
        has_open_origin: bool,
    ) -> impl Iterator<Item = (&'a str, &'a BehaviourExportAbi)> + '_ {
        let mut concrete = call
            .targets
            .as_deref()
            .into_iter()
            .flatten()
            .filter_map(|origin| {
                let stem = match origin {
                    StaticTarget::Owned(owned) => owned.program.as_str(),
                    StaticTarget::OwnProgram => caller,
                    StaticTarget::OwnerProgram { program, .. } => program.as_str(),
                    StaticTarget::WiredField(_) => return None,
                };
                let &ordinal = self.by_stem.get(stem)?;
                let (stem, export) = &self.exports[ordinal];
                origin.matches(caller, stem, export).then_some(ordinal)
            });
        let mut first = concrete.next();
        let mut more = Vec::new();
        // No allocation to collect the common zero/one concrete target.
        if let Some(second) = concrete.next() {
            more.extend(first.take());
            more.push(second);
            more.extend(concrete);
            more.sort_unstable();
        }
        let mut concrete = first.into_iter().chain(more).peekable();
        let open = if has_open_origin {
            self.by_prefix
                .get(call.abi.target_prefix.as_str())
                .map_or(&[][..], Vec::as_slice)
        } else {
            &[]
        };
        let mut open = open.iter().copied().peekable();
        std::iter::from_fn(move || {
            let ordinal = match (concrete.peek(), open.peek()) {
                (Some(left), Some(right)) => *left.min(right),
                (Some(ordinal), None) | (None, Some(ordinal)) => *ordinal,
                (None, None) => return None,
            };
            while concrete.next_if_eq(&ordinal).is_some() {}
            open.next_if_eq(&ordinal);
            let (stem, export) = &self.exports[ordinal];
            Some((stem.as_str(), export))
        })
    }
}
