//! The warnings for errors that can leave a program with nothing catching them: one per place
//! that raises, across a whole batch.
use crate::source_map;
use std::collections::{BTreeMap, BTreeSet};
use typeudon_analysis::uncaught::Uncaught;
use typeudon_backend::Warning;

/// Where an error is raised in the project's files and the entry points it leaves.
#[derive(Clone, Debug)]
pub(crate) struct Site {
    rejection: bool,
    place: String,
    /// Which file `place` names: programs of different roots can share a relative name.
    file: std::path::PathBuf,
    entries: BTreeSet<String>,
}

impl Site {
    pub(crate) fn warning(&self) -> Warning {
        let named: Vec<&str> = self.entries.iter().take(3).map(String::as_str).collect();
        let others = self.entries.len() - named.len();
        let mut entries = named.join(", ");
        if others > 0 {
            entries = format!("{entries} and {others} more");
        }
        let (code, message) = if self.rejection {
            (
                "rejection",
                format!("a rejection raised here may be left unhandled in {entries}"),
            )
        } else {
            (
                "throw",
                format!("an error thrown here may leave {entries} uncaught"),
            )
        };
        Warning {
            code: format!("uncaught/{code}"),
            message: format!("{}: {message}", self.place),
        }
    }
}

/// A place with no position in the project's files raises the compiler's own error and is left out.
pub(crate) fn locate(
    linked: &typeudon_frontend::project::LinkedProject,
    found: Vec<Uncaught>,
) -> Vec<Site> {
    let Some(locator) = linked.locator() else {
        return Vec::new();
    };
    let paths: Vec<_> = locator.paths().collect();
    found
        .into_iter()
        .filter_map(|found| {
            let (file, line, column) = locator.position(found.origin.start)?;
            Some(Site {
                rejection: found.rejection,
                place: format!("{}:{line}:{column}", source_map::section_name(paths[file])),
                file: paths[file].to_path_buf(),
                entries: found.entries.into_iter().collect(),
            })
        })
        .collect()
}

/// Replaces the warnings each program of a batch got on its own with one per place, on the first
/// program that reaches it: programs that share a file would repeat it.
pub(crate) fn merge<'a>(programs: impl Iterator<Item = (&'a [Site], &'a mut Vec<Warning>)>) {
    let mut merged: BTreeMap<(std::path::PathBuf, String, bool), (Site, usize)> = BTreeMap::new();
    let mut lists = Vec::new();
    for (index, (sites, warnings)) in programs.enumerate() {
        let own: Vec<Warning> = sites.iter().map(Site::warning).collect();
        warnings.retain(|warning| {
            !own.iter()
                .any(|own| own.code == warning.code && own.message == warning.message)
        });
        lists.push(warnings);
        for site in sites {
            merged
                .entry((site.file.clone(), site.place.clone(), site.rejection))
                .and_modify(|(known, _)| known.entries.extend(site.entries.iter().cloned()))
                .or_insert_with(|| (site.clone(), index));
        }
    }
    for (site, index) in merged.into_values() {
        lists[index].push(site.warning());
    }
}
