//! The source map of a program: for each `EXTERN`, the place in the author's TypeScript whose
//! evaluation calls it. A Udon runtime error names the address of the
//! instruction that failed, and an `EXTERN` is the instruction that throws.
use std::ffi::OsStr;
use std::path::Path;
use typeudon_frontend::project::{LinkedProject, Locator};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceMap {
    /// The files the sites are in, as the section names them: the path from the file's project
    /// root with `/` between its components and `%`, line breaks and bytes that are not UTF-8
    /// percent-encoded.
    pub sources: Vec<String>,
    pub sites: Vec<Site>,
}

/// An `EXTERN` at `address` and the 1-based line and UTF-16 column, in `sources[source]`, of the
/// construct that calls it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Site {
    pub address: u32,
    pub source: usize,
    pub line: u32,
    pub column: u32,
}

impl SourceMap {
    fn from_locator(locator: &Locator<'_>, sites: &[(u32, typeudon_hir::Origin)]) -> Self {
        let paths: Vec<&Path> = locator.paths().collect();
        // Each file is listed once, in the order its first site names it.
        let mut listed: Vec<Option<usize>> = vec![None; paths.len()];
        let mut sources = Vec::new();
        let sites = sites
            .iter()
            .filter_map(|(address, origin)| {
                let (file, line, column) = locator.position(origin.start)?;
                let source = *listed[file].get_or_insert_with(|| {
                    sources.push(section_name(paths[file]));
                    sources.len() - 1
                });
                Some(Site {
                    address: *address,
                    source,
                    line,
                    column,
                })
            })
            .collect();
        Self { sources, sites }
    }
}

fn missed_with_locator(
    locator: &Locator<'_>,
    missed: Vec<typeudon_hir::missed::Missed>,
) -> Vec<crate::MissedSite> {
    let paths: Vec<&Path> = locator.paths().collect();
    let mut names = vec![None; paths.len()];
    let mut name = |file: usize| {
        names[file]
            .get_or_insert_with(|| section_name(paths[file]))
            .clone()
    };
    missed
        .into_iter()
        .filter_map(|site| {
            let (file, line, column) = locator.position(site.origin.start)?;
            Some(crate::MissedSite {
                source: name(file),
                line,
                column,
                pass: site.pass,
                reason: site.reason,
                because: site
                    .because
                    .and_then(|at| locator.position(at.start))
                    .map(|(file, line, column)| (name(file), line, column)),
            })
        })
        .collect()
}

/// Resolve both optional outputs using the same line index, and no index if neither is needed.
pub(crate) fn resolve_outputs(
    project: &LinkedProject,
    sites: &[(u32, typeudon_hir::Origin)],
    missed: Vec<typeudon_hir::missed::Missed>,
) -> (SourceMap, Vec<crate::MissedSite>) {
    if sites.is_empty() && missed.is_empty() {
        return (SourceMap::default(), Vec::new());
    }
    let Some(locator) = project.locator() else {
        return (SourceMap::default(), Vec::new());
    };
    let map = if sites.is_empty() {
        SourceMap::default()
    } else {
        SourceMap::from_locator(&locator, sites)
    };
    let missed = if missed.is_empty() {
        Vec::new()
    } else {
        missed_with_locator(&locator, missed)
    };
    (map, missed)
}

/// The line that opens the source map section after the UASM of a `.tasm`.
pub const SECTION_FENCE: &str = "--- sourceMap";

impl SourceMap {
    /// The section written after the UASM: the fence, a `source <index> <name>` line for each
    /// file, then an `<address> <source>:<line>:<column>` line for each site. Empty when there is
    /// no site.
    pub(crate) fn append_section(&self, section: &mut String) {
        if self.sites.is_empty() {
            return;
        }
        section.push_str(SECTION_FENCE);
        section.push('\n');
        for (index, name) in self.sources.iter().enumerate() {
            section.push_str(&format!("source {index} {name}\n"));
        }
        for site in &self.sites {
            section.push_str(&format!(
                "{} {}:{}:{}\n",
                site.address, site.source, site.line, site.column
            ));
        }
    }
}

/// The name of `source` in the section. The root is looked up here, while the project is
/// compiled, so that writing the section later reads nothing from the file system.
pub(crate) fn section_name(source: &Path) -> String {
    let relative = typeudon_frontend::project::project_root(source)
        .and_then(|root| source.strip_prefix(root).ok())
        .unwrap_or(source);
    let parts: Vec<String> = relative
        .components()
        .map(|part| escape_component(part.as_os_str()))
        .collect();
    parts.join("/")
}

/// `component` with `%`, `\n`, `\r` and every byte that is not part of a UTF-8 character
/// written as `%XX`.
// Why not refuse such a path: it is a legal file name on Unix, and the map was asked for.
fn escape_component(component: &OsStr) -> String {
    let mut escaped = String::new();
    for chunk in component.as_encoded_bytes().utf8_chunks() {
        for c in chunk.valid().chars() {
            match c {
                '%' => escaped.push_str("%25"),
                '\n' => escaped.push_str("%0A"),
                '\r' => escaped.push_str("%0D"),
                c => escaped.push(c),
            }
        }
        for byte in chunk.invalid() {
            escaped.push_str(&format!("%{byte:02X}"));
        }
    }
    escaped
}
