//! Refuses module state that two behaviours share in the source and could tell apart: every
//! program evaluates the modules it links for itself, so a write made by one is not seen by
//! another. Which variables a program uses and can change is `analysis::module_state`; only a
//! batch sees every program, so only a batch can refuse.
use crate::source_map;
use std::{collections::BTreeMap, path::PathBuf};
use typeudon_analysis::effects::CacheValue;
use typeudon_analysis::module_state::Change;
use typeudon_backend::Warning;
use typeudon_hir::budget::CompilationBudget;

/// A module variable one program uses, before it has a file and line.
pub(crate) struct Used {
    offset: u32,
    name: String,
    change: Option<Change>,
    varies: bool,
    lazy_value: Option<CacheValue>,
    initialized_by: Vec<u32>,
}

type SourceAnchor = ((PathBuf, u32, u32), (PathBuf, u32, u32));

/// The same in the author's files. `file`, `line` and `name` identify the declaration across
/// programs, which give it different offsets and may rename it.
#[derive(Clone, Debug)]
pub(crate) struct Site {
    file: PathBuf,
    line: u32,
    name: String,
    change: Option<Change>,
    varies: bool,
    lazy_value: Option<CacheValue<SourceAnchor>>,
    /// The module code that also initializes it, by file and line, in the order it runs.
    initialized_by: Vec<(PathBuf, u32)>,
}

pub(crate) fn collect(program: &typeudon_hir::Program, budget: &CompilationBudget) -> Vec<Used> {
    let uses =
        typeudon_analysis::module_state::uses(program, &program.module_origins.statements, budget);
    let declared: std::collections::HashMap<_, _> =
        program.module_origins.declared.iter().copied().collect();
    let names: std::collections::HashMap<_, _> = program
        .modules
        .iter()
        .map(|module| (module.binding.id, &module.binding.name))
        .collect();
    uses.into_iter()
        .filter_map(|used| {
            let binding = used.binding;
            Some(Used {
                offset: *declared.get(&binding)?,
                name: names.get(&binding)?.to_string(),
                change: used.change,
                varies: used.varies,
                lazy_value: used.lazy_value,
                initialized_by: used.initialized_by,
            })
        })
        .collect()
}

pub(crate) fn locate(
    linked: &typeudon_frontend::project::LinkedProject,
    used: Vec<Used>,
) -> Vec<Site> {
    let locator = linked.locator();
    let lines = typeudon_frontend::LineIndex::new(&linked.source);
    let paths: Vec<_> = locator.iter().flat_map(|locator| locator.paths()).collect();
    let precise_position = |offset: u32| match &locator {
        Some(locator) => {
            let (file, line, column) = locator.position(offset)?;
            Some((paths[file].to_path_buf(), line, column))
        }
        None => {
            let (line, column) = lines.position(&linked.source, offset as usize)?;
            Some((linked.entry.clone(), line, column))
        }
    };
    let position = |offset| precise_position(offset).map(|(file, line, _)| (file, line));
    let mut anchor = |origin: typeudon_hir::Origin| {
        if origin.end <= origin.start {
            return None;
        }
        let start = precise_position(origin.start)?;
        let end = precise_position(origin.end)?;
        (start.0 == end.0).then_some((start, end))
    };
    used.into_iter()
        .filter_map(|used| {
            let (file, line) = position(used.offset)?;
            let name = linked
                .renames
                .iter()
                .find(|(linker, _)| *linker == used.name)
                .map_or(used.name, |(_, written)| written.clone());
            let expected = used.lazy_value.is_some();
            let lazy_value = used
                .lazy_value
                .and_then(|value| value.map_origins(&mut anchor));
            let change = used
                .change
                .or_else(|| (expected && lazy_value.is_none()).then_some(Change::Assigned));
            Some(Site {
                file,
                line,
                name,
                change,
                varies: used.varies,
                lazy_value,
                initialized_by: used
                    .initialized_by
                    .into_iter()
                    .filter_map(position)
                    .collect(),
            })
        })
        .collect()
}

impl Site {
    /// Why one copy of it need not equal another, when one program can tell.
    fn differs(&self) -> Option<&'static str> {
        match self.change {
            Some(Change::Assigned) => Some("is assigned after it is initialized"),
            Some(Change::Written) => {
                Some("holds an object that is written after it is initialized")
            }
            Some(Change::Unfollowed) => {
                Some("holds an object whose writes and identity comparisons cannot be followed")
            }
            None => self.varies.then_some(
                "is initialized with a value that can differ from one evaluation to the next",
            ),
        }
    }
}

impl Site {
    fn place(&self) -> String {
        format!("{}:{}", source_map::section_name(&self.file), self.line)
    }

    /// What a program says of its own instances, which no batch can see.
    pub(crate) fn warning(&self) -> Option<Warning> {
        Some(Warning {
            code: "module-state/per-instance".to_owned(),
            message: format!(
                "{}: {} {}; every instance of a behaviour has its own copy",
                self.place(),
                self.name,
                self.differs()?
            ),
        })
    }
}

/// The programs, by position, that share a variable one of them can change, each with why.
pub(crate) fn check(programs: &[(&str, &[Site])]) -> Vec<(usize, String)> {
    // Each declaration, with its uses by the programs.
    type Declaration<'a> = (&'a PathBuf, u32, &'a str);
    let mut shared: BTreeMap<Declaration, BTreeMap<usize, &Site>> = BTreeMap::new();
    for (position, (_, sites)) in programs.iter().enumerate() {
        for site in *sites {
            shared
                .entry((&site.file, site.line, &site.name))
                .or_default()
                .insert(position, site);
        }
    }
    let mut refused: BTreeMap<usize, String> = BTreeMap::new();
    for users in shared.values().filter(|users| users.len() > 1) {
        let mut sites = users.values();
        let Some(first) = sites.next() else {
            continue;
        };
        let why = users.values().find_map(|site| site.differs()).or_else(|| {
            users.values().any(|site| site.lazy_value != first.lazy_value)
                .then_some("has no identical proved lazy provider value in every program")
        }).or_else(|| {
            sites
                .any(|site| site.initialized_by != first.initialized_by)
                .then_some("is initialized by module code that not every one of them imports, or imports in the same order")
        });
        let Some(why) = why else {
            continue;
        };
        let names: Vec<&str> = users.keys().map(|&at| programs[at].0).collect();
        let message = format!(
            "{}: {} is shared by {} and {why}; each behaviour has its own copy, so keep the state in one behaviour and reach it through a reference to that behaviour",
            first.place(),
            first.name,
            names.join(", "),
        );
        for &user in users.keys() {
            refused.entry(user).or_insert_with(|| message.clone());
        }
    }
    refused.into_iter().collect()
}

pub(crate) fn refusal(path: &std::path::Path, message: String) -> anyhow::Error {
    typeudon_hir::Unsupported::reject(message).context(crate::Attribution {
        stage: crate::Stage::Frontend,
        code: Some(crate::Code::Unsupported),
        label: Some(path.to_path_buf()),
        path: None,
        location: None,
        helper: false,
    })
}
