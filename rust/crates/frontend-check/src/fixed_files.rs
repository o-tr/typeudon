//! The declaration files whose text is part of the compiler (the bundled libraries and the host
//! declarations), parsed and bound once per process and shared by every program that names them.
//!
//! Why sharing is sound: a bound tree is read-only for a checker, which keeps what it finds out
//! about a node or a symbol in its own links and copies a symbol before it merges into it. tsrs shares files between
//! programs in the same way (`tsrs_project::parsecache`). What a file fills on first use (line
//! map, name table) is guarded and allocated where the file lives (`arena::enter_owner`).
//!
//! Why the files are never given back: there are about twenty of them, whatever is compiled.
use std::collections::HashMap;
use std::sync::{Arc, LazyLock, Mutex, PoisonError};

use tsrs_ast::{SourceFile, SourceFileParseOptions};
use tsrs_compiler::CompilerHost;
use tsrs_contentmapper::{Error, Mapper, Project, SourceFiles};
use tsrs_core::P;
use tsrs_core::tspath::Path;
use tsrs_tsoptions::ParsedCommandLine;
use tsrs_vfs::FS;

/// A file of the program whose text does not depend on what is compiled.
#[derive(Clone, Copy)]
pub struct FixedFile {
    pub name: &'static str,
    pub text: &'static str,
}

/// The parse options hold the name; the address and length of the text tell two files of one name
/// apart.
type Key = (SourceFileParseOptions, usize, usize);

static PARSED: LazyLock<Mutex<HashMap<Key, P<SourceFile>>>> = LazyLock::new(Mutex::default);

fn parsed(options: SourceFileParseOptions, text: &'static str) -> P<SourceFile> {
    let mut files = PARSED.lock().unwrap_or_else(PoisonError::into_inner);
    *files
        .entry((options, text.as_ptr().addr(), text.len()))
        .or_insert_with_key(|(options, ..)| {
            // Without the routing, what the file fills on first use would go to the region of the
            // program that asks first.
            tsrs_core::arena::route_by_owner();
            // Why on a thread of its own: this one may be inside the regions of a compile and of a
            // checker, which are freed before the file is, and the parser allocates in both. A new
            // thread allocates in its arena, which is never freed.
            std::thread::scope(|scope| {
                scope
                    .spawn(|| {
                        let kind = tsrs_core::ensure_script_kind_from_file_name(&options.file_name);
                        let options = options.clone();
                        let file = tsrs_parser::parse_source_file_embedded(options, text, kind);
                        tsrs_binder::bind_source_file(file);
                        file
                    })
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
        })
}

struct SharingHost {
    inner: Arc<dyn CompilerHost>,
    fixed: Option<FixedFile>,
}

/// `inner`, except that the bundled libraries and `fixed` are the process's shared ones.
pub fn sharing_host(
    inner: Arc<dyn CompilerHost>,
    fixed: Option<FixedFile>,
) -> Arc<dyn CompilerHost> {
    Arc::new(SharingHost { inner, fixed })
}

impl CompilerHost for SharingHost {
    fn get_source_file(&self, options: SourceFileParseOptions) -> Option<P<SourceFile>> {
        let text = self
            .fixed
            .filter(|fixed| fixed.name == options.file_name)
            .map(|fixed| fixed.text)
            .or_else(|| tsrs_vfs::bundled::embedded_file(&options.file_name));
        match text {
            Some(text) => Some(parsed(options, text)),
            None => self.inner.get_source_file(options),
        }
    }
    fn fs(&self) -> &dyn FS {
        self.inner.fs()
    }
    fn default_library_path(&self) -> &str {
        self.inner.default_library_path()
    }
    fn get_current_directory(&self) -> &str {
        self.inner.get_current_directory()
    }
    fn trace(
        &self,
        message: &'static tsrs_diagnostics::Message,
        arguments: &[&dyn std::fmt::Display],
    ) {
        self.inner.trace(message, arguments);
    }
    fn get_content_mapped_source_files(
        &self,
        options: SourceFileParseOptions,
        mapper: &Mapper,
    ) -> Result<SourceFiles, Error> {
        self.inner.get_content_mapped_source_files(options, mapper)
    }
    fn content_mapper_project(&self) -> Option<Arc<dyn Project>> {
        self.inner.content_mapper_project()
    }
    fn get_resolved_project_reference(
        &self,
        file_name: &str,
        path: Path,
    ) -> Option<P<ParsedCommandLine>> {
        self.inner.get_resolved_project_reference(file_name, path)
    }
}
