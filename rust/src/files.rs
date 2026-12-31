//! File handling shared by the single-file CLI and the batch driver.
use std::{
    fs, io,
    io::{Read, Write},
    path::{Component, Path, PathBuf},
};

/// Reads a regular UTF-8 control file, following ordinary file symlinks.
/// Reject special file types before opening and recheck the opened descriptor.
/// On Unix, a path that becomes a FIFO during the open cannot block the caller.
pub fn read_regular_text(path: &Path) -> io::Result<String> {
    require_regular_input(fs::metadata(path)?)?;
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK);
    }
    let mut file = options.open(path)?;
    require_regular_input(file.metadata()?)?;
    let mut text = String::new();
    file.read_to_string(&mut text)?;
    Ok(text)
}

fn require_regular_input(metadata: fs::Metadata) -> io::Result<()> {
    if !metadata.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a regular file",
        ));
    }
    Ok(())
}

/// A path with symbolic links and `.` / `..` resolved, for comparing two spellings of one file.
/// A file that does not exist yet (an output) is resolved through its longest existing ancestor,
/// and the components below that are normalized by name.
fn identity(path: &Path) -> PathBuf {
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    for ancestor in absolute.ancestors() {
        let Ok(real) = ancestor.canonicalize() else {
            continue;
        };
        let mut resolved = real;
        let below = absolute.strip_prefix(ancestor).unwrap_or(Path::new(""));
        for component in below.components() {
            match component {
                Component::Normal(name) => resolved.push(name),
                Component::ParentDir => {
                    resolved.pop();
                }
                _ => {}
            }
        }
        return resolved;
    }
    absolute
}

/// Whether two spellings name the same file, so `./a.ts` and a link to `a.ts` are not mistaken
/// for different files.
pub fn same_file(left: &Path, right: &Path) -> bool {
    identity(left) == identity(right)
}

/// A batch's unpublished outputs live in a private, exclusively created directory on the
/// destination filesystem. Its files retain the destination's mode, but the directory also
/// prevents exposing any staged contents before publication (including if a destination changes).
pub(crate) struct StagingDirectory(PathBuf);

impl StagingDirectory {
    pub(crate) fn new(parent: &Path) -> io::Result<Self> {
        for _ in 0..16 {
            let path = temporary_name(parent);
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => {
                    let directory = Self(path);
                    // A restrictive umask must not make our own staging directory unsearchable.
                    // The files inside still honor the original output-mode/umask contract.
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        fs::set_permissions(&directory.0, fs::Permissions::from_mode(0o700))?;
                    }
                    return Ok(directory);
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(name_exhausted())
    }

    pub(crate) fn stage_with<T>(
        &self,
        path: &Path,
        write: impl FnOnce(&mut dyn Write) -> io::Result<T>,
    ) -> io::Result<(StagedWrite, T)> {
        StagedWrite::new(path, &self.0, write)
    }
}

impl Drop for StagingDirectory {
    fn drop(&mut self) {
        // Each StagedWrite owns its file. Never recursively delete a directory that could have
        // acquired unrelated entries.
        let _ = fs::remove_dir(&self.0);
    }
}

fn temporary_name(parent: &Path) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let sequence = NEXT.fetch_add(1, Ordering::Relaxed);
    // Short and independent of the target's name, including for concurrent writers.
    parent.join(format!(
        ".typeudon-{}-{unique:x}-{sequence:x}.tmp",
        std::process::id()
    ))
}

fn name_exhausted() -> io::Error {
    io::Error::new(
        io::ErrorKind::AlreadyExists,
        "could not create a unique temporary file",
    )
}

/// A complete, synced file that has not yet replaced the destination. Dropping it on a
/// duplicate, write failure or unwind discards only our temporary file.
pub(crate) struct StagedWrite {
    temporary: Option<PathBuf>,
    destination: PathBuf,
}

impl StagedWrite {
    fn new<T>(
        path: &Path,
        parent: &Path,
        write: impl FnOnce(&mut dyn Write) -> io::Result<T>,
    ) -> io::Result<(Self, T)> {
        if path.file_name().is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "path has no file name",
            ));
        }
        for _ in 0..16 {
            let temporary = temporary_name(parent);
            let mut options = fs::OpenOptions::new();
            options.write(true).create_new(true);
            // A private existing output is never readable through the temporary file while
            // its contents are being written.
            #[cfg(unix)]
            if let Ok(existing) = fs::metadata(path) {
                use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
                options.mode(existing.permissions().mode());
            }
            let file = match options.open(&temporary) {
                Ok(file) => file,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            };
            let staged = Self {
                temporary: Some(temporary),
                destination: path.to_path_buf(),
            };
            // Bind the handle after the cleanup guard: Windows needs it closed first,
            // including when the writer returns an error or unwinds.
            let mut file = file;
            let result = write(&mut file)?;
            file.sync_all()?;
            return Ok((staged, result));
        }
        Err(name_exhausted())
    }

    pub(crate) fn reader(&self) -> io::Result<fs::File> {
        fs::File::open(self.temporary.as_ref().expect("unpublished file"))
    }

    pub(crate) fn commit(mut self) -> io::Result<()> {
        let temporary = self.temporary.as_ref().expect("unpublished file");
        // Read the mode at publication time as well: replacing an existing file must preserve
        // its permissions even when they changed during compilation.
        if let Ok(existing) = fs::metadata(&self.destination) {
            fs::set_permissions(temporary, existing.permissions())?;
        }
        fs::rename(temporary, &self.destination)?;
        self.temporary = None;
        Ok(())
    }
}

impl Drop for StagedWrite {
    fn drop(&mut self) {
        if let Some(path) = &self.temporary {
            let removed = fs::remove_file(path);
            // On Windows a failed replacement can leave our own temporary file read-only.
            #[cfg(windows)]
            if removed.is_err()
                && let Ok(metadata) = fs::metadata(path)
            {
                let mut permissions = metadata.permissions();
                permissions.set_readonly(false);
                let _ = fs::set_permissions(path, permissions);
                let _ = fs::remove_file(path);
            }
            #[cfg(not(windows))]
            let _ = removed;
        }
    }
}

/// Writes through an exclusive temporary file in the same directory and renames it into
/// place, so a crash leaves either the old file or the new one and never a truncated one.
pub fn write_atomic(path: &Path, contents: impl AsRef<[u8]>) -> io::Result<()> {
    write_atomic_parts(path, [contents])
}

pub(crate) fn write_atomic_parts(
    path: &Path,
    parts: impl IntoIterator<Item = impl AsRef<[u8]>>,
) -> io::Result<()> {
    let parent = path.parent().unwrap_or_else(|| Path::new(""));
    let (staged, ()) = StagedWrite::new(path, parent, |file| {
        for part in parts {
            file.write_all(part.as_ref())?;
        }
        Ok(())
    })?;
    staged.commit()
}
