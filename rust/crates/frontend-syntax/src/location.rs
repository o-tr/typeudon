use serde::Serialize;
use std::path::PathBuf;

/// Where a failure is in a file the author wrote, computed from the text the offset indexes.
/// `line` and `column` are 1-based and `column` counts UTF-16 code units, as TypeScript does.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Location {
    #[serde(rename = "sourcePath", serialize_with = "serialize_path_lossy")]
    pub source_path: PathBuf,
    pub start: u32,
    pub length: u32,
    pub line: u32,
    pub column: u32,
}

/// A path as text. A path that is not valid UTF-8 would otherwise make serializing a manifest
/// fail after every output was already written, so the caller would receive no manifest at all.
pub fn serialize_path_lossy<S: serde::Serializer>(
    path: &std::path::Path,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(&path.to_string_lossy())
}

impl Location {
    pub fn new(source_path: PathBuf, source: &str, (start, length): (u32, u32)) -> Option<Self> {
        let before = source.get(..start as usize)?;
        // TypeScript's line terminators; CRLF is one break, counted at its LF.
        let mut line = 1u32;
        let mut line_start = 0;
        let mut characters = before.char_indices().peekable();
        while let Some((index, character)) = characters.next() {
            let ends_line = match character {
                '\n' | '\u{2028}' | '\u{2029}' => true,
                '\r' => characters.peek().is_none_or(|&(_, next)| next != '\n'),
                _ => false,
            };
            if ends_line {
                line += 1;
                line_start = index + character.len_utf8();
            }
        }
        Some(Self {
            source_path,
            start,
            length,
            line,
            column: u32::try_from(before[line_start..].encode_utf16().count()).ok()? + 1,
        })
    }
}

/// Error context naming the project file a failure is in, with its position in the text the
/// author wrote when one is known. Its message is the path alone.
#[derive(Debug)]
pub struct FileSite {
    pub path: PathBuf,
    pub location: Option<Location>,
}

impl FileSite {
    /// The site of `error` in the file at `path`, whose text as written is `source`, for a check
    /// that read that text.
    pub fn in_written(path: &std::path::Path, source: &str, error: &anyhow::Error) -> Self {
        Self {
            path: path.to_path_buf(),
            location: typeudon_hir::innermost_span(error).and_then(|origin| {
                Location::new(
                    path.to_path_buf(),
                    source,
                    (origin.start, origin.end - origin.start),
                )
            }),
        }
    }
}

impl std::fmt::Display for FileSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.path.display())
    }
}

/// The offset and length of the site an Oxc diagnostic names, when that is certain: the label
/// marked primary, or the only label. Oxc orders several unmarked labels differently from one
/// diagnostic to the next (a redeclaration lists the first declaration before the second, a
/// tuple-element error the reverse), so an unmarked set gets no location instead of a guess.
/// Each label is `(primary, offset, length)`.
pub fn offending_span(labels: impl Iterator<Item = (bool, u32, u32)>) -> Option<(u32, u32)> {
    let labels: Vec<_> = labels.collect();
    match labels.as_slice() {
        [(_, offset, length)] => Some((*offset, *length)),
        _ => labels
            .iter()
            .find(|(primary, ..)| *primary)
            .map(|&(_, offset, length)| (offset, length)),
    }
}

/// The messages of Oxc diagnostics, one per line, as the author should read them.
///
/// Formatting the diagnostics with `{:?}` was tried first and rejected: it prints the parser's own
/// structure (`Diagnostics([OxcDiagnostic { inner: ... Span { start, end } ... }])`), which names
/// no line and reads as an internal failure. The position is carried separately by the error's
/// span, so the text is only what the parser said went wrong.
pub fn diagnostic_messages<D: std::fmt::Display>(
    diagnostics: impl IntoIterator<Item = D>,
) -> String {
    diagnostics
        .into_iter()
        .map(|diagnostic| diagnostic.to_string())
        .collect::<Vec<_>>()
        .join("\n")
}

/// The start of each line of a text, to give the line and column of many offsets in it without
/// scanning the text from its start for each, as `Location::new` does for one.
pub struct LineIndex {
    starts: Vec<usize>,
    /// Each non-ASCII scalar's end byte and cumulative excess of bytes over UTF-16 units.
    /// Both the byte end and its corresponding UTF-16 end (byte end minus excess) are strictly
    /// increasing, so the same index works in both directions without a per-line reverse table.
    excess: Vec<(usize, usize)>,
}

impl LineIndex {
    pub fn new(text: &str) -> Self {
        let mut starts = vec![0];
        let mut excess: Vec<(usize, usize)> = Vec::new();
        let mut characters = text.char_indices().peekable();
        while let Some((index, character)) = characters.next() {
            if !character.is_ascii() {
                let total = excess.last().map_or(0, |&(_, total)| total);
                excess.push((
                    index + character.len_utf8(),
                    total + character.len_utf8() - character.len_utf16(),
                ));
            }
            let ends_line = match character {
                '\n' | '\u{2028}' | '\u{2029}' => true,
                '\r' => characters.peek().is_none_or(|&(_, next)| next != '\n'),
                _ => false,
            };
            if ends_line {
                starts.push(index + character.len_utf8());
            }
        }
        Self { starts, excess }
    }

    /// The 1-based line and UTF-16 column of `offset` in `text`, the text the index was built from,
    /// as `Location::new` counts them.
    pub fn position(&self, text: &str, offset: usize) -> Option<(u32, u32)> {
        let line = self.starts.partition_point(|&start| start <= offset) - 1;
        let start = self.starts[line];
        text.get(start..offset)?;
        let column = offset - start - (self.excess_before(offset) - self.excess_before(start));
        Some((
            u32::try_from(line + 1).ok()?,
            u32::try_from(column + 1).ok()?,
        ))
    }

    fn excess_before(&self, offset: usize) -> usize {
        self.total_excess(self.excess.partition_point(|&(end, _)| end <= offset))
    }

    fn total_excess(&self, completed: usize) -> usize {
        match completed {
            0 => 0,
            used => self.excess[used - 1].1,
        }
    }
}
