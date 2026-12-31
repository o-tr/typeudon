//! The text a project is compiled from: its files as written. One file is taken unchanged;
//! several are concatenated with the linker's names written over the identifiers that carry them
//! and with local edits for the projections (`TextForm`). A project that takes more is refused.

use super::text_form::Piece;
use super::*;
use oxc_ast::ast::{Declaration, ExportFromDeclaration, ImportOrExportKind, Statement};

/// Puts the text to compile into `output`. Why after the files were linked: the linker finds the
/// constructors it takes out of a class, and makes its refusals, while it links them.
pub(super) fn restore(
    link: &FileLink<'_>,
    names: &FileNames,
    output: &mut LinkedProject,
) -> Result<()> {
    let tables = link.class_tables;
    // Whether an imported class or a handle interface requires linked text.
    let has_handles =
        !tables.handle_interfaces.is_empty() || !link.statements.lineage_homes.is_empty();
    // In link order.
    let paths: std::vec::Vec<_> = output.origins.iter().map(|o| o.path.clone()).collect();
    let unchanged_file = match paths.as_slice() {
        // A declaration under a taken name is written under the linker's name, so the file
        // is not taken unchanged.
        [only]
            if !has_handles
                && names.values().all(|edits| edits.name_edits.is_empty())
                && !output
                    .renames
                    .iter()
                    .any(|(_, original)| link.graph.taken.contains(original)) =>
        {
            link.graph
                .files
                .get(only)
                .filter(|file| needs_no_module_syntax_removed(&file.source))
                .map(|file| (only, file))
        }
        _ => None,
    };
    if let Some((only, file)) = unchanged_file {
        let mut source = file.source.clone();
        // The keywords the constructor check takes out, blanked so that no position moves.
        if let Some(form) = output.text_forms.get(only) {
            for (span, _) in &form.replaced {
                let range = span.start as usize..span.end as usize;
                let blank = blanked(&source[range.clone()], false);
                source.replace_range(range, &blank);
            }
        }
        output.source = source;
        output.joined = file.written.clone();
        output.verbatim = file.written.is_none();
        output.origins[0].linked_start = 0;
        output.origins[0].linked_end =
            u32::try_from(output.source.len()).expect("the file size is limited");
        output.renames.clear();
    } else {
        let joined = join(link, names, output, &paths)?;
        output.source = joined.source;
        output.origins = paths
            .into_iter()
            .zip(joined.files)
            .map(|(path, linked)| SourceOrigin {
                path,
                linked_start: linked.start,
                linked_end: linked.end,
            })
            .collect();
        output.verbatim = false;
        output.joined = Some(joined.written);
    }
    Ok(())
}

/// Why a `;`: no statement of one file continues into the next. Why the line break first: each
/// file starts a line, so its columns are those of the file.
const SEPARATOR: &str = "\n;\n";

/// Whether the file's module syntax is all that a program of one file takes: imports of the
/// host and an export of a decorated class. The linker removes the rest, a file's import of
/// itself included.
fn needs_no_module_syntax_removed(source: &str) -> bool {
    crate::shared_parse::with(source, |parsed| {
        parsed.is_some_and(|parsed| {
            parsed.program.body.iter().all(|statement| match statement {
                Statement::ImportDeclaration(import) => {
                    import.source.value.as_str().is_some_and(load::host)
                }
                Statement::ExportDeclaration(export) => exports_behaviour(&export.declaration),
                Statement::ExportNamedDeclaration(_)
                | Statement::ExportFromDeclaration(_)
                | Statement::ExportAllDeclaration(_)
                | Statement::ExportDefaultDeclaration(_)
                | Statement::TSExportAssignment(_)
                | Statement::TSNamespaceExportDeclaration(_) => false,
                _ => true,
            })
        })
    })
}

/// Whether the export is of a decorated class.
fn exports_behaviour(declaration: &Declaration<'_>) -> bool {
    matches!(declaration, Declaration::ClassDeclaration(class) if !class.decorators.is_empty())
}

/// The linker's names and checked name expressions in one file.
pub(super) struct FileRenames {
    pub(super) names: HashMap<SourceOffset, String>,
    pub(super) name_edits: std::vec::Vec<(Span, String)>,
}

pub(super) type FileNames = HashMap<PathBuf, FileRenames>;

struct Joined {
    source: String,
    /// Where each file lies in `source`.
    files: std::vec::Vec<std::ops::Range<u32>>,
    written: crate::project::JoinedText,
}

/// The files of a project as one module: their texts in link order, with the module syntax that
/// joins them blanked and every identifier under the linker's name for it, so that one scope
/// binds every name as the modules did. Refused when that takes more than these two edits.
fn join(
    link: &FileLink<'_>,
    names: &FileNames,
    output: &LinkedProject,
    paths: &[PathBuf],
) -> Result<Joined> {
    let mut is_module = false;
    let mut source = String::new();
    let mut files = std::vec::Vec::with_capacity(paths.len());
    let mut written = crate::project::JoinedText::default();
    for path in paths {
        let file = link
            .graph
            .files
            .get(path)
            .context("linked module is missing from the project")?;
        let form = output.text_forms.get(path);
        typeudon_hir::ensure_supported!(
            form.is_some() || link.graph.runtime.contains(path),
            "{}: this module is imported for its types only and has no declaration the compiler \
             can take without running it; import it with `import type`",
            path.display()
        );
        let entry = path == &output.entry;
        let edits = crate::shared_parse::with(&file.source, |parsed| {
            file_edits(
                entry,
                form,
                &parsed.ok_or(UNSPELLED_NAME)?.program,
                &file.source,
                names.get(path).ok_or(UNSPELLED_NAME)?,
                file.written.as_ref(),
                &mut is_module,
            )
        });
        let edits = match edits {
            Ok(edits) => edits,
            Err(reason) => typeudon_hir::bail_unsupported!("{}: {reason}", path.display()),
        };
        if !files.is_empty() {
            source.push_str(SEPARATOR);
            written.text.push_str(SEPARATOR);
        }
        let start = u32::try_from(source.len())?;
        apply(file, edits, &mut source, &mut written).context("an edit is outside its file")?;
        files.push(start..u32::try_from(source.len())?);
    }
    // Without an export the text would be a script, whose declarations collide with the
    // ambient ones that a module's shadow.
    if !is_module {
        // Why not `export {}`: the compiler takes a type export and no other. The name is free:
        // no written name begins with the generated prefix followed by `_`.
        let export = format!(
            "{SEPARATOR}export type {}_module = number;\n",
            link.statements.behaviour_prefix
        );
        source.push_str(&export);
        written.text.push_str(&export);
    }
    // Generic instances are numbered only in a text below this size.
    typeudon_hir::ensure_supported!(
        source.len() < typeudon_frontend_registration::site::MAX_INSTANCE_TEXT,
        "the files of this project are too large together to be compiled as one program; \
         split the behaviours so that each imports less"
    );
    Ok(Joined {
        source,
        files,
        written,
    })
}

/// What one range of a file becomes.
enum Edit {
    /// Gone, leaving a `;` so that the line after does not continue the one before.
    Statement,
    /// Gone.
    Part,
    /// A spelling or checked intrinsic replacement, mapped to the exact authored range.
    Mapped(String),
    /// Another text, which `JoinedText` maps back to the range.
    Text(String),
}

/// Appends `file` with `edits`, which are in order and apart, to the compiled text and to the text
/// positions are counted in.
fn apply(
    file: &load::File,
    edits: std::vec::Vec<(Span, Edit)>,
    source: &mut String,
    written: &mut crate::project::JoinedText,
) -> Option<()> {
    let mut copied = 0;
    let authored = file.written.as_ref();
    let file = file.source.as_str();
    for (span, edit) in edits {
        // Every range that `method_interfaces` changed is an edit or inside one.
        let kept = file.get(copied..span.start as usize)?;
        source.push_str(kept);
        written.text.push_str(kept);
        let new = file.get(span.start as usize..span.end as usize)?;
        let old = match authored {
            Some(authored) => authored.text.get(
                authored.written_offset(span.start) as usize
                    ..authored.written_offset(span.end) as usize,
            )?,
            None => new,
        };
        copied = span.end as usize;
        match edit {
            Edit::Statement | Edit::Part => {
                let statement = matches!(edit, Edit::Statement);
                let blank = blanked(new, statement);
                if new.len() == old.len() {
                    source.push_str(&blank);
                    written.text.push_str(&blank);
                } else {
                    replace(&blank, &blanked(old, statement), source, written)?;
                }
            }
            Edit::Mapped(text) => {
                replace(&text, old, source, written)?;
            }
            Edit::Text(text) => {
                replace(&text, &blanked(old, false), source, written)?;
            }
        }
    }
    source.push_str(&file[copied..]);
    written.text.push_str(&file[copied..]);
    Some(())
}

/// Appends `text` to the compiled text where the one positions are counted in has `old`.
fn replace(
    text: &str,
    old: &str,
    source: &mut String,
    written: &mut crate::project::JoinedText,
) -> Option<()> {
    let linked = u32::try_from(source.len()).ok()?;
    let at = u32::try_from(written.text.len()).ok()?;
    source.push_str(text);
    written.text.push_str(old);
    written.replaced(
        linked..u32::try_from(source.len()).ok()?,
        at..u32::try_from(written.text.len()).ok()?,
    );
    Some(())
}

/// `text` as spaces, with the line breaks kept and as many columns as it had. A `statement`
/// starts with a `;`.
fn blanked(text: &str, statement: bool) -> String {
    let mut blank = String::with_capacity(text.len());
    for (index, c) in text.char_indices() {
        if c.is_whitespace() {
            blank.push(c);
            continue;
        }
        let mut columns = c.len_utf16();
        if statement && index == 0 {
            blank.push(';');
            columns -= 1;
        }
        blank.extend(std::iter::repeat_n(' ', columns));
    }
    blank
}

const UNSPELLED_NAME: &str = "`import()`, an `import(...)` type and an identifier that cannot \
    be renamed where it is written are not supported across files; use a static `import` and \
    plain identifiers";
const HOST_REEXPORT: &str = "`export * from` a host module and a host re-export under a name \
    written as a string are not supported; re-export plain names";
const UNSUPPORTED_EXPORT: &str = "`export default`, `export =`, `export * as`, `import =`, \
    `declare module` and `declare global` are not supported across files; write named exports";
/// The edits of one file in order, or why blanking and renaming cannot say what it needs.
fn file_edits(
    entry: bool,
    form: Option<&TextForm>,
    program: &Program<'_>,
    source: &str,
    names: &FileRenames,
    rewritten: Option<&crate::project::JoinedText>,
    is_module: &mut bool,
) -> std::result::Result<std::vec::Vec<(Span, Edit)>, &'static str> {
    let mut renaming = Renaming {
        source,
        names: &names.names,
        edits: std::vec::Vec::new(),
        unsupported: false,
    };
    oxc_ast_visit::Visit::visit_program(&mut renaming, program);
    if renaming.unsupported {
        return Err(UNSPELLED_NAME);
    }

    // A checked name supersedes the linker's spelling changes inside the expression.
    // The declaration and other references still need their linked spelling.
    overlay_mapped_edits(&mut renaming.edits, &names.name_edits)?;

    // The declarations of the entry's behaviour class, which an interface or a namespace may
    // merge with: all of them keep their export, as the checker requires.
    let behaviours: HashSet<&str> = program
        .body
        .iter()
        .filter_map(|statement| match statement {
            Statement::ExportDeclaration(export) if entry => match &export.declaration {
                Declaration::ClassDeclaration(class) if exports_behaviour(&export.declaration) => {
                    class.id.as_ref().map(|id| id.name.as_str())
                }
                _ => None,
            },
            _ => None,
        })
        .collect();
    let mut edits: std::vec::Vec<(Span, Edit)> = std::vec::Vec::new();
    // Inert, as `link_file` requires, and a directive of the first file alone would say
    // something of the others.
    for directive in &program.directives {
        edits.push((directive.span, Edit::Statement));
    }
    for &span in form.iter().flat_map(|form| &form.gone) {
        edits.push((span, Edit::Statement));
    }
    // The keywords that `method_interfaces` wrote are put like names, over the ones written.
    for (compiled, _) in rewritten
        .iter()
        .flat_map(|written| written.replaced_ranges())
    {
        let keyword = source
            .get(compiled.start as usize..compiled.end as usize)
            .ok_or(UNSPELLED_NAME)?;
        renaming
            .edits
            .push((Span::new(compiled.start, compiled.end), keyword.to_owned()));
    }
    renaming
        .edits
        .sort_by_key(|(span, _)| (span.start, span.end));
    for (span, pieces) in form.iter().flat_map(|form| &form.replaced) {
        if crosses_mapped_edit(&names.name_edits, *span) || pieces.iter().any(|piece| {
            matches!(piece, Piece::Source(range) if crosses_mapped_edit(&names.name_edits, *range))
        }) {
            return Err(UNSPELLED_NAME);
        }
        let text = spelled(pieces, source, &renaming.edits).ok_or(UNSPELLED_NAME)?;
        let edit = if text.is_empty() {
            Edit::Part
        } else {
            Edit::Text(text)
        };
        edits.push((*span, edit));
    }
    // A statement that is already gone or replaced is left to that edit.
    let done: HashSet<_> = edits
        .iter()
        .map(|(span, _)| (span.start, span.end))
        .collect();
    for statement in &program.body {
        let span = statement.span();
        if done.contains(&(span.start, span.end)) {
            continue;
        }
        match statement {
            Statement::ImportDeclaration(import) => {
                if !load::host(import.source.value.as_str().ok_or(UNSPELLED_NAME)?) {
                    edits.push((import.span, Edit::Statement));
                }
            }
            Statement::ExportDeclaration(export) => {
                // The entry keeps the export of its behaviour. A behaviour of another file
                // is no export of the program.
                let merged = match &export.declaration {
                    Declaration::ClassDeclaration(class) => {
                        exports_behaviour(&export.declaration).then_some(class.id.as_ref())
                    }
                    Declaration::TSInterfaceDeclaration(interface) => Some(Some(&interface.id)),
                    _ => None,
                };
                if merged
                    .flatten()
                    .is_some_and(|id| behaviours.contains(id.name.as_str()))
                {
                    *is_module = true;
                    continue;
                }
                let start = export.span.start;
                edits.push((
                    Span::new(start, export.declaration.span().start),
                    Edit::Part,
                ));
            }
            Statement::ExportFromDeclaration(export) => {
                // An empty re-export binds nothing, and an empty host import is refused.
                let binds = !export.specifiers.is_empty()
                    && load::host(export.source.value.as_str().ok_or(UNSPELLED_NAME)?);
                let edit = if binds {
                    Edit::Text(host_import(export, source, &names.names).ok_or(HOST_REEXPORT)?)
                } else {
                    Edit::Statement
                };
                edits.push((export.span, edit));
            }
            Statement::ExportAllDeclaration(export) => {
                if export.exported.is_some() {
                    return Err(UNSUPPORTED_EXPORT);
                }
                if load::host(export.source.value.as_str().ok_or(UNSPELLED_NAME)?) {
                    return Err(HOST_REEXPORT);
                }
                edits.push((export.span, Edit::Statement));
            }
            Statement::ExportNamedDeclaration(export) => {
                edits.push((export.span, Edit::Statement));
            }
            Statement::ExportDefaultDeclaration(_)
            | Statement::TSExportAssignment(_)
            | Statement::TSNamespaceExportDeclaration(_)
            | Statement::TSImportEqualsDeclaration(_)
            | Statement::TSExternalModuleDeclaration(_)
            | Statement::TSGlobalDeclaration(_) => return Err(UNSUPPORTED_EXPORT),
            _ => {}
        }
    }
    edits.sort_by_key(|(span, _)| (span.start, span.end));
    if edits
        .iter()
        .any(|(span, _)| crosses_mapped_edit(&names.name_edits, *span))
    {
        return Err(UNSPELLED_NAME);
    }
    // An identifier of a removed range is gone with it.
    let removed: std::vec::Vec<Span> = edits
        .iter()
        .map(|(span, _)| *span)
        .filter(|span| span.start < span.end)
        .collect();
    renaming.edits.retain(|(span, _)| {
        let at = removed.partition_point(|range| range.end <= span.start);
        removed.get(at).is_none_or(|range| span.start < range.start)
    });
    edits.extend(
        renaming
            .edits
            .into_iter()
            .map(|(span, text)| (span, Edit::Mapped(text))),
    );
    edits.sort_by_key(|(span, _)| (span.start, span.end));
    let apart = edits
        .windows(2)
        .all(|pair| pair[0].0.end <= pair[1].0.start);
    apart.then_some(edits).ok_or(UNSPELLED_NAME)
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// Replace spelling edits inside a wider checked source-site edit. Both boundaries must agree.
fn overlay_mapped_edits(
    edits: &mut std::vec::Vec<(Span, String)>,
    mapped: &[(Span, String)],
) -> std::result::Result<(), &'static str> {
    if mapped.is_empty() {
        return Ok(());
    }
    let mut crossed = false;
    edits.retain(|(span, _)| {
        let at = mapped.partition_point(|(range, _)| range.end <= span.start);
        let Some((range, _)) = mapped.get(at).filter(|(range, _)| range.start < span.end) else {
            return true;
        };
        crossed |= !contains(*range, *span);
        false
    });
    if crossed {
        return Err(UNSPELLED_NAME);
    }
    edits.extend(mapped.iter().cloned());
    Ok(())
}

/// The wider edits are ordered and disjoint. Only their first and last overlapping ranges can
/// cross a boundary of a containing edit or copied piece.
fn crosses_mapped_edit(mapped: &[(Span, String)], span: Span) -> bool {
    let first = mapped.partition_point(|(range, _)| range.end <= span.start);
    let end = mapped.partition_point(|(range, _)| range.start < span.end);
    first < end && (!contains(span, mapped[first].0) || !contains(span, mapped[end - 1].0))
}

/// The import that binds what a re-export from a host module passes on, under the linker's
/// names: the host's names are bound by the re-export alone.
fn host_import(
    export: &ExportFromDeclaration<'_>,
    source: &str,
    names: &HashMap<SourceOffset, String>,
) -> Option<String> {
    let written = |span: Span| source.get(span.start as usize..span.end as usize);
    let kind = |kind: ImportOrExportKind| match kind {
        ImportOrExportKind::Value => "",
        ImportOrExportKind::Type => "type ",
    };
    let mut specifiers = std::vec::Vec::with_capacity(export.specifiers.len());
    for specifier in &export.specifiers {
        specifiers.push(format!(
            "{}{} as {}",
            kind(specifier.export_kind),
            written(specifier.local.span())?,
            names.get(&SourceOffset(specifier.exported.span().start))?,
        ));
    }
    Some(format!(
        "import {}{{ {} }} from {};",
        kind(export.export_kind),
        specifiers.join(", "),
        written(export.source.span)?,
    ))
}

/// The text of `pieces`, with the ranges of `source` under `renames`, which are in order.
fn spelled(pieces: &[Piece], source: &str, renames: &[(Span, String)]) -> Option<String> {
    let mut text = String::new();
    for piece in pieces {
        match piece {
            Piece::Text(piece) => text.push_str(piece),
            Piece::Source(range) => {
                let mut copied = range.start;
                let first = renames.partition_point(|(span, _)| span.start < range.start);
                for (span, name) in renames[first..]
                    .iter()
                    .take_while(|(span, _)| span.end <= range.end)
                {
                    text.push_str(source.get(copied as usize..span.start as usize)?);
                    text.push_str(name);
                    copied = span.end;
                }
                text.push_str(source.get(copied as usize..range.end as usize)?);
            }
        }
    }
    Some(text)
}

/// The identifiers the linker names anew: the ones the linker's rewrite visits.
struct Renaming<'n> {
    source: &'n str,
    names: &'n HashMap<SourceOffset, String>,
    edits: std::vec::Vec<(Span, String)>,
    /// Module syntax that is not a top-level statement, or a name that is not where its binding
    /// starts.
    unsupported: bool,
}

impl Renaming<'_> {
    fn renamed(&self, start: u32, written: &str) -> Option<&String> {
        self.names
            .get(&SourceOffset(start))
            .filter(|name| name.as_str() != written)
    }

    fn rename(&mut self, span: Span, written: &str) {
        if let Some(name) = self.renamed(span.start, written).cloned() {
            self.replace_name(span, written, name);
        }
    }

    /// Puts `text` over the identifier that reads `written` at the start of `span`.
    fn replace_name(&mut self, span: Span, written: &str, text: String) {
        // Why not `span.end`: the span of a binding covers its annotation in places.
        match name_length(&self.source[span.start as usize..], written) {
            Some(length) => self
                .edits
                .push((Span::new(span.start, span.start + length as u32), text)),
            None => self.unsupported = true,
        }
    }
}

/// How many bytes of `source` spell the identifier `name` at its start, with any of its
/// characters written as `\uXXXX` or `\u{...}`.
fn name_length(source: &str, name: &str) -> Option<usize> {
    let mut rest = source;
    for expected in name.chars() {
        let written = match rest.strip_prefix("\\u") {
            Some(escape) => {
                let (digits, after) = match escape.strip_prefix('{') {
                    Some(braced) => braced.split_once('}')?,
                    None => (escape.get(..4)?, escape.get(4..)?),
                };
                rest = after;
                char::from_u32(u32::from_str_radix(digits, 16).ok()?)?
            }
            None => {
                let written = rest.chars().next()?;
                rest = &rest[written.len_utf8()..];
                written
            }
        };
        if written != expected {
            return None;
        }
    }
    Some(source.len() - rest.len())
}

impl<'a> oxc_ast_visit::Visit<'a> for Renaming<'_> {
    fn visit_identifier_reference(&mut self, node: &IdentifierReference<'a>) {
        self.rename(node.span, node.name.as_str());
    }

    fn visit_binding_identifier(&mut self, node: &BindingIdentifier<'a>) {
        self.rename(node.span, node.name.as_str());
    }

    fn visit_object_property(&mut self, node: &ObjectProperty<'a>) {
        // `{ name }` says the property too, which keeps its name.
        if node.shorthand
            && let Expression::Identifier(value) = &node.value
            && let Some(name) = self.renamed(value.span.start, value.name.as_str())
        {
            let text = format!("{}: {name}", value.name);
            self.replace_name(value.span, value.name.as_str(), text);
            return;
        }
        oxc_ast_visit::walk::walk_object_property(self, node);
    }

    fn visit_import_specifier(&mut self, node: &ImportSpecifier<'a>) {
        // `{ name }` says what is imported too, which keeps its name.
        if node.imported.span() == node.local.span
            && let Some(name) = self.renamed(node.local.span.start, node.local.name.as_str())
        {
            let text = format!("{} as {name}", node.local.name);
            self.replace_name(node.local.span, node.local.name.as_str(), text);
            return;
        }
        oxc_ast_visit::walk::walk_import_specifier(self, node);
    }

    fn visit_assignment_target_property_identifier(
        &mut self,
        node: &oxc_ast::ast::AssignmentTargetPropertyIdentifier<'a>,
    ) {
        self.unsupported |= self
            .renamed(node.binding.span.start, node.binding.name.as_str())
            .is_some();
        oxc_ast_visit::walk::walk_assignment_target_property_identifier(self, node);
    }

    fn visit_import_expression(&mut self, _: &ImportExpression<'a>) {
        self.unsupported = true;
    }

    fn visit_ts_import_type(&mut self, _: &TSImportType<'a>) {
        self.unsupported = true;
    }
}
