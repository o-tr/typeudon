//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::*;

/// A call whose result is a match array.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegexpMatchCall {
    pub kind: RegexpMetadataKind,
    pub pattern: ConstantPattern,
}

/// What a variable that holds a match array is given by its declaration or a write.
#[derive(Clone, Debug)]
pub enum RegexpMatchSource {
    Call(RegexpMatchCall),
    /// A global string match returns an array without match metadata.
    Plain,
    /// The value of another such variable, by where that one is declared.
    Copy(InstancePosition),
    /// `null` or `undefined`, which has nothing to read.
    Absent,
    /// The element of a `matchAll` loop.
    Element(ConstantPattern),
}

/// Possible non-null results, including those reached through copies.
#[derive(Clone, Debug, Default)]
pub struct RegexpMatchOrigins {
    pub patterns: Vec<ConstantPattern>,
    pub includes_plain: bool,
}

impl RegexpMatchOrigins {
    /// The patterns that can supply metadata, and whether a write can instead
    /// supply a plain array. No layout is needed for plain arrays alone.
    pub fn records(&self) -> Option<(&[ConstantPattern], bool)> {
        (!self.patterns.is_empty()).then_some((&self.patterns, self.includes_plain))
    }
}

pub struct Variable {
    pub name: InstancePosition,
    pub declared: RegexpMatchSource,
    /// Each write, by where its target starts.
    pub writes: Vec<(InstancePosition, RegexpMatchSource)>,
}

impl Variable {
    pub fn sources(&self) -> impl Iterator<Item = &RegexpMatchSource> {
        std::iter::once(&self.declared).chain(self.writes.iter().map(|(_, source)| source))
    }
}

/// All diagnostics must be the optional-member code at an authenticated
/// file-local match metadata read. Keep the file identity with the position:
/// an equal offset in another file cannot authorize a read. This is not a
/// pattern or layout decision; registration and lowering still require the
/// actual match origin.
pub fn proved_metadata_diagnostics(
    program: &OwnedProgram,
    ctx: &Context,
    diagnostics: impl IntoIterator<Item = (P<tsrs_ast::SourceFile>, i32, u32)>,
) -> bool {
    let mut files: HashMap<P<tsrs_ast::SourceFile>, HashSet<u32>> = HashMap::default();
    for (file, code, offset) in diagnostics {
        if code != 18048 {
            return false;
        }
        files.entry(file).or_default().insert(offset);
    }
    !files.is_empty()
        && files
            .into_iter()
            .all(|(file, offsets)| proved_metadata_optional_offsets(program, ctx, file, &offsets))
}

fn proved_metadata_optional_offsets(
    program: &OwnedProgram,
    ctx: &Context,
    file: P<tsrs_ast::SourceFile>,
    offsets: &HashSet<u32>,
) -> bool {
    if offsets.is_empty() {
        return false;
    }
    let mut nodes = Vec::new();
    collect_nodes(file.as_node(), &mut nodes);
    let mut checker = program.get_type_checker_for_file(ctx, file);
    let mut proved = HashSet::default();
    for node in nodes {
        if node.kind() != Kind::PropertyAccessExpression {
            continue;
        }
        let member = node.as_property_access_expression();
        let name = member.name();
        if name.kind() != Kind::Identifier
            || !(regexp_patterns::is_index_or_input_member(name.text())
                || regexp_patterns::is_groups_member(name.text()))
        {
            continue;
        }
        let Some(pos) = crate::files::file_start(node) else {
            continue;
        };
        if !offsets.contains(&pos) {
            continue;
        }
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let declarations = symbol.declarations();
        if declarations.is_empty()
            || !declarations.iter().all(|declaration| {
                declaration.kind() == Kind::PropertySignature
                    && declaration.parent().is_some_and(|parent| {
                        parent.kind() == Kind::InterfaceDeclaration
                            && parent.name().is_some_and(|name| {
                                regexp_patterns::is_match_array_name(name.text())
                            })
                    })
                    && library_identity::is_default_library_declaration(program, *declaration)
            })
        {
            continue;
        }
        if nullability::may_be_absent(checker.get_type_at_location(member.expression())) {
            continue;
        }
        proved.insert(pos);
    }
    offsets.is_subset(&proved)
}
