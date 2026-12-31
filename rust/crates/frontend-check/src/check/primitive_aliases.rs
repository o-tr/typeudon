//! The references to a type alias of a primitive (`type Count = number`), with the keyword each
//! stands for. Registration records them on `CheckedSource`.
//!
//! Why the checker answers and not the spelling: the alias and the keyword are one type. Readers
//! that match a keyword, or that copy an annotation into another scope, ask this map instead of
//! requiring a pre-check reprint.
use super::*;
use crate::files::GlobalPosition as _;

/// The exact primitive denoted by a checker type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive {
    Number,
    String,
    Boolean,
    BigInt,
}

impl Primitive {
    pub fn of_type(ty: P<tsrs_checker::Type>) -> Option<Self> {
        // The intrinsic boolean type also carries Union because it contains true and false.
        let flags = ty.flags();
        if flags == TypeFlags::Number {
            Some(Self::Number)
        } else if flags == TypeFlags::String {
            Some(Self::String)
        } else if flags == TypeFlags::BigInt {
            Some(Self::BigInt)
        } else if flags.contains(TypeFlags::Boolean) {
            Some(Self::Boolean)
        } else {
            None
        }
    }

    pub fn keyword(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::String => "string",
            Self::Boolean => "boolean",
            Self::BigInt => "bigint",
        }
    }
}

/// Each reference to an alias of the program that resolves to a primitive, by its span after trivia.
pub type References = HashMap<(u32, u32), Primitive>;

/// The references in the checked `file` to an alias of the program that resolves to `number`,
/// `string`, `boolean` or `bigint`. An alias of the host's declarations (`UdonInt`) is a brand and
/// resolves to no primitive, and is left alone.
pub fn references(
    checker: &mut Checker,
    file: P<Node>,
    source: &str,
    nodes: &[P<Node>],
) -> References {
    let mut result = References::default();
    // A prefilter that only skips work: an alias is declared with `type`.
    if !crate::spelled_names::may_spell(source, "type") {
        return result;
    }
    for node in nodes {
        if node.kind() != Kind::TypeReference {
            continue;
        }
        let name = node.as_type_reference_node().type_name();
        let Some(symbol) = checker.get_symbol_at_location_exported(name) else {
            continue;
        };
        let Some(declaration) =
            super::lexical_type_homes::source_type_only(symbol, |declaration| {
                in_input(declaration, file)
            })
        else {
            continue;
        };
        if declaration.kind() != Kind::TypeAliasDeclaration
            || !declaration.type_parameters().is_empty()
        {
            continue;
        }
        let Some(primitive) =
            Primitive::of_type(crate::check::element_types::type_at(checker, *node))
        else {
            continue;
        };
        let (Some(start), Some(end)) = (node.global_pos(), node.global_end()) else {
            continue;
        };
        result.insert((tsrs_scanner::skip_trivia(source, start), end), primitive);
    }
    result
}

/// The primitive the type at `start..end` is, when that span is a reference this map records.
pub fn at(keywords: &References, source: &str, start: u32, end: u32) -> Option<Primitive> {
    let start = tsrs_scanner::skip_trivia(source, start);
    keywords.get(&(start, end)).copied()
}

/// Whether `node` is inside `file`, by a parent walk.
fn in_input(mut node: P<Node>, file: P<Node>) -> bool {
    while let Some(parent) = node.parent() {
        node = parent;
    }
    node == file
}
