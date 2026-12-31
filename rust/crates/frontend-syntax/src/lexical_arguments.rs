//! Authored implicit `arguments` references and their nearest ordinary function.
use oxc_ast::ast::{Expression, IdentifierReference};
use oxc_semantic::Scoping;
use oxc_str::Ident;
use oxc_syntax::scope::ScopeId;

/// A scope census without unresolved arguments cannot contain an implicit occurrence.
pub fn has_implicit_candidates(scoping: &Scoping) -> bool {
    scoping
        .root_unresolved_references()
        .contains_key(Ident::from("arguments").as_str())
}

pub fn is_arguments_identifier(identifier: &IdentifierReference<'_>) -> bool {
    identifier.name == Ident::from("arguments")
}

pub fn arguments_identifier<'a, 'b>(
    object: &'b Expression<'a>,
) -> Option<&'b IdentifierReference<'a>> {
    match object.without_parentheses() {
        Expression::Identifier(identifier) if is_arguments_identifier(identifier) => {
            Some(identifier)
        }
        _ => None,
    }
}

pub struct ImplicitArgumentsRead {
    pub owner: ScopeId,
    pub member_write_target: bool,
}

/// Oxc resolves implicit arguments to no symbol in the nearest ordinary
/// function. Use the authored reference, not the spelling of any shadow.
pub fn read(object: &Expression<'_>, scoping: &Scoping) -> Option<ImplicitArgumentsRead> {
    let identifier = arguments_identifier(object)?;
    let reference = scoping.get_reference(identifier.reference_id.get()?);
    if reference.symbol_id().is_some() || !reference.is_read() || reference.is_write() {
        return None;
    }
    let owner = owner(identifier, scoping)?;
    Some(ImplicitArgumentsRead {
        owner,
        member_write_target: reference.flags().is_member_write_target(),
    })
}

/// Ordinary lexical home of an implicit arguments occurrence, even if it writes.
pub fn owner(identifier: &IdentifierReference<'_>, scoping: &Scoping) -> Option<ScopeId> {
    if !is_arguments_identifier(identifier) {
        return None;
    }
    let reference = scoping.get_reference(identifier.reference_id.get()?);
    if reference.symbol_id().is_some() {
        return None;
    }
    scoping
        .scope_ancestors(reference.scope_id())
        .find(|ancestor| {
            let flags = scoping.scope_flags(*ancestor);
            flags.is_function() && !flags.is_arrow()
        })
}

/// The implicit arguments object exists at entry to its ordinary function.
/// In strict mode its binding cannot be reassigned; a member mutation does
/// not change the presence of its receiver.
pub fn known_present_receiver(object: &Expression<'_>, scoping: &Scoping) -> bool {
    read(object, scoping).is_some_and(|read| scoping.scope_flags(read.owner).is_strict_mode())
}

/// A numeric argument key names one originally supplied position only when it
/// is a nonnegative integral value within the actual invocation's supply.
pub fn supplied_numeric_position(value: f64, supplied: usize) -> Option<usize> {
    (value >= 0.0 && value.fract() == 0.0 && value < supplied as f64).then_some(value as usize)
}
