//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

pub mod tag_bindings;
use super::*;
use crate::check::method_values::read_symbol;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// Whether `function` destructures a parameter. A tag does not stand for one, so its signature
/// is carried by objects.
pub(in super::super) fn takes_apart(function: P<Node>) -> bool {
    function.parameters().iter().any(|parameter| {
        parameter
            .name()
            .is_some_and(|name| name.kind() != Kind::Identifier)
    })
}

/// Whether a function is a plain one: not async and not a generator.
pub fn plain_function(function: P<Node>) -> bool {
    !function.modifier_flags().contains(ModifierFlags::Async)
        && match function.kind() {
            Kind::FunctionExpression => function.as_function_expression().asterisk_token(),
            Kind::FunctionDeclaration => function.as_function_declaration().asterisk_token(),
            _ => None,
        }
        .is_none()
}
