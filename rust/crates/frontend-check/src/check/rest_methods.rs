//! Rest transport depends on the selected declaration, including inherited methods.
//! An individual caller cannot establish the element type exported by the callee.
use tsrs_ast::{Kind, Node};
use tsrs_core::P;

pub fn untyped_rest(method: P<Node>) -> bool {
    method.parameters().last().is_some_and(|rest| {
        rest.as_parameter_declaration()
            .dot_dot_dot_token()
            .is_some()
            && rest
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
            && rest.type_node().is_some_and(|ty| {
                ty.kind() == Kind::ArrayType
                    && matches!(
                        ty.as_array_type_node().element_type().kind(),
                        Kind::UnknownKeyword | Kind::AnyKeyword
                    )
            })
    })
}
