//! What `this` names at a node: a class, an instance of one, or neither. The one walk from a node
//! to the owner of its `this`; it asks for the checker's own `this` container, which arrow
//! functions do not stop and every other function, member or module does.

use tsrs_ast::{Kind, Node};
use tsrs_core::P;

/// The binding of `this` (and of `super`) where it is evaluated.
#[derive(Clone, Copy)]
pub enum This {
    /// `member`, a static member or static block, binds it to its class.
    Class { member: P<Node> },
    /// `member`, an instance member or constructor, binds it to an instance of its class.
    Instance { class: P<Node>, member: P<Node> },
    /// A function, a member of something that is no class, or the module.
    Neither,
}

/// The node that binds `this` at `node`.
pub fn container(node: P<Node>) -> P<Node> {
    tsrs_ast::get_this_container(node, false, false)
}

pub fn this_at(node: P<Node>) -> This {
    let member = container(node);
    let Some(class) = member
        .parent()
        .filter(|&parent| tsrs_ast::is_class_like(parent))
    else {
        return This::Neither;
    };
    if member.kind() == Kind::ClassStaticBlockDeclaration || tsrs_ast::has_static_modifier(member) {
        This::Class { member }
    } else {
        This::Instance { class, member }
    }
}

/// The object literal whose own method binds `node`, a `this`. A method that reads `this` has no
/// function value, and a call of it is accepted only where the receiver is that literal.
pub fn literal_method_owner(node: P<Node>) -> Option<P<Node>> {
    let node = tsrs_ast::skip_parentheses(node);
    if node.kind() != Kind::ThisKeyword {
        return None;
    }
    let member = container(node);
    member.parent().filter(|&parent| {
        tsrs_ast::is_object_literal_expression(parent) && tsrs_ast::is_method_declaration(member)
    })
}

/// Whether `this` names the class at `node`.
pub fn names_class(node: P<Node>) -> bool {
    matches!(this_at(node), This::Class { .. })
}

/// Whether `node` is evaluated by a static block or a static field initializer: there `this` is
/// the class that declares it, and no subclass it was reached through.
pub fn in_static_initializer(node: P<Node>) -> bool {
    matches!(
        this_at(node),
        This::Class { member } if matches!(
            member.kind(),
            Kind::PropertyDeclaration | Kind::ClassStaticBlockDeclaration
        )
    )
}
