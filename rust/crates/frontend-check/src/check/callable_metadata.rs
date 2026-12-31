//! Runtime metadata belongs to a particular callable. A declaration name, a type
//! and the name the linker gives a binding can all differ from Function.name.
use super::{
    HostBehaviour, element_types, inheritance, library_identity, this_binding, value_flow,
};
use tsrs_ast::{Kind, Node, Symbol};
use tsrs_checker::Checker;
use tsrs_core::P;

/// Only receivers whose evaluation can be elided. In particular, a variable of
/// constructor type need not hold the constructor that declared the type.
fn callable(checker: &mut Checker, receiver: P<Node>) -> Option<P<Node>> {
    if receiver.kind() == Kind::SuperKeyword {
        let this_binding::This::Class { member } = this_binding::this_at(receiver) else {
            return None;
        };
        return inheritance::base_class(checker, member.parent()?);
    }
    if receiver.kind() != Kind::Identifier {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(receiver)?;
    let symbol = element_types::canonical_symbol(checker, symbol);
    let [declaration] = symbol.declarations() else {
        return None;
    };
    Some(*declaration)
}

fn function_name(program: &tsrs_compiler::Program, symbol: P<Symbol>) -> bool {
    let [property] = symbol.declarations() else {
        return false;
    };
    property.kind() == Kind::PropertySignature
        && library_identity::is_default_library_declaration(program, *property)
        && library_identity::LibraryName::of(symbol, *property).is(Some("Function"), "name")
}

/// A read of the library property on a callable whose runtime descriptor
/// the host supplies. User classes, including anonymous ones and subclasses,
/// do not inherit a constructor's own name.
pub fn runtime_name_read(
    checker: &mut Checker,
    program: &tsrs_compiler::Program,
    host: HostBehaviour,
    access: P<Node>,
) -> Option<&'static str> {
    if access.kind() != Kind::PropertyAccessExpression {
        return None;
    }
    let name = access.name()?;
    if name.text() != "name"
        || access
            .as_property_access_expression()
            .question_dot_token()
            .is_some()
        || value_flow::accessed(access) != (true, false)
        || super::is_nameof_argument(checker, access)
    {
        return None;
    }
    let property = checker.get_symbol_at_location_exported(name)?;
    if !function_name(program, property) {
        return None;
    }
    let target = callable(checker, access.expression()?)?;
    (target == host.type_udon_behaviour?)
        .then_some(include_str!("../../../../assets/behaviour-constructor-name.txt").trim_end())
}
