use super::*;

// `x instanceof C` where the type of `x` is a class `T` that may be absent. A leaf class has no
// subclass, so a value of type `T` is an instance of exactly `T`, and the answer follows from
// the two classes: true for a present `x` when `C` is `T` or one of its ancestors, false when
// `C` is anything else. A base class with a subclass is answered through its view or left to the
// class table instead.
pub fn check_node(checker: &mut Checker, node: P<Node>, source: &str, checked: &mut CheckedSource) {
    let Some(is_instance) = leaf_answer(checker, node) else {
        return;
    };
    if let Some(site) = crate::site::Site::of_tsrs_expr(source, node) {
        checked
            .references
            .class_instanceof
            .insert(site, is_instance);
    }
}

/// Whether `node`, `value instanceof Class`, has a value typed as a class that no class extends:
/// it holds an instance of exactly that class, so the answer follows from the `extends` chain.
pub(super) fn leaf_answer(checker: &mut Checker, node: P<Node>) -> Option<bool> {
    if node.kind() != Kind::BinaryExpression {
        return None;
    }
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::InstanceOfKeyword
        || binary.right().kind() != Kind::Identifier
    {
        return None;
    }
    let project_class = |symbol: P<tsrs_ast::Symbol>| match symbol.declarations() {
        [declaration]
            if declaration.kind() == Kind::ClassDeclaration
                && declaration
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::SourceFile)
                && declaration.type_parameters().is_empty() =>
        {
            Some(*declaration)
        }
        _ => None,
    };
    let mut target = checker.get_symbol_at_location_exported(binary.right())?;
    if target.flags().contains(SymbolFlags::Alias) {
        target = checker.get_aliased_symbol(target);
    }
    let target = project_class(target)?;
    let left = declared_types::declared_value(checker, binary.left())?;
    let present = checker.get_non_nullable_type(left);
    if present.flags() == TypeFlags::Union {
        return None;
    }
    let operand = project_class(present.symbol()?)?;
    if operand.modifier_flags().contains(ModifierFlags::Abstract) || records::is_data_class(operand)
    {
        return None;
    }
    if extended_by_a_class(checker, operand) {
        return None;
    }
    Some(super::inheritance::is_or_extends(checker, operand, target))
}

/// Whether a class of the file of `class`, a top-level class, extends it.
pub fn extended_by_a_class(checker: &mut Checker, class: P<Node>) -> bool {
    let Some(file) = class.parent() else {
        return true;
    };
    file.statements()
        .iter()
        .filter(|statement| statement.kind() == Kind::ClassDeclaration)
        .any(|other| super::inheritance::base_class(checker, *other) == Some(class))
}
