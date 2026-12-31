//! Closed domains of checked property keys and their ECMAScript names.

use super::held_literal::held_literal;
use super::variants::TagLiteral;
use super::*;

/// The comparison operand and its ECMAScript property identity travel together.
/// The name alone loses both the key carrier and the equivalence of signed zeros.
pub(super) fn numeric_property(value: TagLiteral) -> Option<(String, f64)> {
    let TagLiteral::Number(bits) = value else {
        return None;
    };
    let number = f64::from_bits(bits);
    Some((typeudon_hir::constant::number_text(number), number))
}

/// A conservative set of names for a bounded integer read. Each integer has a distinct
/// property name in the exact Number range. Bound the expansion before allocating, and
/// leave the whole domain unknown if it cannot be represented within the budget.
pub(super) fn evaluated_numeric_keys(
    checker: &mut Checker,
    key: P<Node>,
) -> Option<Vec<(String, f64)>> {
    const MAX_NAMES: i64 = 256;
    let range = super::evaluation::integer_at(checker, key)?;
    if range.max - range.min >= MAX_NAMES {
        return None;
    }
    (range.min..=range.max)
        .map(|n| numeric_property(TagLiteral::Number((n as f64).to_bits())))
        .collect()
}

/// The exact numeric keys in one numeric literal or an entirely finite numeric literal
/// union. Enum literals carry their declared number and mixed unions are not finite.
pub(super) fn finite_numeric_keys(
    checker: &mut Checker,
    ty: P<Type>,
) -> Option<Vec<(String, f64)>> {
    let members = super::declared_types::members(&ty);
    if members.is_empty() {
        return None;
    }
    let mut keys = Vec::new();
    for &member in members {
        let crate::check::variants::TagLiteral::Number(bits) =
            super::variants::tag_literal(checker, member)?
        else {
            return None;
        };
        let (name, number) = numeric_property(TagLiteral::Number(bits))?;
        if !number.is_finite() {
            return None;
        }
        if !keys.iter().any(|(key, _)| *key == name) {
            keys.push((name, number));
        }
    }
    (!keys.is_empty()).then_some(keys)
}

/// The exact keys in one literal or an entirely finite literal union. Receivers, field
/// presence, effects and the interpretation of these keys are decided by the caller.
pub fn finite_string_keys(ty: P<Type>) -> Option<Vec<&'static str>> {
    let members = if ty.flags() == TypeFlags::Union {
        ty.types()
    } else {
        std::slice::from_ref(&ty)
    };
    if members.is_empty() {
        return None;
    }
    members
        .iter()
        .map(|member| {
            if member.flags() != TypeFlags::StringLiteral {
                return None;
            }
            match member.as_literal_type().value() {
                Some(LiteralValue::String(key)) => Some(key),
                _ => None,
            }
        })
        .collect()
}

/// The string a key or a name argument always holds (`held_literal`).
pub(super) fn constant_key(checker: &mut Checker, key: P<Node>) -> Option<String> {
    match held_literal(checker, key)? {
        TagLiteral::String(units) => String::from_utf16(&units).ok(),
        TagLiteral::Number(_) | TagLiteral::Boolean(_) => None,
    }
}

/// The property that a key, of text or a number, always names.
pub(crate) fn constant_property(checker: &mut Checker, key: P<Node>) -> Option<String> {
    constant_key(checker, key).or_else(|| {
        let literal = super::held_literal::property_literal(checker, key)?;
        numeric_property(literal).map(|(name, _)| name)
    })
}

/// The identifier name a computed key expression always holds, so the access is the static one.
pub(super) fn constant_member_name(checker: &mut Checker, key: P<Node>) -> Option<String> {
    constant_key(checker, key).filter(|name| oxc_syntax::identifier::is_identifier_name(name))
}

/// Records the constant member name of every computed member access whose key resolves to an
/// identifier name, and the string every constant call argument holds, for the stages that have no
/// checker to ask. Runs before the project and accessor validation, which treat such an access as
/// the static member it becomes after the check.
pub fn collect_computed_members(
    checker: &mut Checker,
    source: &str,
    nodes: &[P<Node>],
    checked: &mut CheckedSource,
) {
    for &node in nodes {
        match node.kind() {
            Kind::ComputedPropertyName
                if node
                    .parent()
                    .is_some_and(|owner| owner.kind() == Kind::PropertyAssignment) =>
            {
                let key = node.as_computed_property_name().expression();
                if let Some((name, _)) =
                    super::held_literal::property_literal(checker, key).and_then(numeric_property)
                    && let Some(site) = crate::site::Site::of_tsrs_expr(source, key)
                {
                    checked.literal_keys.numeric_properties.insert(site, name);
                }
            }
            Kind::ElementAccessExpression => {
                let key = node.as_element_access_expression().argument_expression;
                if let Some(text) = constant_key(checker, key)
                    && let Some(site) =
                        crate::site::Site::<crate::site::Expr>::of_tsrs_expr(source, key)
                {
                    if oxc_syntax::identifier::is_identifier_name(&text) {
                        checked
                            .literal_keys
                            .computed_members
                            .insert(site, text.clone());
                    }
                    checked.literal_keys.constant_strings.insert(site, text);
                }
            }
            Kind::CallExpression => {
                for &argument in node.as_call_expression().arguments.nodes() {
                    if let Some(text) = constant_key(checker, argument)
                        && let Some(site) =
                            crate::site::Site::<crate::site::Expr>::of_tsrs_expr(source, argument)
                    {
                        checked.literal_keys.constant_strings.insert(site, text);
                    }
                }
            }
            _ => {}
        }
    }
}

/// The member name a computed key expression writes at compile time.
pub(crate) fn computed_member_name(
    source: &str,
    key: P<Node>,
    checked: &CheckedSource,
) -> Option<String> {
    let site = crate::site::Site::<crate::site::Expr>::of_tsrs_expr(source, key)?;
    checked.literal_keys.computed_members.get(&site).cloned()
}

/// Whether an AST subtree reads a function expression's own `arguments` or `new.target`.
///
/// Nested non-arrow functions (and classes) have their own `arguments`/`new.target`; arrows
/// capture the enclosing function's. Inspect the first function in an initializer, or the
/// initializer's own lexical container before one is entered. Ask the canonical container to
/// distinguish captured bindings from those of nested members.
pub fn reads_own_bindings(checker: &mut Checker, root: P<Node>) -> bool {
    let mut pending = vec![(root, None)];
    while let Some((node, function)) = pending.pop() {
        // The spelling of a property or a shadowed declaration is not this binding.
        // Ask the checker for the symbol; the name of that symbol is only a cheap prefilter.
        let arguments = node.kind() == Kind::Identifier
            && node.text() == checker.get_arguments_symbol().name()
            && super::registration::use_symbol(checker, node)
                .is_some_and(|symbol| checker.is_arguments_symbol(symbol));
        if arguments
            && super::this_binding::container(node)
                == function.unwrap_or_else(|| super::this_binding::container(root))
        {
            return true;
        }
        if node.kind() == Kind::MetaProperty
            && node.as_meta_property().keyword_token() == Kind::NewKeyword
            && tsrs_ast::get_new_target_container(node).is_some_and(|owner| {
                owner == function.unwrap_or_else(|| super::this_binding::container(root))
            })
        {
            return true;
        }
        if matches!(node.kind(), Kind::ClassDeclaration | Kind::ClassExpression) {
            continue;
        }
        let enters = matches!(
            node.kind(),
            Kind::FunctionDeclaration | Kind::FunctionExpression
        );
        if enters && function.is_some() {
            continue;
        }
        let function = if enters { Some(node) } else { function };
        node.for_each_child(&mut |child| {
            pending.push((child, function));
            false
        });
    }
    false
}

/// Whether a checked type mentions `any`, including as an array element.
pub fn type_contains_any(checker: &mut Checker, ty: P<Type>, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    let flags = ty.flags();
    if flags.intersects(TypeFlags::Any) {
        return true;
    }
    if flags.intersects(TypeFlags::Union) {
        return ty
            .types()
            .iter()
            .any(|member| type_contains_any(checker, *member, depth + 1));
    }
    if flags == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference) {
        let arguments = crate::type_arguments(checker, ty).to_vec();
        return arguments
            .into_iter()
            .any(|argument| type_contains_any(checker, argument, depth + 1));
    }
    false
}

/// Whether a checked type is an array whose element type is `any`.
pub fn is_any_array(checker: &mut Checker, ty: P<Type>) -> bool {
    let present = checker.get_non_nullable_type(ty);
    if present.flags() == TypeFlags::Object
        && present.object_flags().intersects(ObjectFlags::Reference)
    {
        let arguments = crate::type_arguments(checker, present).to_vec();
        return matches!(arguments.as_slice(), [element] if element.flags().intersects(TypeFlags::Any));
    }
    false
}

/// Whether a checker node is one of the expressions the Oxc parse indexes as an expression site.
pub fn is_expression_node(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::NumericLiteral
            | Kind::BigIntLiteral
            | Kind::StringLiteral
            | Kind::RegularExpressionLiteral
            | Kind::NoSubstitutionTemplateLiteral
            | Kind::TemplateExpression
            | Kind::Identifier
            | Kind::PrivateIdentifier
            | Kind::ThisKeyword
            | Kind::SuperKeyword
            | Kind::NullKeyword
            | Kind::TrueKeyword
            | Kind::FalseKeyword
            | Kind::ArrayLiteralExpression
            | Kind::ObjectLiteralExpression
            | Kind::PropertyAccessExpression
            | Kind::ElementAccessExpression
            | Kind::CallExpression
            | Kind::NewExpression
            | Kind::TaggedTemplateExpression
            | Kind::TypeAssertionExpression
            | Kind::ParenthesizedExpression
            | Kind::FunctionExpression
            | Kind::ArrowFunction
            | Kind::DeleteExpression
            | Kind::TypeOfExpression
            | Kind::VoidExpression
            | Kind::AwaitExpression
            | Kind::PrefixUnaryExpression
            | Kind::PostfixUnaryExpression
            | Kind::BinaryExpression
            | Kind::ConditionalExpression
            | Kind::YieldExpression
            | Kind::SpreadElement
            | Kind::ClassExpression
            | Kind::OmittedExpression
            | Kind::AsExpression
            | Kind::NonNullExpression
            | Kind::MetaProperty
            | Kind::SatisfiesExpression
    )
}
