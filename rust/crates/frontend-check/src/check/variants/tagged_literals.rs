//! For a fresh record the value of a string discriminator can select the header.
//! A later store through another type cannot grant an existing record that header.
use super::*;

#[derive(Clone)]
pub struct TaggedArm {
    pub value: Vec<u16>,
    pub shape: ShapeId,
}

struct Choice {
    view: crate::hir::ViewId,
    arms: Vec<TaggedArm>,
}

pub(super) fn register(
    checker: &mut Checker,
    nodes: &[P<Node>],
    records: &records::Records,
    variants: &Variants,
    source: &str,
    checked: &mut CheckedSource,
) -> Result<HashMap<P<Node>, crate::hir::ViewId>> {
    let mut fresh = HashMap::default();
    for &node in nodes {
        if node.kind() != Kind::ObjectLiteralExpression {
            continue;
        }
        let Some(Choice { view, arms }) = alternatives(checker, records, variants, node) else {
            continue;
        };
        let Some(site) = crate::site::Site::of_tsrs_expr(source, node) else {
            continue;
        };
        // The scan visits parents before children. Cloning every inner choice
        // into every outer arm would multiply the size at each level.
        typeudon_hir::ensure_supported!(
            !std::iter::successors(node.parent(), |parent| parent.parent())
                .any(|parent| fresh.contains_key(&parent)),
            "nested variable record discriminators are unsupported"
        );
        // The original literal has a broad record type. The generated branches
        // have distinct headers, so they must be joined through this union.
        let span = SourceSpan {
            start: site.start(),
            end: site.end(),
        };
        checked.view_facts.view_coercions.insert(span, view);
        checked.object_facts.tagged_literals.insert(site, arms);
        fresh.insert(node, view);
    }
    if fresh.is_empty() {
        return Ok(fresh);
    }
    // A wrapper still produces a fresh record if every possible result is
    // allocated for this view. A variable of the same type proves no such thing.
    for &node in nodes.iter().rev() {
        let view = match node.kind() {
            Kind::SatisfiesExpression | Kind::NonNullExpression | Kind::ParenthesizedExpression => {
                node.expression().and_then(|inner| fresh.get(&inner))
            }
            Kind::ConditionalExpression => {
                let branch = node.as_conditional_expression();
                fresh
                    .get(&branch.when_true())
                    .filter(|view| fresh.get(&branch.when_false()) == Some(*view))
            }
            _ => continue,
        };
        if let Some(&view) = view
            && let Some(ty) = checker.get_contextual_type_exported(node, ContextFlags::None)
            && records.view_types.get(&checker.get_non_nullable_type(ty)) == Some(&view)
        {
            fresh.insert(node, view);
        }
    }
    Ok(fresh)
}

fn alternatives(
    checker: &mut Checker,
    records: &records::Records,
    variants: &Variants,
    node: P<Node>,
) -> Option<Choice> {
    let expected = checker.get_contextual_type_exported(node, ContextFlags::None)?;
    let expected = checker.get_non_nullable_type(expected);
    if expected.flags() != TypeFlags::Union {
        return None;
    }
    let &view = records.view_types.get(&expected)?;
    // The test runs before the field values. Moving a later discriminator here
    // could observe the old value of a variable assigned by an earlier property.
    let first = *node
        .as_object_literal_expression()
        .properties()
        .nodes()
        .first()?;
    let name = first.name()?;
    if !matches!(
        first.kind(),
        Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment
    ) || name.kind() != Kind::Identifier
    {
        return None;
    }
    let tag = name.text();
    let ty = crate::check::element_types::type_at(checker, node);
    let declared = checker.get_type_of_property_of_type_exported(ty, tag)?;
    let domain = declared_string_tag_literals(checker, declared)?;
    if domain.len() < 2 {
        return None;
    }
    let init = own_tag_initializer(checker, node, tag)?;
    // More than one test can read the value again.
    if domain.len() > 2 && init.kind() != Kind::Identifier {
        return None;
    }
    let mut arms = Vec::new();
    for value in domain {
        let mut matching = expected.types().iter().filter_map(|&member| {
            let shape = records.known_shape(member)?;
            variants.get(&shape)?.iter().any(|variant| {
                variant.primary && variant.tag == tag
                    && matches!(&variant.literal, TagLiteral::String(literal) if literal == &value)
            }).then_some(shape)
        });
        let shape = matching.next()?;
        if matching.next().is_some() {
            return None;
        }
        arms.push(TaggedArm { value, shape });
    }
    if !arms
        .iter()
        .all(|arm| records.same_fields(arms[0].shape, arm.shape))
    {
        return None;
    }
    // Each branch uses the same sites for the field values. A declaration
    // inside a copied value would require a separate identity in each branch.
    let mut inside = Vec::new();
    collect_nodes(node, &mut inside);
    if inside.iter().any(|inner| {
        matches!(
            inner.kind(),
            Kind::FunctionExpression
                | Kind::ArrowFunction
                | Kind::ClassExpression
                | Kind::MethodDeclaration
                | Kind::GetAccessor
                | Kind::SetAccessor
        )
    }) {
        return None;
    }
    Some(Choice { view, arms })
}
