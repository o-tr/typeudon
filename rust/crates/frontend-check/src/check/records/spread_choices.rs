//! Conditional spreads whose branches are present records of different layouts.
//!
//! The union of the branch types is held as a view over its arm layouts, so it has no shared
//! field ordinal for one copy. Each branch is copied into a temporary record of a layout that
//! joins the keys the branches declare, and the spread copies that record. Why one temporary:
//! the condition and the chosen branch still evaluate once, in source order, and presence flags
//! keep an omitted key apart from a key holding `undefined`.
use super::*;
use crate::check::value_flow::conditional_arms;

/// A conditional spread, the branch expressions whose types are its arm layouts, and the joined
/// layout their values are copied through.
#[derive(Clone)]
pub struct SpreadUnion {
    pub shape: ShapeId,
    pub arms: Vec<(P<Node>, ShapeId)>,
}

impl Records {
    pub fn spread_union(&self, node: P<Node>) -> Option<&SpreadUnion> {
        self.spread_unions.get(&node)
    }

    /// The destination context checks the copy, but it need not describe the source
    /// allocation. Require the authored fields and the checked layout to agree before
    /// giving the allocation and its one immediate reader the same layout.
    fn fresh_spread_shape(
        &self,
        checker: &mut Checker,
        literal: P<Node>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        if !tsrs_ast::is_object_literal_expression(literal) {
            return None;
        }
        let members: Vec<_> = crate::check::member_writes::plain_properties(literal)?
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        self.component_shape(checker, udon_int, literal, &[], &members)
    }

    /// Lays out the joined copy record of each conditional spread whose branches are definitely
    /// present data records with different, already interned layouts.
    pub(super) fn collect_spread_choices(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        udon_int: Option<P<Type>>,
        next: &mut u32,
    ) {
        for &node in nodes {
            if node.kind() != Kind::SpreadAssignment
                || self.spread_unions.contains_key(&node)
                || !node.parent().is_some_and(|parent| {
                    parent.kind() == Kind::ObjectLiteralExpression
                        && !crate::check::is_written(parent)
                })
            {
                continue;
            }
            let Some(operand) = node
                .expression()
                .and_then(super::literal_unions::plain_expression)
            else {
                continue;
            };
            if let Some(shape) = self.fresh_spread_shape(checker, operand, udon_int) {
                self.fresh_spreads.extend([(node, shape), (operand, shape)]);
                continue;
            }
            if conditional_arms(operand).is_none()
                || super::literal_unions::spread_literal_union(checker, node).is_some()
            {
                continue;
            }
            let mut leaves = Vec::new();
            if !conditional_leaves(operand, &mut leaves) {
                continue;
            }
            let mut arms = Vec::with_capacity(leaves.len());
            let mut shapes = Vec::new();
            let mut valid = true;
            for leaf in leaves {
                let Some(shape) = self.present_record_shape(checker, leaf, udon_int) else {
                    valid = false;
                    break;
                };
                arms.push((leaf, shape));
                if !shapes.contains(&shape) {
                    shapes.push(shape);
                }
            }
            if !valid || shapes.len() < 2 {
                continue;
            }
            let Some(mut fields) = self.join_class_fields(&shapes, &|shape| shape) else {
                continue;
            };
            let mut cursor = *next;
            let mut assigned = true;
            for field in &mut fields {
                field.identity = cursor;
                let Some(after) = cursor.checked_add(1) else {
                    assigned = false;
                    break;
                };
                cursor = after;
            }
            if !assigned {
                continue;
            }
            let shape = ShapeId(cursor);
            let Some(after) = cursor.checked_add(1) else {
                continue;
            };
            *next = after;
            let unstored_keys = shapes.iter().any(|arm| self.shapes[arm].unstored_keys);
            self.shapes.insert(
                shape,
                RecordShape {
                    fields,
                    unstored_keys,
                },
            );
            self.spread_unions.insert(node, SpreadUnion { shape, arms });
        }
    }

    /// The layout of a branch expression whose checked type is a definitely present data record
    /// with an already interned layout. Classes, interface views, arrays, tuples, and nullable
    /// types are not records this copy may read field by field.
    fn present_record_shape(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        udon_int: Option<P<Type>>,
    ) -> Option<ShapeId> {
        let ty = crate::check::element_types::type_at(checker, node);
        if nullability::is_nullish(ty)
            || checker.get_non_nullable_type(ty) != ty
            || ty.flags() != TypeFlags::Object
            || checker.is_array_type_exported(ty)
            || arrays::is_tuple(ty)
            || self.class_shape(ty).is_some()
            || self.interface_view(ty).is_some()
            || self.view_types.contains_key(&ty)
            || self.view_type(ty).is_some()
        {
            return None;
        }
        let shape = self.shape(checker, ty, udon_int)?;
        let record = self.shapes.get(&shape)?;
        record
            .fields
            .iter()
            .all(|field| field.role == FieldRole::Declared)
            .then_some(shape)
    }
}

/// The runtime expressions at the leaves of a conditional tree, stripping only wrappers that do
/// not change the value. Every other branch is a leaf whose checked type must be one present
/// record layout.
fn conditional_leaves(node: P<Node>, leaves: &mut Vec<P<Node>>) -> bool {
    let Some(plain) = super::literal_unions::plain_expression(node) else {
        return false;
    };
    if let Some((left, right)) = conditional_arms(plain) {
        conditional_leaves(left, leaves) && conditional_leaves(right, leaves)
    } else {
        if matches!(
            plain.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression | Kind::NonNullExpression
        ) {
            return false;
        }
        leaves.push(plain);
        true
    }
}
