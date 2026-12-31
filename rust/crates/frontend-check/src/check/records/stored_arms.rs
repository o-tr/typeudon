use super::*;

/// A checked member, its physical owner, and the field holding the actual tag.
/// A value in two tag domains cannot select either member.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StoredArm {
    ty: P<Type>,
    pub shape: ShapeId,
    pub field: u32,
}

pub struct StoredArms(Vec<StoredArm>);

impl StoredArms {
    pub fn bind(
        records: &Records,
        present: P<Type>,
        shapes: &[ShapeId],
        tag: &str,
        kind: ScalarKind,
    ) -> Option<Self> {
        let fields = variants::shared_shape_field(
            shapes.iter().copied(),
            records,
            tag,
            Some(ValueType::plain(kind)),
        )?;
        // A reordered alias may list the members in a different order. Consume
        // each physical field once so a merged arm cannot stand in for another.
        let mut remaining: HashMap<_, _> = fields.into_iter().collect();
        if remaining.len() != shapes.len() {
            return None;
        }
        let mut arms = Vec::with_capacity(shapes.len());
        for &ty in present.types() {
            let shape = records.known_shape(ty)?;
            let field = remaining.remove(&shape)?;
            arms.push(StoredArm { ty, shape, field });
        }
        remaining.is_empty().then_some(Self(arms))
    }

    pub fn get(&self, ty: P<Type>) -> Option<StoredArm> {
        self.0.iter().find(|arm| arm.ty == ty).copied()
    }

    pub fn shapes(&self) -> impl Iterator<Item = ShapeId> + '_ {
        self.0.iter().map(|arm| arm.shape)
    }

    pub fn ordered_like(&self, other: &Self) -> Option<Self> {
        let ordered = other
            .0
            .iter()
            .map(|target| {
                self.0
                    .iter()
                    .find(|arm| arm.shape == target.shape && arm.field == target.field)
                    .copied()
            })
            .collect::<Option<Vec<_>>>()?;
        let result = Self(ordered);
        result.matches(self).then_some(result)
    }

    pub fn matches(&self, other: &Self) -> bool {
        self.0.len() == other.0.len() && self.0.iter().all(|arm| other.0.contains(arm))
    }
}
