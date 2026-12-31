use crate::hir::*;
use typeudon_hir::HashSet;

/// The shapes whose objects every field holds a scalar (or a byte or scalar array), and child
/// objects that are flat themselves: the children are found from the leaves up.
pub fn flat_shapes(program: &Program) -> HashSet<ShapeId> {
    let mut shapes: HashSet<ShapeId> = HashSet::default();
    loop {
        let before = shapes.len();
        for (id, fields) in &program.objects.shapes {
            if shapes.contains(id) {
                continue;
            }
            let flat = fields.iter().all(|field| match field {
                ReadyField::Scalar(field) => {
                    matches!(field.ty.payload, None | Some(PayloadKind::Scalar(_)))
                }
                ReadyField::ConstructedValue { ty, .. } => {
                    matches!(ty.payload, None | Some(PayloadKind::Scalar(_)))
                        || (ty.payload == Some(PayloadKind::TypedArray(TypedArrayKind::Uint8))
                            && !ty.nullable())
                        || (matches!(
                            ty.payload,
                            Some(PayloadKind::Array(ArrayElementKind::Scalar(_)))
                        ) && !ty.nullable())
                        // A child built by the constructor: `bag = new Bag()` where Bag has one.
                        || (matches!(ty.payload, Some(PayloadKind::Object(child)) if shapes.contains(&child))
                            && !ty.nullable())
                }
                ReadyField::Object(child) => shapes.contains(&child.shape),
            });
            if flat {
                shapes.insert(*id);
            }
        }
        if shapes.len() == before {
            return shapes;
        }
    }
}
