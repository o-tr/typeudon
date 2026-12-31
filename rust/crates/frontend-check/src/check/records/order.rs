//! A comparison of checked field types and class arguments, independent of the order
//! in which the checker allocated types. Equal ranks are never evidence of identity.
use super::*;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Description<'a> {
    class: Option<usize>,
    flags: u32,
    brand: Option<ScalarKind>,
    typed_array: Option<u8>,
    array: bool,
    collection: Option<usize>,
    literal: Option<variants::TagLiteral>,
    fields: Vec<(&'a str, bool, bool, FieldRole)>,
}

fn ranks<K: Ord>(keys: &[K]) -> Vec<usize> {
    let mut order: Vec<_> = (0..keys.len()).collect();
    order.sort_unstable_by_key(|&at| &keys[at]);
    let mut result = vec![0; keys.len()];
    for pair in order.windows(2) {
        let (a, b) = (pair[0], pair[1]);
        result[b] = result[a] + usize::from(keys[a] != keys[b]);
    }
    result
}

impl Records {
    pub(super) fn order_types(
        &mut self,
        checker: &mut Checker,
        candidates: &mut [(P<Type>, Vec<SourceField>)],
        originals: &HashMap<P<Type>, usize>,
    ) {
        let fields: HashMap<_, _> = candidates
            .iter()
            .map(|(ty, fields)| (*ty, fields))
            .collect();
        let mut pending: Vec<_> = fields.keys().chain(originals.keys()).copied().collect();
        let mut positions = HashMap::default();
        let mut descriptions = Vec::new();
        let mut edges = Vec::new();
        while let Some(ty) = pending.pop() {
            if positions.contains_key(&ty) {
                continue;
            }
            positions.insert(ty, descriptions.len());
            let class = originals.get(&ty).copied();
            let array = arrays::is_canonical(ty, self.array_targets);
            let collection = if ty.flags() == TypeFlags::Object {
                self.collection_target(ty.target())
            } else {
                None
            };
            let properties = fields.get(&ty).map_or(&[][..], |f| f.as_slice());
            descriptions.push(Description {
                class,
                flags: ty.flags().bits(),
                brand: self.branded_scalar(ty),
                typed_array: self.typed_array_targets.kind(ty).map(|kind| kind as u8),
                array,
                collection,
                literal: variants::tag_literal(checker, ty),
                fields: properties
                    .iter()
                    .map(|f| (f.name.as_str(), f.mutable, f.optional, f.role))
                    .collect(),
            });
            let union = ty.flags() == TypeFlags::Union;
            let children = if union {
                ty.types().to_vec()
            } else if (array || collection.is_some() || class.is_some())
                && !super::super::expanding_types::contains(ty)
            {
                crate::type_arguments(checker, ty).to_vec()
            } else {
                properties.iter().map(|field| field.ty).collect()
            };
            pending.extend_from_slice(&children);
            edges.push((union, children));
        }
        // A record may hold itself. Each round splits existing groups by their children;
        // an unchanged partition therefore finishes even on a cycle. Only union arms
        // are unordered. A tuple position or a map key cannot trade places with a value.
        let mut order = ranks(&descriptions);
        loop {
            let keys: Vec<_> = edges
                .iter()
                .enumerate()
                .map(|(i, (union, children))| {
                    let mut children: Vec<_> =
                        children.iter().map(|t| order[positions[t]]).collect();
                    if *union {
                        children.sort_unstable();
                    }
                    (order[i], children)
                })
                .collect();
            let next = ranks(&keys);
            if next == order {
                break;
            }
            order = next;
        }
        for &(ty, shape) in &self.classes {
            if originals.contains_key(&ty) {
                self.declaration_order.insert(shape, order[positions[&ty]]);
            }
        }
        candidates.sort_by_key(|(ty, _)| order[positions[ty]]);
    }
}
