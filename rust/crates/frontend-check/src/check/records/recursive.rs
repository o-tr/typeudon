//! Records that hold themselves (`interface L { next?: L }`), alone or through each other. No
//! member of such a group has the layouts of its fields before the others, so the identities of
//! the group are given together.

use super::*;

/// A candidate of `source_graph`: a record type and its properties.
type Candidate = (P<Type>, Vec<SourceField>);

/// Stands for the layout of a record of the group while the group is still being told apart.
const OPEN: u32 = u32::MAX;

/// The records of the closed groups, with the identity and base key each was given.
pub(super) type Group = Vec<(usize, ShapeId, Vec<FieldKey>)>;

impl Records {
    /// The groups that need nothing outside themselves but layouts already given, with their
    /// identities taken from `next`. A record that only holds such a group is laid out by the
    /// ordinary rounds that follow.
    pub(super) fn recursive_group(
        &self,
        checker: &mut Checker,
        candidates: &[Candidate],
        udon_int: Option<P<Type>>,
        array_view: &impl Fn(P<Type>) -> Option<ViewId>,
        next: &mut u32,
    ) -> Result<Group> {
        let mut declined = HashSet::default();
        let (group, class) = loop {
            let group = self.closed_groups(checker, candidates, udon_int, array_view, &declined);
            match self.tell_apart(checker, candidates, &group, udon_int, array_view) {
                Ok(class) => break (group, class),
                Err(unresolved) => declined.extend(unresolved),
            }
        };
        let mut identities = HashMap::default();
        let mut given: HashMap<P<Type>, ShapeId> = HashMap::default();
        for (&at, &class) in group.iter().zip(&class) {
            let (ty, fields) = &candidates[at];
            let identity = match identities.get(&class) {
                Some(&identity) => identity,
                None => {
                    let identity = ShapeId(*next);
                    *next = u32::try_from(fields.len())
                        .ok()
                        .and_then(|fields| next.checked_add(fields)?.checked_add(1))
                        .ok_or_else(|| anyhow::anyhow!("record identity overflow"))?;
                    identities.insert(class, identity);
                    identity
                }
            };
            given.insert(*ty, identity);
        }
        Ok(group
            .iter()
            .map(|&at| {
                let (ty, fields) = &candidates[at];
                let base = self
                    .base_key(
                        checker,
                        *ty,
                        fields,
                        udon_int,
                        &|ty| given.get(&ty).copied().or(self.reference_shape(ty)),
                        array_view,
                    )
                    .expect("the group resolved with its identities open");
                (at, given[ty], base)
            })
            .collect())
    }

    /// Which members of the group share a layout, or the members that have none once the
    /// others are told apart from each other (`A | B` of two records that differ).
    /// Why the group starts as one layout and is split: two records that hold themselves are
    /// alike unless some property, at some depth, tells them apart. So `L` and a type that
    /// only repeats it have one layout, as records that do not hold themselves do.
    fn tell_apart(
        &self,
        checker: &mut Checker,
        candidates: &[Candidate],
        group: &[usize],
        udon_int: Option<P<Type>>,
        array_view: &impl Fn(P<Type>) -> Option<ViewId>,
    ) -> Result<Vec<usize>, Vec<P<Type>>> {
        let mut class = vec![0; group.len()];
        loop {
            let provisional: HashMap<P<Type>, ShapeId> = group
                .iter()
                .zip(&class)
                .map(|(&at, &class)| (candidates[at].0, ShapeId(OPEN - class as u32)))
                .collect();
            let mut signatures = Vec::new();
            let mut unresolved = Vec::new();
            for (&at, &before) in group.iter().zip(&class) {
                let (ty, fields) = &candidates[at];
                let Some(key) = self.base_key(
                    checker,
                    *ty,
                    fields,
                    udon_int,
                    &|ty| provisional.get(&ty).copied().or(self.reference_shape(ty)),
                    array_view,
                ) else {
                    unresolved.push(*ty);
                    continue;
                };
                let literals: Vec<_> = fields
                    .iter()
                    .map(|field| variants::tag_literal(checker, field.ty))
                    .collect();
                // Why the class before is part of it: classes then only split, so this ends.
                signatures.push((before, method_owner_offset(checker, *ty), key, literals));
            }
            if !unresolved.is_empty() {
                return Err(unresolved);
            }
            let split: Vec<usize> = signatures
                .iter()
                .map(|signature| {
                    signatures
                        .iter()
                        .position(|other| other == signature)
                        .expect("a signature is among the signatures")
                })
                .collect();
            if split == class {
                return Ok(class);
            }
            class = split;
        }
    }

    /// Records the layouts of a group.
    pub(super) fn intern_group(
        &mut self,
        checker: &mut Checker,
        candidates: &[Candidate],
        group: Group,
    ) {
        for (at, identity, base) in group {
            let (ty, fields) = &candidates[at];
            self.known_types.insert(*ty, identity);
            if self.shapes.contains_key(&identity) {
                continue;
            }
            let key = self.with_literals(checker, *ty, fields, base);
            let layout = key
                .iter()
                .zip(identity.0 + 1..)
                .map(|(field, at)| RecordField {
                    identity: at,
                    name: field.name.clone(),
                    ty: field.ty,
                    mutable: field.mutable,
                    optional: field.optional,
                    role: field.role,
                })
                .collect();
            let owner = method_owner_offset(checker, *ty);
            self.shapes.insert(
                identity,
                RecordShape {
                    fields: layout,
                    unstored_keys: owner.is_some(),
                },
            );
            self.keys.push((owner, key, identity));
        }
    }

    /// The candidates without a layout whose properties all resolve if each other's do, narrowed
    /// to the groups that reach only themselves.
    fn closed_groups(
        &self,
        checker: &mut Checker,
        candidates: &[Candidate],
        udon_int: Option<P<Type>>,
        array_view: &impl Fn(P<Type>) -> Option<ViewId>,
        declined: &HashSet<P<Type>>,
    ) -> Vec<usize> {
        let mut open: HashMap<P<Type>, usize> = candidates
            .iter()
            .enumerate()
            .filter(|(_, (ty, _))| !self.known_types.contains_key(ty) && !declined.contains(ty))
            .map(|(at, (ty, _))| (*ty, at))
            .collect();
        let held = loop {
            let mut held: HashMap<usize, Vec<usize>> = HashMap::default();
            let mut unresolved = Vec::new();
            for (at, (ty, fields)) in candidates.iter().enumerate() {
                if open.get(ty) != Some(&at) {
                    continue;
                }
                let asked = std::cell::RefCell::new(Vec::new());
                let key = self.base_key(
                    checker,
                    *ty,
                    fields,
                    udon_int,
                    &|ty| match open.get(&ty) {
                        Some(&other) => {
                            asked.borrow_mut().push(other);
                            Some(ShapeId(OPEN))
                        }
                        None => self.reference_shape(ty),
                    },
                    array_view,
                );
                match key {
                    Some(_) => {
                        held.insert(at, asked.into_inner());
                    }
                    None => unresolved.push(*ty),
                }
            }
            if unresolved.is_empty() {
                break held;
            }
            for ty in unresolved {
                open.remove(&ty);
            }
        };
        let reach: HashMap<usize, HashSet<usize>> = held
            .keys()
            .map(|&from| {
                let mut seen = HashSet::default();
                let mut pending = held[&from].clone();
                while let Some(at) = pending.pop() {
                    if seen.insert(at) {
                        pending.extend_from_slice(&held[&at]);
                    }
                }
                (from, seen)
            })
            .collect();
        (0..candidates.len())
            .filter(|at| {
                reach.get(at).is_some_and(|reached| {
                    !reached.is_empty() && reached.iter().all(|other| reach[other].contains(at))
                })
            })
            .collect()
    }
}
