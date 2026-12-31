//! The one interval store of a state: every integer-valued quantity the analysis bounds, keyed by
//! the term it names. A local, a field path and the length of an array are all terms
//! (`relations::Term`), so a guard, a write and a join treat them alike. The current
//! cardinality of an actual Map allocation uses the same store; it is not an affine
//! relation over a reference path.
use super::bits::Bits;
use super::lengths::Reference;
use super::relations::Term;
use super::*;
use crate::integer_range::Bounds;
use std::marker::PhantomData;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Slot {
    Term(Term),
    /// The cardinality of an actual collection allocation, not an affine
    /// term over a possibly rebound reference path.
    CollectionSize(ExprId),
}

/// What a slot knows beyond its interval. A local carries the interval it excludes inside its hull
/// (`holes`, now pieces), the exact values it takes when they are few (`points`), the congruence
/// its values keep (`stride`) and the coerced known bits of its word (`bits`) next to its range,
/// so a write that forgets the local forgets all of it at once. A slot with none of them is dropped.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Entry {
    value: Option<Value>,
    bits: Bits,
    /// The exact values of a local that takes few (`points`); read only while the range is the
    /// hull they were recorded against.
    points: Option<super::points::Points>,
    /// The congruence of a local's values (`stride`); read only while the range is the hull it
    /// was recorded against.
    stride: Option<super::stride::Stride>,
}
/// One source interval, either a proved whole value or an ordered Number envelope.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Value {
    Whole(Bounds),
    Ordered(super::real_bounds::Ordered),
}
impl From<Range> for Value {
    fn from(range: Range) -> Self {
        Self::Whole(range.into())
    }
}
impl From<Bounds> for Value {
    fn from(bounds: Bounds) -> Self {
        Self::Whole(bounds)
    }
}
impl Value {
    pub(super) fn whole(&self) -> Option<&Bounds> {
        match self {
            Self::Whole(value) => Some(value),
            _ => None,
        }
    }
    fn ordered(self) -> Option<super::real_bounds::Ordered> {
        match self {
            Self::Whole(value) => super::real_bounds::Ordered::from_range(*value.closed()?),
            Self::Ordered(value) => Some(value),
        }
    }
    pub(super) fn join(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Whole(a), Self::Whole(b)) => a.join(b).map(Self::Whole),
            (a, b) => a.ordered()?.join(b.ordered()?).map(Self::Ordered),
        }
    }
}
impl Entry {
    /// The interval of the value, where both of its ends are known.
    fn range(&self) -> Option<Range> {
        self.value.as_ref()?.whole()?.closed().copied()
    }
    fn word(&self) -> Bits {
        let Some(range) = self.range() else {
            return self.bits;
        };
        if range.kind != IntegerKind::Number {
            return Bits::default();
        }
        let word = self.bits.meet(Bits::from_range(range));
        self.points
            .as_ref()
            .map_or(word, |points| word.meet(points.bits(range)))
    }
    fn empty(&self) -> bool {
        self.value.is_none()
            && self.bits == Bits::default()
            && self.points.is_none()
            && self.stride.is_none()
    }
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Intervals(HashMap<Slot, Entry>, bool);

/// What a view addresses: a family of slots and the key that names one of them.
pub(super) trait Family {
    type Key: Clone;
    fn slot(key: &Self::Key) -> Slot;
    fn key(slot: &Slot) -> Option<Self::Key>;
}
/// Scalar locals.
pub(super) struct Locals;
/// Object field paths (`recv.f`).
pub(super) struct Fields;
/// Lengths of array references.
pub(super) struct Lengths;
/// The current size of a checked collection allocation.
pub(super) struct CollectionSizes;
/// The hull of the elements of one array (`Term::Elem`).
pub(super) struct Elems;

impl Family for Locals {
    type Key = BindingId;
    fn slot(key: &BindingId) -> Slot {
        Slot::Term(Term::Value(Reference::Local(*key)))
    }
    fn key(slot: &Slot) -> Option<BindingId> {
        match slot {
            Slot::Term(Term::Value(Reference::Local(id))) => Some(*id),
            _ => None,
        }
    }
}
impl Family for Fields {
    type Key = Reference;
    fn slot(key: &Reference) -> Slot {
        Slot::Term(Term::Value(key.clone()))
    }
    fn key(slot: &Slot) -> Option<Reference> {
        match slot {
            Slot::Term(Term::Value(reference @ Reference::Field(..))) => Some(reference.clone()),
            _ => None,
        }
    }
}
impl Family for Lengths {
    type Key = Reference;
    fn slot(key: &Reference) -> Slot {
        Slot::Term(Term::Length(key.clone()))
    }
    fn key(slot: &Slot) -> Option<Reference> {
        match slot {
            Slot::Term(Term::Length(reference)) => Some(reference.clone()),
            _ => None,
        }
    }
}
impl Family for CollectionSizes {
    type Key = ExprId;
    fn slot(key: &ExprId) -> Slot {
        Slot::CollectionSize(*key)
    }
    fn key(slot: &Slot) -> Option<ExprId> {
        match slot {
            Slot::CollectionSize(id) => Some(*id),
            _ => None,
        }
    }
}
impl Family for Elems {
    type Key = Reference;
    fn slot(key: &Reference) -> Slot {
        Slot::Term(Term::Elem(key.clone()))
    }
    fn key(slot: &Slot) -> Option<Reference> {
        match slot {
            Slot::Term(Term::Elem(reference)) => Some(reference.clone()),
            _ => None,
        }
    }
}

pub(super) struct View<'a, F>(&'a HashMap<Slot, Entry>, PhantomData<F>);
pub(super) struct ViewMut<'a, F>(&'a mut HashMap<Slot, Entry>, PhantomData<F>);

impl Intervals {
    pub(super) fn view<F: Family>(&self) -> View<'_, F> {
        View(&self.0, PhantomData)
    }
    pub(super) fn view_mut<F: Family>(&mut self) -> ViewMut<'_, F> {
        ViewMut(&mut self.0, PhantomData)
    }
    pub(super) fn clear(&mut self) {
        self.0.clear();
    }
    /// Forgets everything about a local: range, hole and single-bit fact.
    pub(super) fn forget_local(&mut self, id: BindingId) {
        self.0.remove(&Locals::slot(&id));
        // Why the other records: one that names this local as the divisor rests on the value it
        // had, and a rebinding gives it another.
        if self.1 {
            self.each_local(|_, entry| {
                if entry
                    .stride
                    .is_some_and(|stride| stride.divisor == Some(id))
                {
                    entry.stride = None;
                }
            });
        }
    }
    /// Notes that a record names a divisor, so a rebinding has records to look for.
    pub(super) fn note_divisor(&mut self) {
        self.1 = true;
    }
    /// The locals both stores give a range, each with that range where it is the same in both and
    /// neither records points or a stride. Why one pass: a join asks this of every local, and most
    /// are as the other side has them.
    pub(super) fn shared_locals<'a>(
        &'a self,
        other: &'a Self,
    ) -> impl Iterator<Item = (BindingId, Option<Range>)> + 'a {
        self.0.iter().filter_map(|(slot, entry)| {
            let id = Locals::key(slot)?;
            let range = entry.range()?;
            let next = other.0.get(slot)?;
            let unrecorded = next.range()? == range
                && entry.points.is_none()
                && next.points.is_none()
                && entry.stride.is_none()
                && next.stride.is_none();
            Some((id, unrecorded.then_some(range)))
        })
    }
    pub(super) fn points_record(&self, id: BindingId) -> Option<&super::points::Points> {
        self.0.get(&Locals::slot(&id))?.points.as_ref()
    }
    pub(super) fn set_points_record(
        &mut self,
        id: BindingId,
        points: Option<super::points::Points>,
    ) {
        self.edit_local(id, |entry| entry.points = points);
    }
    /// Makes `points` the only point records.
    pub(super) fn replace_points(&mut self, points: HashMap<BindingId, super::points::Points>) {
        self.each_local(|_, entry| entry.points = None);
        for (id, record) in points {
            self.set_points_record(id, Some(record));
        }
    }
    pub(super) fn stride_record(&self, id: BindingId) -> Option<&super::stride::Stride> {
        self.0.get(&Locals::slot(&id))?.stride.as_ref()
    }
    pub(super) fn set_stride_record(
        &mut self,
        id: BindingId,
        stride: Option<super::stride::Stride>,
    ) {
        self.edit_local(id, |entry| entry.stride = stride);
    }
    /// Makes `classes` the only stride records, each against the range its local has now.
    pub(super) fn replace_strides(&mut self, classes: HashMap<BindingId, super::stride::Joined>) {
        self.each_local(|_, entry| entry.stride = None);
        for (id, joined) in classes {
            let slot = Locals::slot(&id);
            if let Some(entry) = self.0.get_mut(&slot)
                && let Some(hull) = entry.range()
            {
                entry.stride = Some(super::stride::Stride {
                    hull,
                    class: joined.class.unwrap_or(super::stride::EVERY_INTEGER),
                    divisor: joined.divisor,
                });
                self.1 |= joined.divisor.is_some();
            }
        }
    }
    /// Widen written locals to unknown; a loop consisting solely of
    /// single-bit-preserving writes may keep that relation, not fixed masks. The
    /// congruence is dropped with the range and pieces it was recorded against,
    /// because a later write re-records both from its own expression.
    pub(super) fn kill_locals(
        &mut self,
        written: &HashSet<BindingId>,
        broken: &HashSet<BindingId>,
    ) {
        self.each_local(|id, entry| {
            if written.contains(&id) {
                entry.bits = if broken.contains(&id) {
                    Bits::default()
                } else {
                    entry
                        .range()
                        .filter(|range| range.kind == IntegerKind::Number)
                        .map_or(entry.bits, |_| entry.word())
                        .only_single()
                };
                entry.value = None;
                entry.points = None;
                entry.stride = None;
            }
        });
    }
    fn edit_local(&mut self, id: BindingId, edit: impl FnOnce(&mut Entry)) {
        let slot = Locals::slot(&id);
        let entry = self.0.entry(slot.clone()).or_default();
        edit(entry);
        if entry.empty() {
            self.0.remove(&slot);
        }
    }
    fn each_local(&mut self, mut edit: impl FnMut(BindingId, &mut Entry)) {
        self.0.retain(|slot, entry| {
            if let Some(id) = Locals::key(slot) {
                edit(id, entry);
            }
            !entry.empty()
        });
    }
}

impl<'a, F: Family> View<'a, F> {
    pub(super) fn get(&self, key: &F::Key) -> Option<&'a Range> {
        self.value_ref(key)?.closed()
    }
    fn value_ref(&self, key: &F::Key) -> Option<&'a Bounds> {
        self.0.get(&F::slot(key))?.value.as_ref()?.whole()
    }
    /// What is known of the value, an open end included.
    pub(super) fn value(&self, key: &F::Key) -> Option<Bounds> {
        self.value_ref(key).copied()
    }
    pub(super) fn ordered(&self, key: &F::Key) -> Option<super::real_bounds::Ordered> {
        self.0.get(&F::slot(key))?.value?.ordered()
    }
    pub(super) fn bits(&self, key: &F::Key) -> Bits {
        self.0
            .get(&F::slot(key))
            .map_or_else(Bits::default, Entry::word)
    }
    /// The stored word constraint alone, rather than the bits an interval implies.
    pub(super) fn explicit_bits(&self, key: &F::Key) -> Bits {
        self.0
            .get(&F::slot(key))
            .map_or_else(Bits::default, |entry| entry.bits)
    }
    pub(super) fn facts(&self) -> impl Iterator<Item = (F::Key, Option<Range>, Bits)> + use<'a, F> {
        self.0
            .iter()
            .filter_map(|(slot, entry)| Some((F::key(slot)?, entry.range(), entry.word())))
    }
    pub(super) fn contains_key(&self, key: &F::Key) -> bool {
        self.get(key).is_some()
    }
    pub(super) fn iter(&self) -> impl Iterator<Item = (F::Key, &'a Range)> + use<'a, F> {
        self.0.iter().filter_map(|(slot, entry)| {
            Some((F::key(slot)?, entry.value.as_ref()?.whole()?.closed()?))
        })
    }
    pub(super) fn keys(&self) -> impl Iterator<Item = F::Key> + use<'a, F> {
        self.0
            .iter()
            .filter(|(_, entry)| entry.range().is_some())
            .filter_map(|(slot, _)| F::key(slot))
    }
}
impl<'a, F: Family> ViewMut<'a, F> {
    pub(super) fn set_ordered(&mut self, key: F::Key, value: super::real_bounds::Ordered) {
        let entry = self.0.entry(F::slot(&key)).or_default();
        if entry.value.is_none_or(|value| value.whole().is_none()) {
            entry.value = Some(Value::Ordered(value));
        }
    }
    pub(super) fn set_bits(&mut self, key: &F::Key, bits: Bits) {
        let slot = F::slot(key);
        if bits == Bits::default() && !self.0.contains_key(&slot) {
            return;
        }
        let entry = self.0.entry(slot.clone()).or_default();
        if entry.value.is_none_or(|value| {
            value
                .whole()
                .is_none_or(|whole| whole.kind() == IntegerKind::Number)
        }) {
            entry.bits = bits;
        }
        if entry.empty() {
            self.0.remove(&slot);
        }
    }
    /// A value can keep word facts without knowing whether its original Number
    /// was an integer. Join the two components independently.
    pub(super) fn join_values(&mut self, right: View<'_, F>) {
        self.0.retain(|slot, entry| {
            if F::key(slot).is_some() {
                if let Some(other) = right.0.get(slot) {
                    entry.bits = entry.word().join(other.word());
                    entry.value = entry.value.zip(other.value).and_then(|(a, b)| a.join(b));
                } else {
                    *entry = Entry::default();
                }
                if entry.range().is_none() {
                    entry.points = None;
                    entry.stride = None;
                }
            }
            !entry.empty()
        });
    }
    /// Invalidation must include slots that contain only a word fact.
    pub(super) fn retain_keys(&mut self, mut keep: impl FnMut(&F::Key) -> bool) {
        self.0
            .retain(|slot, _| F::key(slot).is_none_or(|key| keep(&key)));
    }
    pub(super) fn insert(&mut self, key: F::Key, range: Range) -> Option<Range> {
        let entry = self.0.entry(F::slot(&key)).or_default();
        let old = entry.range();
        entry.value = Some(Value::Whole(range.into()));
        // Why only the congruence: pieces and bits are re-derived against the new
        // hull by their readers, but a class recorded for another hull must not
        // survive a raw replacement; narrowing writers re-record it.
        if old.is_some_and(|old| old != range) {
            entry.stride = None;
        }
        old
    }
    /// Records what is known of the value, an open end included.
    pub(super) fn set_value(&mut self, key: F::Key, value: Bounds) {
        let entry = self.0.entry(F::slot(&key)).or_default();
        if entry.range() != value.closed().copied() {
            entry.stride = None;
        }
        entry.value = Some(Value::Whole(value));
    }
    pub(super) fn remove(&mut self, key: &F::Key) -> Option<Range> {
        let slot = F::slot(key);
        let entry = self.0.get_mut(&slot)?;
        let old = entry.range();
        entry.value = None;
        // Pieces and the congruence recorded against a range that is gone must not
        // apply to a later equal one.
        entry.points = None;
        entry.bits = Bits::default();
        entry.stride = None;
        if entry.empty() {
            self.0.remove(&slot);
        }
        old
    }
    pub(super) fn entry_or_insert(self, key: F::Key, range: Range) -> &'a mut Range {
        self.refine_or_insert(key, range, |_| {})
    }
    pub(super) fn retain(&mut self, mut keep: impl FnMut(&F::Key, &mut Range) -> bool) {
        self.0.retain(|slot, entry| {
            if let (Some(key), Some(mut range)) = (F::key(slot), entry.range()) {
                let old = range;
                if keep(&key, &mut range) {
                    if range != old {
                        entry.value = Some(Value::Whole(range.into()));
                    }
                    return !entry.empty();
                }
                entry.value = None;
                entry.bits = Bits::default();
                entry.points = None;
                entry.stride = None;
            }
            !entry.empty()
        });
    }
    /// Narrows the stored interval with `refine`, or stores `range` when there is none.
    pub(super) fn refine_or_insert(
        self,
        key: F::Key,
        range: Range,
        refine: impl FnOnce(&mut Range),
    ) -> &'a mut Range {
        let entry = self.0.entry(F::slot(&key)).or_default();
        let next = match entry.range() {
            Some(mut old) => {
                refine(&mut old);
                old
            }
            None => range,
        };
        if entry.range() != Some(next) {
            entry.value = Some(Value::Whole(next.into()));
        }
        let Some(Value::Whole(value)) = entry.value.as_mut() else {
            unreachable!("the interval was just stored")
        };
        value.span_mut()
    }
    /// Makes the family hold exactly what `source` holds.
    pub(super) fn replace_with(&mut self, source: View<'_, F>) {
        self.clear();
        for (key, range, bits) in source.facts() {
            if let Some(range) = range {
                self.insert(key.clone(), range);
            }
            self.set_bits(&key, bits);
        }
    }
    pub(super) fn clear(&mut self) {
        self.retain_keys(|_| false);
    }
}
