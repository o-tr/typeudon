//! The order of the keys of the objects of a record shape, read from every record of that shape
//! the lowered program makes. An object of a record shape is made by a record (an object literal),
//! and its keys keep the order the record wrote them in: a write to a property that is there
//! changes no key, and the stores that add a key or move one are the ones this file refuses.
//!
//! The contract `JSON.stringify` must meet for an object of a record shape is ECMAScript's
//! ordinary own-property order (ECMA-262 `OrdinaryOwnPropertyKeys`): array-index keys first in
//! ascending numeric order, then the other string keys in the order they were first added. A
//! record writes its keys in the order it lists them, and the array-index part is applied again
//! when a writer orders its properties (`integer_keys::order_keys`), so two records that differ
//! only in the relative order of array-index keys still write the same text. Presence is part of
//! the contract: a key the record lists with an unset presence is not a key of the object, so a
//! writer tests the presence of every optional property when it runs. What this file cannot
//! represent is a key sequence that depends on what ran after the record: a spread copies another
//! object's keys at the position it stands, and a store to a property the record left absent adds
//! the key at the end (a delete and store again likewise). Those shapes answer `KeyOrder::
//! Unavailable` and the writer refuses them through this query instead of deriving the answer
//! again. A widened layout includes every field of the records it holds, with a presence
//! test for a field that only some of them have. Its keys come from those same records.

use super::*;
use std::collections::HashSet;

/// The records of each shape, as the keys each writes in order, and the stores that could move a
/// key.
#[derive(Default)]
pub(super) struct ShapeFacts {
    /// Records the compiler builds field by field, in the order of the type, from the keys of
    /// another object: the copy of what another behaviour wrote, and an object rest. Their keys
    /// keep the order of that object, which is not the order the copy lists.
    pub copied: HashSet<h::ShapeId>,
    /// The checker merged every contributing record into the same internal layout.
    pub widened: HashSet<h::ShapeId>,
    records: HashMap<h::ShapeId, HashSet<Vec<h::FieldId>>>,
    /// A record that spreads another object: its keys are not the ones it lists.
    spreads: HashSet<h::ShapeId>,
    /// An exact copy preserves a static order, but a spread cannot supply a new tag.
    copies: HashSet<h::ShapeId>,
    /// The properties a store or an update writes.
    written: HashSet<(h::ShapeId, h::FieldId)>,
    /// The shapes whose presence of a property a store changes.
    presence_written: HashSet<h::ShapeId>,
    /// The names of the properties some `delete` removes (`ObjectFacts::deleted_names`).
    pub deleted_names: HashSet<String>,
    /// The properties a store gives something other than the literal `undefined`. A `delete` of
    /// such a property can move its key to the end.
    stored: HashSet<(h::ShapeId, h::FieldId)>,
    /// The properties some record of the shape lists with an unset presence.
    left_out: HashSet<(h::ShapeId, h::FieldId)>,
}

impl ShapeFacts {
    /// The facts of every expression the program runs: the functions, and the initializers
    /// outside them.
    pub(super) fn collect(
        functions: &HashMap<h::FunctionId, h::Function>,
        outside: &[&h::Expr],
    ) -> Self {
        let mut facts = Self::default();
        for function in functions.values() {
            h::visit::function(&mut facts, function);
        }
        for value in outside {
            h::visit::Visit::expr(&mut facts, value);
        }
        facts
    }

    /// The key order of the objects of `shape`: the single query every writer of such an object
    /// asks, so that the decision between one static order, one order per record (carried by
    /// `RecordTag`), and no representation is made once, from the records, spreads and presence
    /// stores collected here, and never from a literal's spelling. A shape no record of the
    /// program makes has the empty static order, vacuously: its objects can only arrive from
    /// outside the program's records, and the writer then uses the declared order.
    pub(super) fn key_order(&self, shape: h::ShapeId) -> KeyOrder {
        if self.copied.contains(&shape) {
            return KeyOrder::Copied;
        }
        if self.spreads.contains(&shape)
            || self.presence_written.contains(&shape)
            || (self.copies.contains(&shape) && !self.records.contains_key(&shape))
        {
            return KeyOrder::Unavailable;
        }
        let Some(records) = self.records.get(&shape) else {
            return KeyOrder::Static(Vec::new());
        };
        let mut sequences: Vec<Vec<h::FieldId>> = records.iter().cloned().collect();
        // Why sorted: the answer is a function of the sequences and not of the order a set lists
        // them in, so a writer's arms and a tag's indexes are stable across runs.
        sequences.sort();
        match linearize(sequences.iter().collect()) {
            // The one order every record agrees on. Keys that no record writes together may be
            // placed either way, as no object has both.
            Ok(order) => KeyOrder::Static(order),
            Err(_) if self.copies.contains(&shape) => KeyOrder::Unavailable,
            Err(_) => KeyOrder::Tagged(sequences),
        }
    }

    /// Orders that still describe the present keys after every possible write. A store of
    /// `undefined` adds a key too, so the JSON writer's set of non-undefined stores cannot
    /// bound these transitions. Treat any omitted or deleted slot as potentially restored,
    /// including through an alias. Array indices sort independently of insertion order.
    pub(super) fn record_keys(
        &self,
        shape: h::ShapeId,
        fields: &[crate::check::RecordField],
        for_in: bool,
    ) -> Result<KeyOrder> {
        use typeudon_frontend_registration::integer_keys::is_array_index;
        let mut order = self.key_order(shape);
        let Some(records) = self.records.get(&shape) else {
            typeudon_hir::bail_unsupported!(
                "the keys of this object are not known at compile time: no checked record allocation"
            );
        };
        typeudon_hir::ensure_supported!(
            !matches!(order, KeyOrder::Unavailable | KeyOrder::Copied)
                && records
                    .iter()
                    .flatten()
                    .all(|key| fields.iter().any(|f| f.identity == key.0)),
            "the keys of this object are not known at compile time: a record is copied or has unknown effects"
        );
        let mut has_tail = false;
        for field in fields {
            let key = h::FieldId(field.identity);
            let deleted = self.deleted_names.contains(&field.name);
            // The loop captures its list once. A deletion through an alias in the body
            // would require a fresh presence check before visiting each remaining key.
            typeudon_hir::ensure_supported!(
                !for_in || !deleted,
                "the keys of this object are not known at compile time: for-in may visit a deleted property"
            );
            if !deleted && records.iter().all(|sequence| sequence.contains(&key)) {
                continue;
            }
            // A construction tag alone says nothing about later insertions. A single order
            // survives removal and insertion exactly when the inserted string key is last.
            let KeyOrder::Static(keys) = &mut order else {
                typeudon_hir::bail_unsupported!(
                    "the keys of this object are not known at compile time: a record tag cannot track insertions"
                );
            };
            typeudon_hir::ensure_supported!(
                field.optional,
                "the keys of this object are not known at compile time: a required field may be absent"
            );
            if !is_array_index(&field.name) {
                let mut follows = keys.iter().skip_while(|id| **id != key).skip(1);
                typeudon_hir::ensure_supported!(
                    !has_tail
                        && follows.all(|id| fields
                            .iter()
                            .any(|f| f.identity == id.0 && is_array_index(&f.name))),
                    "the keys of this object are not known at compile time: a store can change insertion order"
                );
                has_tail = true;
            }
            keys.retain(|id| *id != key);
            keys.push(key);
        }
        Ok(order)
    }

    /// Fails unless every instance of the class layout `shape` holds its keys in the order the
    /// class declares its `names`. Why for every instance and not per object: which `delete`s
    /// ran on the object a site reads is a question of control flow and allocation, which the
    /// shared proof on the prepared program answers (`typeudon_analysis::record_order`). Why by
    /// name: a `delete` names the type it is written against, which need not be the class.
    pub(super) fn class_key_order<'n>(
        &self,
        shape: h::ShapeId,
        mut names: impl Iterator<Item = &'n str>,
    ) -> Result<()> {
        self.class_instances(shape)?;
        typeudon_hir::ensure_supported!(
            !self.presence_written.contains(&shape)
                && !names.any(|name| self.deleted_names.contains(name)),
            "the keys of this class instance are not known at compile time: the program deletes a property of that name, and storing it again would move its key to the end; assign `undefined` instead of deleting it"
        );
        Ok(())
    }

    /// A spread or a static view test assumes every declared key is present.
    /// Unlike a key listing, it does not consult each object's presence cells.
    pub(super) fn require_complete_class(&self, shape: h::ShapeId) -> Result<()> {
        typeudon_hir::ensure_supported!(
            !self.presence_written.contains(&shape),
            "the keys of this class instance are not known at compile time: an own property may have been deleted"
        );
        Ok(())
    }

    /// Fails unless the objects of the class layout `shape` are made by its class.
    pub(super) fn class_instances(&self, shape: h::ShapeId) -> Result<()> {
        typeudon_hir::ensure_supported!(
            !self.records.contains_key(&shape) && !self.copied.contains(&shape),
            "the keys of this class instance are not known at compile time: the program copies a property of the class, or writes an object of it as a literal"
        );
        Ok(())
    }

    /// The closed-view row writer has no declared-order fallback: every reachable
    /// layout needs an observed, complete sequence from its local allocations.
    pub(super) fn proves_closed_row_order(
        &self,
        shape: h::ShapeId,
        properties: &[crate::check::JsonProperty],
    ) -> bool {
        if self.widened.contains(&shape)
            || matches!(
                self.key_order(shape),
                KeyOrder::Unavailable | KeyOrder::Copied
            )
        {
            return false;
        }
        let Some(records) = self.records.get(&shape) else {
            return false;
        };
        let fields: HashSet<_> = properties
            .iter()
            .map(|property| h::FieldId(property.target.field))
            .collect();
        !records.is_empty()
            && fields.len() == properties.len()
            && fields
                .iter()
                .all(|field| !self.left_out(shape, *field) && !self.written(shape, *field))
            && records.iter().all(|sequence| {
                sequence.len() == fields.len()
                    && sequence.iter().copied().collect::<HashSet<_>>() == fields
            })
    }

    /// The stored properties, for a caller that knows their names.
    pub(super) fn stored(&self) -> impl Iterator<Item = (h::ShapeId, h::FieldId)> + '_ {
        self.stored.iter().copied()
    }

    /// Class layouts whose property a `delete` removes: the declared order of a class cannot say
    /// that the key moves to the end when stored again. A record layout needs no mark: its delete
    /// only leaves the key out, unless the property is also stored (`refuse_restored_keys`).
    pub(super) fn delete_stores(&mut self, shapes: impl IntoIterator<Item = h::ShapeId>) {
        self.presence_written.extend(shapes);
    }

    /// Refuses a property whose key a `delete` and a later store can move to the end, where neither
    /// a record nor a class lists it. Why by name: a `delete` names the type it is written against,
    /// which need not be the layout the object was made with. Why an object no
    /// record makes (a class instance) is refused for the `delete` alone: which stores can follow is
    /// not collected by name for a class.
    pub(super) fn refuse_restored_keys(
        &self,
        properties: &[crate::check::JsonProperty],
        stored_names: &HashSet<String, impl std::hash::BuildHasher>,
    ) -> Result<()> {
        for property in properties {
            let shape = property.target.shape;
            let deleted = self.deleted_names.contains(&property.name);
            if self.records.contains_key(&shape) {
                typeudon_hir::ensure_supported!(
                    !deleted || !stored_names.contains(&property.name),
                    "JSON.stringify of an object requires that no property is both deleted and stored"
                );
            } else {
                typeudon_hir::ensure_supported!(
                    !property.optional || !(deleted || self.presence_written.contains(&shape)),
                    "JSON.stringify of a class instance requires its optional properties not to be deleted and stored again"
                );
            }
            if let crate::check::JsonValueKind::Object(children) = &property.kind {
                self.refuse_restored_keys(children, stored_names)?;
            }
        }
        Ok(())
    }

    /// Whether some record of `shape` has no key for `field`, so that a store would add one.
    pub(super) fn left_out(&self, shape: h::ShapeId, field: h::FieldId) -> bool {
        self.left_out.contains(&(shape, field))
    }

    /// Whether a store writes the property: it may add the key or, with a `delete`, move it.
    pub(super) fn written(&self, shape: h::ShapeId, field: h::FieldId) -> bool {
        self.written.contains(&(shape, field))
    }
}

impl ShapeFacts {
    /// The receiver of a store that only removes a key or clears a value: the presence store of a
    /// `delete`, which changes the order of no other key, or a store of `undefined`, which is
    /// written but never puts a key in the text.
    fn removing_store<'e>(&mut self, expr: &'e h::Expr) -> Option<&'e h::Expr> {
        let write = expr.write()?;
        let value = write.stored?;
        match write.target {
            h::Place::Field {
                target,
                receiver: Some(receiver),
            } => match target {
                h::FieldTarget::ObjectPresence { effect, .. } => (*effect
                    == h::PropertyPresenceEffect::CheckedRecordDelete)
                    .then_some(&**receiver),
                h::FieldTarget::Object { shape, field } => {
                    let cleared =
                        h::constant::closed(value) == Some(h::constant::Constant::Undefined);
                    cleared.then(|| {
                        self.written.insert((*shape, *field));
                        &**receiver
                    })
                }
                h::FieldTarget::Builtin(_)
                | h::FieldTarget::MapSize(_)
                | h::FieldTarget::Behavior(_)
                | h::FieldTarget::Native(_)
                | h::FieldTarget::ArrayLength
                | h::FieldTarget::StringLength => None,
            },
            h::Place::Field { receiver: None, .. }
            | h::Place::Local(_)
            | h::Place::Module(_)
            | h::Place::Index { .. } => None,
        }
    }
}

/// The key order of the objects of one record shape, as `ShapeFacts::key_order` answers it. Why
/// the writer branches on this instead of asking for an order and catching its refusal: whether
/// the records disagree is a fact the tag is built from, and a shape whose keys are not those its
/// records list (a spread, or a store that changes a presence) must be refused by every writer
/// alike, including one that would only delegate the object to another writer.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum KeyOrder {
    /// One order of the keys serves every object of the shape.
    Static(Vec<h::FieldId>),
    /// No one order serves, so each object carries which sequence its record wrote
    /// (`RecordTag`), and the writer is a chain on that tag with one arm per sequence.
    Tagged(Vec<Vec<h::FieldId>>),
    /// The keys of an object are not the ones its record lists, so no sequence of the shape
    /// describes it.
    Unavailable,
    /// Some object of the shape copies the keys of another object (`ShapeFacts::copied`), whose
    /// order neither the type nor this program's records say.
    Copied,
}

/// The field that holds, in each object of a shape whose records disagree on the order of their
/// keys, the index of the key sequence its record wrote.
#[derive(Clone)]
pub(in crate::frontend) struct RecordTag {
    pub(in crate::frontend) field: h::FieldId,
    pub(super) sequences: Vec<Vec<h::FieldId>>,
}

impl RecordTag {
    pub(super) fn new(shape: h::ShapeId, sequences: Vec<Vec<h::FieldId>>) -> Self {
        // Why far above the positions of the source, where the identities of fields are.
        Self {
            field: h::FieldId(0xF000_0000 + shape.0),
            sequences,
        }
    }
}

/// Appends to every record of a tagged shape the index of its key sequence.
pub(in crate::frontend) struct TagRecords<'a> {
    pub(in crate::frontend) tags: &'a HashMap<h::ShapeId, RecordTag>,
    pub(in crate::frontend) next_expr: &'a mut u32,
}

impl h::visit_mut::VisitMut for TagRecords<'_> {
    fn expr(&mut self, expr: &mut h::Expr) {
        h::visit_mut::walk_expr(self, expr);
        let origin = expr.origin;
        let h::ExprKind::Record { shape, fields } = &mut expr.kind else {
            return;
        };
        let Some(tag) = self.tags.get(shape) else {
            return;
        };
        let keys: Vec<h::FieldId> = fields
            .iter()
            .enumerate()
            .filter_map(|(index, item)| match item {
                h::RecordItem::Field(field, _) if absent(fields.get(index + 1), *field) => None,
                h::RecordItem::Field(field, _) => Some(*field),
                _ => None,
            })
            .collect();
        let at = tag
            .sequences
            .iter()
            .position(|sequence| *sequence == keys)
            .expect("the record was counted when the sequences were read");
        let value = h::Expr {
            id: h::ExprId(*self.next_expr),
            origin,
            kind: h::ExprKind::Literal(h::Literal::Number(at as f64)),
        };
        *self.next_expr += 1;
        fields.push(h::RecordItem::Field(tag.field, value));
    }
}

/// Whether `next`, the item after the value of `field`, says the property is not there.
pub(super) fn absent(next: Option<&h::RecordItem>, field: h::FieldId) -> bool {
    matches!(
        next,
        Some(h::RecordItem::Presence(of, flag))
            if *of == field
                && matches!(flag.kind, h::ExprKind::Literal(h::Literal::Boolean(false)))
    )
}

impl h::visit::Visit for ShapeFacts {
    fn expr(&mut self, expr: &h::Expr) {
        if let h::ExprKind::Record { shape, fields } = &expr.kind {
            // A complete copy between identical layouts introduces no new key sequence.
            // Combining it with another property could move keys, and a tagged layout
            // would need to propagate the source tag as well.
            if let [
                h::RecordItem::Spread {
                    shape: source,
                    fields: mapping,
                    ..
                },
            ] = fields.as_slice()
                && source == shape
                && mapping.iter().all(|(from, to)| from == to)
            {
                self.copies.insert(*shape);
                h::visit::walk_expr(self, expr);
                return;
            }
            let mut keys = Vec::new();
            for (index, item) in fields.iter().enumerate() {
                match item {
                    // Why a property the record leaves out is no key: the literal lists it last
                    // with an unset presence, and an object that lacks it writes no key for it.
                    h::RecordItem::Field(field, _) if absent(fields.get(index + 1), *field) => {
                        self.left_out.insert((*shape, *field));
                    }
                    h::RecordItem::Field(field, _) => keys.push(*field),
                    // Whether an optional property is there is read from the object when the text
                    // is made, and the key it takes is that of its `Field`.
                    h::RecordItem::Presence(..) => {}
                    h::RecordItem::Spread { .. } => {
                        self.spreads.insert(*shape);
                    }
                }
            }
            self.records.entry(*shape).or_default().insert(keys);
        }
        if let Some(receiver) = self.removing_store(expr) {
            h::visit::Visit::expr(self, receiver);
            return;
        }
        h::visit::walk_expr(self, expr);
    }

    fn place(&mut self, place: &h::Place) {
        if let h::Place::Field { target, .. } = place {
            match target {
                h::FieldTarget::Object { shape, field } => {
                    self.written.insert((*shape, *field));
                    self.stored.insert((*shape, *field));
                }
                h::FieldTarget::ObjectPresence { shape, .. } => {
                    self.presence_written.insert(*shape);
                }
                _ => {}
            }
        }
        h::visit::walk_place(self, place);
    }
}

/// One order of the keys that agrees with every sequence: a key that is before another in one
/// sequence is before it in the result. Keys that no sequence writes together may be placed either
/// way, as no object has both. Why the sequences are sorted: the result is a function of the
/// sequences and not of the order a set lists them in.
pub(super) fn linearize(mut sequences: Vec<&Vec<h::FieldId>>) -> Result<Vec<h::FieldId>> {
    sequences.sort();
    let mut fields: Vec<h::FieldId> = Vec::new();
    for sequence in &sequences {
        for field in *sequence {
            if !fields.contains(field) {
                fields.push(*field);
            }
        }
    }
    let mut before: HashSet<(h::FieldId, h::FieldId)> = HashSet::new();
    for sequence in &sequences {
        for (index, earlier) in sequence.iter().enumerate() {
            for later in &sequence[index + 1..] {
                typeudon_hir::ensure_supported!(
                    !before.contains(&(*later, *earlier)),
                    "JSON.stringify of an object requires its records to write the same keys in the same order"
                );
                before.insert((*earlier, *later));
            }
        }
    }
    let mut order = Vec::new();
    while !fields.is_empty() {
        let Some(next) = fields.iter().position(|field| {
            fields
                .iter()
                .all(|other| other == field || !before.contains(&(*other, *field)))
        }) else {
            typeudon_hir::bail_unsupported!(
                "JSON.stringify of an object requires its records to write the same keys in the same order"
            );
        };
        order.push(fields.remove(next));
    }
    Ok(order)
}
