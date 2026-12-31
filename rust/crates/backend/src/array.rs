use super::*;
use typeudon_analysis::array_layout::{ArrayStorageDensity, UnsetSlots};
use typeudon_analysis::exceptions::SPARSE_INDEX_LIMIT as MAX_SPARSE_INDEX;
use typeudon_analysis::fault_contracts;
use typeudon_externs::KnownExtern;
use typeudon_hir::literals::{NegativeZero, int32_value};
use typeudon_hir::{ElementProof, IndexPresence};
mod concat;
mod constant_literal;
mod growth;
mod jagged;
mod properties;
mod splice;
mod state;
use state::slot_state_kind;
mod system_copy;

// Aliases share a stable descriptor; backing storage may change independently.
#[derive(Clone, Copy)]
pub(super) struct ArrayDescriptor {
    slot: SlotId,
    element: ArrayElementKind,
    density: ArrayDensity,
    /// The cell that says a store has gone past the end of an array, for an array that has no
    /// hole until one has: its presence flags are read only then.
    grown: Option<SlotId>,
}
impl ArrayDescriptor {
    /// What an insertion may hold: a sparse array also takes `undefined` as a hole. An array of
    /// null holes takes `null` at any density, because inside its length an unset presence flag
    /// is the stored `null` and a row read from an outer array carries no density to say so.
    fn admitted(self) -> ValueType {
        store_fit::array_admitted_type(self.element, self.density)
    }
    fn from_value(value: Value) -> Result<Self> {
        receivers::PresentCarrier::Array.require_present(value.ty)?;
        let Some(PayloadKind::Array(element)) = value.ty.payload else {
            return Err(crate::refusals::RuleId::ArrayReferenceRequired.error());
        };
        Ok(Self {
            slot: value.slot(),
            element,
            density: value.density(),
            grown: None,
        })
    }
}
/// Plain copies of the three descriptor cells of the array an instance of a fixed-cell class holds in
/// a field (`analysis::shadow_fields`). Every write of a descriptor cell of that array writes its
/// copy too, and a store of the field copies the descriptor again, so a read takes the copy and
/// costs no `Object[]` read.
///
/// Why the copies follow a read (`alias_descriptor_shadow`) and not only the field's own cell: the
/// backend reads a field into a cell of its own before it indexes it, and a growth through that cell
/// must reach the copies.
#[derive(Clone, Copy)]
pub(super) struct DescriptorShadow {
    /// The cell of the field itself.
    pub(super) owner: SlotId,
    /// `None` where only the length is kept.
    pub(super) backing: Option<SlotId>,
    pub(super) length: SlotId,
    /// `None` for a flag-free array.
    pub(super) presence: Option<SlotId>,
    /// Whether `length` alone holds the length and the descriptor's cell is stale until a
    /// `return` hands the array out (`analysis::length_owned`).
    pub(super) owns_length: bool,
}
/// The physical storage of an array at its allocation before any spread can widen it.
pub(super) fn literal_density(
    layout: &analysis::array_layout::Analysis,
    id: ExprId,
) -> ArrayDensity {
    if layout.sparse_allocation(id) {
        ArrayDensity::Sparse
    } else {
        ArrayDensity::Dense
    }
}

/// Coverage may change the density of a reference read without changing the descriptor.
pub(super) fn reference_covered(
    layout: &analysis::array_layout::Analysis,
    expression: ExprId,
    ty: ValueType,
) -> bool {
    matches!(ty.payload, Some(PayloadKind::Array(element)) if element.is_reference())
        && layout.covered_at(expression)
}

/// The descriptor and returned density after appending a spread.
fn literal_spread_density(
    kind: ArrayElementKind,
    mut descriptor: ArrayDensity,
    mut result: ArrayDensity,
    source: ArrayDensity,
    validating: bool,
) -> (ArrayDensity, ArrayDensity) {
    if !validating && Emitter::presence_free_kind(kind) {
        // Once a fresh descriptor is dynamic, a later spread cannot relabel it Sparse
        // without actually creating flags.
        if descriptor == ArrayDensity::Dense && source != ArrayDensity::Dense {
            descriptor = ArrayDensity::Unknown;
        }
        result = descriptor;
    } else if result != ArrayDensity::Dense || source != ArrayDensity::Dense {
        // Reference/nullable carriers keep flags; symbolic validation uses a placeholder.
        result = ArrayDensity::Sparse;
    }
    (descriptor, result)
}

impl Emitter<'_> {
    /// Notes that the cell `read`, just made for one read of `source`, holds the array `source` holds.
    ///
    /// Why the reads of a binding (`snapshot`) and of a field (`load_object_field`) call this and not
    /// every copy: code is emitted in another order than it runs, so only a cell with a single writer
    /// is known to hold the array of the last copy emitted. The arms of a selection share one cell.
    pub(super) fn alias_descriptor_shadow(&mut self, source: SlotId, read: SlotId) {
        if let Some(shadow) = self.descriptor_shadows.get(&source).copied() {
            self.descriptor_shadows.insert(read, shadow);
        }
    }
    /// Ends the alias of a cell that a copy overwrites. The owner keeps its copies: whoever
    /// replaces its array refreshes them.
    pub(super) fn forget_descriptor_alias(&mut self, destination: SlotId) {
        if self
            .descriptor_shadows
            .get(&destination)
            .is_some_and(|shadow| shadow.owner != destination)
        {
            self.descriptor_shadows.remove(&destination);
        }
    }
    /// Gives the array held in the cell `owner` plain copies of its descriptor cells, filled from
    /// the array it holds now.
    pub(super) fn shadow_descriptor(
        &mut self,
        owner: SlotId,
        element: ArrayElementKind,
        density: ArrayDensity,
    ) {
        let backing = self.heap_cell("shadow_backing", &backing_type_name(element));
        let length = self.heap_cell("shadow_length", "SystemInt32");
        let presence = self.keeps_presence_cell(element, density).then(|| {
            self.heap_cell(
                "shadow_presence",
                &backing_type_name(slot_state_kind(element)),
            )
        });
        self.descriptor_shadows.insert(
            owner,
            DescriptorShadow {
                owner,
                backing: Some(backing),
                length,
                presence,
                owns_length: false,
            },
        );
        self.refresh_descriptor_shadow(owner);
    }
    /// Keeps the length of the array the local cell `owner` holds in a typed cell, so a push or a
    /// pop boxes nothing.
    pub(super) fn own_array_length(&mut self, owner: SlotId) {
        let length = self.heap_cell("shadow_length", "SystemInt32");
        self.descriptor_shadows.insert(
            owner,
            DescriptorShadow {
                owner,
                backing: None,
                length,
                presence: None,
                owns_length: true,
            },
        );
        self.refresh_descriptor_shadow(owner);
    }
    /// Writes an owned length back into the descriptor in `array`, before the array leaves.
    pub(super) fn publish_array_length(&mut self, array: SlotId) {
        if let Some(shadow) = self.descriptor_shadows.get(&array).copied()
            && shadow.owns_length
        {
            let index = self.int32_literal(1);
            self.descriptor_set(array, index.0, shadow.length);
        }
    }
    /// Copies the descriptor of the array that the field cell `owner` now holds into its copies.
    pub(super) fn refresh_descriptor_shadow(&mut self, owner: SlotId) {
        let Some(shadow) = self.descriptor_shadows.get(&owner).copied() else {
            return;
        };
        for (index, cell) in [
            (0, shadow.backing),
            (1, Some(shadow.length)),
            (2, shadow.presence),
        ] {
            if let Some(cell) = cell {
                let index = self.int32_literal(index);
                self.abi_descriptor_get(owner, index.0, cell);
            }
        }
    }
}
/// The physical ABI name of a descriptor's backing, also used by its shadow cell and
/// the typed key of the empty-backing cache. Logical element kinds may name one type.
pub(super) fn backing_type_name(element: ArrayElementKind) -> String {
    format!("{}Array", element.udon_type())
}

#[derive(Clone, Copy)]
struct ArrayBacking {
    slot: SlotId,
    element: ArrayElementKind,
}
impl ArrayBacking {
    fn udon_type(self) -> String {
        backing_type_name(self.element)
    }
}
// Backing replacement publishes payload and presence together after both copies.
#[derive(Clone, Copy)]
struct ArrayStorage {
    payload: ArrayBacking,
    /// `None` for a flag-free array or when dynamic presence is handled separately.
    presence: Option<ArrayBacking>,
}
impl ArrayStorage {
    /// The backings that move together, one place at a time.
    fn backings(self) -> impl Iterator<Item = ArrayBacking> {
        [Some(self.payload), self.presence].into_iter().flatten()
    }
    /// The presence of an array whose elements may be absent, which always has some.
    fn flags(self) -> ArrayBacking {
        self.presence
            .expect("an array that may hold absent elements keeps presence cells")
    }
}
/// Whether the value is an array whose elements live in an Int32 backing.
pub(super) fn int32_backed(value: Value) -> bool {
    !value.ty.nullable()
        && value.ty.payload == Some(PayloadKind::Array(ArrayElementKind::Int32Number))
}
/// How a `for-of` walk reads each element.
#[derive(Clone, Copy)]
struct ForOfElement {
    hole_free: bool,
    /// The binding keeps the element's Int32 cell.
    int32: bool,
}

// Both supported iterables retain one captured reference, but yield different
// typed values and use distinct host operations.
#[derive(Clone, Copy)]
enum IterableValue {
    Array(ArrayDescriptor),
    List(SlotId),
    /// A `UdonList`: its size and items are read on every step, as `push` in the body changes them.
    Udon(SlotId, NativeArrayKind),
    External(Value, InspectorElement),
    /// A typed array: its length is fixed, and each element is read when its turn comes.
    Typed(Value),
    /// A string, iterated by code point: a high surrogate followed by a low one is one element.
    Text(ScalarValue),
    /// The keys (or values) of a Map whose body only sets: the key list is counted again at every
    /// step, so a key the body appends is visited and an update of a key is not a revisit.
    Map {
        kind: MapType,
        projection: MapProjection,
        keys: Value,
        dictionary: Option<Value>,
    },
}
impl IterableValue {
    fn from_value(value: Value) -> Result<Self> {
        if let Some(PayloadKind::ExternalArray(element, _)) = value.ty.payload {
            return Ok(Self::External(value, element));
        }
        if let Some(PayloadKind::List(kind)) = value.ty.payload
            && !value.ty.nullable()
        {
            return Ok(Self::Udon(value.slot(), kind));
        }
        if value.ty == ValueType::native(NativeKind::List) {
            return Ok(Self::List(value.slot()));
        }
        if let Some(PayloadKind::TypedArray(kind)) = value.ty.payload
            && value.ty == ValueType::typed_array(kind)
        {
            return Ok(Self::Typed(value));
        }
        if value.ty == ValueType::plain(ScalarKind::String) {
            return Ok(Self::Text(value.plain()?));
        }
        if !(matches!(value.ty.payload, Some(PayloadKind::Array(_)))) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ForOfOverThisValueIsUnsupported,
                format_args!(
                    "for-of over this value is unsupported: it iterates arrays and Inspector arrays, not another iterable"
                ),
            ));
        };
        Ok(Self::Array(ArrayDescriptor::from_value(value)?))
    }
    fn element_type(self) -> ValueType {
        match self {
            Self::Array(array) => ValueType {
                undefined: array.element.stores_undefined()
                    || array.density != ArrayDensity::Dense && !array.element.null_holes(),
                ..array.element.value_type()
            },
            Self::List(_) => ValueType::native(NativeKind::Token),
            Self::Udon(_, kind) => ValueType::plain(kind.element()),
            Self::External(_, element) => element.value_type(),
            Self::Typed(_) => ValueType::plain(ScalarKind::Number),
            Self::Text(_) => ValueType::plain(ScalarKind::String),
            Self::Map {
                kind, projection, ..
            } => match projection {
                MapProjection::Keys => kind.key_type(),
                MapProjection::Values => kind.value_type(),
            },
        }
    }
}

impl ArrayPlace {
    /// A store that may land on the length: the place is not readable before it is written.
    pub(super) fn may_append(&self) -> bool {
        matches!(self, Self::Element(element) if element.appends)
    }
}

#[derive(Clone, Copy)]
pub(super) enum ArrayPlace {
    NativeArray(super::native_array::NativeArrayPlace),
    TypedArray(super::typed_array::TypedArrayPlace),
    Element(ArrayElement),
    Property {
        array: ArrayDescriptor,
        key: ScalarValue,
    },
    /// A key that no analysis shows to be an array index inside the array: an array index
    /// reads and stores an element (a store past the end extends the array), any other number is
    /// an own property.
    Dynamic {
        array: ArrayDescriptor,
        key: ScalarValue,
        facts: properties::KeyFacts,
    },
    /// A Number key that may be `undefined`, which is the own property `"undefined"` and never an
    /// element; any other key is a dynamic one.
    Optional {
        array: ArrayDescriptor,
        key: Value,
    },
}

#[derive(Clone, Copy)]
pub(super) struct ArrayElement {
    array: ArrayDescriptor,
    index: integer::Int32Value,
    proven_present: bool,
    /// The index is proven below the length at the read. A sparse read still needs its
    /// presence flag; an unset flag represents `null` for null holes, otherwise `undefined`.
    inside: bool,
    /// The store is at or below the length of the array, so it extends the array by one
    /// element where it lands on the length.
    appends: bool,
}

/// What a search for the literal `undefined` matches.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UndefinedMatch {
    /// Any unset flag, a hole included (`includes`).
    Unset,
    /// A stored `undefined` only (`indexOf`, `lastIndexOf`).
    Stored(UnsetSlots),
}

impl Emitter<'_> {
    pub(super) fn copy_native_array_to_array(
        &mut self,
        source: Value,
        kind: NativeArrayKind,
        density: ArrayDensity,
    ) -> Result<Value> {
        ensure!(
            source.ty == ValueType::native_array(kind),
            "conversion requires the matching native array"
        );
        let length = self.native_array_length_int32(source)?;
        let mut result = self.allocate(ValueType::array_from_native(kind));
        result.array_density = density;
        result.array_bounds = ArrayBounds::length(source.array_bounds.minimum_len());
        let descriptor = ArrayDescriptor::from_value(result)?;
        self.initialize_array(descriptor, length);
        let storage = self.array_storage(descriptor)?;
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[source.slot(), storage.payload.slot, length.0],
        );
        if let Some(presence) = storage.presence {
            self.mark_all_present(presence.slot, length);
        }
        Ok(result)
    }
    /// A `(string | null)[]` from a native string array: a null element is an unset presence
    /// flag, which reads as `null`. Why flags and not null payloads: the element of an array of
    /// null holes is read as a present string where its flag is set.
    pub(super) fn copy_native_array_to_nullable_array(&mut self, source: Value) -> Result<Value> {
        ensure!(
            source.ty == ValueType::native_array(NativeArrayKind::String),
            "conversion requires a native string array"
        );
        let ty = ValueType::array(ArrayElementKind::NullHoles(ScalarKind::String));
        let length = self.native_array_length_int32(source)?;
        let mut result = self.allocate(ty);
        result.array_density = ArrayDensity::Sparse;
        let descriptor = ArrayDescriptor::from_value(result)?;
        self.initialize_array(descriptor, length);
        let storage = self.array_storage(descriptor)?;
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[source.slot(), storage.payload.slot, length.0],
        );
        let flags = storage.flags().slot;
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.0);
        let head = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let element = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringArrayGet.signature(),
            &[source.slot(), index.0],
            element.slot,
        );
        let null = self.null_object();
        let is_null = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[element.slot, null],
            is_null.slot,
        );
        let present = self.temporary(ScalarKind::Boolean);
        let signature = unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?
            .expect("Boolean negation signature");
        self.abi_extern(&signature, &[is_null.slot], present.slot);
        self.abi_void(
            KnownExtern::BooleanArraySet.signature(),
            &[flags, index.0, present.slot],
        );
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(result)
    }
    // A typed array setter takes a null of its element type, not a null Object slot.
    fn null_array_element(&mut self, element: ArrayElementKind) -> SlotId {
        let null = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__null_element_{}", null.0),
            ty: element.udon_type().into(),
            initializer: None,
        });
        null
    }
    /// The native string array of a `(string | null)[]`, with a null element at every position the
    /// array holds no string: its unset flags.
    pub(super) fn copy_nullable_array_to_native_array(&mut self, source: Value) -> Result<Value> {
        ensure!(
            source.ty == ValueType::array(ArrayElementKind::NullHoles(ScalarKind::String)),
            "native array copy requires a present array of strings or null"
        );
        let array = ArrayDescriptor::from_value(source)?;
        let payload = self.array_backing(array);
        let positions = self.copy_backing_to_native(array, payload, NativeArrayKind::String);
        if array.density == ArrayDensity::Dense {
            return Ok(positions);
        }
        let presence = self
            .array_presence_cell(array)?
            .expect("null holes keep flags");
        let length = self.array_logical_length(array);
        let null = self.null_array_element(array.element);
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.0);
        let head = self.label();
        let next = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let held = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::BooleanArrayGet.signature(),
            &[presence.slot, index.0],
            held.slot,
        );
        let clear = self.label();
        self.push(held.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(clear));
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&clear);
        self.abi_void(
            KnownExtern::StringArraySet.signature(),
            &[positions.slot(), index.0, null],
        );
        self.mark(&next);
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        Ok(positions)
    }
    /// Writes `true` into the first `length` cells of the presence array `presence`.
    fn mark_all_present(&mut self, presence: SlotId, length: integer::Int32Value) {
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        let present = self.literal(ScalarKind::Boolean, "true".into());
        self.copy(zero.0, index.0);
        let head = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.abi_void(
            KnownExtern::BooleanArraySet.signature(),
            &[presence, index.0, present.slot],
        );
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
    }
    pub(super) fn copy_array_to_native(
        &mut self,
        source: Value,
        kind: NativeArrayKind,
        hole_free: bool,
    ) -> Result<Value> {
        ensure!(
            Some(source.ty) == kind.copy_source_type(),
            "native array copy requires the matching present array"
        );
        if self.mode.validating && source.density() == ArrayDensity::Unknown {
            self.defer(ProofRule::NativeCopyDensity);
        } else {
            if !(source.density() == ArrayDensity::Dense || hole_free) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::NativeArrayCopyRequiresADenseArray,
                    format_args!(
                        "native array copy requires a dense array without holes or undefined"
                    ),
                ));
            };
        }
        self.copy_array_elements_to_native(source, kind)
    }
    /// The fixed array of the array's positions, at any density: a hole's position holds whatever
    /// its payload cell does, which only `copy_array_presence_to_native` tells from an element.
    pub(super) fn copy_array_elements_to_native(
        &mut self,
        source: Value,
        kind: NativeArrayKind,
    ) -> Result<Value> {
        ensure!(
            source.ty == ValueType::array(ArrayElementKind::Scalar(kind.element())),
            "native array copy requires the matching present array"
        );
        let array = ArrayDescriptor::from_value(source)?;
        let payload = self.array_backing(array);
        let mut result = self.copy_backing_to_native(array, payload, kind);
        result.array_bounds = ArrayBounds::length(source.array_bounds.minimum_len());
        Ok(result)
    }
    /// The fixed array of the array's positions with the element default at every position that
    /// holds no element. Why not `copy_array_elements_to_native`: its holes keep their payload
    /// cell, which may still hold an element that `pop` or a shrunk length removed, and a reader
    /// that has no presence array takes that cell for an element.
    pub(super) fn copy_array_positions_to_native(
        &mut self,
        source: Value,
        kind: NativeArrayKind,
    ) -> Result<Value> {
        let positions = self.copy_array_elements_to_native(source, kind)?;
        if source.density() == ArrayDensity::Dense {
            return Ok(positions);
        }
        let array = ArrayDescriptor::from_value(source)?;
        let dynamic = self.presence_is_dynamic(array);
        let skipped = self.label();
        let presence = if dynamic {
            // Why a test: an array of unknown layout keeps no cell when it keeps no flag, and
            // every position inside its length holds an element then.
            let presence = self.descriptor_presence(array);
            self.jump_if_null(presence.slot, skipped);
            presence
        } else {
            match self.array_presence_cell(array)? {
                Some(presence) => presence,
                None => return Ok(positions),
            }
        };
        let length = self.array_logical_length(array);
        let default = self.temporary(kind.element());
        let element = kind.element().udon_type();
        let array_type = format!("{element}Array");
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.0);
        let head = self.label();
        let next = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let held = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::BooleanArrayGet.signature(),
            &[presence.slot, index.0],
            held.slot,
        );
        let clear = self.label();
        self.push(held.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(clear));
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&clear);
        self.abi_void(
            &typeudon_externs::signature(
                &array_type,
                "Set",
                &["SystemInt32", element],
                "SystemVoid",
            ),
            &[positions.slot(), index.0, default.slot],
        );
        self.mark(&next);
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        self.mark(&skipped);
        Ok(positions)
    }
    /// Jumps to `target` when the object in `slot` is null.
    fn jump_if_null(&mut self, slot: SlotId, target: LabelId) {
        let null = self.null_object();
        let is_null = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[slot, null],
            is_null.slot,
        );
        let stay = self.label();
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(stay));
        self.buffer.code.push(Instruction::Jump(target));
        self.mark(&stay);
    }
    /// The fixed Boolean array that says which positions of the array hold an element.
    pub(super) fn copy_array_presence_to_native(&mut self, source: Value) -> Result<Value> {
        let array = ArrayDescriptor::from_value(source)?;
        // Why a null array for a lean one: `array_from_copied` reads a missing presence array as
        // every position holding an element, which is what a lean array holds.
        if self.presence_is_dynamic(array) {
            let result = self.allocate(ValueType::native_array(NativeArrayKind::Boolean));
            let null = self.null_object();
            self.copy(null, result.slot());
            let cell = self.descriptor_presence(array);
            let end = self.label();
            self.jump_if_null(cell.slot, end);
            let copied = self.copy_backing_to_native(array, cell, NativeArrayKind::Boolean);
            self.copy(copied.slot(), result.slot());
            self.mark(&end);
            return Ok(result);
        }
        let Some(presence) = self.array_presence_cell(array)? else {
            let result = self.allocate(ValueType::native_array(NativeArrayKind::Boolean));
            let null = self.null_object();
            self.copy(null, result.slot());
            return Ok(result);
        };
        Ok(self.copy_backing_to_native(array, presence, NativeArrayKind::Boolean))
    }
    fn copy_backing_to_native(
        &mut self,
        array: ArrayDescriptor,
        backing: ArrayBacking,
        kind: NativeArrayKind,
    ) -> Value {
        let array_type = format!("{}Array", kind.element().udon_type());
        self.copy_backing(array, backing, ValueType::native_array(kind), &array_type)
    }
    fn copy_backing(
        &mut self,
        array: ArrayDescriptor,
        backing: ArrayBacking,
        ty: ValueType,
        array_type: &str,
    ) -> Value {
        let length = self.array_logical_length(array);
        let result = self.allocate(ty);
        self.abi_extern(
            &typeudon_externs::signature(array_type, "ctor", &["SystemInt32"], array_type),
            &[length.0],
            result.slot(),
        );
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[backing.slot, result.slot(), length.0],
        );
        result
    }
    /// The `SystemObjectArray` of the positions of an array of host references.
    pub(super) fn copy_array_elements_to_boxed(&mut self, source: Value) -> Result<Value> {
        ensure!(
            matches!(
                source.ty.payload,
                Some(PayloadKind::Array(
                    ArrayElementKind::External(_) | ArrayElementKind::NullableExternal(_)
                ))
            ),
            "boxed array copy requires an array of host references"
        );
        // Why not carried: the callee's array of references is dense, so a hole made by
        // `new Array<T>(length)` would read as `null` there and as `undefined` in JavaScript.
        if !(source.density() != ArrayDensity::Sparse) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AnArrayOfObjectsMadeByNew,
                format_args!(
                    "an array of objects made by `new Array<T>(length)` or written past its end has holes and cannot be passed to another behaviour; build it with `push` or an array literal"
                ),
            ));
        };
        let array = ArrayDescriptor::from_value(source)?;
        let payload = self.array_backing(array);
        let ty = ValueType::native(NativeKind::External(ExternalType(&BOXED_ARRAY)));
        Ok(self.copy_backing(array, payload, ty, BOXED_ARRAY.udon))
    }
    /// The array that `copy_array_elements_to_boxed` and `copy_array_presence_to_native` copied.
    pub(super) fn copy_boxed_arrays_to_array(
        &mut self,
        elements: Value,
        presence: Value,
        element: ArrayElementKind,
    ) -> Result<Value> {
        ensure!(
            elements.ty == ValueType::native(NativeKind::External(ExternalType(&BOXED_ARRAY)))
                && presence.present().ty == ValueType::native_array(NativeArrayKind::Boolean),
            "conversion requires the matching boxed and presence arrays"
        );
        let length = self.int32_temporary();
        self.abi_extern(
            KnownExtern::ObjectLength.signature(),
            &[elements.slot()],
            length.0,
        );
        self.array_from_copied(ValueType::array(element), elements, presence, length)
    }
    /// The array that `copy_array_elements_to_native` and `copy_array_presence_to_native` copied:
    /// a fresh one with the same length, elements and holes.
    pub(super) fn copy_native_arrays_to_array(
        &mut self,
        elements: Value,
        presence: Value,
        kind: NativeArrayKind,
    ) -> Result<Value> {
        ensure!(
            elements.ty == ValueType::native_array(kind)
                && presence.present().ty == ValueType::native_array(NativeArrayKind::Boolean),
            "conversion requires the matching native arrays"
        );
        let length = self.native_array_length_int32(elements)?;
        self.array_from_copied(
            ValueType::array(ArrayElementKind::Scalar(kind.element())),
            elements,
            presence,
            length,
        )
    }
    fn array_from_copied(
        &mut self,
        ty: ValueType,
        elements: Value,
        presence: Value,
        length: integer::Int32Value,
    ) -> Result<Value> {
        let mut result = self.allocate(ty);
        // Why dense for references: the storage class of a held array of references is checked
        // to be dense, and an element that is `undefined` is an unset flag inside the length.
        let element_is_reference = matches!(
            ty.payload,
            Some(PayloadKind::Array(element)) if element.is_reference()
        );
        result.array_density = if element_is_reference {
            ArrayDensity::Dense
        } else {
            ArrayDensity::Sparse
        };
        let descriptor = ArrayDescriptor::from_value(result)?;
        self.initialize_array(descriptor, length);
        let storage = self.array_storage(descriptor)?;
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[elements.slot(), storage.payload.slot, length.0],
        );
        // Why a missing presence array means every position holds an element: a caller that
        // does not know it (an UdonSharp call through a generated stub writes the positions
        // variable only) passes a hole-free array.
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[presence.slot(), null],
            absent.slot,
        );
        let copied = self.label();
        let done = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(copied));
        self.mark_all_present(storage.flags().slot, length);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&copied);
        self.abi_void(
            KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            &[presence.slot(), storage.flags().slot, length.0],
        );
        self.mark(&done);
        Ok(result)
    }
    /// Whether the index range puts a whole number from zero below the limit.
    fn index_below(&self, index: ScalarValue, expression: &Expr, limit: usize) -> bool {
        if index.kind != ScalarKind::Number {
            return false;
        }
        self.facts
            .integer_ranges
            .get(expression.id)
            .is_some_and(|range| range.array_index() && (range.max as usize) < limit)
    }
    /// Whether `key` is a Number that may be `undefined` and cannot be `null`.
    fn optional_number_key(key: Value) -> bool {
        key.ty.undefined
            && !key.ty.null
            && key.ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
    }
    /// Consume the actual evaluated canonical decimal String, not the Number that
    /// once produced it. Ordinary array index checks and the text slot are unchanged.
    fn array_index_operand(&mut self, expression: &Expr) -> Result<Value> {
        let key = self.expression(expression)?;
        if key.ty != ValueType::plain(ScalarKind::String)
            || !self.facts.index_text.holds(expression.id)
        {
            return Ok(key);
        }
        let text = key.plain()?;
        let parsed = self.int32_temporary();
        self.abi_extern(KnownExtern::Int32Parse.signature(), &[text.slot], parsed.0);
        Ok(self.int32_temporary_number(parsed).into())
    }

    /// All ordinary scalar array index consumers require a Number carrier after
    /// the common exact text conversion. An unproved key is an intentional refusal.
    fn numeric_array_index(index: ScalarValue) -> Result<ScalarValue> {
        if index.kind != ScalarKind::Number {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ArrayIndexMustBeANumber,
                format_args!("array index must be a number"),
            ));
        }
        Ok(index)
    }

    pub(super) fn array_element(
        &mut self,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> Result<ArrayPlace> {
        let value = self.array_operand(array_expression)?;
        if matches!(value.ty.payload, Some(PayloadKind::NativeArray(_))) {
            return self
                .native_array_place(value, array_expression, index_expression)
                .map(ArrayPlace::NativeArray);
        }
        if matches!(value.ty.payload, Some(PayloadKind::TypedArray(_))) {
            return self
                .typed_array_place(value, array_expression, index_expression)
                .map(ArrayPlace::TypedArray);
        }
        let array = ArrayDescriptor::from_value(value)?;
        let key = self.array_index_operand(index_expression)?;
        if Self::optional_number_key(key) {
            if !(properties::dynamic_index_admitted(array)) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AStoreAtAKeyThatMay,
                    format_args!(
                        "a store at a key that may be undefined needs an array that can hold own properties"
                    ),
                ));
            };
            return Ok(ArrayPlace::Optional { array, key });
        }
        let index = Self::numeric_array_index(key.plain()?)?;
        // A write exactly at the length grows both the payload and the flags before setting
        // the last cell. Beyond that, an unset flag would mean null instead of a hole's undefined.
        if array.element.null_holes() {
            let appends =
                !self.index_proven_inside(value, index, array_expression, index_expression);
            if !(!appends
                || (self.append_index_proven(value, index, array_expression, index_expression)))
            {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AnIndexStoreIntoAnArrayWith,
                    format_args!(
                        "an index store into an array with null elements needs an index proven inside or at its length: a store past the end leaves holes, which read as undefined, while an unset flag here reads as null"
                    ),
                ));
            };
            return Ok(ArrayPlace::Element(ArrayElement {
                array,
                proven_present: false,
                inside: false,
                appends,
                index: self.bounded_int32(index),
            }));
        }
        if self
            .facts
            .integer_ranges
            .numeric_property_key(index_expression)
            || self
                .proof
                .known_numbers
                .get(&index.slot)
                .is_some_and(|bits| {
                    let n = f64::from_bits(*bits);
                    n.is_finite() && !properties::is_array_index(n)
                })
        {
            properties::require_scalar_kind(array.element)?;
            return Ok(ArrayPlace::Property { array, key: index });
        }
        if array.density == ArrayDensity::Sparse {
            self.reject_huge_sparse_index(index, index_expression)?;
        }
        self.indexed_array_element(value, array, index, array_expression, index_expression)
    }
    /// A store past the end of a growable array allocates cells up to the index in both the payload
    /// and the presence arrays, which Node keeps as dictionary elements. An index that is provably
    /// beyond `MAX_SPARSE_INDEX` cannot be represented, so it is rejected instead of left to
    /// exhaust the heap; an index that is not proven either way is not covered.
    fn reject_huge_sparse_index(&self, index: ScalarValue, index_expression: &Expr) -> Result<()> {
        let proven_floor = self
            .proof
            .known_numbers
            .get(&index.slot)
            .map(|bits| f64::from_bits(*bits))
            .filter(|number| number.is_finite() && number.fract() == 0.0)
            .map(|number| number as i64)
            .or_else(|| {
                self.facts
                    .integer_ranges
                    .get(index_expression.id)
                    .map(|range| range.min)
            });
        if !(proven_floor.is_none_or(|floor| floor <= MAX_SPARSE_INDEX)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AStoreAtAnIndexAboveMax,
                format_args!(
                    "a store at an index above {MAX_SPARSE_INDEX} would allocate a backing array that large; Udon has no sparse array representation"
                ),
            ));
        };
        Ok(())
    }
    /// Whether the array is a local or parameter every incoming array of which is an allocation
    /// without a hole: an element at an index inside it is present, whatever storage capability
    /// its callers agreed on.
    fn hole_free_array(&self, array_expression: &Expr) -> bool {
        self.facts.array_layout.hole_free_at(array_expression)
    }
    /// Whether the array is a local or parameter every incoming array of which is an allocation
    /// that no store gives an own property, so a read at a key that is not an element is
    /// `undefined`.
    fn property_free_array(&self, array_expression: &Expr) -> bool {
        self.facts.array_layout.property_free_at(array_expression)
    }
    /// Whether the read is below a cursor of the array and finds a present element.
    fn cursor_present(&self, array_expression: &Expr) -> bool {
        !self.suspension_may_shrink_arrays(array_expression.id)
            && self
                .facts
                .element_presence(self.program.arrays_may_shrink)
                .stored_below_cursor(array_expression)
    }
    /// A relation found the index below the length of the array at every visit, and the index is
    /// a whole number from zero.
    pub(super) fn relation_inside(&self, array_expression: &Expr, index_expression: &Expr) -> bool {
        !self.suspension_may_shrink_arrays(array_expression.id)
            && self
                .facts
                .element_presence(self.program.arrays_may_shrink)
                .below_length_inside(array_expression.id, self.refined_range(index_expression))
    }
    fn append_length_stable(&self, array: &Expr) -> bool {
        self.facts.array_mutation.stable_expr(array.id)
            && !self.suspension_may_shrink_arrays(array.id)
    }
    fn append_by_relation(&self, array: &Expr, index: &Expr) -> bool {
        !self.suspension_may_shrink_arrays(array.id)
            && typeudon_analysis::array_layout::appends_in_place(
                &self.facts.integer_ranges,
                array.id,
                index.id,
                self.facts.array_mutation.stable_expr(array.id),
            )
    }
    fn append_index_proven(
        &self,
        value: Value,
        index: ScalarValue,
        array: &Expr,
        expression: &Expr,
    ) -> bool {
        self.append_by_relation(array, expression)
            || (self.append_length_stable(array)
                && self.index_below(
                    index,
                    expression,
                    value.array_bounds.minimum_len().saturating_add(1),
                ))
    }
    fn index_proven_inside(
        &mut self,
        value: Value,
        index: ScalarValue,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> bool {
        if self.related_inside(array_expression, index_expression) {
            return true;
        }
        if !self.array_length_stable(array_expression.id) {
            return false;
        }
        let minimum = value.array_bounds.minimum_len();
        self.facts
            .integer_ranges
            .get(index_expression.id)
            .is_some_and(|range| range.array_index() && (range.max as usize) < minimum)
            || self
                .proof
                .known_numbers
                .get(&index.slot)
                .is_some_and(|bits| {
                    let number = f64::from_bits(*bits);
                    number.is_finite()
                        && number.fract() == 0.0
                        && number >= 0.0
                        && number < minimum as f64
                })
    }
    fn indexed_array_element(
        &mut self,
        value: Value,
        array: ArrayDescriptor,
        index: ScalarValue,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> Result<ArrayPlace> {
        let proven_present = self.initialized_index(array_expression, index_expression);
        if self.related_inside(array_expression, index_expression) {
            return Ok(ArrayPlace::Element(ArrayElement {
                array,
                proven_present,
                inside: true,
                appends: false,
                index: self.bounded_int32(index),
            }));
        }
        if let Some(range) = self.facts.integer_ranges.get(index_expression.id)
            && range.growth_index()
        {
            let below_length = self.array_length_stable(array_expression.id)
                && (range.max as usize) < value.array_bounds.minimum_len();
            // Why only a hole-free array may drop the sparse capability here: its store leaves
            // every position present, so neither the extension nor the presence flag is needed.
            if below_length && self.hole_free_array(array_expression) {
                return Ok(ArrayPlace::Element(ArrayElement {
                    array: ArrayDescriptor {
                        density: ArrayDensity::Dense,
                        ..array
                    },
                    proven_present: true,
                    inside: true,
                    appends: false,
                    index: self.bounded_int32(index),
                }));
            }
            if array.density == ArrayDensity::Sparse || below_length {
                return Ok(ArrayPlace::Element(ArrayElement {
                    array,
                    proven_present,
                    // A growth index alone justifies extension, not the read of
                    // the previous value in a compound assignment.
                    inside: below_length,
                    appends: false,
                    index: self.bounded_int32(index),
                }));
            }
        }
        let proven = if array.density == ArrayDensity::Sparse {
            self.proof.known_numbers.get(&index.slot).and_then(|bits| {
                let number = f64::from_bits(*bits);
                int32_value(number, NegativeZero::Zero)
                    .filter(|index| (0..i32::MAX).contains(index))
            })
        } else {
            None
        };
        let index = if let Some(index) = proven {
            index
        } else {
            // Why only a dense array: a sparse one extends and flags every store already. A store at
            // the length appends the element that follows the last, so the array stays dense.
            if array.density == ArrayDensity::Dense
                && Self::presence_free_kind(array.element)
                && self.append_by_relation(array_expression, index_expression)
            {
                return Ok(ArrayPlace::Element(ArrayElement {
                    array,
                    proven_present,
                    inside: false,
                    appends: true,
                    index: self.bounded_int32(index),
                }));
            }
            if properties::dynamic_index_admitted(array) {
                let facts = self.key_facts(index_expression);
                return Ok(ArrayPlace::Dynamic {
                    array,
                    key: index,
                    facts,
                });
            }
            if let Some(bits) = self.proof.known_numbers.get(&index.slot) {
                let number = f64::from_bits(*bits);
                if !int32_value(number, NegativeZero::Zero)
                    .is_some_and(|index| (0..i32::MAX).contains(&index))
                {
                    return Err(crate::refusals::RuleId::ArrayStoreIndexRepresentable.error());
                }
            }
            if array.density == ArrayDensity::Dense
                && matches!(
                    array.element,
                    ArrayElementKind::View(_) | ArrayElementKind::NullableView(_)
                )
            {
                // Dense view reads require a row at every index below length.
                // Overwrite and one-past-the-last append preserve that contract.
                let gap_free = self.index_is_zero(index)
                    || self.index_below(index, index_expression, 1)
                    || self.index_proven_inside(value, index, array_expression, index_expression)
                    || (self.append_index_proven(value, index, array_expression, index_expression));
                self.admit(ProofRule::ElementWriteBounds, gap_free, || {
                    "a store into a dense array of record views requires an index proved inside or at its length; a store past its end would leave holes".to_string()
                })?;
            }
            // A store at position zero, or at most at the length the array has, leaves no hole.
            let appends = proven_present
                || self.index_below(index, index_expression, 1)
                || self.index_proven_inside(value, index, array_expression, index_expression)
                || (self.append_index_proven(value, index, array_expression, index_expression));
            return self.append_or_fault_store(array, index, index_expression, appends);
        };
        Ok(ArrayPlace::Element(ArrayElement {
            array,
            index: self.int32_literal(index),
            proven_present,
            inside: false,
            appends: false,
        }))
    }
    fn index_is_zero(&self, index: ScalarValue) -> bool {
        matches!(
            self.slot_constant(index.slot),
            Some(crate::fold::Const::I32(0))
        ) || self
            .proof
            .known_numbers
            .get(&index.slot)
            .is_some_and(|bits| f64::from_bits(*bits) == 0.0)
    }
    /// The store no proof places. The density solve gives every array it traces that such a store
    /// can reach the sparse capability, so what gets here dense is a store at or below the length or
    /// into an array it does not trace (a host array, a row of a flattened grid). Why the latter is
    /// refused past the length and not let through: a dense array has nothing to mark the
    /// positions in between with, so a walk would visit them where ECMAScript skips a hole.
    /// A negative key faults: ECMAScript would define a property there, which this path cannot.
    /// A sparse array takes any index from zero, and what fails far past the length is only the
    /// allocation.
    fn append_or_fault_store(
        &mut self,
        array: ArrayDescriptor,
        index: ScalarValue,
        index_expression: &Expr,
        appends: bool,
    ) -> Result<ArrayPlace> {
        if matches!(
            array.element,
            ArrayElementKind::Array(_) | ArrayElementKind::Object(_)
        ) {
            // Why unreachable code passes: it never runs, so the key it stores at needs no proof.
            if !(self.mode.unreachable
                || matches!(
                    self.slot_constant(index.slot),
                    Some(crate::fold::Const::I32(n)) if (0..=MAX_SPARSE_INDEX as i32).contains(&n)
                )
                || self
                    .facts
                    .integer_ranges
                    .get(index_expression.id)
                    .is_some_and(|range| range.array_index()))
            {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AStoreIntoAnArrayOfReferences,
                    format_args!(
                        "a store into an array of references at a key not proven to be an array index: ECMAScript defines a property there, which this array cannot hold"
                    ),
                ));
            };
        }
        if self.index_is_zero(index) {
            // Why no check: position zero is at most the length of every array, so the store
            // overwrites the first element or appends it.
            return Ok(ArrayPlace::Element(ArrayElement {
                array,
                proven_present: false,
                inside: false,
                appends: true,
                index: self.bounded_int32(index),
            }));
        }
        // Why refused and not checked at run time: the check would stop the program where
        // ECMAScript extends the array, and a dense array has no flags to mark holes with.
        if !self.mode.unreachable
            && !self.mode.validating
            && !appends
            && array.density != ArrayDensity::Sparse
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AStorePastTheLengthOfAnArray,
                format_args!(
                    "a store that may be past the length of an array the compiler cannot give holes, such as an array of objects a field holds, one of host objects or one a parameter or Inspector field receives from outside the program: add the element with `push`, or keep the index in a `const i` and guard the store with `if (Number.isInteger(i) && i >= 0 && i < array.length)`, testing the integer first, and store right after it: compute the value in a `const` and make other calls and Unity member accesses before the guard"
                ),
            ));
        }
        let fault = self.out_of_range_label();
        let end = self.label();
        if self.slot_constant(index.slot).is_none() && self.int32_source(index).is_none() {
            self.jump_unless_array_index(index, Default::default(), fault)?;
        }
        let source = self.bounded_int32(index);
        let position = self.int32_temporary();
        self.copy(source.0, position.0);
        // Why a sparse array takes a store past its length: the extension flags the holes.
        let bounded = array.density != ArrayDensity::Sparse
            && !matches!(
                array.element,
                ArrayElementKind::Array(_) | ArrayElementKind::Object(_)
            );
        let upper = bounded.then(|| self.array_logical_length(array));
        let zero = self.int32_literal(0);
        for (operator, bound) in [
            Some((KnownExtern::IntGreaterEqual.signature(), zero)),
            upper.map(|upper| (KnownExtern::Int32LessThanOrEqual.signature(), upper)),
        ]
        .into_iter()
        .flatten()
        {
            let within = self.temporary(ScalarKind::Boolean);
            self.abi_extern(operator, &[position.0, bound.0], within.slot);
            self.push(within.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(fault));
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.emit_unplaced_store_fault(array, fault);
        self.mark(&end);
        Ok(ArrayPlace::Element(ArrayElement {
            array,
            proven_present: false,
            inside: false,
            appends: true,
            index: position,
        }))
    }
    pub(super) fn load_array_element(&mut self, element: ArrayElement) -> Value {
        if element.array.element == ArrayElementKind::Int32Number {
            return self.load_int32_element(element);
        }
        if element.array.element == ArrayElementKind::Int64BigInt {
            return self.load_int64_element(element);
        }
        let result = self.allocate(element.array.element.value_type());
        let backing = self.array_backing(element.array);
        if let Some(kind) = boxed_nullable_kind(element.array.element) {
            let boxed = self.boxed_slot();
            self.abi_extern(
                KnownExtern::ObjectGet.signature(),
                &[backing.slot, element.index.0],
                boxed,
            );
            self.unbox_scalar(boxed, kind, result.slot());
            return result;
        }
        let before = self.buffer.code.len();
        self.abi_extern(
            &typeudon_externs::signature(
                &backing.udon_type(),
                "Get",
                &["SystemInt32"],
                element.array.element.udon_type(),
            ),
            &[backing.slot, element.index.0],
            result.slot(),
        );
        // Why only these kinds: an element of a record or of an array is never `null` or
        // `undefined` where the element type has no such member, and the read faults rather than
        // return a hole.
        if (matches!(element.array.element, ArrayElementKind::Object(_))
            || matches!(element.array.element, ArrayElementKind::Array(nested) if !nested.nullable()))
            && let [.., Instruction::Extern(signature, _)] = &mut self.buffer.code[before..]
            && typeudon_externs::entry(signature.as_str()).is_some_and(|row| {
                row.id == typeudon_externs::ExternId::array_get(typeudon_externs::Element::Object)
            })
        {
            *signature = std::mem::take(signature).proven_present();
        }
        result
    }
    /// An element of an Int32 backing, as the Double view of its Int32 cell: a consumer that wants
    /// an Int32 (an index, a comparison, a sum of exact views) reads the cell back and skips the
    /// conversion, one that wants a Double pays it once.
    fn load_int32_element(&mut self, element: ArrayElement) -> Value {
        let backing = self.array_backing(element.array);
        let cell = self.int32_temporary();
        self.abi_extern(
            KnownExtern::Int32ArrayGet.signature(),
            &[backing.slot, element.index.0],
            cell.0,
        );
        self.int32_temporary_number(cell).into()
    }
    /// An element of an Int64 backing, as the decimal text a bigint value is held as. Why text and
    /// not the cell: a consumer that wants a string or a comparison against text takes the value
    /// as every bigint is, and the cell costs one conversion here instead of text arithmetic
    /// wherever the element is stored back.
    fn load_int64_element(&mut self, element: ArrayElement) -> Value {
        let backing = self.array_backing(element.array);
        let cell = self.temporary(ScalarKind::UdonLong);
        self.abi_extern(
            KnownExtern::Int64ArrayGet.signature(),
            &[backing.slot, element.index.0],
            cell.slot,
        );
        let text = self
            .scalar_to_text(cell)
            .expect("an Int64 has decimal text");
        self.mode.int64_loaded = Some((text.slot, cell.slot));
        ScalarValue {
            slot: text.slot,
            kind: ScalarKind::BigInt,
        }
        .into()
    }
    pub(super) fn read_array_element(&mut self, element: ArrayElement) -> Result<Value> {
        // The appended position has no previous cell to read for an update or compound store.
        if !(!(element.appends && element.array.element.null_holes())) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AReadModifyWriteOfAnArray,
                format_args!(
                    "a read-modify-write of an array with null elements needs an index proven inside its length"
                ),
            ));
        };
        let text = element.array.element.null_payload();
        let stored_undefined = element.array.element.stores_undefined();
        if element.array.density == ArrayDensity::Dense || element.proven_present {
            if text || stored_undefined {
                let result = self.allocate(ValueType {
                    null: text,
                    undefined: stored_undefined,
                    ..element.array.element.value_type()
                });
                self.load_tagged_array_element(element, result)?;
                return Ok(result);
            }
            return Ok(self.load_array_element(element));
        }
        // A parameter is validated with symbolic arguments, whose density their callers decide;
        // the call that passes the real array is checked with it, so a deferred obligation stands
        // in for the presence this read cannot show yet.
        if self.mode.validating && element.array.density == ArrayDensity::Unknown {
            self.defer(ProofRule::ElementReadDensity);
            if text || stored_undefined {
                let result = self.allocate(ValueType {
                    null: text,
                    undefined: stored_undefined,
                    ..element.array.element.value_type()
                });
                self.load_tagged_array_element(element, result)?;
                return Ok(result);
            }
            return Ok(self.load_array_element(element));
        }
        if element.inside && element.array.element.null_holes() {
            let result = self.allocate(ValueType {
                null: true,
                ..element.array.element.value_type()
            });
            self.copy_value(Value::absent(ValueType::NULL), result)?;
            self.load_present_array_element(element, result)?;
            return Ok(result);
        }
        let result = self.allocate(ValueType {
            undefined: true,
            null: element.array.element.null_holes() || text,
            ..element.array.element.value_type()
        });
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        if element.inside && element.array.density == ArrayDensity::Sparse {
            self.load_present_array_element(element, result)?;
            return Ok(result);
        }
        let length = self.array_logical_length(element.array);
        let within = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[element.index.0, length.0],
            within.slot,
        );
        let end = self.label();
        self.push(within.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        if element.array.element.null_holes() {
            // Inside the length an unset presence flag is the `null` that was stored; outside it
            // the read stays the `undefined` it started as.
            self.copy_value(Value::absent(ValueType::NULL), result)?;
        }
        self.load_present_array_element(element, result)?;
        self.mark(&end);
        Ok(result)
    }
    pub(super) fn store_array_element(
        &mut self,
        element: ArrayElement,
        value: Value,
    ) -> Result<()> {
        self.store_array_element_into(element, None, value)
    }
    /// `storage` is the array's backing pair when the caller already fetched it and knows the
    /// store cannot replace either backing.
    fn store_array_element_into(
        &mut self,
        element: ArrayElement,
        storage: Option<ArrayStorage>,
        value: Value,
    ) -> Result<()> {
        let value = self.prepare_array_store(element.array, value)?;
        if element.array.density == ArrayDensity::Sparse || element.appends {
            self.extend_sparse_array(element.array, element.index)?;
        }
        self.store_sized_array_element(element, storage, value)
    }

    fn prepare_array_store(&mut self, array: ArrayDescriptor, value: Value) -> Result<Value> {
        let plan = store_fit::adapt(
            self.program,
            store_fit::StoreBoundary::ArrayElement,
            value.ty,
            array.element.value_type(),
            Some(store_fit::ScalarStorage::Array(array.element)),
        )
        .map_err(store_fit::adaptation_error)?;
        let value = if plan.mixed {
            self.adapt_mixed(value, array.element.value_type())?
        } else {
            value
        };
        let value =
            self.widen_runtime_stored(value, store_fit::ScalarStorage::Array(array.element))?;
        // Nested references load without per-element density metadata.
        self.require_erased_array_density(value)?;
        let deferred_density = self.mode.validating && array.density == ArrayDensity::Unknown;
        if deferred_density {
            self.defer(ProofRule::ElementWriteDensity);
        }
        let allowed = if deferred_density {
            ArrayDescriptor {
                density: ArrayDensity::Sparse,
                ..array
            }
        } else {
            array
        }
        .admitted();
        if value.ty.undefined && !array.element.admits_undefined() {
            return Err(nullable::absent_refusal());
        }
        if let Some(failure) = store_fit::array_failure(value.ty, allowed) {
            match failure {
                store_fit::ArrayFailure::NumberForSingle => {
                    super::nullable::reject_number_for_single(allowed, value.ty)?;
                }
                store_fit::ArrayFailure::WidthSubtyping => {
                    return Err(crate::refusals::width_subtyping(
                        crate::refusals::RuleId::WidthSubtyping,
                        value.ty,
                        allowed,
                    ));
                }
                store_fit::ArrayFailure::DoesNotFit => {
                    return Err(store_fit::StoreMismatch::ArrayStore.error());
                }
            }
        }
        Ok(value)
    }

    /// The backing already covers the index. Its presence flag may still be unset.
    fn store_sized_array_element(
        &mut self,
        element: ArrayElement,
        storage: Option<ArrayStorage>,
        value: Value,
    ) -> Result<()> {
        if element.array.element.null_payload() || element.array.element.stores_undefined() {
            return self.store_tagged_array_element(element, storage, value);
        }
        if element.proven_present && !value.ty.undefined && !value.ty.null {
            // The position holds a present value and still will: no flag to write.
            return self.store_present_payload(element, storage, value);
        }
        if element.array.element.has_slot_state_tags() {
            return self.store_tagged_array_element(element, storage, value);
        }
        if self.presence_is_dynamic(element.array) {
            // Why a refusal for a value that may be absent: where the array keeps no flag, no
            // place holds that absence, and the layout is not known until run time.
            if !(!value.ty.undefined && !value.ty.null) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AValueThatMayBeUndefinedCannot,
                    format_args!(
                        "a value that may be undefined cannot be stored in an array whose layout is not known"
                    ),
                ));
            };
            self.set_dynamic_flag(element.array, element.index, true);
            return self.store_present_payload(element, storage, value);
        }
        if self.presence_free(element.array.element, element.array.density) {
            // A flag-free array holds no absent element, so a value that may be absent has no
            // place in it.
            if value.ty.undefined || value.ty.null {
                return self.lean_violation();
            }
            return self.store_present_payload(element, storage, value);
        }
        let presence = match storage {
            Some(storage) => storage.flags(),
            None => self.array_presence(element.array)?,
        };
        let present = self.is_present(value);
        self.push(presence.slot);
        self.push(element.index.0);
        self.push(present.slot);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::BooleanArraySet.signature().into(),
            3,
        ));
        let end = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        // Why retyped as present: this branch runs only for a present value, and an Int32 backing
        // converts its payload, which takes no nullable value.
        let stored = Value {
            ty: value.ty.present(),
            ..value
        };
        self.store_present_payload(element, storage, stored)?;
        self.mark(&end);
        Ok(())
    }

    fn store_present_payload(
        &mut self,
        element: ArrayElement,
        storage: Option<ArrayStorage>,
        value: Value,
    ) -> Result<()> {
        if let Some(payload) = value.payload {
            let backing = match storage {
                Some(storage) => storage.payload,
                None => self.array_backing(element.array),
            };
            let payload = if element.array.element == ArrayElementKind::Int64BigInt {
                // The analysis showed every stored element a safe integer, so the parse cannot
                // fail.
                self.int64_cell_of_text(payload)
            } else if element.array.element == ArrayElementKind::Int32Number {
                // The analysis proved the value an exact Int32 that is never `-0`, so the
                // conversion neither rounds nor overflows.
                self.bounded_int32(value.plain()?).0
            } else {
                payload
            };
            self.push(backing.slot);
            self.push(element.index.0);
            self.push(payload);
            self.buffer.code.push(Instruction::Extern(
                typeudon_externs::signature(
                    &backing.udon_type(),
                    "Set",
                    &["SystemInt32", element.array.element.udon_type()],
                    "SystemVoid",
                )
                .into(),
                3,
            ));
        }
        Ok(())
    }

    fn store_payload_cell(&mut self, backing: ArrayBacking, element: ArrayElement, cell: SlotId) {
        self.push(backing.slot);
        self.push(element.index.0);
        self.push(cell);
        self.buffer.code.push(Instruction::Extern(
            typeudon_externs::signature(
                &backing.udon_type(),
                "Set",
                &["SystemInt32", element.array.element.udon_type()],
                "SystemVoid",
            )
            .into(),
            3,
        ));
    }

    /// The occupied null payload represents the element kind's distinguished absent value.
    /// Other kinds still use an unset flag for undefined.
    fn store_tagged_array_element(
        &mut self,
        element: ArrayElement,
        storage: Option<ArrayStorage>,
        value: Value,
    ) -> Result<()> {
        let storage = match storage {
            Some(storage) => storage,
            None => self.array_storage(element.array)?,
        };
        if element.array.element.has_slot_state_tags() {
            return self.store_slot_value_state(storage, element, value);
        }
        let stored_undefined = element.array.element.stores_undefined();
        let present = if value.ty.undefined && !stored_undefined {
            let tag = self.tag(value);
            let undefined = self.tag_literal(2);
            let is_undefined = self.tags_equal(tag, undefined);
            let signature = unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?
                .expect("Boolean negation signature");
            self.extern_value(&signature, &[is_undefined], ScalarKind::Boolean)
        } else {
            self.literal(ScalarKind::Boolean, "true".into())
        };
        self.push(storage.flags().slot);
        self.push(element.index.0);
        self.push(present.slot);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::BooleanArraySet.signature().into(),
            3,
        ));
        let end = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let null = self.null_array_element(element.array.element);
        let set = |this: &mut Self, cell: SlotId| {
            this.store_payload_cell(storage.payload, element, cell);
        };
        match value.payload {
            None => set(self, null),
            Some(payload) if value.ty.null || stored_undefined && value.ty.undefined => {
                // Why two stores and not one cell chosen first: no supported contract guarantees that a scalar slot
                // keeps its type after a COPY of the null object into it.
                let tag = self.tag(value);
                let null_tag = self.tag_literal(if stored_undefined { 2 } else { 1 });
                let is_null = self.tags_equal(tag, null_tag);
                let value_store = self.label();
                let stored = self.label();
                self.push(is_null.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(value_store));
                set(self, null);
                self.buffer.code.push(Instruction::Jump(stored));
                self.mark(&value_store);
                set(self, payload);
                self.mark(&stored);
            }
            Some(payload) => set(self, payload),
        }
        self.mark(&end);
        Ok(())
    }

    /// The element of a string that starts at `index`: two units when a high surrogate is followed
    /// by a low one (the pair is one code point, as `for...of` iterates), one otherwise, and the
    /// number of units goes to `step` for the advance.
    fn text_element(
        &mut self,
        text: ScalarValue,
        index: integer::Int32Value,
        step: integer::Int32Value,
    ) -> Result<ScalarValue> {
        let at = self.int32_number(index);
        // The loop head tested `index` against the length of this text.
        let first = self.string_unit_at(text.into(), at.into())?;
        let one = self.int32_literal(1);
        self.copy(one.0, step.0);
        let single = self.label();
        let high_floor = self.number_literal(55296.0);
        let high_ceiling = self.number_literal(56319.0);
        let low_floor = self.number_literal(56320.0);
        let low_ceiling = self.number_literal(57343.0);
        for (operator, bound) in [
            (BinaryOperator::GreaterEqualThan, high_floor),
            (BinaryOperator::LessEqualThan, high_ceiling),
        ] {
            let test = self.scalar_binary(operator, first, bound)?;
            self.push(test.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(single));
        }
        // Why read only here: few units start a pair. A NaN second unit (past the end) fails each
        // comparison, so a trailing high surrogate stays alone.
        let one_unit = self.number_literal(1.0);
        let following = self.scalar_binary(BinaryOperator::Addition, at, one_unit)?;
        let second = self.string_char_code_at(text.into(), following.into())?;
        for (value, operator, bound) in [
            (second, BinaryOperator::GreaterEqualThan, low_floor),
            (second, BinaryOperator::LessEqualThan, low_ceiling),
        ] {
            let test = self.scalar_binary(operator, value, bound)?;
            self.push(test.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(single));
        }
        let two = self.int32_literal(2);
        self.copy(two.0, step.0);
        self.mark(&single);
        let element = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringSubstring.signature(),
            &[text.slot, index.0, step.0],
            element.slot,
        );
        Ok(element)
    }

    pub(super) fn for_of(
        &mut self,
        binding: &ForOfBinding,
        expression: &Expr,
        body: &Stmt,
    ) -> Result<()> {
        let mut scope = Scope::default();
        scope.insert(binding.id, None);
        self.control.scopes.push(scope);
        let mut shared_walk = false;
        let mut iterable = if let ExprKind::Call {
            target: CallTarget::Host(HostCall::MapLoop(kind, projection, walk)),
            receiver: Some(receiver),
            ..
        } = &expression.kind
        {
            shared_walk = *walk != MapWalk::Local;
            let map = self.expression(receiver)?;
            let keys = self.map_keys(*kind, map)?;
            let dictionary = match projection {
                MapProjection::Keys => None,
                MapProjection::Values => Some(self.map_dictionary(*kind, map)?),
            };
            IterableValue::Map {
                kind: *kind,
                projection: *projection,
                keys,
                dictionary,
            }
        } else {
            let value = self.array_operand(expression)?;
            IterableValue::from_value(value)?
        };
        if self.mode.validating
            && let IterableValue::Array(array) = &mut iterable
            && array.density == ArrayDensity::Unknown
        {
            self.defer(ProofRule::IterationDensity);
            array.density = ArrayDensity::Dense;
        }
        let ty = binding.declared;
        let walk = match &iterable {
            IterableValue::Array(array) => Some(
                self.facts
                    .element_presence(self.program.arrays_may_shrink)
                    .walk_binding(expression, binding, array.element),
            ),
            _ => None,
        };
        if let IterableValue::Array(array) = &iterable
            && walk.is_some_and(|walk| walk.requires_presence)
        {
            let storage = Some((array.density, array.element));
            self.require_never_lacking(storage, Some(expression))?;
        }
        // The binding is declared with the array's declared element type, which includes
        // `undefined` for an array that is declared to hold it whether or not this one has a hole.
        // A binding declared Number takes the Singles the iterable yields.
        let widens =
            super::store_fit::widens_single(iterable.element_type().present(), ty.present());
        let present = if widens {
            ty.present()
        } else {
            iterable.element_type().present()
        };
        let null_holes = matches!(&iterable, IterableValue::Array(array)
            if array.element.null_holes() || array.element.null_payload());
        // An Inspector element is `T | null`, which a `(T | null)[]` field declares.
        let declared_element =
            matches!(&iterable, IterableValue::External(..)) && ty == iterable.element_type();
        if !(ty == present
            || declared_element
            || ty
                == (ValueType {
                    undefined: true,
                    ..present
                })
            || (null_holes
                && (ty
                    == (ValueType {
                        null: true,
                        ..present
                    })
                    || ty
                        == (ValueType {
                            null: true,
                            undefined: true,
                            ..present
                        }))))
        {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ForOfBindingRequiresTheActualElement,
                format_args!("for-of binding requires the actual element type"),
            ));
        }
        // A `let` binding can be assigned any value its declared type holds, so its storage holds
        // that type as well as what the array yields.
        // Why an array that has no hole yields no `undefined` although its storage keeps the
        // presence flags: every position below the length the loop tests is present.
        let hole_free = matches!(&iterable, IterableValue::Array(array)
            if array.density != ArrayDensity::Dense)
            && walk.is_some_and(|walk| walk.present);
        let storage_declaration = walk.map_or(ty, |walk| walk.storage_declaration);
        let mut element_type = if hole_free {
            ValueType {
                undefined: false,
                ..iterable.element_type()
            }
        } else {
            iterable.element_type()
        };
        if widens {
            element_type.payload = ty.payload;
        }
        // Why a `const` over an Int32 backing keeps the element's Int32 cell: a sum, an index or a
        // comparison of the element with another Int32 then stays Int32, where a Double slot
        // would be converted back at every use.
        let numbers = ValueType::plain(ScalarKind::Number);
        let int32_element = !binding.mutable
            && self.optimize_number_inputs
            && storage_declaration == numbers
            && element_type == numbers
            && matches!(&iterable, IterableValue::Array(array)
                if array.element == ArrayElementKind::Int32Number);
        let storage = if int32_element {
            self.allocate(ValueType::plain(ScalarKind::UdonInt))
        } else {
            self.allocate(element_type.join(storage_declaration)?)
        };
        self.control.scopes.last_mut().unwrap().insert(
            binding.id,
            Some(StoragePlace {
                value: storage,
                mutable: binding.mutable || int32_element,
                stable_reference: false,
                known_number: None,
            }),
        );
        if int32_element {
            self.int32_counters.insert(binding.id);
        }
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        self.copy(zero.0, index.0);
        let walk = match &iterable {
            IterableValue::Map { keys, .. } if shared_walk => {
                Some(self.open_map_walk(keys.slot())?)
            }
            _ => None,
        };
        // How many UTF-16 units the current element of a string spans.
        let step = self.int32_temporary();
        // Why before the loop: the walk holds its own string, which no statement can change.
        let text_length = match iterable {
            IterableValue::Text(text) => {
                let length = self.int32_temporary();
                self.abi_extern(
                    KnownExtern::StringGetLength.signature(),
                    &[text.slot],
                    length.0,
                );
                Some(length)
            }
            _ => None,
        };
        let head = self.label();
        let increment = self.label();
        let end = self.label();
        self.mark(&head);
        let length = match iterable {
            IterableValue::Array(array) => self.array_logical_length(array),
            IterableValue::Udon(list, _) => self.list_size(list),
            IterableValue::List(slot) => {
                let length = self.int32_temporary();
                self.abi_extern(KnownExtern::DataListGetCount.signature(), &[slot], length.0);
                length
            }
            IterableValue::External(array, _) => self.external_array_length_int32(array)?,
            IterableValue::Typed(array) => self.typed_array_length_int32(array)?,
            IterableValue::Map { keys, .. } => {
                let length = self.int32_temporary();
                self.abi_extern(
                    KnownExtern::DataListGetCount.signature(),
                    &[keys.slot()],
                    length.0,
                );
                length
            }
            IterableValue::Text(_) => text_length.expect("read before the loop"),
        };
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.for_of_load(
            iterable,
            index,
            step,
            storage,
            ForOfElement {
                hole_free,
                int32: int32_element,
            },
        )?;
        let live_map = match iterable {
            IterableValue::Map { keys, .. } if walk.is_none() => Some(LiveMapLoop {
                keys: keys.slot(),
                index: index.0,
            }),
            _ => None,
        };
        self.control.live_map_loops.extend(live_map);
        // Pushed before the loop body takes its `break` and `continue` destinations, which stay
        // inside this walk.
        self.control.map_walks.extend(walk);
        let body_result = self.loop_body(body, &end, &increment);
        if walk.is_some() {
            self.control.map_walks.pop();
        }
        if live_map.is_some() {
            self.control.live_map_loops.pop();
        }
        body_result?;
        self.mark(&increment);
        let one = self.int32_literal(1);
        let amount = if matches!(iterable, IterableValue::Text(_)) {
            step
        } else {
            one
        };
        // index was below an Int32 length/count and an element spans at most two units, so
        // this cannot overflow Int32 for a string, whose length is below Int32::MAX.
        if let Some(record) = walk {
            // A callee of the body may have moved the position.
            self.read_map_walk_position(record, index.0);
        }
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[index.0, amount.0],
            index.0,
        );
        if let Some(record) = walk {
            self.write_map_walk_position(record, index.0);
        }
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        if let Some(record) = walk {
            self.close_map_walks(&[record]);
        }
        self.leave_local_scope();
        Ok(())
    }

    /// Loads the element at `index` of a `for-of` walk into the binding's storage.
    fn for_of_load(
        &mut self,
        iterable: IterableValue,
        index: integer::Int32Value,
        step: integer::Int32Value,
        storage: Value,
        element: ForOfElement,
    ) -> Result<()> {
        // The loop condition proves bounds. Dense arrays can load directly;
        // Sparse arrays additionally check presence in read_array_element.
        // Captures are unsupported, so each iteration can reuse its local slot.
        // An arm answers the element and the store after them writes the binding. Why no extern
        // writes straight into the payload: a binding that can hold `undefined` has a presence tag
        // as well, which would keep its earlier value.
        let item = match iterable {
            IterableValue::Array(array) => {
                let item = self.read_array_element(ArrayElement {
                    array,
                    index,
                    proven_present: element.hole_free,
                    inside: true,
                    appends: false,
                })?;
                if element.int32 {
                    let cell = self
                        .int32_source(item.plain()?)
                        .expect("an element of an Int32 backing is read as its Int32 cell");
                    self.copy(cell.slot, storage.slot());
                    return Ok(());
                }
                item
            }
            IterableValue::Udon(list, kind) => {
                let items = self.list_items(list, kind);
                let element = kind.element().udon_type();
                let item = self.allocate(iterable.element_type());
                self.abi_extern(
                    &typeudon_externs::signature(
                        &format!("{}Array", element),
                        "Get",
                        &["SystemInt32"],
                        element,
                    ),
                    &[items, index.0],
                    item.slot(),
                );
                item
            }
            IterableValue::List(slot) => {
                let item = self.allocate(iterable.element_type());
                self.abi_extern(
                    KnownExtern::DataListGetItem.signature(),
                    &[slot, index.0],
                    item.slot(),
                );
                item
            }
            IterableValue::External(array, element) => {
                // The host's answer decides the presence, and whether it is asked depends on what
                // the binding can hold, so this read writes the payload and the tag itself.
                self.external_array_element(array.slot(), element, index, storage);
                return Ok(());
            }
            IterableValue::Typed(array) => self.typed_array_element_in_bounds(array, index)?.into(),
            IterableValue::Text(text) => self.text_element(text, index, step)?.into(),
            IterableValue::Map {
                kind,
                projection,
                keys,
                dictionary,
            } => {
                let position = ScalarValue {
                    slot: index.0,
                    kind: ScalarKind::UdonInt,
                };
                let key = self
                    .native_call(NativeMember::ListGetItem, keys, &[position.into()])?
                    .unwrap();
                let token = match dictionary {
                    None => key,
                    Some(dictionary) => self
                        .native_call(NativeMember::DictionaryGetItem, dictionary, &[key])?
                        .unwrap(),
                };
                match projection {
                    MapProjection::Keys => self.map_unpack_key(kind, token)?,
                    MapProjection::Values => self.map_unpack_value(kind, token)?,
                }
            }
        };
        let item = self.widen_stored(item, storage.ty);
        self.copy_value(item, storage)
    }

    /// The first present element in search order strictly equal to the needle, or `-1`.
    /// A hole never matches, and `NaN` never equals anything, as in ECMAScript.
    pub(super) fn array_search(
        &mut self,
        array: Value,
        arguments: &[Value],
        from_end: bool,
        slots: UnsetSlots,
    ) -> Result<ScalarValue> {
        let found = self.array_find(
            array,
            arguments,
            from_end,
            UndefinedMatch::Stored(slots),
            "indexOf and lastIndexOf",
        )?;
        Ok(self.int32_temporary_number(found))
    }

    /// Whether the forward search finds the needle. Why not `indexOf`
    /// compared with -1: `includes` compares with SameValueZero, which finds a `NaN`, and
    /// `indexOf` compares strictly and never does.
    pub(super) fn array_includes(
        &mut self,
        array: Value,
        arguments: &[Value],
    ) -> Result<ScalarValue> {
        let found = self.array_find(array, arguments, false, UndefinedMatch::Unset, "includes")?;
        self.search_found(found)
    }

    /// The index the search finds, or -1. A needle that may be `null` or `undefined` at run time
    /// is searched by what it is: a stored `null`, `undefined`, or a value are three different
    /// scans, so the tag picks one and each branch is the scan for a needle of that one type.
    fn array_find(
        &mut self,
        array: Value,
        arguments: &[Value],
        from_end: bool,
        undefined: UndefinedMatch,
        operation: &str,
    ) -> Result<integer::Int32Value> {
        let descriptor = ArrayDescriptor::from_value(array)?;
        let length = self.array_logical_length(descriptor);
        let order = self.array_search_order(length, arguments.get(1).copied(), from_end)?;
        let needle = arguments[0];
        let tagged_scalar = matches!(
            needle.ty.payload,
            Some(
                PayloadKind::Scalar(_)
                    | PayloadKind::Object(_)
                    | PayloadKind::View(_)
                    | PayloadKind::Native(NativeKind::External(_))
            )
        ) && needle.ty.nullable();
        let tagged_absence = needle.ty.payload.is_none() && needle.ty.null && needle.ty.undefined;
        if !(tagged_scalar || tagged_absence) {
            return self.array_find_resolved(descriptor, needle, order, undefined, operation);
        }
        // Every arm of the scan yields the same Int32 carrier. Merge those cells;
        // only a Number result taken by the caller needs a widening after the join.
        let result = self.int32_temporary();
        let done = self.label();
        let tag = self.tag(needle);
        // A value of `null | undefined` has no payload, so it has no present branch.
        if tagged_scalar {
            let present_tag = self.tag_literal(0);
            let is_present = self.tags_equal(tag, present_tag);
            let not_present = self.label();
            self.push(is_present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(not_present));
            let value = Value {
                ty: ValueType {
                    payload: needle.ty.payload,
                    null: false,
                    undefined: false,
                },
                tag: None,
                ..needle
            };
            let found = self.array_find_resolved(descriptor, value, order, undefined, operation)?;
            self.copy(found.0, result.0);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&not_present);
        }
        let absent = |null: bool| {
            if null {
                ValueType::NULL
            } else {
                ValueType::UNDEFINED
            }
        };
        if needle.ty.null && needle.ty.undefined {
            let null_tag = self.tag_literal(1);
            let is_null = self.tags_equal(tag, null_tag);
            let undefined_branch = self.label();
            self.push(is_null.slot);
            self.buffer
                .code
                .push(Instruction::JumpIfFalse(undefined_branch));
            let null = Value::absent(absent(true));
            let found = self.array_find_resolved(descriptor, null, order, undefined, operation)?;
            self.copy(found.0, result.0);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&undefined_branch);
        }
        let only = Value::absent(absent(needle.ty.null && !needle.ty.undefined));
        let found = self.array_find_resolved(descriptor, only, order, undefined, operation)?;
        self.copy(found.0, result.0);
        self.mark(&done);
        Ok(result)
    }

    /// The scan for a needle whose type is one of: a value, the literal `null`, the literal
    /// `undefined`. `includes` (`UndefinedMatch::Unset`) compares with SameValueZero, so a `NaN`
    /// needle finds a `NaN`.
    fn array_find_resolved(
        &mut self,
        descriptor: ArrayDescriptor,
        needle: Value,
        order: element_search::SearchOrder,
        undefined: UndefinedMatch,
        operation: &str,
    ) -> Result<integer::Int32Value> {
        let same_value_zero = undefined == UndefinedMatch::Unset;
        let kind = match descriptor.element {
            ArrayElementKind::Scalar(kind)
            | ArrayElementKind::NullHoles(kind)
            | ArrayElementKind::SparseNullableScalar(kind)
            | ArrayElementKind::NullableScalar(kind) => Some(kind),
            // The same identity authority applies to the element and needle.
            element if operators::searchable_reference(element.value_type()) => None,
            _ => {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::OperationSearchAnArrayOfNumbersStrings,
                    format_args!(
                        "{operation} search an array of numbers, strings, booleans or objects only"
                    ),
                ));
            }
        };
        // `undefined` is the unset flag, which stands for a stored `undefined` and for a hole.
        // `includes` matches either. Strict searches need to know which flags mean stored values.
        let for_undefined = needle.ty == ValueType::UNDEFINED;
        if for_undefined {
            if !descriptor.element.stores_undefined()
                && !matches!(
                    descriptor.element,
                    ArrayElementKind::Scalar(_)
                        | ArrayElementKind::SparseNullableScalar(_)
                        | ArrayElementKind::NullableScalar(_)
                        | ArrayElementKind::Promise
                )
            {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::OperationOfUndefinedSearchAnArrayWhose,
                    format_args!(
                        "{operation} of undefined search an array whose elements may be undefined only"
                    ),
                ));
            };
            if undefined == UndefinedMatch::Stored(UnsetSlots::Unknown)
                && !descriptor.element.stores_undefined()
            {
                self.admit(ProofRule::HoleFree, false, || {
                    "indexOf(undefined) requires an array proved to have no holes or a known boundary between stored undefined and holes: strict search skips holes".to_string()
                })?;
            }
        }
        // The literal `null` finds the first stored `null`, an unset flag inside the length of an
        // array of null holes; any other needle skips it, as a hole is skipped.
        let for_null = (descriptor.element.null_holes() || descriptor.element.null_payload())
            && needle.ty == ValueType::NULL;
        // A struct is boxed anew on every read, so identity never finds it; it is compared with
        // its own `Equals`, which this search does not call.
        if !(!matches!(
            descriptor.element,
            ArrayElementKind::External(class) | ArrayElementKind::NullableExternal(class)
                if class.0.struct_storage.is_some()
        )) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::OperationOfAnArrayOfStructsIs,
                format_args!(
                    "{operation} of an array of structs is not supported: structs are compared with their Equals method, not by identity"
                ),
            ));
        };
        let reference_needle = if kind.is_none() && !for_null && !for_undefined {
            ensure!(
                !needle.ty.nullable()
                    && operators::searchable_reference(needle.ty)
                    && !matches!(
                        needle.ty.payload,
                        Some(PayloadKind::Native(NativeKind::External(class))) if class.0.struct_storage.is_some()
                    ),
                "a search of references requires a present reference needle"
            );
            Some(needle)
        } else {
            None
        };
        let needle = match kind {
            Some(kind) if !for_null && !for_undefined => {
                Some(self.search_scalar_needle(kind, needle.plain()?)?)
            }
            _ => None,
        };
        // A negative start counts from the full length, even when the proof
        // restricts the stored undefined matches to a shorter prefix.
        let order = match (for_undefined, undefined) {
            (true, UndefinedMatch::Stored(UnsetSlots::StoredPrefix(end)))
                if !descriptor.element.stores_undefined() =>
            {
                self.search_in_prefix(order, end)?
            }
            _ => order,
        };
        let found = self.search_elements(order, |this, index, next| {
            if for_undefined
                && descriptor.element.stores_undefined()
                && matches!(undefined, UndefinedMatch::Stored(_))
            {
                let occupied = this.index_occupancy(descriptor, index)?;
                this.push(occupied.slot);
                this.buffer.code.push(Instruction::JumpIfFalse(next));
            }
            let item = this.read_array_element(ArrayElement {
                array: descriptor,
                index,
                proven_present: false,
                inside: false,
                appends: false,
            })?;
            if for_null && descriptor.element.null_payload() {
                let tag = this.tag(item);
                let null_tag = this.tag_literal(1);
                let is_null = this.tags_equal(tag, null_tag);
                this.push(is_null.slot);
                this.buffer.code.push(Instruction::JumpIfFalse(next));
            } else if for_undefined {
                // An element type that cannot be absent holds no `undefined` and no hole, so no
                // element matches.
                if !item.ty.nullable() {
                    this.buffer.code.push(Instruction::Jump(next));
                } else {
                    // The tag of an unset flag; for an array with null elements a stored null has
                    // its own tag, which is not `undefined`.
                    let tag = this.tag(item);
                    let undefined_tag = this.tag_literal(2);
                    let is_undefined = this.tags_equal(tag, undefined_tag);
                    this.push(is_undefined.slot);
                    this.buffer.code.push(Instruction::JumpIfFalse(next));
                }
            } else if for_null {
                let present = this.is_present(item);
                let matched = this.label();
                this.push(present.slot);
                this.buffer.code.push(Instruction::JumpIfFalse(matched));
                this.buffer.code.push(Instruction::Jump(next));
                this.mark(&matched);
            } else if item.ty.nullable() {
                let present = this.is_present(item);
                this.push(present.slot);
                this.buffer.code.push(Instruction::JumpIfFalse(next));
            }
            if let Some(needle) = reference_needle {
                this.require_same_element(item.present(), needle, same_value_zero, next)?;
            }
            if let (Some(needle), Some(kind)) = (needle, kind) {
                let payload = item
                    .payload
                    .ok_or_else(|| anyhow::anyhow!("array element payload required"))?;
                let element = ScalarValue {
                    slot: payload,
                    kind,
                };
                this.require_same_element(element.into(), needle.into(), same_value_zero, next)?;
            }
            Ok(())
        })?;
        Ok(found)
    }
    /// `array.join(separator)` over strings or booleans: every present element as text,
    /// in order, with the separator (`","` by default) between neighbours. A hole contributes the
    /// empty string, as in ECMAScript.
    pub(super) fn array_join(
        &mut self,
        array: Value,
        separator: Option<Value>,
    ) -> Result<ScalarValue> {
        let descriptor = ArrayDescriptor::from_value(array)?;
        // An unset flag of an array with null elements is a `null`, which joins as the empty string
        // just as a hole does, and so do the stored `null` and the `undefined` of an array that
        // holds both.
        let (ArrayElementKind::Scalar(kind)
        | ArrayElementKind::NullHoles(kind)
        | ArrayElementKind::SparseNullableScalar(kind)
        | ArrayElementKind::NullableScalar(kind)) = descriptor.element
        else {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::JoinJoinsAnArrayOfNumbersStrings,
                format_args!("join joins an array of numbers, strings or booleans only"),
            ));
        };
        // Why a Number array is refused here: a `join` call of one is a loop that calls the
        // printer, so only a text conversion of the array itself reaches this function.
        if !(kind != ScalarKind::Number) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TheTextOfAnArrayOfNumbers,
                format_args!(
                    "the text of an array of numbers is not supported: write `join` with its separator, which spells each number. A `join` of numbers runs as a loop in front of its statement, so it cannot follow a call or an assignment in the same statement: move it into a statement of its own"
                ),
            ));
        };
        if !(matches!(kind, ScalarKind::String | ScalarKind::Boolean)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::JoinJoinsAnArrayOfNumbersStrings,
                format_args!("join joins an array of numbers, strings or booleans only"),
            ));
        };
        let separator = match separator {
            Some(separator) => {
                if !(separator.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String))
                    || (separator.ty.payload.is_none() && separator.ty.nullable()))
                {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::JoinTakesAStringSeparator,
                        format_args!("join takes a string separator"),
                    ));
                };
                // An `undefined` separator is the default ","; `null` is converted to "null".
                let undefined = if separator.ty.undefined {
                    let tag = self.tag(separator);
                    let undefined = self.tag_literal(2);
                    Some(self.tags_equal(tag, undefined))
                } else {
                    None
                };
                let text = self.primitive_to_text(separator, false)?;
                if let Some(undefined) = undefined {
                    let comma = self.literal(ScalarKind::String, ",".to_owned());
                    let kept = self.label();
                    self.push(undefined.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(kept));
                    self.copy(comma.slot, text.slot);
                    self.mark(&kept);
                }
                text
            }
            None => self.literal(ScalarKind::String, ",".to_owned()),
        };
        let length = self.array_logical_length(descriptor);
        // Why not a concat per element: each one copies the text so far, which allocates in
        // proportion to the square of the length. `String.Join` allocates its result once, and
        // reads an element left null, as a hole or a `null` is here, as the empty string.
        let parts = self.backing_slot(ArrayElementKind::Scalar(ScalarKind::String));
        self.abi_extern(
            &typeudon_externs::ExternId::array_new(typeudon_externs::Element::String).signature(),
            &[length.0],
            parts.slot,
        );
        let index = self.int32_temporary();
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.0);
        let head = self.label();
        let next = self.label();
        let end = self.label();
        self.mark(&head);
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let item = self.read_array_element(ArrayElement {
            array: descriptor,
            index,
            proven_present: false,
            inside: false,
            appends: false,
        })?;
        if item.ty.nullable() {
            let present = self.is_present(item);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
        }
        let payload = item
            .payload
            .ok_or_else(|| anyhow::anyhow!("array element payload required"))?;
        let text = self.scalar_to_text(ScalarValue {
            slot: payload,
            kind,
        })?;
        self.abi_void(
            KnownExtern::StringArraySet.signature(),
            &[parts.slot, index.0, text.slot],
        );
        self.mark(&next);
        // The index was below an Int32 length, so one more stays in range.
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], index.0);
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
        self.string_join(parts.slot, separator.slot)
    }
    /// The texts of a number join, all null: as many as the joined array is long.
    pub(super) fn join_texts(&mut self, length: Value) -> Result<Value> {
        let length = self.bounded_int32(length.plain()?);
        let parts = self.allocate(ValueType::native_array(NativeArrayKind::String));
        self.abi_extern(
            &typeudon_externs::ExternId::array_new(typeudon_externs::Element::String).signature(),
            &[length.0],
            parts.slot(),
        );
        Ok(parts)
    }
    /// One text of a number join. Why no index proof: the position is the join loop's own
    /// counter, below the length the array was made with.
    pub(super) fn join_store<T>(&mut self, parts: Value, arguments: &[Value]) -> Result<Option<T>> {
        let [position, text] = arguments else {
            bail!("a join store takes a position and a text");
        };
        let index = self.bounded_int32(position.plain()?);
        self.abi_void(
            KnownExtern::StringArraySet.signature(),
            &[parts.slot(), index.0, text.plain()?.slot],
        );
        Ok(None)
    }
    /// The join of a number join's texts; a position its loop left null is the empty string.
    pub(super) fn join_stored(&mut self, parts: Value, separator: Value) -> Result<Value> {
        let joined = self.string_join(parts.slot(), separator.plain()?.slot)?;
        Ok(joined.into())
    }
    fn string_join(&mut self, parts: SlotId, separator: SlotId) -> Result<ScalarValue> {
        let joined = self.temporary(ScalarKind::String);
        self.abi_extern(
            KnownExtern::StringJoin.signature(),
            &[separator, parts],
            joined.slot,
        );
        Ok(joined)
    }
    pub(super) fn array_slot(&mut self) -> SlotId {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__array_{}", slot.0),
            ty: "SystemObjectArray".into(),
            initializer: None,
        });
        slot
    }
    fn backing_slot(&mut self, element: ArrayElementKind) -> ArrayBacking {
        let slot = SlotId(self.buffer.heap.len());
        self.buffer.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__backing_{}", slot.0),
            ty: backing_type_name(element).into(),
            initializer: None,
        });
        ArrayBacking { slot, element }
    }
    fn array_backing(&mut self, array: ArrayDescriptor) -> ArrayBacking {
        let backing = self.backing_slot(array.element);
        if let Some(shadow) = self.descriptor_shadows.get(&array.slot).copied()
            && let Some(cell) = shadow.backing
        {
            self.copy(cell, backing.slot);
            return backing;
        }
        let index = self.int32_literal(0);
        self.abi_descriptor_get(array.slot, index.0, backing.slot);
        backing
    }
    fn array_storage(&mut self, array: ArrayDescriptor) -> Result<ArrayStorage> {
        Ok(ArrayStorage {
            payload: self.array_backing(array),
            presence: self.array_presence_cell(array)?,
        })
    }
    fn set_array_flag(&mut self, flags: ArrayBacking, index: integer::Int32Value, value: bool) {
        self.write_slot_occupancy(flags, index, value);
    }
    /// Mark every index in an appended range as an own property.
    fn mark_existing_range(
        &mut self,
        flags: ArrayBacking,
        start: integer::Int32Value,
        count: integer::Int32Value,
    ) {
        let position = self.int32_temporary();
        self.copy(start.0, position.0);
        let end_index = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[start.0, count.0],
            end_index.0,
        );
        let head = self.label();
        let end = self.label();
        let one = self.int32_literal(1);
        self.mark(&head);
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[position.0, end_index.0],
            more.slot,
        );
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        self.set_array_flag(flags, position, true);
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[position.0, one.0],
            position.0,
        );
        self.buffer.code.push(Instruction::Jump(head));
        self.mark(&end);
    }
    /// Whether the arrays of this element kind keep no presence cell. Why only
    /// numbers, booleans and text: a reference or nullable element may be absent without any hole,
    /// which is what a flag records.
    pub(super) fn presence_free(&self, element: ArrayElementKind, density: ArrayDensity) -> bool {
        Self::presence_free_kind(element) && density == ArrayDensity::Dense
    }
    /// Unknown layouts may need a shadow for the nullable descriptor cell.
    pub(super) fn keeps_presence_cell(
        &self,
        element: ArrayElementKind,
        density: ArrayDensity,
    ) -> bool {
        !self.presence_free(element, density)
    }
    /// The density of an array value the layout analysis puts in a closed lean component. Why
    /// `Unknown` becomes `Dense`: the label is flow-sensitive and joins to `Unknown` where a
    /// recursion, a field or a return meets arrays of other components, but the component
    /// proves that no array behind it has a hole. Why `Sparse` is a violation: the component
    /// and the label disagree, so the emission refuses rather than trusting either.
    pub(super) fn layout_density(
        &self,
        mut value: Value,
        lean: bool,
        sparse: bool,
        known: Option<ArrayStorageDensity>,
    ) -> Result<Value> {
        let Some(PayloadKind::Array(element)) = value.ty.payload else {
            return Ok(value);
        };
        // Why `Sparse` for an unknown label of a component that holds sparse allocations only: the
        // label joined at a return, a parameter or a field, and no alias is a dense array.
        if sparse
            && Self::presence_free_kind(element)
            && value.array_density == ArrayDensity::Unknown
        {
            value.array_density = ArrayDensity::Sparse;
            return Ok(value);
        }
        if !Self::presence_free_kind(element) {
            return Ok(value);
        }
        if lean {
            match value.array_density {
                ArrayDensity::Unknown => value.array_density = ArrayDensity::Dense,
                ArrayDensity::Sparse => {
                    return self.lean_violation();
                }
                _ => {}
            }
            return Ok(value);
        }
        if value.array_density == ArrayDensity::Unknown {
            value.array_density = match known {
                Some(ArrayStorageDensity::Dense) => ArrayDensity::Dense,
                Some(ArrayStorageDensity::Sparse) => ArrayDensity::Sparse,
                None => ArrayDensity::Unknown,
            };
        }
        Ok(value)
    }
    /// Gives the flags to a copy that the analysis widened to sparse. Why after the copy: the copy
    /// keeps the density of its input, which may be a flag-free array, while the place it is
    /// stored in expects the layout of a sparse one.
    pub(super) fn widen_copy_to_sparse(&mut self, mut value: Value) -> Result<Value> {
        let Some(PayloadKind::Array(element)) = value.ty.payload else {
            return Ok(value);
        };
        let array = ArrayDescriptor::from_value(value)?;
        let dynamic = self.presence_is_dynamic(array);
        if dynamic || self.presence_free(element, value.array_density) {
            let end = self.label();
            // Why the cell is tested: a copy of an array of unknown layout has flags only when
            // that array had them, and those flags must stay.
            if dynamic {
                let flags = self.descriptor_presence(array);
                let build = self.label();
                self.jump_if_null(flags.slot, build);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&build);
            }
            let length = self.array_logical_length(array);
            // Why the capacity of the storage and not the length: a flag array is as long as the
            // storage behind it, and a later push inside the capacity writes its flag.
            let payload = self.array_backing(array);
            let capacity = self.int32_temporary();
            self.abi_extern(
                &typeudon_externs::signature(
                    &payload.udon_type(),
                    "get_Length",
                    &[],
                    "SystemInt32",
                ),
                &[payload.slot],
                capacity.0,
            );
            let presence = self.backing_slot(ArrayElementKind::Scalar(ScalarKind::Boolean));
            self.abi_extern(
                KnownExtern::BooleanArrayCtor.signature(),
                &[capacity.0],
                presence.slot,
            );
            self.mark_all_present(presence.slot, length);
            self.set_descriptor_cell(array, 2, presence.slot);
            self.mark(&end);
        }
        value.array_density = ArrayDensity::Sparse;
        Ok(value)
    }
    /// Whether arrays of this element kind can go without a presence cell at all.
    fn presence_free_kind(element: ArrayElementKind) -> bool {
        matches!(
            element,
            ArrayElementKind::Scalar(_)
                | ArrayElementKind::Int32Number
                | ArrayElementKind::Int64BigInt
        )
    }
    /// A local representation mismatch cannot be repaired by a different
    /// allocation elsewhere in the program.
    fn lean_violation<T>(&self) -> Result<T> {
        Err(crate::refusals::reject(
            crate::refusals::RuleId::AnArrayWithAFlagFreeLayout,
            format_args!("an array with a flag-free layout needs a presence cell here"),
        ))
    }
    fn load_present_array_element(&mut self, element: ArrayElement, result: Value) -> Result<()> {
        // The caller established in-bounds access. A tagged backing already
        // distinguishes a hole and stored undefined from a stored null and
        // payload, so the undefined-capable result needs only one state read.
        // A legacy nullable-only result still uses its original occupancy proof.
        if element.array.element.has_slot_state_tags()
            && result.ty.undefined
            && element.array.grown.is_none()
        {
            return self.load_slot_value_state(element, result);
        }
        // A dense array has no hole below its length, so the flag of an element the caller found
        // inside the length is set.
        // `proven_present` here means the array has no hole at all, so the flag of an element the
        // caller found inside the length is set as it is in a dense array.
        if (element.array.density == ArrayDensity::Dense || element.proven_present)
            && matches!(
                element.array.element,
                ArrayElementKind::Scalar(_)
                    | ArrayElementKind::Int32Number
                    | ArrayElementKind::Int64BigInt
            )
        {
            let value = self.load_array_element(element);
            self.copy_value(value, result)?;
            if let (Some(payload), Ok(number)) = (result.payload, value.plain())
                && let Some(cell) = self.int32_source(number)
            {
                self.mode.int32_element = Some((payload, cell.slot));
            }
            return Ok(());
        }
        let end = self.label();
        if self.presence_is_dynamic(element.array) {
            // Why the cell is tested: an array of unknown layout keeps no presence cell when it is
            // flag-free, and every position inside its length is present then.
            let presence = self.descriptor_presence(element.array);
            let null = self.null_object();
            let flag_free = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[presence.slot, null],
                flag_free.slot,
            );
            let flagged = self.label();
            let load = self.label();
            self.push(flag_free.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(flagged));
            // Why the length is tested: a flag-free array has no flag that is unset past its
            // length, and the storage may hold more than the length.
            let length = self.array_logical_length(element.array);
            let inside = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::IntLess.signature(),
                &[element.index.0, length.0],
                inside.slot,
            );
            self.push(inside.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            self.buffer.code.push(Instruction::Jump(load));
            self.mark(&flagged);
            let present = self.temporary(ScalarKind::Boolean);
            self.read_slot_occupied(presence, element.index, present.slot);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            self.mark(&load);
        } else {
            let load = self.label();
            if let Some(grown) = element.array.grown {
                self.push(grown);
                self.buffer.code.push(Instruction::JumpIfFalse(load));
            }
            let presence = self.array_presence(element.array)?;
            let present = self.temporary(ScalarKind::Boolean);
            self.read_slot_occupied(presence, element.index, present.slot);
            self.push(present.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(end));
            if element.array.grown.is_some() {
                self.mark(&load);
            }
        }
        if element.array.element.null_payload() || element.array.element.stores_undefined() {
            self.load_tagged_array_element(element, result)?;
        } else {
            let value = self.load_array_element(element);
            self.copy_value(value, result)?;
            if let (Some(payload), Ok(number)) = (result.payload, value.plain())
                && let Some(cell) = self.int32_source(number)
            {
                self.mode.int32_element = Some((payload, cell.slot));
            }
        }
        self.mark(&end);
        Ok(())
    }
    /// Decode the occupied null payload as the element kind's distinguished absent value.
    /// The caller has already checked occupancy where the index might be a hole.
    fn load_tagged_array_element(&mut self, element: ArrayElement, result: Value) -> Result<()> {
        let element_type = element.array.element.value_type();
        if element_type.payload.is_none() {
            return self.copy_value(Value::absent(element_type), result);
        }
        if element.array.element.has_slot_state_tags() {
            return self.load_slot_value_state(element, result);
        }
        let null = self.null_object();
        let is_null = self.temporary(ScalarKind::Boolean);
        // Why the element is read into an object slot and rebuilt by `Convert`: the result of an
        // object array `Get` is stored under its own type, not the slot's declared one
        // (checked through public APIs), so a scalar slot would stop being one
        // (see `load_frame_slot`). A text array is a string array and reads typed.
        let (tested, value) = if let Some(kind) = boxed_nullable_kind(element.array.element) {
            let backing = self.array_backing(element.array);
            let boxed = self.boxed_slot();
            self.abi_extern(
                KnownExtern::ObjectGet.signature(),
                &[backing.slot, element.index.0],
                boxed,
            );
            let typed = self.allocate(element.array.element.value_type());
            (boxed, Some((boxed, kind, typed)))
        } else {
            let loaded = self.load_array_element(element);
            (loaded.slot(), None)
        };
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[tested, null],
            is_null.slot,
        );
        let present = self.label();
        let end = self.label();
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        self.copy_value(
            Value::absent(if element.array.element.stores_undefined() {
                ValueType::UNDEFINED
            } else {
                ValueType::NULL
            }),
            result,
        )?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        match value {
            Some((boxed, kind, typed)) => {
                self.unbox_scalar(boxed, kind, typed.slot());
                self.copy_value(typed, result)?;
            }
            None => {
                let loaded = self.load_array_element(element);
                self.copy_value(loaded, result)?;
            }
        }
        self.mark(&end);
        // A host object element is destroyed from outside while the array still holds it.
        self.judge_destroyed(result);
        Ok(())
    }
    /// A scalar slot rebuilt from a boxed one: `Convert` gives the slot its own type back.
    fn unbox_scalar(&mut self, boxed: SlotId, kind: ScalarKind, output: SlotId) {
        let name = kind.udon_type().trim_start_matches("System");
        self.abi_extern(&ids::unbox(name), &[boxed], output);
    }
    /// An occupied slot may contain an explicit undefined. The cursor is an internal
    /// array-walk position; still compare against the live length before reading its flag.
    pub(super) fn array_index_occupied(
        &mut self,
        receiver: Value,
        position: Value,
    ) -> Result<ScalarValue> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let position = self.bounded_int32(position.plain()?);
        self.index_occupancy(array, position)
    }

    fn index_occupancy(
        &mut self,
        array: ArrayDescriptor,
        position: integer::Int32Value,
    ) -> Result<ScalarValue> {
        let length = self.array_logical_length(array);
        let result = self.temporary(ScalarKind::Boolean);
        let no = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(no.slot, result.slot);
        let end = self.label();
        let zero = self.int32_literal(0);
        let nonnegative = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreaterEqual.signature(),
            &[position.0, zero.0],
            nonnegative.slot,
        );
        self.push(nonnegative.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let within = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[position.0, length.0],
            within.slot,
        );
        self.push(within.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let flags = self.array_presence(array)?;
        self.read_slot_occupied(flags, position, result.slot);
        self.mark(&end);
        Ok(result)
    }
    /// The presence cell of an array that is not lean. Why an error for a lean one: the caller
    /// reads or tests a flag that such an array does not have.
    fn array_presence(&mut self, array: ArrayDescriptor) -> Result<ArrayBacking> {
        match self.array_presence_cell(array)? {
            Some(presence) => Ok(presence),
            None => self.lean_violation(),
        }
    }
    /// Whether this array may or may not keep a presence cell, so the cell is read
    /// and tested where the flag is needed. Why not in the validation: its parameters carry no
    /// layout and its output is discarded.
    fn presence_is_dynamic(&self, array: ArrayDescriptor) -> bool {
        !self.mode.validating
            && array.density == ArrayDensity::Unknown
            && Self::presence_free_kind(array.element)
    }
    /// Marks the position present in the flags of an array that keeps them, and does nothing for
    /// one that keeps none.
    fn set_dynamic_flag(
        &mut self,
        array: ArrayDescriptor,
        index: integer::Int32Value,
        value: bool,
    ) {
        let cell = self.descriptor_presence(array);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        let present = self.literal(ScalarKind::Boolean, value.to_string());
        self.abi_void(
            KnownExtern::BooleanArraySet.signature(),
            &[cell.slot, index.0, present.slot],
        );
        self.mark(&end);
    }
    /// Moves the flags of an array of unknown layout down by one with its elements, and clears the
    /// one that is left behind.
    fn shift_dynamic_presence(
        &mut self,
        array: ArrayDescriptor,
        one: integer::Int32Value,
        zero: integer::Int32Value,
        remaining: integer::Int32Value,
    ) {
        let cell = self.descriptor_presence(array);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        self.copy_backing_range(cell, cell, Some(one), zero, remaining);
        self.set_dynamic_flag(array, remaining, false);
        self.mark(&end);
    }
    /// Apply an in-place operation to each backing that the descriptor holds.
    /// Unknown scalar layouts have a nullable presence backing.
    fn with_present_backings(
        &mut self,
        array: ArrayDescriptor,
        mut emit: impl FnMut(&mut Self, ArrayBacking),
    ) -> Result<()> {
        if self.presence_is_dynamic(array) {
            for backing in self.array_storage_without_presence(array).backings() {
                emit(self, backing);
            }
            let flags = self.descriptor_presence(array);
            let end = self.label();
            self.jump_if_null(flags.slot, end);
            emit(self, flags);
            self.mark(&end);
        } else {
            for backing in self.array_storage(array)?.backings() {
                emit(self, backing);
            }
        }
        Ok(())
    }
    /// The payload backing; the caller handles the nullable presence backing separately.
    fn array_storage_without_presence(&mut self, array: ArrayDescriptor) -> ArrayStorage {
        ArrayStorage {
            payload: self.array_backing(array),
            presence: None,
        }
    }
    /// Gives `target` a presence cell of `capacity` positions when `source` has one, and copies the
    /// flags of the range with the elements. Why a branch: whether `source` keeps flags is known at
    /// run time only, and a copy of a flag-free array must stay flag-free, because code that sees
    /// the copy as dense does not write flags.
    fn copy_dynamic_presence(
        &mut self,
        source: ArrayDescriptor,
        target: ArrayDescriptor,
        range: (
            integer::Int32Value,
            integer::Int32Value,
            integer::Int32Value,
        ),
        capacity: integer::Int32Value,
    ) {
        let (start, offset, count) = range;
        let source_cell = self.descriptor_presence(source);
        let null = self.null_object();
        let flag_free = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[source_cell.slot, null],
            flag_free.slot,
        );
        let end = self.label();
        let flagged = self.label();
        self.push(flag_free.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(flagged));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&flagged);
        let target_cell = self.descriptor_presence(target);
        let missing = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[target_cell.slot, null],
            missing.slot,
        );
        let present = self.label();
        self.push(missing.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let created = self.backing_slot(ArrayElementKind::Scalar(ScalarKind::Boolean));
        self.abi_extern(
            KnownExtern::BooleanArrayCtor.signature(),
            &[capacity.0],
            created.slot,
        );
        self.set_descriptor_cell(target, 2, created.slot);
        self.mark(&present);
        let target_cell = self.descriptor_presence(target);
        self.copy_backing_range(source_cell, target_cell, Some(start), offset, count);
        self.mark(&end);
    }
    /// The presence cell of the descriptor, null for an array that keeps none.
    fn descriptor_presence(&mut self, array: ArrayDescriptor) -> ArrayBacking {
        let presence = self.backing_slot(slot_state_kind(array.element));
        if let Some(shadow) = self.descriptor_shadows.get(&array.slot).copied()
            && let Some(cell) = shadow.presence
        {
            self.copy(cell, presence.slot);
            return presence;
        }
        let index = self.int32_literal(2);
        self.abi_descriptor_get(array.slot, index.0, presence.slot);
        presence
    }
    fn array_presence_cell(&mut self, array: ArrayDescriptor) -> Result<Option<ArrayBacking>> {
        if !(!self.presence_is_dynamic(array)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ArrayOperationRequiresAStaticallyKnownPresence,
                format_args!("array operation requires a statically known presence layout"),
            ));
        };
        if self.presence_free(array.element, array.density) {
            return Ok(None);
        }
        let presence = self.backing_slot(slot_state_kind(array.element));
        if let Some(shadow) = self.descriptor_shadows.get(&array.slot).copied()
            && let Some(cell) = shadow.presence
        {
            self.copy(cell, presence.slot);
            return Ok(Some(presence));
        }
        let index = self.int32_literal(2);
        self.abi_descriptor_get(array.slot, index.0, presence.slot);
        Ok(Some(presence))
    }
    fn array_logical_length(&mut self, array: ArrayDescriptor) -> integer::Int32Value {
        let length = self.int32_temporary();
        if let Some(shadow) = self.descriptor_shadows.get(&array.slot).copied() {
            self.copy(shadow.length, length.0);
            return length;
        }
        let index = self.int32_literal(1);
        self.abi_descriptor_get(array.slot, index.0, length.0);
        length
    }
    fn set_descriptor_cell(&mut self, array: ArrayDescriptor, position: i32, value: SlotId) {
        let shadow = self.descriptor_shadows.get(&array.slot).copied();
        if !(position == 1 && shadow.is_some_and(|shadow| shadow.owns_length)) {
            let index = self.int32_literal(position);
            self.descriptor_set(array.slot, index.0, value);
        }
        if let Some(shadow) = shadow {
            let cell = match position {
                0 => shadow.backing,
                1 => Some(shadow.length),
                2 => shadow.presence,
                _ => None,
            };
            if let Some(cell) = cell {
                self.copy(value, cell);
            }
        }
    }
    fn descriptor_set(&mut self, array: SlotId, index: SlotId, value: SlotId) {
        self.push(array);
        self.push(index);
        self.push(value);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
    }
    /// Allocates a descriptor's private backing, sharing only a proved zero-capacity cell.
    /// A zero backing has no writable position. Growth replaces the descriptor's backing,
    /// and conversions to observable native arrays copy the backing instead of returning it.
    fn initialize_backing(
        &mut self,
        element: ArrayElementKind,
        length: integer::Int32Value,
    ) -> ArrayBacking {
        let (backing, ready) = if matches!(self.slot_constant(length.0), Some(fold::Const::I32(0)))
        {
            // The actual array type, not the logical element type, determines what it can hold.
            let ty: SlotType = backing_type_name(element).into();
            let (slot, built) = if let Some(&pair) = self.slots.empty_array_backings.get(&ty) {
                pair
            } else {
                let slot = self.backing_slot(element).slot;
                let built = self.temporary(ScalarKind::Boolean).slot;
                // Like a lazily built switch table, neither cell belongs to the first frame
                // that reaches it. Restoring a recursive or suspended frame must not rewind it.
                self.slots.stack_scratch.extend([slot, built]);
                self.slots.empty_array_backings.insert(ty, (slot, built));
                (slot, built)
            };
            let build = self.label();
            let ready = self.label();
            self.push(built);
            self.buffer.code.push(Instruction::JumpIfFalse(build));
            self.buffer.code.push(Instruction::Jump(ready));
            self.mark(&build);
            (ArrayBacking { slot, element }, Some((built, ready)))
        } else {
            (self.backing_slot(element), None)
        };
        self.abi_extern(
            &typeudon_externs::signature(
                &backing.udon_type(),
                "ctor",
                &["SystemInt32"],
                &backing.udon_type(),
            ),
            &[length.0],
            backing.slot,
        );
        if let Some((built, ready)) = ready {
            let truth = self.literal(ScalarKind::Boolean, "true".into()).slot;
            self.copy(truth, built);
            self.mark(&ready);
        }
        backing
    }

    /// Allocates a fresh descriptor of `array` and returns its element backing.
    fn initialize_array(
        &mut self,
        array: ArrayDescriptor,
        length: integer::Int32Value,
    ) -> ArrayBacking {
        let backing = self.initialize_backing(array.element, length);
        let cells = self.int32_literal(4);
        self.initialize_descriptor(array.slot, cells.0);
        self.set_descriptor_cell(array, 0, backing.slot);
        self.set_descriptor_cell(array, 1, length.0);
        // Why no cell for an array of unknown layout: it is given the layout of the array it
        // copies, which `copy_dynamic_presence` settles at run time.
        if !self.presence_is_dynamic(array) && !self.presence_free(array.element, array.density) {
            let presence = self.initialize_backing(slot_state_kind(array.element), length);
            self.set_descriptor_cell(array, 2, presence.slot);
        }
        // Cell 3 (the property table) stays null until `store_array_property_token` needs it:
        // most arrays never get a property, and the table is a host allocation per array.
        backing
    }
    pub(super) fn present_truthiness(&mut self, value: Value) -> Result<ScalarValue> {
        if value.ty.is_opaque() {
            return self.opaque_truthiness(value);
        }
        if matches!(
            value.ty.payload,
            Some(
                PayloadKind::Array(_)
                    | PayloadKind::TypedArray(_)
                    | PayloadKind::NativeArray(_)
                    | PayloadKind::Object(_)
                    | PayloadKind::View(_)
                    | PayloadKind::Map(_)
                    | PayloadKind::Builtin(_)
                    | PayloadKind::Native(_)
            )
        ) {
            return Ok(self.literal(ScalarKind::Boolean, "true".into()));
        }
        if Self::is_mixed(value.ty) {
            let result = self.temporary(ScalarKind::Boolean);
            self.mixed_dispatch(value, |emitter, scalar| {
                let truth = emitter.scalar_truthiness(scalar.plain()?)?;
                emitter.copy(truth.slot, result.slot);
                Ok(())
            })?;
            return Ok(result);
        }
        self.scalar_truthiness(value.plain()?)
    }
    pub(super) fn reference_equality(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Result<ScalarValue> {
        // Two Unity references of related classes compare as their nearest common base.
        let (left, right) = if matches!(
            (left.ty.payload, right.ty.payload),
            (
                Some(PayloadKind::Native(NativeKind::External(a))),
                Some(PayloadKind::Native(NativeKind::External(b))),
            ) if a != b
        ) {
            let common = left.ty.present().join(right.ty.present())?;
            (
                Value { ty: common, ..left },
                Value {
                    ty: common,
                    ..right
                },
            )
        } else if matches!(
            (left.ty.payload, right.ty.payload),
            (
                Some(PayloadKind::Object(_) | PayloadKind::View(_)),
                Some(PayloadKind::Object(_) | PayloadKind::View(_)),
            )
        ) {
            // A view is the object's own handle, so an object and a view of it (or two views)
            // share one reference whatever interface the compared type names.
            let ty = ValueType {
                payload: left.ty.payload,
                ..right.ty
            };
            (left, Value { ty, ..right })
        } else {
            (left, right)
        };
        operators::require_reference_identity(operator, left.ty, right.ty)?;
        let result = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[left.slot(), right.slot()],
            result.slot,
        );
        if operator == BinaryOperator::StrictInequality {
            let signature =
                unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
            return Ok(self.extern_value(&signature, &[result], ScalarKind::Boolean));
        }
        Ok(result)
    }
    /// An array of the values, which the caller has already computed: its length and
    /// initialized prefix are exactly the number of values.
    pub(super) fn array_of_values(
        &mut self,
        kind: ArrayElementKind,
        values: &[Value],
        density: ArrayDensity,
    ) -> Result<Value> {
        let mut result = self.allocate(ValueType::array(kind));
        result.array_density = density;
        let reference = ArrayDescriptor::from_value(result)?;
        let length = self.int32_constant(
            i32::try_from(values.len()).context("too many items for an Int32 count or index")?,
        );
        self.initialize_array(reference, length);
        let storage = Some(self.array_storage(reference)?);
        for (index, value) in values.iter().enumerate() {
            let index = self.int32_literal(
                i32::try_from(index).context("too many items for an Int32 count or index")?,
            );
            self.store_array_element_into(
                ArrayElement {
                    array: reference,
                    index,
                    proven_present: false,
                    inside: false,
                    appends: false,
                },
                storage,
                *value,
            )?;
        }
        result.array_bounds =
            ArrayBounds::length(values.len()).strengthen(ArrayBounds::length(values.len()));
        Ok(result)
    }
    /// The length of an array that has every element up to it, or `None` where it may have a hole.
    pub(super) fn dense_array_length(
        &mut self,
        value: Value,
    ) -> Result<Option<integer::Int32Value>> {
        if value.density() != ArrayDensity::Dense {
            return Ok(None);
        }
        let array = ArrayDescriptor::from_value(value)?;
        Ok(Some(self.array_logical_length(array)))
    }
    /// The element of a dense array at an index that is below its length.
    pub(super) fn dense_array_element(
        &mut self,
        value: Value,
        index: integer::Int32Value,
    ) -> Result<Value> {
        let element = ArrayElement {
            array: ArrayDescriptor::from_value(value)?,
            index,
            proven_present: true,
            inside: true,
            appends: false,
        };
        if element.array.element.stores_undefined() {
            self.read_array_element(element)
        } else {
            Ok(self.load_array_element(element))
        }
    }
    /// An array of `length` elements, each of which the caller stores before it is read.
    pub(super) fn unfilled_array(
        &mut self,
        kind: ArrayElementKind,
        length: integer::Int32Value,
        density: ArrayDensity,
    ) -> Result<Value> {
        let mut result = self.allocate(ValueType::array(kind));
        result.array_density = density;
        self.initialize_array(ArrayDescriptor::from_value(result)?, length);
        Ok(result)
    }
    /// Stores into an array that `unfilled_array` made, at an index below its length.
    pub(super) fn fill_array_element(
        &mut self,
        array: Value,
        index: integer::Int32Value,
        value: Value,
    ) -> Result<()> {
        let array = ArrayDescriptor::from_value(array)?;
        let storage = Some(self.array_storage(array)?);
        self.store_array_element_into(
            ArrayElement {
                array,
                index,
                proven_present: false,
                inside: false,
                appends: false,
            },
            storage,
            value,
        )
    }
    pub(super) fn array_literal(
        &mut self,
        kind: ArrayElementKind,
        items: &[ArrayItem],
        density: ArrayDensity,
    ) -> Result<Value> {
        let mut result = self.allocate(ValueType::array(kind));
        result.array_density = density;
        let mut reference = ArrayDescriptor::from_value(result)?;
        if items
            .iter()
            .all(|element| matches!(element, ArrayItem::Element(_)))
        {
            let length = self.int32_constant(
                i32::try_from(items.len()).context("too many items for an Int32 count or index")?,
            );
            let backing = self.initialize_array(reference, length);
            if self.copy_constant_elements(reference, backing, items) {
                result.array_bounds = ArrayBounds::length(items.len());
                return Ok(result);
            }
            // A sparse array may be reallocated by a store past its end; no element
            // expression can reach this array before the literal is complete.
            let storage = (density != ArrayDensity::Sparse)
                .then(|| self.array_storage(reference))
                .transpose()?;
            let mut initialized = 0;
            for (index, element) in items.iter().enumerate() {
                let ArrayItem::Element(expression) = element else {
                    unreachable!()
                };
                let value = self.expression(expression)?;
                if index == initialized && !value.ty.nullable() {
                    initialized += 1;
                }
                let index = self.int32_literal(
                    i32::try_from(index).context("too many items for an Int32 count or index")?,
                );
                self.store_array_element_into(
                    ArrayElement {
                        array: reference,
                        index,
                        proven_present: false,
                        inside: false,
                        appends: false,
                    },
                    storage,
                    value,
                )?;
            }
            result.array_bounds =
                ArrayBounds::length(items.len()).strengthen(ArrayBounds::length(initialized));
            return Ok(result);
        }
        let zero = self.int32_constant(0);
        self.initialize_array(reference, zero);
        let mut minimum = 0usize;
        for element in items {
            match element {
                ArrayItem::Guarded {
                    test,
                    when,
                    value: expression,
                    kind: guarded_kind,
                } => {
                    debug_assert_eq!(*guarded_kind, kind);
                    // The guarded store has the same conversion and presence obligations as
                    // a literal store. Only an executed store increments the live length.
                    let run = self.label();
                    let end = self.label();
                    if *when {
                        self.condition(test, &run, &end)?;
                    } else {
                        self.condition(test, &end, &run)?;
                    }
                    self.mark(&run);
                    self.append_array_literal_element(reference, kind, expression)?;
                    self.mark(&end);
                }
                ArrayItem::Spread(spread) => {
                    let value = self.expression(spread)?;
                    let value = if value.ty == ValueType::plain(ScalarKind::String) {
                        self.string_code_points(value)?
                    } else {
                        value
                    };
                    if !(matches!(value.ty.payload, Some(PayloadKind::Array(_)))) {
                        return Err(crate::refusals::reject(
                            crate::refusals::RuleId::AnArrayLiteralCanSpreadAnArray,
                            format_args!(
                                "an array literal can spread an array or a string only, not another iterable"
                            ),
                        ));
                    };
                    let source = ArrayDescriptor::from_value(value)?;
                    self.require_copy_hole_free(
                        Some(spread),
                        value,
                        crate::refusals::RuleId::SpreadingAnArrayThatMayHaveHoles,
                        "spreading an array that may have holes is unsupported",
                    )?;
                    (reference.density, result.array_density) = literal_spread_density(
                        kind,
                        reference.density,
                        result.array_density,
                        source.density,
                        self.mode.validating,
                    );
                    if source.element != kind
                        && super::nullable::object_layouts_differ(
                            source.element.value_type(),
                            kind.value_type(),
                        )
                    {
                        return Err(crate::refusals::width_subtyping(
                            crate::refusals::RuleId::WidthSubtyping,
                            source.element.value_type(),
                            kind.value_type(),
                        ));
                    }
                    minimum = minimum
                        .checked_add(value.array_bounds.minimum_len())
                        .ok_or_else(|| anyhow::anyhow!("array minimum length overflow"))?;
                    self.append_array_spread(source, reference)?;
                }
                ArrayItem::Element(expression) => {
                    self.append_array_literal_element(reference, kind, expression)?;
                    minimum = minimum
                        .checked_add(1)
                        .ok_or_else(|| anyhow::anyhow!("array minimum length overflow"))?;
                }
            }
        }
        i32::try_from(minimum).context("too many items for an Int32 count or index")?;
        result.array_bounds = ArrayBounds::length(minimum);
        Ok(result)
    }
    /// Store one literal element of `kind` into `reference`: the same conversion, width,
    /// presence and element-type obligations on every element path, including a guarded one.
    fn append_array_literal_element(
        &mut self,
        reference: ArrayDescriptor,
        kind: ArrayElementKind,
        expression: &Expr,
    ) -> Result<()> {
        let value = self.expression(expression)?;
        let value = self.widen_runtime_stored(value, store_fit::ScalarStorage::Array(kind))?;
        let value = self.adapt_mixed(value, kind.value_type())?;
        if value.ty != kind.value_type()
            && super::nullable::object_layouts_differ(value.ty, kind.value_type())
        {
            return Err(crate::refusals::width_subtyping(
                crate::refusals::RuleId::WidthSubtyping,
                value.ty,
                kind.value_type(),
            ));
        }
        if value.ty.undefined && !kind.admits_undefined() {
            return Err(nullable::absent_refusal());
        }
        // The admitted element type includes the presence the array's density can hold.
        ensure!(
            reference.admitted().accepts(value.ty),
            "array literal requires its actual element type"
        );
        self.append_array_values(reference, &[value])?;
        Ok(())
    }
    /// The length of a new array as a value the backend can allocate with, and the least and the
    /// most it can be, or a refusal when it is not a proven nonnegative Int32 integer.
    pub(super) fn array_length_proof(
        &mut self,
        length: Value,
        range: Option<integer_range::Range>,
    ) -> Result<(integer::Int32Value, usize, usize)> {
        let length = length.plain()?;
        ensure!(
            length.kind == ScalarKind::Number,
            "Array length requires actual Number"
        );
        let number = self
            .proof
            .known_numbers
            .get(&length.slot)
            .map(|bits| f64::from_bits(*bits));
        Ok(match number {
            Some(number) => {
                if !int32_value(number, NegativeZero::Zero).is_some_and(|length| length >= 0) {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::ArrayLengthMustBeAProvenNonnegative,
                        format_args!("Array length must be a proven nonnegative Int32 integer"),
                    ));
                };
                // Both backing arrays are allocated at the length, where Node reserves nothing for
                // holes, so a constant length beyond the ceiling of a sparse store is refused the
                // same way. A length that is only bounded above is not: its bound says nothing
                // about the size it takes.
                if number > MAX_SPARSE_INDEX as f64 || number.is_nan() {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::AnArrayOfMoreThanMaxSparse,
                        format_args!(
                            "an Array of more than {MAX_SPARSE_INDEX} elements would allocate that many cells up front; Udon has no sparse array representation"
                        ),
                    ));
                };
                (
                    self.int32_constant(number as i32),
                    number as usize,
                    number as usize,
                )
            }
            None if range.is_some_and(integer_range::Range::array_length) => {
                let range = range.unwrap();
                (
                    self.bounded_int32(length),
                    range.min as usize,
                    range.max as usize,
                )
            }
            None => (self.runtime_array_length(length)?, 0, i32::MAX as usize),
        })
    }
    /// The length of `new Array(length)` that no proof covers: Node throws a `RangeError` for a
    /// length that is not an integer of 0 to 2 ** 32 - 1, and a length beyond Int32 is more than
    /// an array here can hold, so it raises the allocation error as a typed array does.
    fn runtime_array_length(&mut self, input: ScalarValue) -> Result<integer::Int32Value> {
        let ready = self.label();
        let invalid = self.out_of_range_label();
        let resource = self.out_of_range_label();
        // Why 2^32 - 1: ECMAScript's longest array. A longer one than Int32 holds is an
        // allocation failure, not an invalid length.
        self.require_whole(input, 0.0, 4294967295.0, invalid)?;
        let maximum = self.number_literal(f64::from(i32::MAX));
        let bounded = self.scalar_binary(BinaryOperator::LessEqualThan, input, maximum)?;
        self.push(bounded.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(resource));
        self.buffer.code.push(Instruction::Jump(ready));
        for (label, reason) in [(invalid, 5), (resource, 2)] {
            self.mark(&label);
            let error = self.allocation_error(input, reason);
            self.capture_exception(error)?;
            self.raise()?;
        }
        self.mark(&ready);
        Ok(self.bounded_int32(input))
    }
    pub(super) fn array_construct(
        &mut self,
        kind: ArrayElementKind,
        length: Value,
        range: Option<integer_range::Range>,
        storage: ArrayDensity,
    ) -> Result<Value> {
        let (length_slot, minimum, maximum) = self.array_length_proof(length, range)?;
        let mut value = self.allocate(ValueType::array(kind));
        value.array_density = match storage {
            ArrayDensity::Dense | ArrayDensity::Sparse => storage,
            ArrayDensity::Unknown if kind.is_reference() && maximum == 0 => ArrayDensity::Dense,
            ArrayDensity::Unknown => ArrayDensity::Sparse,
        };
        value.array_bounds = ArrayBounds::length(minimum);
        let descriptor = ArrayDescriptor::from_value(value)?;
        let length = length_slot;
        self.initialize_array(descriptor, length);
        Ok(value)
    }
    pub(super) fn array_slice(
        &mut self,
        receiver: Value,
        values: &[Value],
        decided: &slice::Decided,
    ) -> Result<Value> {
        let source = ArrayDescriptor::from_value(receiver)?;
        // Why the bare call skips `slice_bounds`: start 0 and end `length` are both known Int32
        // values, so the count is the length and the Double clamping arithmetic has no effect.
        let (start, count) = if values.is_empty() {
            (self.int32_literal(0), self.array_logical_length(source))
        } else {
            let length = self.array_length(source);
            self.slice_bounds(length, values, decided)?
        };
        let mut result = self.allocate(ValueType::array(source.element));
        result.array_density = source.density;
        // Why only the bare call: a copy of the whole receiver has the receiver's length and the
        // elements present in the receiver, while a range has neither.
        if values.is_empty() {
            result.array_bounds = receiver.array_bounds;
        }
        let target = ArrayDescriptor::from_value(result)?;
        self.initialize_array(target, count);
        let dynamic = self.presence_is_dynamic(source);
        let (source_storage, target_storage) = if dynamic {
            (
                self.array_storage_without_presence(source),
                self.array_storage_without_presence(target),
            )
        } else {
            (self.array_storage(source)?, self.array_storage(target)?)
        };
        let zero = self.int32_literal(0);
        if dynamic {
            self.copy_dynamic_presence(source, target, (start, zero, count), count);
        }
        let (source, target) = (source_storage, target_storage);
        self.copy_backing_range(source.payload, target.payload, Some(start), zero, count);
        if let Some((source, target)) = source.presence.zip(target.presence) {
            self.copy_backing_range(source, target, Some(start), zero, count);
        }
        Ok(result)
    }
    /// Refuses the values `push` cannot store in an array of this kind.
    pub(super) fn check_pushable(array: ArrayDescriptor, values: &[Value]) -> Result<()> {
        let admitted = array.admitted();
        for value in values {
            if let Some(failure) = store_fit::push_failure(value.ty, admitted) {
                match failure {
                    store_fit::PushFailure::NumberForSingle => {
                        super::nullable::reject_number_for_single(admitted, value.ty)?;
                    }
                    store_fit::PushFailure::WidthSubtyping => {
                        return Err(crate::refusals::width_subtyping(
                            crate::refusals::RuleId::WidthSubtyping,
                            value.ty,
                            admitted,
                        ));
                    }
                    // A read of a position not proved present (a row of rows, a tuple position, a
                    // string index) may be `undefined`, which an array without holes cannot hold.
                    store_fit::PushFailure::Undefined => {
                        return Err(crate::refusals::reject(
                            crate::refusals::RuleId::ArrayPushRequiresTheActualElementKind,
                            format_args!(
                                "array push requires the actual element kind and permitted presence: the value may be undefined, which an array without holes cannot hold"
                            ),
                        ));
                    }
                    store_fit::PushFailure::DoesNotFit => {
                        return Err(store_fit::StoreMismatch::ArrayPush.error());
                    }
                }
            }
        }
        Ok(())
    }
    pub(super) fn array_push(&mut self, receiver: Value, values: &[Value]) -> Result<ScalarValue> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let values = &self.widen_all(values, array.element)?;
        Self::check_pushable(array, values)?;
        let length = self.append_array_values(array, values)?;
        Ok(self.int32_number(length))
    }
    /// The hole that `map` leaves in `result` for a position of `source` that has no element. A
    /// source without holes that keeps its captured length has an element at every position
    /// the loop reaches, so nothing is appended for it.
    pub(super) fn array_push_hole(
        &mut self,
        result: Value,
        source: Value,
        source_expr: Option<ExprId>,
    ) -> Result<()> {
        if self.mode.validating && source.density() == ArrayDensity::Unknown {
            self.defer(ProofRule::PushHoleDensity);
            return Ok(());
        }
        let intact = source_expr.is_some_and(|id| self.facts.array_mutation.walk_keeps_length(id));
        // An array of null holes has no hole inside its length: an unset flag there is a stored
        // `null`, which `map` visits like any element. Only a position that a callback removed
        // before its visit is a hole of the result, so, like a dense array, it needs nothing
        // when the array cannot shrink.
        let holeless = source.density() == ArrayDensity::Dense
            || matches!(source.ty.payload, Some(PayloadKind::Array(kind)) if kind.null_holes());
        if holeless && intact {
            return Ok(());
        }
        if !(result.density() == ArrayDensity::Sparse) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::MapOfAnArrayThatMayHave,
                format_args!(
                    "map of an array that may have holes needs a result whose holes the analysis tracked: a hole cannot be stored in an array of references"
                ),
            ));
        };
        let array = ArrayDescriptor::from_value(result)?;
        if array.element.stores_undefined() {
            let index = self.array_logical_length(array);
            self.extend_sparse_array(array, index)?;
            let flags = self.array_presence(array)?;
            self.set_array_flag(flags, index, false);
        } else {
            self.array_push(result, &[Value::absent(ValueType::UNDEFINED)])?;
        }
        Ok(())
    }
    /// `array.shift()`: the first element (`undefined` for an empty array or a hole), after which
    /// the remaining elements and their presence flags move down one place and the length drops
    /// by one. `present` is the analyses' proof that the call removes an element of a non-empty
    /// array without holes.
    pub(super) fn array_shift(&mut self, receiver: Value, present: bool) -> Result<Value> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let length = self.array_logical_length(array);
        let zero = self.int32_literal(0);
        let (result, end) = self.removal_result(array, length, present)?;
        let first = ArrayElement {
            array,
            index: zero,
            proven_present: present,
            inside: false,
            appends: false,
        };
        if present {
            let value = self.read_array_element(first)?;
            self.copy_value(value, result)?;
        } else {
            self.load_present_array_element(first, result)?;
        }
        let one = self.int32_literal(1);
        let remaining = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[length.0, one.0],
            remaining.0,
        );
        let dynamic = self.presence_is_dynamic(array);
        let storage = if dynamic {
            self.array_storage_without_presence(array)
        } else {
            self.array_storage(array)?
        };
        for backing in storage.backings() {
            self.copy_backing_range(backing, backing, Some(one), zero, remaining);
        }
        if dynamic {
            self.shift_dynamic_presence(array, one, zero, remaining);
        }
        if let Some(presence) = storage.presence {
            self.write_slot_occupancy(presence, remaining, false);
        }
        self.set_descriptor_cell(array, 1, remaining.0);
        if let Some(end) = end {
            self.mark(&end);
        }
        Ok(result)
    }
    pub(super) fn array_pop(&mut self, receiver: Value, present: bool) -> Result<Value> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let length = self.array_logical_length(array);
        let (result, end) = self.removal_result(array, length, present)?;
        let one = self.int32_literal(1);
        let index = self.int32_temporary();
        self.abi_extern(KnownExtern::IntSub.signature(), &[length.0, one.0], index.0);
        let last = ArrayElement {
            array,
            index,
            proven_present: present,
            inside: false,
            appends: false,
        };
        if present {
            let value = self.read_array_element(last)?;
            self.copy_value(value, result)?;
        } else {
            self.load_present_array_element(last, result)?;
        }
        let dynamic = self.presence_is_dynamic(array);
        if dynamic {
            self.set_dynamic_flag(array, index, false);
        }
        let cells = if dynamic {
            None
        } else {
            self.array_presence_cell(array)?
        };
        if let Some(presence) = cells {
            self.write_slot_occupancy(presence, index, false);
        }
        self.set_descriptor_cell(array, 1, index.0);
        if let Some(end) = end {
            self.mark(&end);
        }
        Ok(result)
    }
    /// The slot a removal stores its element in. Unless the element is known present, it starts
    /// as `undefined` and an empty array jumps to the returned label.
    fn removal_result(
        &mut self,
        array: ArrayDescriptor,
        length: integer::Int32Value,
        present: bool,
    ) -> Result<(Value, Option<LabelId>)> {
        let result = self.allocate(ValueType {
            undefined: !present || array.element.stores_undefined(),
            null: array.element.null_holes() || array.element.null_payload(),
            ..array.element.value_type()
        });
        if present {
            return Ok((result, None));
        }
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        let zero = self.int32_literal(0);
        let nonempty = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreater.signature(),
            &[length.0, zero.0],
            nonempty.slot,
        );
        let end = self.label();
        self.push(nonempty.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        if array.element.null_holes() {
            // The array is not empty, so an unset presence flag is the `null` that was stored.
            self.copy_value(Value::absent(ValueType::NULL), result)?;
        }
        Ok((result, Some(end)))
    }
    /// `array.reverse()`: the logical elements and their presence flags reversed in place, so a
    /// hole moves with its position. The result is the receiver, as in ECMAScript.
    pub(super) fn array_reverse(&mut self, receiver: Value) -> Result<Value> {
        let array = ArrayDescriptor::from_value(receiver)?;
        let length = self.array_logical_length(array);
        let zero = self.int32_literal(0);
        self.with_present_backings(array, |this, backing| {
            this.abi_void(
                KnownExtern::ArrayReverseArrayInt32Int32.signature(),
                &[backing.slot, zero.0, length.0],
            );
        })?;
        Ok(receiver)
    }
    /// `array.copyWithin(target, start, end)`: the range from `start` to `end` copied onto the
    /// array at `target`, cut short at the end of the array, with relative indexes clamped as
    /// `slice` clamps them. The payload and the presence flags move together with the
    /// overlap-safe `Array.Copy`, so a hole is copied as a hole. The result is the receiver.
    pub(super) fn array_copy_within(
        &mut self,
        receiver: Value,
        values: &[Value],
        decided: &slice::Decided,
    ) -> Result<Value> {
        ensure!(
            fault_contracts::host_takes(HostCall::ArrayCopyWithin, values.len()),
            "copyWithin takes a target, a start and an optional end"
        );
        let typed = matches!(receiver.ty.payload, Some(PayloadKind::TypedArray(_)));
        let length = if typed {
            self.typed_array_length(receiver)?
        } else {
            let array = ArrayDescriptor::from_value(receiver)?;
            self.array_length(array)
        };
        let done = self.label();
        let (from, to, take) = if self.bounds_proven(values, decided) {
            let length = self.bounded_int32(length);
            let zero = self.int32_literal(0);
            let [to, from, end] = [(0, zero), (1, zero), (2, length)].map(|(index, omitted)| {
                self.clamped_endpoint(
                    values.get(index).copied(),
                    omitted,
                    length,
                    decided.inside(index),
                )
            });
            let (to, from, end) = (to?, from?, end?);
            let wanted = self.int32_op("Subtraction", end, from);
            // A range that is ordered and fits its target is copied as it is: `Array.Copy` takes
            // a count of zero.
            if decided.ordered {
                (from, to, wanted)
            } else {
                let room = self.int32_op("Subtraction", length, to);
                let take = self.int32_temporary();
                self.copy(wanted.0, take.0);
                let int32 = |value: integer::Int32Value| ScalarValue {
                    slot: value.0,
                    kind: ScalarKind::UdonInt,
                };
                let fits = self.label();
                let over =
                    self.scalar_binary(BinaryOperator::GreaterThan, int32(take), int32(room))?;
                self.push(over.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(fits));
                self.copy(room.0, take.0);
                self.mark(&fits);
                let positive =
                    self.scalar_binary(BinaryOperator::GreaterThan, int32(take), int32(zero))?;
                self.push(positive.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(done));
                (from, to, take)
            }
        } else {
            let zero = self.number_literal(0.0);
            let target = self.index_endpoint(
                values.first().copied(),
                zero,
                length,
                slice::IndexMode::Relative,
            )?;
            let start = self.index_endpoint(
                values.get(1).copied(),
                zero,
                length,
                slice::IndexMode::Relative,
            )?;
            let end = self.index_endpoint(
                values.get(2).copied(),
                length,
                length,
                slice::IndexMode::Relative,
            )?;
            let wanted = self.scalar_binary(BinaryOperator::Subtraction, end, start)?;
            let room = self.scalar_binary(BinaryOperator::Subtraction, length, target)?;
            let count = self.extern_value(
                KnownExtern::MathMin.signature(),
                &[wanted, room],
                ScalarKind::Number,
            );
            let positive = self.scalar_binary(BinaryOperator::GreaterThan, count, zero)?;
            self.push(positive.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(done));
            (
                self.bounded_int32(start),
                self.bounded_int32(target),
                self.bounded_int32(count),
            )
        };
        if typed {
            // `Array.Copy` moves the elements as `memmove` does, so an overlapping range is safe.
            let slot = self.typed_array_receiver(receiver)?;
            self.abi_void(
                KnownExtern::ArrayCopyOffsets.signature(),
                &[slot, from.0, slot, to.0, take.0],
            );
        } else {
            let array = ArrayDescriptor::from_value(receiver)?;
            self.with_present_backings(array, |this, backing| {
                this.copy_backing_range(backing, backing, Some(from), to, take);
            })?;
        }
        self.mark(&done);
        Ok(receiver)
    }
    /// `array.fill(value, start, end)`: the value stored at every logical position from `start` up
    /// to `end` (both optional, negative counted from the end and clamped to the array), so a hole
    /// there becomes present. The result is the receiver. A value that may be `undefined` is
    /// stored as `push` stores it, in an array whose analysis counted that store as an element it
    /// can lack; any other array refuses it.
    /// `fresh_length` is the length of an array the call receiver has just constructed, when it is
    /// a constant.
    pub(super) fn array_fill(
        &mut self,
        receiver: Value,
        values: &[Value],
        fresh_length: Option<u32>,
        decided: &slice::Decided,
    ) -> Result<Value> {
        if matches!(receiver.ty.payload, Some(PayloadKind::TypedArray(_))) {
            return self.typed_array_fill(receiver, values, decided);
        }
        ensure!(
            fault_contracts::host_takes(HostCall::ArrayFill, values.len()),
            "fill takes a value, a start and an optional end"
        );
        let array = ArrayDescriptor::from_value(receiver)?;
        // An array with `null` elements takes a `null` as the element it is; `undefined` stays
        // refused for every kind.
        let stored = store_fit::array_fill_type(array.element, array.density);
        let mut values = values.to_vec();
        // Preserve the existing fill-specific presence admission for Single.
        // The native bigint escape consumes the exact physical element carrier.
        values[0] = self.widen_stored(values[0], stored);
        values[0] =
            self.escape_scalar_storage(values[0], store_fit::ScalarStorage::Array(array.element))?;
        let values = values.as_slice();
        if let Some(failure) = store_fit::array_failure(values[0].ty, stored) {
            match failure {
                store_fit::ArrayFailure::NumberForSingle => {
                    super::nullable::reject_number_for_single(stored, values[0].ty)?;
                }
                store_fit::ArrayFailure::WidthSubtyping => {
                    return Err(crate::refusals::width_subtyping(
                        crate::refusals::RuleId::WidthSubtyping,
                        values[0].ty,
                        stored,
                    ));
                }
                store_fit::ArrayFailure::DoesNotFit => {
                    return Err(store_fit::StoreMismatch::ArrayFill.error());
                }
            }
        }
        let value = values[0];
        if let (Some(length), 1) = (fresh_length, values.len()) {
            return self.fill_constructed(array, receiver, value, length);
        }
        let count = self.array_length(array);
        let proven = self.bounds_proven(&values[1..], &decided.after(1));
        let (start, length) = if proven {
            let count = self.bounded_int32(count);
            let zero = self.int32_literal(0);
            (
                self.clamped_endpoint(values.get(1).copied(), zero, count, decided.inside(1))?,
                self.clamped_endpoint(values.get(2).copied(), count, count, decided.inside(2))?,
            )
        } else {
            let zero = self.number_literal(0.0);
            let first = self.index_endpoint(
                values.get(1).copied(),
                zero,
                count,
                slice::IndexMode::Relative,
            )?;
            let last = self.index_endpoint(
                values.get(2).copied(),
                count,
                count,
                slice::IndexMode::Relative,
            )?;
            let last = self.bounded_int32(last);
            (self.bounded_int32(first), last)
        };
        let end = self.label();
        let in_bounds = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[start.0, length.0],
            in_bounds.slot,
        );
        self.push(in_bounds.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        // One store, then each copy doubles the filled run. A per-element store reloads both
        // backings and tests presence, which costs far more than the log2(count) copies. The
        // store replaces neither backing: every index is below the logical length.
        // Why the cell is read at run time for an array of unknown layout: it keeps flags or not
        // as the array it was made from did, so the payload doubles first and the flags follow
        // only where the cell exists.
        let dynamic = self.presence_is_dynamic(array);
        let storage = if dynamic {
            self.array_storage_without_presence(array)
        } else {
            self.array_storage(array)?
        };
        let first_element = ArrayElement {
            array,
            index: start,
            proven_present: false,
            inside: false,
            appends: false,
        };
        self.store_array_element_into(
            first_element,
            if dynamic { None } else { Some(storage) },
            value,
        )?;
        let count = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[length.0, start.0],
            count.0,
        );
        if dynamic {
            let payload_done = self.label();
            self.double_filled_run(storage, start, count, payload_done);
            self.mark(&payload_done);
            let cell = self.descriptor_presence(array);
            let null = self.null_object();
            let flag_free = self.temporary(ScalarKind::Boolean);
            self.abi_extern(
                KnownExtern::ReferenceEquals.signature(),
                &[cell.slot, null],
                flag_free.slot,
            );
            let flagged = self.label();
            self.push(flag_free.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(flagged));
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&flagged);
            let flags = ArrayStorage {
                payload: cell,
                presence: None,
            };
            self.double_filled_run(flags, start, count, end);
        } else {
            self.double_filled_run(storage, start, count, end);
        }
        self.mark(&end);
        Ok(receiver)
    }
    /// Repeats the value stored at `start` over the `count` positions that begin there: each copy
    /// doubles the filled run, and the code goes to `end` once the run covers them.
    fn double_filled_run(
        &mut self,
        storage: ArrayStorage,
        start: integer::Int32Value,
        count: integer::Int32Value,
        end: LabelId,
    ) {
        let filled = self.int32_temporary();
        let one = self.int32_literal(1);
        self.copy(one.0, filled.0);
        let head = self.label();
        self.mark(&head);
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[filled.0, count.0],
            more.slot,
        );
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let remaining = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[count.0, filled.0],
            remaining.0,
        );
        let chunk = self.int32_temporary();
        self.copy(filled.0, chunk.0);
        let whole = self.label();
        let fits = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::Int32LessThanOrEqual.signature(),
            &[chunk.0, remaining.0],
            fits.slot,
        );
        self.push(fits.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(whole));
        let copy = self.label();
        self.buffer.code.push(Instruction::Jump(copy));
        self.mark(&whole);
        self.copy(remaining.0, chunk.0);
        self.mark(&copy);
        let destination = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[start.0, filled.0],
            destination.0,
        );
        for backing in storage.backings().map(|backing| backing.slot) {
            self.abi_void(
                KnownExtern::ArrayCopyOffsets.signature(),
                &[backing, start.0, backing, destination.0, chunk.0],
            );
        }
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[filled.0, chunk.0],
            filled.0,
        );
        self.buffer.code.push(Instruction::Jump(head));
    }
    /// The fill of an array that was constructed with `length` positions by the receiver itself,
    /// the whole of it: the doubling copies have constant chunks, so no length, bound or chunk is
    /// computed at run time. Why not the generic loop: its bounds are read back from the
    /// descriptor, which costs about ten externs for each doubling.
    fn fill_constructed(
        &mut self,
        array: ArrayDescriptor,
        receiver: Value,
        value: Value,
        length: u32,
    ) -> Result<Value> {
        let start = self.int32_literal(0);
        let storage = self.array_storage(array)?;
        let first_element = ArrayElement {
            array,
            index: start,
            proven_present: false,
            inside: false,
            appends: false,
        };
        self.store_array_element_into(first_element, Some(storage), value)?;
        let mut filled = 1;
        while filled < length {
            let chunk = filled.min(length - filled);
            let destination = self.int32_literal(filled as i32);
            let count = self.int32_literal(chunk as i32);
            for backing in storage.backings().map(|backing| backing.slot) {
                self.abi_void(
                    KnownExtern::ArrayCopyOffsets.signature(),
                    &[backing, start.0, backing, destination.0, count.0],
                );
            }
            filled += chunk;
        }
        Ok(receiver)
    }
    fn array_length(&mut self, array: ArrayDescriptor) -> ScalarValue {
        let result = self.array_logical_length(array);
        self.int32_temporary_number(result)
    }
    pub(super) fn array_length_member(&mut self, value: Value) -> Result<ScalarValue> {
        if matches!(value.ty.payload, Some(PayloadKind::ExternalArray(..))) {
            return self.external_array_length(value);
        }
        if matches!(value.ty.payload, Some(PayloadKind::NativeArray(_))) {
            return self.native_array_length(value);
        }
        if matches!(value.ty.payload, Some(PayloadKind::TypedArray(_))) {
            return self.typed_array_length(value);
        }
        Ok(self.array_length(ArrayDescriptor::from_value(value)?))
    }
    fn initialized_index(&self, array: &Expr, expression: &Expr) -> bool {
        // Why no function in a region: a callee inlined there shares the job of a sliced caller,
        // which may have suspended before the callee's code.
        let function = match self.call.region_owner {
            Some(_) => None,
            None => self.call.calls.last().copied(),
        };
        self.facts
            .element_presence(self.program.arrays_may_shrink)
            .initialized_index(function, array, expression)
    }
    /// `ElementPresence::fixed_index_inside` at the call being emitted.
    pub(super) fn fixed_index_inside(&self, array: &Expr, index: &Expr, least: usize) -> bool {
        // Why no function in a region: see `initialized_index`.
        let function = match self.call.region_owner {
            Some(_) => None,
            None => self.call.calls.last().copied(),
        };
        self.facts
            .element_presence(self.program.arrays_may_shrink)
            .fixed_index_inside(function, array, index, least)
    }
    /// `relation_inside`, or the counter of a loop that the length bounds.
    fn related_inside(&self, array_expression: &Expr, index_expression: &Expr) -> bool {
        !self.suspension_may_shrink_arrays(array_expression.id)
            && self
                .facts
                .element_presence(self.program.arrays_may_shrink)
                .related_inside(
                    array_expression.id,
                    index_expression.id,
                    self.refined_range(index_expression),
                )
    }
    pub(super) fn array_read(
        &mut self,
        array_expression: &Expr,
        index_expression: &Expr,
        presence: IndexPresence,
    ) -> Result<Value> {
        let absence_consumed = std::mem::take(&mut self.mode.coalesced_read);
        let mut value = self.array_operand(array_expression)?;
        // A parameter of an uncalled root has no caller whose array could be inspected: the body
        // never runs, and each real call re-emits it with the density that call passes. A local
        // may alias the parameter (`const source = a`), and the backend keeps no alias origin, so
        // any local is exempt. Why not a field read: the array of an object a caller built still
        // has to show its presence.
        if self.mode.uncalled_root
            && matches!(value.ty.payload, Some(PayloadKind::Array(_)))
            && value.density() == ArrayDensity::Unknown
            && matches!(array_expression.kind, ExprKind::Local(_))
        {
            value.array_density = ArrayDensity::Dense;
        }
        // Why not only where the source was captured: a kept iterator reads later, and a store in
        // between may have left the array without an element that it had then.
        if presence == IndexPresence::NeedsProof(ElementProof::NeverLacking) {
            self.require_never_lacking_value(&value, Some(array_expression))?;
        }
        if let Some(PayloadKind::ExternalArray(_, reads)) = value.ty.payload {
            if !self.fixed_index_inside(array_expression, index_expression, 0) {
                return match reads {
                    ExternalArrayReads::JsArray => {
                        self.read_external_array_unguarded(value, index_expression)
                    }
                    ExternalArrayReads::Native => {
                        self.read_external_array_faulting(value, index_expression)
                    }
                };
            }
            let place = self.external_array_place(value, index_expression)?;
            return Ok(self.read_external_array(place));
        }
        if matches!(value.ty.payload, Some(PayloadKind::NativeArray(_))) {
            let place = self.native_array_place(value, array_expression, index_expression)?;
            return Ok(self.read_native_array(place));
        }
        if matches!(value.ty.payload, Some(PayloadKind::TypedArray(_))) {
            let place = self.typed_array_place(value, array_expression, index_expression)?;
            return self.read_typed_array(place);
        }
        if value.ty.payload == Some(PayloadKind::Scalar(ScalarKind::String)) {
            let index = self.expression(index_expression)?;
            let inside = self
                .facts
                .integer_ranges
                .index_inside(array_expression.id, index_expression.id);
            return self.string_index_read(value, index, inside);
        }
        let mut array = ArrayDescriptor::from_value(value)?;
        if self
            .facts
            .array_layout
            .hole_free_until_grown_at(array_expression)
        {
            array.grown = self.grown_cell;
        }
        let key = self.array_index_operand(index_expression)?;
        if Self::optional_number_key(key) && properties::dynamic_index_admitted(array) {
            return self.read_array_place(ArrayPlace::Optional { array, key });
        }
        if Self::optional_number_key(key) {
            // Why the absent key reads `undefined` without a dictionary: no store gave this array
            // a property, so the property "undefined" is not there.
            if !self.property_free_array(array_expression) {
                return Err(
                    crate::refusals::RuleId::OptionalArrayReadRequiresPropertyFreeLayout.error(),
                );
            }
            return self.read_optional_key_of_plain_array(
                key,
                array,
                absence_consumed,
                array_expression,
                index_expression,
            );
        }
        let index = key.plain()?;
        self.array_read_at(
            array,
            index,
            absence_consumed,
            array_expression,
            index_expression,
        )
    }
    fn read_optional_key_of_plain_array(
        &mut self,
        key: Value,
        array: ArrayDescriptor,
        absence_consumed: bool,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> Result<Value> {
        let result = self.allocate(ValueType {
            undefined: true,
            ..array.element.value_type()
        });
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        let end = self.label();
        let present = self.is_present(key);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let index = Self::present_key(key)?;
        let element = self.array_read_at(
            array,
            index,
            absence_consumed,
            array_expression,
            index_expression,
        )?;
        self.copy_value(element, result)?;
        self.mark(&end);
        Ok(result)
    }
    fn array_read_at(
        &mut self,
        array: ArrayDescriptor,
        index: ScalarValue,
        absence_consumed: bool,
        array_expression: &Expr,
        index_expression: &Expr,
    ) -> Result<Value> {
        let index = Self::numeric_array_index(index)?;
        {
            if let Some(rows) = self
                .facts
                .element_presence(self.program.arrays_may_shrink)
                .grid_row_read(array_expression, index_expression)
            {
                let index = self.bounded_int32(index);
                let mut row = self.load_array_element(ArrayElement {
                    array,
                    index,
                    proven_present: self.hole_free_array(array_expression),
                    inside: false,
                    appends: false,
                });
                if rows.dense {
                    row.array_density = ArrayDensity::Dense;
                }
                row.array_bounds = ArrayBounds::length(rows.length);
                return Ok(row);
            }
            if self.initialized_index(array_expression, index_expression) {
                let index = self.bounded_int32(index);
                return self.read_array_element(ArrayElement {
                    array,
                    index,
                    proven_present: true,
                    inside: false,
                    appends: false,
                });
            }
            if !self.suspension_may_shrink_arrays(array_expression.id)
                && self
                    .facts
                    .element_presence(self.program.arrays_may_shrink)
                    .index_inside_within(
                        self.call.calls.last().copied(),
                        array_expression,
                        index_expression,
                        self.refined_range(index_expression),
                    )
            {
                // Why the literal when the slot holds a known whole number: it needs no conversion.
                let index = match self.proof.known_numbers.get(&index.slot) {
                    Some(bits) => self.int32_literal(f64::from_bits(*bits) as i32),
                    None => self.bounded_int32(index),
                };
                return self.read_array_element(ArrayElement {
                    array,
                    index,
                    proven_present: self.hole_free_array(array_expression)
                        || (self.relation_inside(array_expression, index_expression)
                            && self.cursor_present(array_expression)),
                    inside: true,
                    appends: false,
                });
            }
        }
        // The first callable validation has no caller bounds or density.
        // Defer presence for every element kind; actual callers and strict
        // unused-root checks must subsequently justify any required presence.
        if self.mode.validating || (array.element.is_reference() && self.mode.unreachable) {
            self.defer_reachable(ProofRule::ElementPresence);
            return Ok(self.allocate(array.element.value_type()));
        }

        // Why a rejection here and not a nullable vector: a vector slot is a native value that has
        // no absent state, so a read that can fall outside the array has no representation unless `??`
        // takes the absence at once.
        if !(absence_consumed || !matches!(array.element, ArrayElementKind::Vector(_))) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AVector2Vector3ArrayElementReadAt,
                format_args!(
                    "a Vector2/Vector3 array element read at an index that is not proven inside the array is unsupported: the element can be absent (undefined) and a vector cannot be nullable, so test the index against the array's length or iterate with a counted loop over the array"
                ),
            ));
        };
        let result = self.allocate(ValueType {
            undefined: true,
            null: array.element.null_holes() || array.element.null_payload(),
            ..array.element.value_type()
        });
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        // A property key is never an array index, so the own-property table is consulted only
        // for an index that is not a valid in-range integer.
        // A range fact is an integer fact: the index is a whole number in Int32, so the two checks
        // that exist for a fraction or an out-of-Int32 value are skipped and the length is
        // compared as the Int32 it is.
        let whole = self
            .refined_range(index_expression)
            .filter(|range| range.kind == integer_range::IntegerKind::Number && range.fits_int32());
        // A whole index from zero is an array index: past the length it is `undefined` and never a
        // property, so the property table (and the Double key it needs) is left out.
        let has_properties = properties::scalar_kind(array.element).is_some()
            && !whole.is_some_and(|range| range.min >= 0)
            && !self.property_free_array(array_expression);
        let end = self.label();
        let other = if has_properties {
            self.out_of_range_label()
        } else {
            end
        };
        let element = if whole.is_some() || self.int32_source(index).is_some() {
            let element = self.bounded_int32(index);
            // Why the descriptor cells are read before the first test: the out-of-range path
            // skips whatever follows it, so a read placed after the tests is available on only
            // one path into the code after the read and is read again by the next one.
            let length = self.array_logical_length(array);
            let _backing = self.array_backing(array);
            let element = integer::ElementIndex::Int32 {
                index: element,
                length: Some(length),
            };
            self.require_element_index(element, whole.is_some_and(|range| range.min >= 0), other)?
        } else {
            let facts = self.key_facts(index_expression);
            // Why read before the first test, as above: a load that every run of the read reaches
            // is one a loop can take out, and its conversion with it.
            let length = self.array_length(array);
            let index = integer::ElementIndex::Number {
                index,
                length: Some(length),
                whole: facts.non_fractional,
            };
            self.require_index_or_property(index, facts.non_negative, other, has_properties)?
        };
        if array.element.null_holes() {
            // An integral index inside the length: an unset flag is the stored `null`.
            self.copy_value(Value::absent(ValueType::NULL), result)?;
        }
        self.load_present_array_element(
            ArrayElement {
                array,
                index: element,
                proven_present: self.hole_free_array(array_expression),
                inside: false,
                appends: false,
            },
            result,
        )?;
        if has_properties {
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&other);
            let cell = self.mode.int32_element.take().filter(|&(payload, _)| {
                // A plain Number consumer already has the dictionary's Double. Only a direct
                // comparison or coalesce consumes this extra view of a found property.
                self.mode.int32_property_read == Some(array_expression.id)
                    && array.element == ArrayElementKind::Int32Number
                    && result.payload == Some(payload)
            });
            let property = self.read_array_property(
                array,
                index,
                cell.map(|(_, slot)| integer::Int32Value(slot)),
            )?;
            self.copy_value(property, result)?;
            self.mode.int32_element = cell;
        }
        self.mark(&end);
        Ok(result)
    }
}

/// Whether `place` is one element of an Int32 backing.
pub(super) fn holds_int32_elements(place: &ArrayPlace) -> bool {
    matches!(place, ArrayPlace::Element(element) if element.array.element == ArrayElementKind::Int32Number)
}

/// The scalar kind of a nullable element that is held in an object array, the kinds whose own
/// array has no null: text is a string array and keeps a null string.
fn boxed_nullable_kind(element: ArrayElementKind) -> Option<ScalarKind> {
    match element {
        ArrayElementKind::SparseNullableScalar(ScalarKind::String | ScalarKind::BigInt)
        | ArrayElementKind::NullableScalar(ScalarKind::String | ScalarKind::BigInt) => None,
        ArrayElementKind::SparseNullableScalar(kind) | ArrayElementKind::NullableScalar(kind) => {
            Some(kind)
        }
        _ => None,
    }
}
