//! The value and type vocabulary of the IR: scalar, array, map and native kinds, and the
//! host call and member catalogs.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarKind {
    Boolean,
    Number,
    Single,
    UdonByte,
    UdonInt,
    UdonLong,
    UdonUInt,
    UdonULong,
    BigInt,
    String,
}

impl ScalarKind {
    /// What `typeof` answers for a value of a kind a union of primitives may hold.
    pub fn typeof_text(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::String => "string",
            Self::Boolean => "boolean",
            Self::BigInt => "bigint",
            _ => "",
        }
    }

    /// Carriers of ECMAScript Number values with an exact widening to Double.
    pub fn is_number_backed(self) -> bool {
        matches!(self, Self::Number | Self::Single | Self::UdonByte)
    }

    /// A present scalar search needle: the same checked carrier, or a Number-backed
    /// native value exactly representable in the Number element's comparison domain.
    /// This is directional and does not authorize a store or a numeric operator.
    pub fn accepts_search_needle(self, needle: Self) -> bool {
        self == needle || self == Self::Number && needle.is_number_backed()
    }

    /// The name source code gives this kind's type, for diagnostics.
    pub fn source_name(self) -> &'static str {
        match self {
            Self::Boolean => "boolean",
            Self::Number => "number",
            Self::Single => "UdonFloat",
            Self::UdonByte => "UdonByte",
            Self::UdonInt => "UdonInt",
            Self::UdonLong => "UdonLong",
            Self::UdonUInt => "UdonUInt",
            Self::UdonULong => "UdonULong",
            Self::BigInt => "bigint",
            Self::String => "string",
        }
    }
    /// The text `typeof` reports for a present value of this kind. A branded Udon integer is what
    /// the published stubs declare it as, a `bigint` or a `number`, whatever Udon type holds it.
    pub fn typeof_spelling(self) -> &'static str {
        match self {
            Self::Boolean => "boolean",
            Self::Number | Self::Single | Self::UdonByte => "number",
            Self::UdonInt | Self::UdonLong | Self::UdonUInt | Self::UdonULong | Self::BigInt => {
                "bigint"
            }
            Self::String => "string",
        }
    }
}

/// Element representation is independent of the host array's storage ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArrayElementKind {
    /// The checked element is exactly null, with no arbitrary scalar or object payload.
    /// A missing index is distinct from a stored null.
    NullOnly,
    Scalar(ScalarKind),
    /// A union of primitive kinds (`number | string`) held as the box `PayloadKind::Mixed` values
    /// are: one object per element, so the element is a reference like a record. Why not one
    /// array per kind: the elements of one array keep their order and length across kinds.
    Mixed(MixedKinds),
    /// A union of primitive kinds that may be `null`, held like `NullableObject`: `null` is a null
    /// payload and `undefined` an unset flag.
    NullableMixed(MixedKinds),
    /// A Number element held in an Int32 backing. Why a kind of its own and not `Scalar(Number)`:
    /// the descriptor, the copies of it and every argument that passes it must agree on the
    /// backing type, which the element kind is what they all read. Only an array whose every
    /// element the analysis proved to be an exact Int32 that is never `-0` has it, so the element
    /// is a Number and the backing is not.
    Int32Number,
    /// A bigint element held in an Int64 backing. Why a kind of its own and not `Scalar(BigInt)`:
    /// the same as `Int32Number`, the descriptor and every argument that passes it must agree on
    /// the backing. Only an array whose every element the analysis proved to be a safe integer,
    /// with no hole, has it, so the element is a bigint and the backing is not text.
    Int64BigInt,
    NullHoles(ScalarKind),
    /// A string, number, boolean or integer element that may be `null` or `undefined`:
    /// `undefined` is an unset presence flag, `null` a set one over a null element. Why a boxed
    /// array for the kinds that are not text: a value-type array has no null, an object array does.
    NullableScalar(ScalarKind),
    /// The backing of NullableScalar for a declared T | null element. A gap may
    /// read as undefined, but a write of undefined would lose an own property.
    SparseNullableScalar(ScalarKind),
    Object(ShapeId),
    View(ViewId),
    /// A record that may be `null`. Why a kind of its own and not `Object` with a flag: the
    /// element type decides what a read may yield, and `T[]` and `(T | null)[]` differ the same
    /// way as for a host object, `null` being a null payload and `undefined` an unset flag.
    NullableObject(ShapeId),
    /// An optional record; an occupied null payload is stored undefined, not a missing index.
    UndefinedObject(ShapeId),
    /// An optional nullable record, with a four-state slot tag independent of occupancy.
    NullableUndefinedObject(ShapeId),
    /// An interface view that may be `null`, held like `NullableObject`.
    NullableView(ViewId),
    /// A non-null host object (`GameObject`, `VRCPlayerApi`) held by a JS array. Why not the
    /// class's own typed Udon array: the descriptor of a JS array is the same boxed array for
    /// every reference element, and its length changes by the same growth rules.
    External(ExternalType),
    /// A host object that may be `null`. Why a kind of its own and not `External` with a flag:
    /// the element type of an array decides what a read may yield, and `T[]` and `(T | null)[]`
    /// are different types whose elements `null` is told apart from `undefined` by a set flag.
    NullableExternal(ExternalType),
    /// A `Vector3` or `Vector2`, which is an immutable struct in the host and is boxed in the JS
    /// array like a reference element. Why not `External`: a vector is a built-in native kind
    /// with its own operators and constructors, not an authenticated host class.
    Vector(NativeKind),
    /// A typed array held by reference, boxed in the JS array like a host reference. Why not
    /// `External`: a typed array is its own payload kind with an authenticated element type
    /// and length facts, not an opaque host class.
    TypedArray(TypedArrayKind),
    /// A `UdonList` held by reference, boxed in the JS array like a typed array. Why not `Object`:
    /// the descriptor is its own payload kind with an authenticated element kind.
    List(NativeArrayKind),
    NullableList(NativeArrayKind),
    UndefinedList(NativeArrayKind),
    NullableUndefinedList(NativeArrayKind),
    /// A Promise held by reference: the element is the cell itself, so reading it back is the
    /// same Promise. The value it settles with is not part of the kind.
    Promise,
    Array(NestedArray),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ArrayLeaf {
    NullOnly,
    Scalar(ScalarKind),
    Int32Number,
    NullHoles(ScalarKind),
    NullableScalar(ScalarKind),
    Mixed(MixedKinds),
    NullableMixed(MixedKinds),
    NullableExternal(ExternalType),
    NullableObject(ShapeId),
    /// An optional record; an occupied null payload is stored undefined, not a missing index.
    UndefinedObject(ShapeId),
    /// An optional nullable record, with a four-state slot tag independent of occupancy.
    NullableUndefinedObject(ShapeId),
    NullableView(ViewId),
    Object(ShapeId),
    View(ViewId),
    External(ExternalType),
    Vector(NativeKind),
    TypedArray(TypedArrayKind),
    List(NativeArrayKind),
    NullableList(NativeArrayKind),
    UndefinedList(NativeArrayKind),
    NullableUndefinedList(NativeArrayKind),
    Promise,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NestedArray {
    leaf: ArrayLeaf,
    depth: std::num::NonZeroU32,
    /// Bit `i` (zero is the outermost array) is set when the array at that nesting level may be
    /// `null`. Why a mask instead of only a leaf kind: a nullable array can itself be an element
    /// or nested another level even where its deepest element kind is not nullable.
    null_levels: u32,
}

impl NestedArray {
    const fn new(leaf: ArrayLeaf, depth: std::num::NonZeroU32, null_levels: u32) -> Self {
        Self {
            leaf,
            depth,
            null_levels,
        }
    }

    /// Whether the outermost array of this element value may be `null`.
    pub const fn nullable(self) -> bool {
        self.null_levels & 1 != 0
    }

    /// Whether any array level of this element value may be `null`.
    pub const fn has_null_levels(self) -> bool {
        self.null_levels != 0
    }

    /// What one element of this array is: an array of one level less, or the leaf.
    pub const fn element(self) -> ArrayElementKind {
        match std::num::NonZeroU32::new(self.depth.get() - 1) {
            Some(depth) => ArrayElementKind::Array(Self {
                depth,
                null_levels: self.null_levels >> 1,
                ..self
            }),
            None => match self.leaf {
                ArrayLeaf::NullOnly => ArrayElementKind::NullOnly,
                ArrayLeaf::Scalar(kind) => ArrayElementKind::Scalar(kind),
                ArrayLeaf::Int32Number => ArrayElementKind::Int32Number,
                ArrayLeaf::NullHoles(kind) => ArrayElementKind::NullHoles(kind),
                ArrayLeaf::NullableScalar(kind) => ArrayElementKind::NullableScalar(kind),
                ArrayLeaf::Mixed(kinds) => ArrayElementKind::Mixed(kinds),
                ArrayLeaf::NullableMixed(kinds) => ArrayElementKind::NullableMixed(kinds),
                ArrayLeaf::NullableExternal(class) => ArrayElementKind::NullableExternal(class),
                ArrayLeaf::NullableObject(shape) => ArrayElementKind::NullableObject(shape),
                ArrayLeaf::UndefinedObject(shape) => ArrayElementKind::UndefinedObject(shape),
                ArrayLeaf::NullableUndefinedObject(shape) => {
                    ArrayElementKind::NullableUndefinedObject(shape)
                }
                ArrayLeaf::NullableView(view) => ArrayElementKind::NullableView(view),
                ArrayLeaf::Object(shape) => ArrayElementKind::Object(shape),
                ArrayLeaf::View(view) => ArrayElementKind::View(view),
                ArrayLeaf::External(class) => ArrayElementKind::External(class),
                ArrayLeaf::Vector(kind) => ArrayElementKind::Vector(kind),
                ArrayLeaf::TypedArray(kind) => ArrayElementKind::TypedArray(kind),
                ArrayLeaf::List(kind) => ArrayElementKind::List(kind),
                ArrayLeaf::NullableList(kind) => ArrayElementKind::NullableList(kind),
                ArrayLeaf::UndefinedList(kind) => ArrayElementKind::UndefinedList(kind),
                ArrayLeaf::NullableUndefinedList(kind) => {
                    ArrayElementKind::NullableUndefinedList(kind)
                }
                ArrayLeaf::Promise => ArrayElementKind::Promise,
            },
        }
    }
}
impl ArrayElementKind {
    /// The checked record element domain selects one canonical logical kind.
    pub const fn record_value_kind(shape: ShapeId, null: bool, undefined: bool) -> Self {
        match (null, undefined) {
            (false, false) => Self::Object(shape),
            (true, false) => Self::NullableObject(shape),
            (false, true) => Self::UndefinedObject(shape),
            (true, true) => Self::NullableUndefinedObject(shape),
        }
    }

    /// A checked List element domain retains the same typed descriptor.
    pub const fn list_value_kind(kind: NativeArrayKind, null: bool, undefined: bool) -> Self {
        match (null, undefined) {
            (false, false) => Self::List(kind),
            (true, false) => Self::NullableList(kind),
            (false, true) => Self::UndefinedList(kind),
            (true, true) => Self::NullableUndefinedList(kind),
        }
    }

    /// Whether every element of this kind converts to one of `other` by widening a Single to the
    /// Number it denotes, with the same way of holding an absent or `null` element.
    pub fn widens_into(self, other: Self) -> bool {
        use ScalarKind::{Number, Single};
        matches!(
            (self, other),
            (Self::Scalar(Single), Self::Scalar(Number))
                | (Self::NullHoles(Single), Self::NullHoles(Number))
                | (Self::NullableScalar(Single), Self::NullableScalar(Number))
        )
    }
    pub const fn value_type(self) -> ValueType {
        match self {
            Self::NullOnly => ValueType::NULL,
            Self::Scalar(kind) => ValueType::plain(kind),
            Self::Int32Number => ValueType::plain(ScalarKind::Number),
            Self::Int64BigInt => ValueType::plain(ScalarKind::BigInt),
            Self::NullHoles(kind) => ValueType::plain(kind),
            Self::SparseNullableScalar(kind) | Self::NullableScalar(kind) => ValueType::plain(kind),
            Self::Mixed(kinds) | Self::NullableMixed(kinds) => ValueType::mixed(kinds),
            Self::Object(shape)
            | Self::NullableObject(shape)
            | Self::UndefinedObject(shape)
            | Self::NullableUndefinedObject(shape) => ValueType::object(shape),
            Self::View(view) | Self::NullableView(view) => ValueType::view(view),
            Self::External(class) | Self::NullableExternal(class) => {
                ValueType::native(NativeKind::External(class))
            }
            Self::Vector(kind) => ValueType::native(kind),
            Self::TypedArray(kind) => ValueType::typed_array(kind),
            Self::List(kind)
            | Self::NullableList(kind)
            | Self::UndefinedList(kind)
            | Self::NullableUndefinedList(kind) => ValueType::list(kind),
            Self::Promise => ValueType::builtin(BuiltinKind::Promise),
            Self::Array(array) => ValueType::array(array.element()),
        }
    }
    pub fn nested(self, depth: u32) -> Option<Self> {
        let Some(depth) = std::num::NonZeroU32::new(depth) else {
            return Some(self);
        };
        let (leaf, depth) = match self {
            // Why no rows of Int32 elements here: only the retyping of an Int32 family makes them
            // (`int32_rows`), so a nesting a caller asks for starts from the declared types.
            Self::Int32Number | Self::Int64BigInt => return None,
            Self::NullOnly => (ArrayLeaf::NullOnly, depth),
            Self::Scalar(kind) => (ArrayLeaf::Scalar(kind), depth),
            Self::NullHoles(kind) => (ArrayLeaf::NullHoles(kind), depth),
            Self::SparseNullableScalar(_) => return None,
            Self::NullableScalar(kind) => (ArrayLeaf::NullableScalar(kind), depth),
            Self::Mixed(kinds) => (ArrayLeaf::Mixed(kinds), depth),
            Self::NullableMixed(kinds) => (ArrayLeaf::NullableMixed(kinds), depth),
            Self::NullableExternal(class) => (ArrayLeaf::NullableExternal(class), depth),
            Self::NullableObject(shape) => (ArrayLeaf::NullableObject(shape), depth),
            Self::UndefinedObject(shape) => (ArrayLeaf::UndefinedObject(shape), depth),
            Self::NullableUndefinedObject(shape) => {
                (ArrayLeaf::NullableUndefinedObject(shape), depth)
            }
            Self::NullableView(view) => (ArrayLeaf::NullableView(view), depth),
            Self::Object(shape) => (ArrayLeaf::Object(shape), depth),
            Self::View(view) => (ArrayLeaf::View(view), depth),
            Self::External(class) => (ArrayLeaf::External(class), depth),
            Self::Vector(kind) => (ArrayLeaf::Vector(kind), depth),
            Self::TypedArray(kind) => (ArrayLeaf::TypedArray(kind), depth),
            Self::List(kind) => (ArrayLeaf::List(kind), depth),
            Self::NullableList(kind) => (ArrayLeaf::NullableList(kind), depth),
            Self::UndefinedList(kind) => (ArrayLeaf::UndefinedList(kind), depth),
            Self::NullableUndefinedList(kind) => (ArrayLeaf::NullableUndefinedList(kind), depth),
            Self::Promise => (ArrayLeaf::Promise, depth),
            Self::Array(array) => {
                let new_depth = array.depth.checked_add(depth.get())?;
                // The inner array levels keep their nullability, shifted by the new present
                // outer levels; a nullable level beyond the mask is not representable.
                let shift = depth.get();
                let null_levels = if array.null_levels == 0 {
                    0
                } else if shift == 0 {
                    array.null_levels
                } else if shift >= 32 || array.null_levels >> (32 - shift) != 0 {
                    return None;
                } else {
                    array.null_levels << shift
                };
                return Some(Self::Array(NestedArray::new(
                    array.leaf,
                    new_depth,
                    null_levels,
                )));
            }
        };
        Some(Self::Array(NestedArray::new(leaf, depth, 0)))
    }
    /// The same element value with its outermost array able to be `null`.
    pub fn with_nullable_outer(self) -> Option<Self> {
        match self {
            Self::Array(array) if !array.nullable() => Some(Self::Array(NestedArray::new(
                array.leaf,
                array.depth,
                array.null_levels | 1,
            ))),
            _ => None,
        }
    }
    /// An array of Number rows with the rows held in an Int32 backing, where this is an array of
    /// Number rows one level deep and no other kind.
    pub const fn int32_rows(self) -> Option<Self> {
        match self {
            Self::Array(array)
                if array.null_levels == 0
                    && array.depth.get() == 1
                    && matches!(array.leaf, ArrayLeaf::Scalar(ScalarKind::Number)) =>
            {
                Some(Self::Array(NestedArray::new(
                    ArrayLeaf::Int32Number,
                    array.depth,
                    0,
                )))
            }
            _ => None,
        }
    }
    /// The same element kind with every record shape it names replaced by `map` of it.
    pub fn map_shapes(self, map: &impl Fn(ShapeId) -> ShapeId) -> Self {
        match self {
            Self::Object(shape) => Self::Object(map(shape)),
            Self::NullableObject(shape) => Self::NullableObject(map(shape)),
            Self::UndefinedObject(shape) => Self::UndefinedObject(map(shape)),
            Self::NullableUndefinedObject(shape) => Self::NullableUndefinedObject(map(shape)),
            Self::Array(array) => Self::Array(NestedArray::new(
                match array.leaf {
                    ArrayLeaf::Object(shape) => ArrayLeaf::Object(map(shape)),
                    ArrayLeaf::NullableObject(shape) => ArrayLeaf::NullableObject(map(shape)),
                    ArrayLeaf::UndefinedObject(shape) => ArrayLeaf::UndefinedObject(map(shape)),
                    ArrayLeaf::NullableUndefinedObject(shape) => {
                        ArrayLeaf::NullableUndefinedObject(map(shape))
                    }
                    leaf => leaf,
                },
                array.depth,
                array.null_levels,
            )),
            other => other,
        }
    }
    /// Whether an unset presence flag inside the length is a `null` element and not `undefined`.
    pub const fn null_holes(self) -> bool {
        matches!(self, Self::NullHoles(_))
    }
    /// Reference element domains whose ordinary owned descriptor can retain
    /// holes through a persistent field. These are compiler-owned record or
    /// list handles; foreign/native views are not admitted by this contract.
    pub const fn owned_reference_slots(self) -> bool {
        matches!(
            self,
            Self::Object(_)
                | Self::NullableObject(_)
                | Self::UndefinedObject(_)
                | Self::NullableUndefinedObject(_)
                | Self::List(_)
                | Self::NullableList(_)
                | Self::UndefinedList(_)
                | Self::NullableUndefinedList(_)
        )
    }
    /// Whether the payload can distinguish stored undefined from missing occupancy.
    pub const fn stores_undefined(self) -> bool {
        matches!(
            self,
            Self::UndefinedObject(_)
                | Self::NullableUndefinedObject(_)
                | Self::UndefinedList(_)
                | Self::NullableUndefinedList(_)
        )
    }
    /// The record pool ABI is separately established for these record domains.
    pub const fn has_record_slot_state_tags(self) -> bool {
        matches!(
            self,
            Self::NullableObject(_) | Self::NullableUndefinedObject(_)
        )
    }
    /// The same physical slot-state owner serves nullable records and all
    /// authenticated List reference views. Logical absence remains distinct.
    pub const fn has_slot_state_tags(self) -> bool {
        self.has_record_slot_state_tags() || self.list_slot_domain().is_some()
    }
    const fn list_slot_domain(self) -> Option<(NativeArrayKind, bool, bool)> {
        Some(match self {
            Self::List(kind) => (kind, false, false),
            Self::NullableList(kind) => (kind, true, false),
            Self::UndefinedList(kind) => (kind, false, true),
            Self::NullableUndefinedList(kind) => (kind, true, true),
            _ => return None,
        })
    }
    /// The same descriptor can be observed through a wider authored absence
    /// domain of the same typed reference. Source write checks independently
    /// reject mutations that would violate a narrower view.
    pub fn tagged_slot_view_into(self, other: Self) -> bool {
        if let (Some((from, null, undefined)), Some((to, wider_null, wider_undefined))) =
            (self.list_slot_domain(), other.list_slot_domain())
        {
            return from == to && (!null || wider_null) && (!undefined || wider_undefined);
        }
        match (self, other) {
            (Self::NullableObject(from), Self::NullableUndefinedObject(to)) => from == to,
            (Self::Array(from), Self::Array(to))
                if from.depth == to.depth && from.null_levels == to.null_levels =>
            {
                from.element().tagged_slot_view_into(to.element())
            }
            _ => false,
        }
    }
    /// A gap can read as undefined even where an explicit undefined store is forbidden.
    pub const fn admits_undefined(self) -> bool {
        !matches!(
            self,
            Self::NullOnly | Self::NullHoles(_) | Self::SparseNullableScalar(_)
        )
    }
    /// Whether an element may be `null` and `undefined` both, `null` as a null payload.
    pub const fn null_payload(self) -> bool {
        match self {
            Self::NullOnly
            | Self::SparseNullableScalar(_)
            | Self::NullableScalar(_)
            | Self::NullableMixed(_)
            | Self::NullableExternal(_)
            | Self::NullableObject(_)
            | Self::NullableUndefinedObject(_)
            | Self::NullableView(_)
            | Self::NullableList(_)
            | Self::NullableUndefinedList(_) => true,
            Self::Array(array) => array.nullable(),
            _ => false,
        }
    }
    pub const fn is_reference(self) -> bool {
        !matches!(
            self,
            Self::Scalar(_)
                | Self::Int32Number
                | Self::Int64BigInt
                | Self::NullHoles(_)
                | Self::SparseNullableScalar(_)
                | Self::NullableScalar(_)
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MapType {
    /// A key is a primitive or an authenticated reference. The dictionary's DataToken
    /// representation retains the actual reference rather than its mutable fields. How the
    /// dictionary compares such keys (type-strict, `-0` equal to `0`, `NaN` equal to `NaN`, references by
    /// instance) is what the lowering assumes; nothing re-checks it at run time.
    pub key: MapValueKind,
    /// The key type also contains `null`, which the table holds as one more key under a token of
    /// another type than the keys. Only a reference, number, string or boolean key can have it.
    pub null_key: bool,
    pub value: MapValueKind,
    /// The value type also contains `null`, which the table holds under a token of another type
    /// than the values. `undefined` is never a value: a read answers it for a missing key.
    pub null_value: bool,
}
impl MapType {
    /// The actual selected item and its null flag for either projection.
    fn projection_item(self, projection: MapProjection) -> (MapValueKind, bool) {
        match projection {
            MapProjection::Keys => (self.key, self.null_key),
            MapProjection::Values => (self.value, self.null_value),
        }
    }
    /// The element kind of the array that holds the keys or the values of a table, when the
    /// table's kind has one.
    pub fn array_element(self, projection: MapProjection) -> Option<ArrayElementKind> {
        self.projected_array_element(projection).ok()
    }
    /// The same representation decision with its typed failure for consumers that diagnose it.
    pub fn projected_array_element(
        self,
        projection: MapProjection,
    ) -> std::result::Result<ArrayElementKind, MapProjectionFailure> {
        let (item, null_items) = self.projection_item(projection);
        Ok(match item {
            MapValueKind::Unknown => return Err(MapProjectionFailure::OpaqueItem),
            MapValueKind::Scalar(scalar) if null_items => ArrayElementKind::NullHoles(scalar),
            MapValueKind::Mixed(kinds) if null_items => ArrayElementKind::NullableMixed(kinds),
            MapValueKind::Mixed(kinds) => ArrayElementKind::Mixed(kinds),
            MapValueKind::Object(shape) if null_items => ArrayElementKind::NullableObject(shape),
            MapValueKind::View(view) if null_items => ArrayElementKind::NullableView(view),
            MapValueKind::Array(element) if null_items => element
                .nested(1)
                .and_then(ArrayElementKind::with_nullable_outer)
                .ok_or(MapProjectionFailure::UnrepresentableNesting)?,
            MapValueKind::TypedArray(_) | MapValueKind::Promise if null_items => {
                return Err(MapProjectionFailure::NullableReference);
            }
            MapValueKind::TypedArray(kind) => ArrayElementKind::TypedArray(kind),
            MapValueKind::Promise => ArrayElementKind::Promise,
            MapValueKind::Scalar(scalar) => ArrayElementKind::Scalar(scalar),
            MapValueKind::Object(shape) => ArrayElementKind::Object(shape),
            MapValueKind::View(view) => ArrayElementKind::View(view),
            MapValueKind::Array(element) => element
                .nested(1)
                .ok_or(MapProjectionFailure::UnrepresentableNesting)?,
        })
    }
    pub const fn new(key: MapValueKind, value: MapValueKind) -> Self {
        Self {
            key,
            null_key: false,
            value,
            null_value: false,
        }
    }
    /// What a value read back from the table (`get`, iteration, `forEach`) is typed as.
    pub fn value_type(self) -> ValueType {
        let value = self.value.value_type();
        ValueType {
            null: value.null || self.null_value,
            ..value
        }
    }
    /// What a key read back from the table (iteration, `forEach`) is typed as.
    pub fn key_type(self) -> ValueType {
        ValueType {
            null: self.null_key,
            ..self.key.value_type()
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MapValueKind {
    Unknown,
    Scalar(ScalarKind),
    /// A union of primitive kinds, held as the box of `PayloadKind::Mixed` under a reference token.
    /// Only a value has it: a key of several kinds would need one table entry per kind.
    Mixed(MixedKinds),
    Object(ShapeId),
    View(ViewId),
    /// An array is held by reference, so a value read back is the array that was stored.
    Array(ArrayElementKind),
    /// A typed array is held by reference, like an array.
    TypedArray(TypedArrayKind),
    /// A Promise is held by reference, so a value read back is the Promise that was stored.
    Promise,
}
impl MapValueKind {
    fn map_shapes(self, map: &impl Fn(ShapeId) -> ShapeId) -> Self {
        match self {
            Self::Object(shape) => Self::Object(map(shape)),
            Self::Array(element) => Self::Array(element.map_shapes(map)),
            other => other,
        }
    }
    pub const fn value_type(self) -> ValueType {
        match self {
            Self::Unknown => ValueType::UNKNOWN,
            Self::Scalar(kind) => ValueType::plain(kind),
            Self::Mixed(kinds) => ValueType::mixed(kinds),
            Self::Object(shape) => ValueType::object(shape),
            Self::View(view) => ValueType::view(view),
            Self::Array(element) => ValueType::array(element),
            Self::TypedArray(kind) => ValueType::typed_array(kind),
            Self::Promise => ValueType::builtin(BuiltinKind::Promise),
        }
    }
}
/// Why the selected Map item has no materialized array element representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapProjectionFailure {
    OpaqueItem,
    NullableReference,
    UnrepresentableNesting,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapProjection {
    Keys,
    Values,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapMember {
    Set,
    Get,
    /// A read of a key that is known to be in the map (the entry loop has just listed it), so
    /// the value has no `undefined` case.
    GetPresent,
    Has,
    Delete,
    Clear,
}
impl MapMember {
    pub const fn arity(self) -> usize {
        match self {
            Self::Set => 2,
            Self::Clear => 0,
            _ => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NativeKind {
    Vector3,
    Vector2,
    List,
    Dictionary,
    Token,
    External(ExternalType),
}

/// What copying a host struct by value still permits a callee to change.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StructStorage {
    /// All instance fields are scalar values or recursively flat structs.
    Flat,
    /// Some instance fields may reach shared storage, or the layout is unknown.
    Referents,
}

/// An opaque Unity object reference. The payload is the Udon type name derived from the host
/// declaration, so adding a type never adds a variant here or a backend case.
impl NativeKind {
    /// The registered storage representation rather than the nullability of the carrier.
    pub fn struct_storage(self) -> Option<StructStorage> {
        match self {
            Self::External(external) => external.0.struct_storage,
            Self::Vector2 | Self::Vector3 => Some(StructStorage::Flat),
            Self::Token => Some(StructStorage::Referents),
            Self::List | Self::Dictionary => None,
        }
    }

    /// Whether the SDK type is a class, so that a variable of it may hold `null`. A vector or a
    /// token is a struct, which has no null value.
    pub fn is_reference(self) -> bool {
        match self {
            Self::List | Self::Dictionary | Self::External(_) => true,
            Self::Vector3 | Self::Vector2 | Self::Token => false,
        }
    }
}

#[derive(Debug)]
pub struct ExternalClass {
    pub udon: &'static str,
    /// The CLR full name, which a `System.Type` argument carries to the VM.
    pub clr: &'static str,
    /// Whether the type derives from UnityEngine.Object, whose equality treats a destroyed
    /// object as null. Other external types compare by reference.
    pub unity_object: bool,
    /// The declared CLR struct representation, absent for reference classes. A struct has no
    /// reference identity itself, but can contain a reference: its setters (for example a
    /// ParticleSystem module's setters) may change the referent.
    pub struct_storage: Option<StructStorage>,
    /// The base classes a value of this type may stand in for, nearest first.
    pub bases: &'static [&'static ExternalClass],
    /// A Udon `UnityEngineComponentArray` of components; `Get` returns the Component base,
    /// narrowed to the declared element class by a copy.
    pub component_array: bool,
    /// The number of Single components a constructor call can fold into a TASM heap constant.
    pub constant_components: Option<usize>,
    /// Udon exposes the writable members as fields, whose setter signature has no
    /// `__SystemVoid` return suffix (the VRC constraint components).
    pub field_members: bool,
    /// The project behaviour class this reference stands for, named by its declaration in the
    /// linked source. Two references of different classes are different types even though both
    /// are `VRCUdonUdonBehaviour` handles at run time, and the host's own `UdonBehaviour`
    /// has none.
    pub behaviour: Option<&'static str>,
    /// The handle interfaces of the project a behaviour class lists in `implements` (directly, by
    /// a base or by an interface that extends one), by the name each has in the linked source. A
    /// handle of the class stands in for a handle of any of them: it is the same Udon value, and
    /// the call through the interface checks its segment of the type id. Why it is no part of the
    /// identity below: it follows from the class, and a by-name lookup that does not know it has
    /// to find the class it is a view of.
    pub implements: &'static [&'static str],
}

impl PartialEq for ExternalClass {
    fn eq(&self, other: &Self) -> bool {
        (
            self.udon,
            self.clr,
            self.unity_object,
            self.struct_storage,
            self.bases,
            self.component_array,
            self.constant_components,
            self.field_members,
            self.behaviour,
        ) == (
            other.udon,
            other.clr,
            other.unity_object,
            other.struct_storage,
            other.bases,
            other.component_array,
            other.constant_components,
            other.field_members,
            other.behaviour,
        )
    }
}
impl Eq for ExternalClass {}
impl std::hash::Hash for ExternalClass {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.udon, self.clr, self.behaviour).hash(state);
    }
}

/// The `System.Object[]` that carries the positions of an array of host references across a
/// behaviour boundary. Why one class for every element class: the array's backing is already a
/// boxed `SystemObjectArray`, so the copy needs no per-class array type from the host.
pub static BOXED_ARRAY: ExternalClass = ExternalClass {
    udon: "SystemObjectArray",
    clr: "System.Object[]",
    unity_object: false,
    struct_storage: None,
    bases: &[],
    component_array: false,
    constant_components: None,
    field_members: false,
    behaviour: None,
    implements: &[],
};

/// A reference to the host table entry, so the many copies of a value's type stay one word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExternalType(pub &'static ExternalClass);

/// A host enum parameter: the Udon type of its heap constant and the values its declaration names.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HostEnum {
    pub udon: &'static str,
    pub values: Vec<i32>,
}

/// How a checked extern's Bool success and trailing by-reference payload become
/// one source-language result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ByRefResult {
    /// The payload itself carries the failed result, as with VRCJson's error token.
    HostPayload,
    /// The payload is valid only when the success flag is true.
    UndefinedOnFailure,
}

/// How an authenticated external member reaches Udon. The frontend derives every signature from
/// the host declaration; the backend only passes the strings through.
#[derive(Debug, PartialEq, Eq, Hash)]
pub enum ExternalAccess {
    Method {
        signature: String,
        arguments: Vec<ValueType>,
        result: Option<ValueType>,
        /// The `System.Type` the extern takes: its position, the class it names, and whether the
        /// class comes from an explicit type argument (`GetComponent<Class>()`) rather than a
        /// `typeof Class` argument, which the call site passes as the class itself.
        type_argument: Option<(usize, &'static str, bool)>,
        /// The extern's result is the UnityEngine.Component base, narrowed to `result` by a copy.
        component_result: bool,
        /// The extern writes its payload through the last parameter and returns Bool.
        result_by_reference: Option<ByRefResult>,
        /// Per argument, the host enum it is a member of. Udon passes an enum as a typed heap
        /// constant, so the call site supplies one of the declared members as a constant.
        enums: Vec<Option<HostEnum>>,
        /// How many trailing parameters are optional host enums. A call may leave them out, and the
        /// call site then passes the enum's zero member, the `default(T)` of the host language.
        optional_enums: usize,
    },
    Property {
        getter: String,
        setter: Option<String>,
        value: ValueType,
        /// The host enum the property is a member of. The program sees its Int32 value as a
        /// number, and a write passes one of the declared members as a typed heap constant.
        host_enum: Option<HostEnum>,
    },
    /// A component of the owning behaviour, which Udon exposes as a `this` heap variable.
    Owner,
    Constructor {
        signature: String,
        arguments: Vec<ValueType>,
    },
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub struct ExternalMember {
    pub receiver: ExternalType,
    /// A static member is called on the class and takes no receiver argument.
    pub is_static: bool,
    pub access: ExternalAccess,
    /// The shared extern table says using the member cannot run program code. `hir` cannot read
    /// the table, so whoever declares the member records the answer here. Writing a property is
    /// not covered: a setter can always raise an event.
    pub runs_no_program_code: bool,
}

static INTERNED_MEMBERS: std::sync::LazyLock<
    std::sync::Mutex<crate::HashSet<&'static ExternalMember>>,
> = std::sync::LazyLock::new(Default::default);

impl ExternalMember {
    /// What a call or a read of the member gives, as the host declares it.
    pub fn result(&self) -> Option<ValueType> {
        match &self.access {
            ExternalAccess::Method { result, .. } => *result,
            ExternalAccess::Property { value, .. } => Some(*value),
            ExternalAccess::Owner | ExternalAccess::Constructor { .. } => None,
        }
    }
    /// Descriptors are `Copy`-referenced from HIR, so they live for the process. Interning by
    /// content bounds that to the distinct host declarations however many compilations run.
    pub fn intern(mut self) -> &'static ExternalMember {
        // Project behaviours are distinct value types, but their Udon extern receiver is the
        // common UdonBehaviour base. Sharing that receiver in the descriptor prevents every
        // compiled behaviour from retaining a duplicate copy of the same host member metadata.
        if self.receiver.0.behaviour.is_some()
            && let Some(base) = self.receiver.0.bases.first()
        {
            self.receiver = ExternalType(base);
        }
        intern_host(self, &INTERNED_MEMBERS)
    }
}

impl HostEnum {
    pub fn intern(self) -> &'static Self {
        static ENUMS: std::sync::LazyLock<std::sync::Mutex<crate::HashSet<&'static HostEnum>>> =
            std::sync::LazyLock::new(Default::default);
        intern_host(self, &ENUMS)
    }
}

fn intern_host<T: Eq + std::hash::Hash>(
    value: T,
    table: &std::sync::Mutex<crate::HashSet<&'static T>>,
) -> &'static T {
    let mut interned = table
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(existing) = interned.get(&value) {
        return existing;
    }
    let leaked: &'static T = Box::leak(Box::new(value));
    interned.insert(leaked);
    leaked
}

/// What an extern that raises a named event later or on another machine takes as the delay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventDelay {
    /// A network event: no delay.
    None,
    Seconds,
    Frames,
}

/// The externs that raise a named event later or on another machine: the position of the name
/// among their arguments and the delay they take.
const SCHEDULED_EVENTS: [(&str, usize, EventDelay); 3] = [
    (
        "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomNetworkEvent__VRCUdonCommonInterfacesNetworkEventTarget_SystemString__SystemVoid",
        1,
        EventDelay::None,
    ),
    (
        "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEventDelayedSeconds__SystemString_SystemSingle_VRCUdonCommonEnumsEventTiming__SystemVoid",
        0,
        EventDelay::Seconds,
    ),
    (
        "VRCUdonCommonInterfacesIUdonEventReceiver.__SendCustomEventDelayedFrames__SystemString_SystemInt32_VRCUdonCommonEnumsEventTiming__SystemVoid",
        0,
        EventDelay::Frames,
    ),
];

impl ExternalMember {
    /// For an instance extern that raises a named event later or on another machine, the position
    /// of the event name among its arguments and the delay it takes; `None` for any other member.
    pub fn scheduled_event(&self) -> Option<(usize, EventDelay)> {
        let ExternalAccess::Method { signature, .. } = &self.access else {
            return None;
        };
        if self.is_static {
            return None;
        }
        SCHEDULED_EVENTS
            .iter()
            .find(|(declared, ..)| declared == signature)
            .map(|(_, position, delay)| (*position, *delay))
    }
}

/// The program variable in which a behaviour lists its own type, read by the call function of a
/// caller before it runs a method of the behaviour.
pub const TYPE_ID_VARIABLE: &str = "__typeudon_type_id";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinKind {
    Error,
    /// Internal immutable thrown-value packet, not a source value or an opaque box.
    ReasonPacket,
    /// A compiler-owned Promise cell with a stable identity, a settlement state, a
    /// fulfillment value or rejection packet, and a queue of pending reactions.
    Promise,
}

/// The `name` an `Error` constructed by `new` carries: the class that was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorName {
    Error,
    RangeError,
    TypeError,
}

impl ErrorName {
    /// The class tag an Error of the library class carries; project classes count up from 1.
    pub const fn tag(self) -> i32 {
        match self {
            Self::Error => 0,
            Self::RangeError => -1,
            Self::TypeError => -2,
        }
    }
    pub const fn text(self) -> &'static str {
        match self {
            Self::Error => "Error",
            Self::RangeError => "RangeError",
            Self::TypeError => "TypeError",
        }
    }
}

/// The cell of an Error packet that holds the first parameter property of a project subclass; the
/// cells before it are the message, the name, three allocation cells and the class tag.
pub const ERROR_FIELD_CELL_BASE: i32 = 6;

/// The property number of a parameter property named `name`, which shares the cell of the name of
/// the Error instead of having one of its own. Why not `BuiltinMember::ErrorName`: that member of
/// a plain Error is read-only, while this one is written by the subclass.
pub const ERROR_NAME_FIELD: u8 = u8::MAX;
/// The slot of an `ErrorField` write that stores the message of the Error.
pub const ERROR_MESSAGE_FIELD: u8 = u8::MAX - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinMember {
    ErrorMessage,
    /// A read of an annotated rejection parameter; post-lowering must prove its
    /// cell can carry only an actual Error before restoring the ordinary member.
    LiftedErrorMember(crate::LiftedErrorMember),
    ErrorName,
    /// The number that names the project class an Error was built by; 0 for the library classes.
    ErrorClass,
    /// 1 when the message is not stored but derived from the reason and the argument (the
    /// RangeError of a run-time checked allocation), 0 for a stored message.
    ErrorEncoding,
    /// The Number a derived message names.
    ErrorArgument,
    /// Which derived message the error stands for.
    ErrorReason,
    /// A parameter property of a project Error subclass: its position among the fields and kind.
    ErrorField(u8, ScalarKind),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypedArrayKind {
    Uint8,
    Int32,
    Uint16,
    Uint32,
    /// A `Uint16Array` held in an Int32 backing: every element is an exact integer in 0..=65535 as
    /// in `Uint16`, and a store wraps modulo 65536 by a mask. Why a kind of its own and not
    /// `Int32`: the elements keep the range of a `Uint16` read, which an `Int32` read does not
    /// have, and the Int32 backing needs no conversion in either direction. Only a local that
    /// nothing but its own indexing and length reaches has it (`analysis::wide_typed_arrays`).
    Uint16Wide,
    Int8,
    Uint8Clamped,
    Float32,
    Float64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixedArrayCarrier {
    Uint8,
    Byte,
    Int32,
    Int64,
    Boolean,
    Single,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NativeArrayKind {
    Byte,
    Number,
    Boolean,
    String,
    /// Decimal strings of `bigint` elements, in a fixed string array.
    BigInt,
    Int32,
    Int64,
    Single,
}
impl NativeArrayKind {
    /// The JS source type accepted by the copy overload of a native factory.
    /// Density is a separate storage proof. BigInt has no native copy lowering.
    pub const fn copy_source_type(self) -> Option<ValueType> {
        match self {
            Self::Number
            | Self::Boolean
            | Self::String
            | Self::Int32
            | Self::Byte
            | Self::Int64
            | Self::Single => Some(ValueType::array_from_native(self)),
            Self::BigInt => None,
        }
    }

    pub const fn element(self) -> ScalarKind {
        match self {
            Self::Byte => ScalarKind::UdonByte,
            Self::Number => ScalarKind::Number,
            Self::Boolean => ScalarKind::Boolean,
            Self::String => ScalarKind::String,
            Self::BigInt => ScalarKind::BigInt,
            Self::Int32 => ScalarKind::UdonInt,
            Self::Int64 => ScalarKind::UdonLong,
            Self::Single => ScalarKind::Single,
        }
    }
}
/// What an index outside the array does where the source declared it: `T[]` answers `undefined`,
/// and the fixed `UdonArray<T>` throws, as the Udon array faults.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExternalArrayReads {
    JsArray,
    Native,
}
/// The element of an array the Inspector fills: a Unity object class, or a string.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InspectorElement {
    Class(ExternalType),
    String,
}
impl InspectorElement {
    /// The needle type for `indexOf`, when strict equality is established for this
    /// Inspector element. Object comparisons have no supported identity contract here.
    pub const fn index_of_needle_kind(self) -> Option<ScalarKind> {
        match self {
            Self::String => Some(ScalarKind::String),
            Self::Class(_) => None,
        }
    }
    /// The Udon name that spells both the array type and its externs. A project behaviour is a
    /// `VRCUdonUdonBehaviour` as a single value, but the SDK has no array of that type: an array of
    /// behaviours is an array of the event receiver interface they implement, as UdonSharp types
    /// `TypeUdonBehaviour[]`.
    pub fn udon(self) -> &'static str {
        match self {
            Self::Class(class) if class.0.behaviour.is_some() => {
                "VRCUdonCommonInterfacesIUdonEventReceiver"
            }
            Self::Class(class) => class.0.udon,
            Self::String => "SystemString",
        }
    }
    pub fn value_type(self) -> ValueType {
        match self {
            // The Inspector leaves an empty slot of an object array `null`, so a test of the element
            // is a runtime test. Typed as present, `if (element)` would fold to true.
            Self::Class(class) => ValueType {
                null: true,
                ..ValueType::native(NativeKind::External(class))
            },
            Self::String => ValueType::plain(ScalarKind::String),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PayloadKind {
    Unknown,
    View(ViewId),
    Builtin(BuiltinKind),
    Map(MapType),
    Scalar(ScalarKind),
    Array(ArrayElementKind),
    TypedArray(TypedArrayKind),
    NativeArray(NativeArrayKind),
    /// `UdonList<E>`: a two-cell descriptor, the items (a native array of the element kind whose
    /// length is the capacity) and the size (Int32). Why not an object shape: the descriptor has no
    /// header or absence tags, which is the whole gain over `number[]`.
    List(NativeArrayKind),
    /// A fixed Udon array of one external class (`UnityEngineGameObjectArray`) that the
    /// Inspector fills. Its length and elements belong to the Inspector, so the program can
    /// only read them.
    ExternalArray(InspectorElement, ExternalArrayReads),
    Native(NativeKind),
    Object(ShapeId),
    /// A union of primitive kinds (`number | string`): one object cell that holds a two-element
    /// object array, the value and the code of its kind (see `MixedKinds::code`).
    Mixed(MixedKinds),
    /// The ordinary opaque box whose actual selected value is proved not to be adoptable.
    /// This is a compiler-issued domain, never an authored type or assertion.
    OpaqueNonThenable,
}

/// The primitive kinds a `PayloadKind::Mixed` value may hold: a set of two or more of Number,
/// String, Boolean and BigInt. `null` and `undefined` are not members; `ValueType` carries them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MixedKinds(u8);

impl MixedKinds {
    const ORDER: [ScalarKind; 4] = [
        ScalarKind::Number,
        ScalarKind::String,
        ScalarKind::Boolean,
        ScalarKind::BigInt,
    ];
    fn bit(kind: ScalarKind) -> Option<u8> {
        Self::ORDER
            .iter()
            .position(|member| *member == kind)
            .map(|index| 1 << index)
    }
    /// The set of two kinds, or `None` when either is not a member kind or they are the same.
    pub fn pair(left: ScalarKind, right: ScalarKind) -> Option<Self> {
        (left != right)
            .then(|| Some(Self(Self::bit(left)? | Self::bit(right)?)))
            .flatten()
    }
    pub fn contains(self, kind: ScalarKind) -> bool {
        Self::bit(kind).is_some_and(|bit| self.0 & bit != 0)
    }
    pub fn with(self, kind: ScalarKind) -> Option<Self> {
        Some(Self(self.0 | Self::bit(kind)?))
    }
    pub fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    pub fn is_subset_of(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }
    pub fn kinds(self) -> impl Iterator<Item = ScalarKind> {
        Self::ORDER
            .into_iter()
            .filter(move |kind| self.contains(*kind))
    }
    /// The Int32 that the box of a value of `kind` holds beside the value, for a member kind.
    /// Why in the box and not in the tag cell: the tag cell says present, null or undefined for
    /// every nullable type, and the places that store and test values read it so. The numbers
    /// are those of the kind tag of an `unknown` packet (Number 1, String 2, Boolean 3, BigInt 4;
    /// 0 is unclassified), so a union boxed into `unknown` keeps its tag.
    pub fn code(kind: ScalarKind) -> Option<i32> {
        match kind {
            ScalarKind::Number => Some(1),
            ScalarKind::String => Some(2),
            ScalarKind::Boolean => Some(3),
            ScalarKind::BigInt => Some(4),
            _ => None,
        }
    }
}

/// What an `unknown` value is, written beside its payload when a typed value is boxed. Why a cell
/// and not a CLR type: arrays, records, classes and Maps share one CLR type, and a number is
/// a Double or an Int32 by storage selection, so no CLR type tells JavaScript kinds apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum JsKind {
    /// A boxed value whose kind the boxing did not know: a `typeof` of it halts.
    Unclassified = 0,
    Number = 1,
    String = 2,
    Boolean = 3,
    BigInt = 4,
    Object = 5,
    Function = 6,
}

impl JsKind {
    pub const ALL: [Self; 6] = [
        Self::Number,
        Self::String,
        Self::Boolean,
        Self::BigInt,
        Self::Object,
        Self::Function,
    ];

    /// The kind `typeof` reports for a boxed payload.
    pub fn of_payload(payload: PayloadKind) -> Self {
        match payload {
            PayloadKind::Scalar(ScalarKind::Number) => Self::Number,
            PayloadKind::Scalar(ScalarKind::String) => Self::String,
            PayloadKind::Scalar(ScalarKind::Boolean) => Self::Boolean,
            PayloadKind::Scalar(ScalarKind::BigInt) => Self::BigInt,
            PayloadKind::Scalar(_)
            | PayloadKind::Unknown
            | PayloadKind::OpaqueNonThenable
            | PayloadKind::Native(_) => Self::Unclassified,
            _ => Self::Object,
        }
    }

    pub fn spelling(self) -> &'static str {
        match self {
            Self::Unclassified => "undefined",
            Self::Number => "number",
            Self::String => "string",
            Self::Boolean => "boolean",
            Self::BigInt => "bigint",
            Self::Object => "object",
            Self::Function => "function",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueType {
    pub payload: Option<PayloadKind>,
    pub null: bool,
    pub undefined: bool,
}

/// The representation from which an authenticated ordinary primitive narrowing
/// can read. The chosen kind need not be present on an unreachable branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpaquePrimitiveProjection {
    Direct,
    Mixed,
    Opaque,
}

impl ValueType {
    /// The type of a read of this value that the checker narrowed to `to`. Why the absence of the
    /// value and not of `to`: the checker types a missing element without `undefined`, so a
    /// narrowing that did not test for it leaves it in place. A value that was never boxed is its
    /// own narrowing.
    pub fn narrowed_to(self, to: Self) -> Self {
        if !self.is_opaque() && !matches!(self.payload, Some(PayloadKind::Mixed(_))) {
            return self;
        }
        Self {
            null: self.null,
            undefined: self.undefined,
            ..to
        }
    }

    /// A host SDK struct has value storage rather than reference identity. Its members may
    /// still contain references or have setters.
    pub fn sdk_struct_storage(self) -> Option<StructStorage> {
        match self.payload {
            Some(PayloadKind::Native(kind)) => kind.struct_storage(),
            _ => None,
        }
    }

    pub fn opaque_primitive_projection(
        self,
        wanted: ScalarKind,
    ) -> Option<OpaquePrimitiveProjection> {
        if !matches!(
            wanted,
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean
        ) {
            return None;
        }
        if self.payload == Some(PayloadKind::Scalar(wanted)) {
            return Some(OpaquePrimitiveProjection::Direct);
        }
        if matches!(self.payload, Some(PayloadKind::Mixed(_))) {
            return Some(OpaquePrimitiveProjection::Mixed);
        }
        self.is_opaque()
            .then_some(OpaquePrimitiveProjection::Opaque)
    }

    /// `unknown` admits `undefined` without saying so.
    pub fn admits_undefined(self) -> bool {
        self.undefined || self.payload == Some(PayloadKind::Unknown)
    }
}

/// The operand representation accepted by a JavaScript numeric operator that computes in Double.
/// This does not cover the separate BigInt, branded integer, bitwise or string paths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberOperand {
    NumberOrNullish,
    WidenSingle,
}

/// Whether a value of `ty` may be a thenable that the language adopts instead of handing over. The
/// checker rejects an `await` of a value whose static type has a callable `then`, but an `unknown`
/// value or one typed by an interface says nothing about its runtime class.
pub fn may_be_thenable(ty: ValueType) -> bool {
    matches!(
        ty.payload,
        Some(PayloadKind::Unknown | PayloadKind::View(_))
    )
}

/// Whether resolving a Promise with a value of `ty` may adopt it instead of storing it: a
/// thenable, or a Promise, whose state the resolution takes over.
pub fn may_be_adopted(ty: ValueType) -> bool {
    may_be_thenable(ty) || matches!(ty.payload, Some(PayloadKind::Builtin(BuiltinKind::Promise)))
}

impl ValueType {
    /// Whether a value of this type is a primitive or an absent value, which no write through
    /// another name changes.
    pub fn is_primitive(self) -> bool {
        match self.payload {
            None | Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_)) => true,
            Some(
                PayloadKind::Unknown
                | PayloadKind::OpaqueNonThenable
                | PayloadKind::View(_)
                | PayloadKind::Builtin(_)
                | PayloadKind::Map(_)
                | PayloadKind::Array(_)
                | PayloadKind::TypedArray(_)
                | PayloadKind::NativeArray(_)
                | PayloadKind::List(_)
                | PayloadKind::ExternalArray(..)
                | PayloadKind::Native(_)
                | PayloadKind::Object(_),
            ) => false,
        }
    }

    /// The result of retaining a present left operand or evaluating the fallback.
    /// The type does not prove that evaluating the fallback is fault-free.
    pub fn nullish_result(self, fallback: Self) -> Result<Self> {
        self.present().join(fallback)
    }

    /// A present `UdonInt`, `UdonLong`, `UdonUInt` or `UdonULong`: a `bigint` to the checker, held
    /// in the Udon integer of its brand. Why not `UdonByte`: it is a `number` to the checker, and
    /// the compiler admits no arithmetic on it.
    pub fn is_branded_bigint(self) -> bool {
        use ScalarKind as S;
        [S::UdonInt, S::UdonLong, S::UdonUInt, S::UdonULong]
            .into_iter()
            .any(|kind| self == Self::plain(kind))
    }

    /// Addition uses the existing text-concatenation path when either operand
    /// is an established present String. This chooses the operation, not an
    /// admission proof for the other operand's text conversion.
    pub fn addition_uses_text(self, other: Self) -> bool {
        let string = Self::plain(ScalarKind::String);
        self == string || other == string
    }

    /// Exact same-carrier compound operations that may be expanded through a
    /// checked place into a binary operation and a store of its own result.
    /// The Number path also admits updates (whose synthetic one is Number).
    /// The only other admitted carrier is exact String addition; neither
    /// branded numeric overflow nor mixed text coercion is proved here.
    pub fn same_carrier_compound(self, addition: bool) -> bool {
        self == Self::plain(ScalarKind::Number) || (addition && self.addition_uses_text(self))
    }

    pub fn number_operand(self) -> Option<NumberOperand> {
        match self.payload {
            Some(PayloadKind::Scalar(ScalarKind::Single)) if !self.null && !self.undefined => {
                Some(NumberOperand::WidenSingle)
            }
            Some(PayloadKind::Scalar(ScalarKind::Number)) | None => {
                Some(NumberOperand::NumberOrNullish)
            }
            _ => None,
        }
    }

    pub const UNKNOWN: Self = Self {
        payload: Some(PayloadKind::Unknown),
        null: true,
        undefined: true,
    };

    pub const OPAQUE_NON_THENABLE: Self = Self {
        payload: Some(PayloadKind::OpaqueNonThenable),
        ..Self::UNKNOWN
    };

    /// Identical boxed physical storage for the unrestricted and proved opaque domains.
    pub fn is_opaque(self) -> bool {
        matches!(
            self.payload,
            Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable)
        )
    }

    /// No arbitrary object/unknown can gain the compiler-issued receipt by a storage conversion.
    pub fn opaque_accepts(self, other: Self) -> bool {
        self.payload == Some(PayloadKind::Unknown)
            || (self.payload == Some(PayloadKind::OpaqueNonThenable)
                && (other.is_primitive() || other.payload == self.payload))
    }

    pub const fn view(view: ViewId) -> Self {
        Self {
            payload: Some(PayloadKind::View(view)),
            null: false,
            undefined: false,
        }
    }
    pub const NULL: Self = Self {
        payload: None,
        null: true,
        undefined: false,
    };
    pub const UNDEFINED: Self = Self {
        payload: None,
        null: false,
        undefined: true,
    };
    /// The ordinary unbranded capture carriers shared by source transport
    /// and its exact value proof. Absence and initialization remain separate.
    pub const fn ordinary_capture_payload(self) -> bool {
        matches!(
            self.payload,
            Some(PayloadKind::Scalar(
                ScalarKind::Number | ScalarKind::Boolean | ScalarKind::String
            ))
        )
    }

    pub const fn plain(kind: ScalarKind) -> Self {
        Self {
            payload: Some(PayloadKind::Scalar(kind)),
            null: false,
            undefined: false,
        }
    }
    pub const fn map(kind: MapType) -> Self {
        Self {
            payload: Some(PayloadKind::Map(kind)),
            null: false,
            undefined: false,
        }
    }
    pub const fn array(kind: ArrayElementKind) -> Self {
        Self {
            payload: Some(PayloadKind::Array(kind)),
            null: false,
            undefined: false,
        }
    }
    pub const fn list(kind: NativeArrayKind) -> Self {
        Self {
            payload: Some(PayloadKind::List(kind)),
            null: false,
            undefined: false,
        }
    }
    /// The JavaScript array produced by a scalar native copy on normal return.
    /// The separate nullable-string conversion carries nulls in presence flags.
    pub const fn array_from_native(kind: NativeArrayKind) -> Self {
        Self::array(ArrayElementKind::Scalar(kind.element()))
    }
    pub const fn native_array(kind: NativeArrayKind) -> Self {
        Self {
            payload: Some(PayloadKind::NativeArray(kind)),
            null: false,
            undefined: false,
        }
    }
    /// Why an Inspector-filled array rejects every operation but the read-only ones.
    pub const EXTERNAL_ARRAY_READ_ONLY: &'static str = "an Inspector-filled array of Unity objects or strings supports only indexed reads, `length` and for-of; the Inspector owns its size and contents";
    pub const fn external_array(element: InspectorElement, reads: ExternalArrayReads) -> Self {
        Self {
            payload: Some(PayloadKind::ExternalArray(element, reads)),
            null: false,
            undefined: false,
        }
    }
    pub const fn typed_array(kind: TypedArrayKind) -> Self {
        Self {
            payload: Some(PayloadKind::TypedArray(kind)),
            null: false,
            undefined: false,
        }
    }
    pub const fn mixed(kinds: MixedKinds) -> Self {
        Self {
            payload: Some(PayloadKind::Mixed(kinds)),
            null: false,
            undefined: false,
        }
    }
    pub const fn object(shape: ShapeId) -> Self {
        Self {
            payload: Some(PayloadKind::Object(shape)),
            null: false,
            undefined: false,
        }
    }
    pub const fn builtin(kind: BuiltinKind) -> Self {
        Self {
            payload: Some(PayloadKind::Builtin(kind)),
            null: false,
            undefined: false,
        }
    }
    pub const fn native(kind: NativeKind) -> Self {
        Self {
            payload: Some(PayloadKind::Native(kind)),
            null: false,
            undefined: false,
        }
    }
    pub fn nullable(self) -> bool {
        self.null || self.undefined
    }
    pub fn tagged(self) -> bool {
        (self.payload.is_some() && self.nullable()) || (self.null && self.undefined)
    }
    pub fn accepts(self, other: Self) -> bool {
        (other.payload.is_none()
            || self.payload == other.payload
            || self.widens_from(other)
            || self.opaque_accepts(other)
            || self.mixed_accepts(other.payload))
            && (!other.null || self.null)
            && (!other.undefined || self.undefined)
    }
    /// A union of primitive kinds holds a value of one of its kinds, or of a union of some of them.
    fn mixed_accepts(self, other: Option<PayloadKind>) -> bool {
        let Some(PayloadKind::Mixed(kinds)) = self.payload else {
            return false;
        };
        match other {
            Some(PayloadKind::Scalar(kind)) => kinds.contains(kind),
            Some(PayloadKind::Mixed(other)) => other.is_subset_of(kinds),
            _ => false,
        }
    }
    /// A wider checked view holds the same reference and physical layout.
    pub fn widens_from(self, other: Self) -> bool {
        matches!(
            (other.payload, self.payload),
            (Some(PayloadKind::Array(from)), Some(PayloadKind::Array(to)))
                if from.tagged_slot_view_into(to)
        ) || matches!(
            (self.payload, other.payload),
            (
                Some(PayloadKind::Native(NativeKind::External(base))),
                Some(PayloadKind::Native(NativeKind::External(derived))),
            ) if derived.0.bases.iter().any(|class| class.udon == base.0.udon)
                // The Udon name is shared by every behaviour handle, so the class itself decides:
                // a behaviour stands in for its own class only, never for the host's
                // `UdonBehaviour`, which would lose which class the handle came from.
                && base.0.behaviour == derived.0.behaviour
        ) || matches!(
            (self.payload, other.payload),
            (
                Some(PayloadKind::Native(NativeKind::External(interface))),
                Some(PayloadKind::Native(NativeKind::External(class))),
            ) if interface.0.behaviour.is_some_and(|name| class.0.implements.contains(&name))
        )
    }
    /// A Single joined with a Number, as the Number the Single converts to exactly.
    fn single_number_join(self, other: Self) -> Option<Self> {
        let single = Some(PayloadKind::Scalar(ScalarKind::Single));
        let number = Some(PayloadKind::Scalar(ScalarKind::Number));
        ((self.payload == single && other.payload == number)
            || (self.payload == number && other.payload == single))
            .then_some(Self {
                payload: number,
                null: self.null || other.null,
                undefined: self.undefined || other.undefined,
            })
    }
    /// The nearest declared class both external types stand in for, when they differ.
    fn common_external_base(self, other: Self) -> Option<Self> {
        let (
            Some(PayloadKind::Native(NativeKind::External(left))),
            Some(PayloadKind::Native(NativeKind::External(right))),
        ) = (self.payload, other.payload)
        else {
            return None;
        };
        // Two behaviours, or a behaviour and anything else, have no common type that keeps whose
        // handle it is.
        if left.0.behaviour != right.0.behaviour {
            return None;
        }
        left.0
            .bases
            .iter()
            .find(|class| right.0.bases.iter().any(|other| other.udon == class.udon))
            .map(|class| Self {
                payload: Some(PayloadKind::Native(NativeKind::External(ExternalType(
                    class,
                )))),
                null: self.null || other.null,
                undefined: self.undefined || other.undefined,
            })
    }
    pub fn join(self, other: Self) -> Result<Self> {
        if self.widens_from(other) {
            return Ok(Self {
                null: self.null || other.null,
                undefined: self.undefined || other.undefined,
                ..self
            });
        }
        if other.widens_from(self) {
            return other.join(self);
        }
        if self.payload != other.payload
            && let Some(common) = self.common_external_base(other)
        {
            return Ok(common);
        }
        // Why Number and not Single: every Single is exactly a Number, while a Number written as
        // a literal or computed in double precision is not a Single, so the join keeps the wider.
        if let Some(wide) = self.single_number_join(other) {
            return Ok(wide);
        }
        if self.is_opaque() || other.is_opaque() {
            let proved = Self::OPAQUE_NON_THENABLE;
            let payload = if proved.opaque_accepts(self) && proved.opaque_accepts(other) {
                proved.payload
            } else {
                Self::UNKNOWN.payload
            };
            return Ok(Self {
                payload,
                null: self.null || other.null,
                undefined: self.undefined || other.undefined,
            });
        }
        crate::ensure_supported!(
            !matches!(
                (self.payload, other.payload),
                (Some(PayloadKind::Object(a)), Some(PayloadKind::Object(b))) if a != b
            ),
            "values of objects with different layouts cannot be joined: a record with more properties than another record type (width subtyping), or a class that only has the same shape; declare one common object type for both"
        );
        if let Some(kinds) = self.mixed_join(other.payload) {
            return Ok(Self {
                payload: Some(PayloadKind::Mixed(kinds)),
                null: self.null || other.null,
                undefined: self.undefined || other.undefined,
            });
        }
        let primitive = |payload: Option<PayloadKind>| {
            matches!(
                payload,
                Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
            )
        };
        crate::ensure_supported!(
            self.payload.is_none()
                || other.payload.is_none()
                || self.payload == other.payload
                || primitive(self.payload)
                || primitive(other.payload),
            "values of different object, array or container types are unsupported as one value (an array of one element type is not an array of another, not even of a subclass and its base): build the value with the type it is stored as"
        );
        crate::ensure_supported!(
            self.payload.is_none() || other.payload.is_none() || self.payload == other.payload,
            "mixed primitive unions are unsupported"
        );
        crate::ensure_supported!(
            !matches!(
                self.payload.or(other.payload),
                Some(PayloadKind::Native(kind)) if !kind.is_reference()
            ) || !(self.nullable() || other.nullable()),
            "nullable native values are unsupported"
        );
        Ok(Self {
            payload: self.payload.or(other.payload),
            null: self.null || other.null,
            undefined: self.undefined || other.undefined,
        })
    }
    /// The union of kinds that holds both payloads, when both are primitives of the member kinds.
    fn mixed_join(self, other: Option<PayloadKind>) -> Option<MixedKinds> {
        let kinds = |payload: Option<PayloadKind>| match payload? {
            PayloadKind::Mixed(kinds) => Some(kinds),
            PayloadKind::Scalar(kind) => MixedKinds::bit(kind).map(MixedKinds),
            _ => None,
        };
        let joined = kinds(self.payload)?.union(kinds(other)?);
        (joined.0.count_ones() > 1).then_some(joined)
    }
    /// A literal of this type for an argument that nothing reads: a call narrowed to a member of a
    /// union of views passes the union's helper an argument for a parameter that member lacks.
    /// `None` for a type without a plain literal.
    pub fn unreachable_literal(self) -> Option<crate::Literal> {
        match self {
            Self {
                payload: Some(PayloadKind::Scalar(kind)),
                null: false,
                undefined: false,
            } => match kind {
                ScalarKind::Number => Some(crate::Literal::Number(0.0)),
                ScalarKind::Boolean => Some(crate::Literal::Boolean(false)),
                ScalarKind::String => Some(crate::Literal::String(String::new())),
                _ => None,
            },
            _ => None,
        }
    }
    pub fn present(self) -> Self {
        Self {
            null: false,
            undefined: false,
            ..self
        }
    }
    /// The same type with every record shape it names replaced by `map` of it.
    pub fn map_shapes(self, map: &impl Fn(ShapeId) -> ShapeId) -> Self {
        let payload = self.payload.map(|payload| match payload {
            PayloadKind::Object(shape) => PayloadKind::Object(map(shape)),
            PayloadKind::Array(element) => PayloadKind::Array(element.map_shapes(map)),
            PayloadKind::Map(kind) => PayloadKind::Map(MapType {
                key: kind.key.map_shapes(map),
                value: kind.value.map_shapes(map),
                ..kind
            }),
            other => other,
        });
        Self { payload, ..self }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMember {
    Length,
    Slice,
    Split,
    Replace,
    ToString,
    Search(StringSearch),
    Transform(StringTransform),
    /// `padStart` (`true`) or `padEnd` (`false`): written as a call of the compiler-owned helper.
    Pad(bool),
    /// `replaceAll` with a string pattern and a string replacement: the compiler-owned helper.
    ReplaceAll,
    /// `normalize(form)`: refused, so no helper is written for it.
    Normalize,
    /// A built-in method refused with its own reason. Kept as an identity so that only the
    /// built-in method, not a same-named member, gets the reason.
    Refused(RefusedStringMethod),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusedStringMethod {
    /// `localeCompare`: its order follows the host's locale collation.
    LocaleCompare,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringTransform {
    Trim,
    TrimStart,
    TrimEnd,
    Lowercase,
    Uppercase,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringSearch {
    IndexOf,
    Includes,
    StartsWith,
    EndsWith,
    /// `charCodeAt(position)`: not a search, but it takes the receiver and an optional position like one.
    CharCodeAt,
    /// `charAt(position)`: the one-unit string at a position, or the empty string outside the text.
    CharAt,
    /// `substring(start, end?)`: both ends are clamped and ordered.
    Substring,
    /// `codePointAt(position)`: the code point at a position, or `undefined` outside the text.
    CodePointAt,
    /// `repeat(count)`: the receiver concatenated `count` times, after the `RangeError` checks
    /// that a count or result length the analysis does not prove needs.
    Repeat,
    /// `lastIndexOf(search)`: the last ordinal match, or `-1`.
    LastIndexOf,
    /// `concat(...strings)`: the receiver followed by every argument.
    Concat,
    /// `substr(from, length?)`: a start (relative to the end when negative) and a length.
    Substr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MathIntrinsic {
    Ceil,
    Abs,
    Floor,
    Trunc,
    Round,
    Fround,
    Imul,
    /// The count of leading zero bits of ToUint32 of the operand (32 for 0, NaN and infinities).
    Clz32,
    Pow,
    Sign,
    /// The correctly rounded square root, which IEEE 754 and so both runtimes define exactly.
    Sqrt,
    /// No operands: a number from [0, 1) drawn anew by every call, so it is not a pure function.
    Random,
    /// One to three operands: the sum is scaled by the largest, so it is not a pairwise fold.
    Hypot,
    /// The exponential function, lowered to the `System.Math` extern.
    Exp,
    /// The natural logarithm, lowered like `Exp`.
    Log,
    /// The arc tangent and the two-operand arc tangent, lowered like `Exp`.
    Atan,
    Atan2,
    /// The cube root, lowered like `Exp`.
    Cbrt,
    /// The inverse sine and cosine, lowered like `Exp`.
    Asin,
    Acos,
    /// The base 10 logarithm, lowered like `Exp`.
    Log10,
    /// The base 2 logarithm, lowered like `Exp`.
    Log2,
    /// The sine and cosine, lowered like `Exp`.
    Sin,
    Cos,
    /// The tangent, lowered like `Exp`.
    Tan,
    /// `exp(x) - 1`, lowered like `Exp`.
    Expm1,
    /// `log(1 + x)`, lowered like `Exp`.
    Log1p,
    /// The inverse hyperbolic sine, cosine and tangent, lowered like `Exp`.
    Asinh,
    Acosh,
    Atanh,
    /// The hyperbolic sine, cosine and tangent, lowered like `Exp`.
    Sinh,
    Cosh,
    Tanh,
    /// Two operands; the frontend folds any other arity into pairs.
    Max,
    Min,
    /// `(index, length)`: the position a relative index argument names, not clamped. Only the
    /// string helpers call it.
    RelativePosition,
}

impl MathIntrinsic {
    /// Fixed JavaScript argument count, or no fixed count for existing variadic forms.
    /// The caller still checks each variadic form's own domain.
    pub fn fixed_arity(self) -> Option<usize> {
        match self {
            Self::Random => Some(0),
            Self::Pow | Self::Imul | Self::Atan2 | Self::RelativePosition => Some(2),
            Self::Max | Self::Min | Self::Hypot => None,
            Self::Ceil
            | Self::Abs
            | Self::Floor
            | Self::Trunc
            | Self::Round
            | Self::Fround
            | Self::Clz32
            | Self::Sign
            | Self::Sqrt
            | Self::Exp
            | Self::Log
            | Self::Atan
            | Self::Cbrt
            | Self::Asin
            | Self::Acos
            | Self::Log10
            | Self::Log2
            | Self::Sin
            | Self::Cos
            | Self::Tan
            | Self::Expm1
            | Self::Log1p
            | Self::Asinh
            | Self::Acosh
            | Self::Atanh
            | Self::Sinh
            | Self::Cosh
            | Self::Tanh => Some(1),
        }
    }
}

/// .NET string indexing with Int32 positions (the SystemStringOps stub).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringOp {
    Length,
    Substring,
    CharCodeAt,
    Replace,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConvertCall {
    pub input: ScalarKind,
    pub output: ScalarKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MathfIntrinsic {
    SingleAdd,
    SingleSubtract,
    SingleMultiply,
    SingleDivide,
    SingleLessThan,
    SingleLessThanOrEqual,
    SingleGreaterThan,
    SingleGreaterThanOrEqual,
    /// `System.Math.Abs(double)`: the .NET method itself, so Unity's result is the oracle.
    SystemAbs,
    /// `System.Math.Truncate(double)`.
    SystemTruncate,
    /// `System.Math.Pow(double, double)`, which differs from JavaScript `Math.pow` for
    /// `1 ** NaN` and `1 ** ±Infinity`.
    SystemPow,
    Pow,
    Clamp,
    Clamp01,
    Lerp,
    CeilToInt,
    FloorToInt,
    RoundToInt,
    Sqrt,
    Sin,
    Cos,
    Tan,
    SmoothStep,
    MoveTowards,
    InverseLerp,
    LerpUnclamped,
    Repeat,
    PingPong,
    DeltaAngle,
    LerpAngle,
    MoveTowardsAngle,
    IsPowerOfTwo,
    NextPowerOfTwo,
    ClosestPowerOfTwo,
    Approximately,
    MinInt,
    MaxInt,
    ClampInt,
    AbsInt,
    Atan2,
    Atan,
    Asin,
    Acos,
    Log,
    LogBase,
    Log10,
    Exp,
    GammaToLinearSpace,
    LinearToGammaSpace,
    PerlinNoise,
    PerlinNoise1D,
    Sign,
    Round,
    Min,
    Max,
    Abs,
    Floor,
    Ceil,
}

impl MathfIntrinsic {
    /// The kind of value a call answers.
    pub fn result_kind(self) -> ScalarKind {
        match self {
            Self::SystemAbs | Self::SystemTruncate | Self::SystemPow => ScalarKind::Number,
            Self::MinInt
            | Self::MaxInt
            | Self::ClampInt
            | Self::AbsInt
            | Self::NextPowerOfTwo
            | Self::ClosestPowerOfTwo
            | Self::CeilToInt
            | Self::FloorToInt
            | Self::RoundToInt => ScalarKind::UdonInt,
            Self::IsPowerOfTwo
            | Self::SingleLessThan
            | Self::SingleLessThanOrEqual
            | Self::SingleGreaterThan
            | Self::SingleGreaterThanOrEqual
            | Self::Approximately => ScalarKind::Boolean,
            Self::SingleAdd
            | Self::SingleSubtract
            | Self::SingleMultiply
            | Self::SingleDivide
            | Self::Pow
            | Self::Clamp
            | Self::Clamp01
            | Self::Lerp
            | Self::Sqrt
            | Self::Sin
            | Self::Cos
            | Self::Tan
            | Self::SmoothStep
            | Self::MoveTowards
            | Self::InverseLerp
            | Self::LerpUnclamped
            | Self::Repeat
            | Self::PingPong
            | Self::DeltaAngle
            | Self::LerpAngle
            | Self::MoveTowardsAngle
            | Self::Atan2
            | Self::Atan
            | Self::Asin
            | Self::Acos
            | Self::Log
            | Self::LogBase
            | Self::Log10
            | Self::Exp
            | Self::GammaToLinearSpace
            | Self::LinearToGammaSpace
            | Self::PerlinNoise
            | Self::PerlinNoise1D
            | Self::Sign
            | Self::Round
            | Self::Min
            | Self::Max
            | Self::Abs
            | Self::Floor
            | Self::Ceil => ScalarKind::Single,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UdonConverter {
    ToUdonFloat,
    ToUdonInt,
    TruncToUdonInt,
    ToUdonByte,
    ToUdonUInt,
    ToUdonDouble,
    ToUdonLong,
    ToUdonULong,
}

impl UdonConverter {
    /// The name of the `UdonTypeConverters` member, for diagnostics.
    pub fn source_name(self) -> &'static str {
        match self {
            Self::ToUdonFloat => "toUdonFloat",
            Self::ToUdonInt => "toUdonInt",
            Self::TruncToUdonInt => "truncToUdonInt",
            Self::ToUdonByte => "toUdonByte",
            Self::ToUdonUInt => "toUdonUInt",
            Self::ToUdonDouble => "toUdonDouble",
            Self::ToUdonLong => "toUdonLong",
            Self::ToUdonULong => "toUdonULong",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeConstructor {
    External(&'static ExternalMember),
    Vector3,
    Vector2,
    List,
    Dictionary,
    Token(ScalarKind),
    TokenNative(NativeKind),
    TokenEnum(&'static HostEnum),
    /// `new DataToken()`: a Null token.
    TokenNull,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VectorConstant {
    Zero,
    One,
    Up,
    Down,
    Left,
    Right,
    Forward,
    Back,
    PositiveInfinity,
    NegativeInfinity,
}
impl VectorConstant {
    /// The x, y, z of the constant; a Vector2 keeps x and y.
    pub fn components(self) -> [f32; 3] {
        match self {
            Self::Zero => [0.0, 0.0, 0.0],
            Self::One => [1.0, 1.0, 1.0],
            Self::Up => [0.0, 1.0, 0.0],
            Self::Down => [0.0, -1.0, 0.0],
            Self::Left => [-1.0, 0.0, 0.0],
            Self::Right => [1.0, 0.0, 0.0],
            Self::Forward => [0.0, 0.0, 1.0],
            Self::Back => [0.0, 0.0, -1.0],
            Self::PositiveInfinity => [f32::INFINITY; 3],
            Self::NegativeInfinity => [f32::NEG_INFINITY; 3],
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Zero => "zero",
            Self::One => "one",
            Self::Up => "up",
            Self::Down => "down",
            Self::Left => "left",
            Self::Right => "right",
            Self::Forward => "forward",
            Self::Back => "back",
            Self::PositiveInfinity => "positiveInfinity",
            Self::NegativeInfinity => "negativeInfinity",
        }
    }
    /// The constant `kind` declares under `name`: Vector2 has no `forward` or `back`.
    pub fn from_name(kind: NativeKind, name: &str) -> Option<Self> {
        Some(match name {
            "zero" => Self::Zero,
            "one" => Self::One,
            "up" => Self::Up,
            "down" => Self::Down,
            "left" => Self::Left,
            "right" => Self::Right,
            "forward" => Self::Forward,
            "back" => Self::Back,
            "positiveInfinity" => Self::PositiveInfinity,
            "negativeInfinity" => Self::NegativeInfinity,
            _ => return None,
        })
        .filter(|constant| {
            kind == NativeKind::Vector3 || !matches!(constant, Self::Forward | Self::Back)
        })
    }
}

/// A UnityEngine.Mathf constant. `Epsilon` is not given by the public documentation, so it is read
/// from the host like the vector tolerances; the others are a Single known at compile time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MathfConstant {
    Pi,
    Epsilon,
    Deg2Rad,
    Rad2Deg,
    Infinity,
    NegativeInfinity,
}
impl MathfConstant {
    /// The documented Single of the constant, or `None` when only the host defines it.
    pub fn value(self) -> Option<f32> {
        Some(match self {
            Self::Pi => std::f32::consts::PI,
            Self::Epsilon => return None,
            Self::Deg2Rad => (std::f64::consts::PI * 2.0 / 360.0) as f32,
            Self::Rad2Deg => (360.0 / (std::f64::consts::PI * 2.0)) as f32,
            Self::Infinity => f32::INFINITY,
            Self::NegativeInfinity => f32::NEG_INFINITY,
        })
    }
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "PI" => Self::Pi,
            "Epsilon" => Self::Epsilon,
            "Deg2Rad" => Self::Deg2Rad,
            "Rad2Deg" => Self::Rad2Deg,
            "Infinity" => Self::Infinity,
            "NegativeInfinity" => Self::NegativeInfinity,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeMember {
    /// The physical component bound to the executing program, viewed at an
    /// authenticated nominal Behaviour class. No host extern is selected.
    BehaviourOwner(ExternalType),
    External(&'static ExternalMember),
    VectorConstant(NativeKind, VectorConstant),
    MathfConstant(MathfConstant),
    Vector3Add,
    Vector3Subtract,
    Vector3Multiply,
    Vector3Dot,
    Vector3Distance,
    Vector3Angle,
    Vector3ClampMagnitude,
    Vector3LerpUnclamped,
    Vector3Max,
    Vector3Min,
    Vector3MoveTowards,
    Vector3Project,
    Vector3ProjectOnPlane,
    Vector3Reflect,
    Vector3SignedAngle,
    Vector3Magnitude,
    Vector3Normalized,
    Vector3Cross,
    Vector3Scale,
    Vector3Lerp,
    Vector3Divide,
    Vector3SqrMagnitude,
    Vector3X,
    Vector3Y,
    Vector3Z,
    Vector2Add,
    Vector2Subtract,
    Vector2Multiply,
    Vector2Dot,
    Vector2Distance,
    Vector2Magnitude,
    Vector2Normalized,
    Vector2X,
    Vector2Y,
    Vector2SqrMagnitude,
    Vector2Scale,
    Vector2Lerp,
    Vector2Angle,
    Vector2ClampMagnitude,
    Vector2LerpUnclamped,
    Vector2Max,
    Vector2Min,
    Vector2MoveTowards,
    Vector2Perpendicular,
    Vector2Reflect,
    Vector2SignedAngle,
    ListAdd,
    ListGetItem,
    ListSetItem,
    ListRemove,
    ListInsert,
    ListRemoveAt,
    ListClear,
    ListCount,
    ListSort,
    ListIndexOf,
    ListGetRange,
    TokenDouble,
    TokenString,
    TokenBoolean,
    TokenInt,
    TokenLong,
    TokenFloat,
    TokenIsNull,
    TokenIsNumber,
    TokenType,
    TokenError,
    TokenDictionary,
    TokenList,
    DictionarySetValue,
    DictionaryGetItem,
    DictionaryCount,
    DictionaryContainsKey,
    DictionaryRemove,
    DictionaryGetKeys,
    DictionaryGetValues,
    DictionaryShallowClone,
    DictionaryClear,
}
