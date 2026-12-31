use crate::hir::{PayloadKind, ScalarKind, ValueType};
use crate::instruction::SlotId;
use anyhow::{Result, bail};

#[derive(Clone, Copy, Debug)]
pub struct ScalarValue {
    pub slot: SlotId,
    pub kind: ScalarKind,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ArrayBounds {
    minimum_len: usize,
}
impl ArrayBounds {
    pub const UNKNOWN: Self = Self { minimum_len: 0 };
    pub const fn length(minimum_len: usize) -> Self {
        Self { minimum_len }
    }
    pub const fn minimum_len(self) -> usize {
        self.minimum_len
    }
    pub fn strengthen(self, other: Self) -> Self {
        Self {
            minimum_len: self.minimum_len.max(other.minimum_len),
        }
    }
    pub fn join(self, other: Self) -> Self {
        Self {
            minimum_len: self.minimum_len.min(other.minimum_len),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArrayDensity {
    Dense,
    Sparse,
    Unknown,
}
impl ArrayDensity {
    pub fn for_element(self, element: crate::hir::ArrayElementKind) -> Self {
        // Erased reference-array storage has a checked Dense ABI: every store
        // into fields, nested references, opaque packets and return slots must
        // reject an explicit Sparse capability before discarding its metadata.
        if element.is_reference() && self == Self::Unknown {
            Self::Dense
        } else {
            self
        }
    }
    /// Whether this destination accepts the source's already-normalized storage density.
    /// An unconstrained destination accepts any class; a concrete one cannot change it.
    pub(super) fn accepts_storage(self, source: Self) -> bool {
        self == Self::Unknown || self == source
    }
    pub fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Value {
    pub ty: ValueType,
    pub payload: Option<SlotId>,
    pub tag: Option<SlotId>,
    pub array_bounds: ArrayBounds,
    pub array_density: ArrayDensity,
}

impl Value {
    /// The cell that holds this value's payload. A value whose type has a payload always has one
    /// (it is allocated, or built, from that type); only a value of a nullish-only type has none,
    /// and no caller asks such a value for its slot. This is the one place that states it.
    #[track_caller]
    pub fn slot(&self) -> SlotId {
        self.payload
            .expect("a value that is asked for its slot has a payload cell")
    }

    /// The presence tag cell of a nullable value. Callers ask for it only after the value's type
    /// established that it is nullable, which is the one place that states the invariant.
    #[track_caller]
    pub fn tag_slot(&self) -> SlotId {
        self.tag
            .expect("a nullable value that is asked for its tag has a tag cell")
    }

    /// The density an array value is known to have. A reference array is Dense even when none was
    /// recorded, because every storage boundary rejects a Sparse one (see `for_element`).
    pub fn density(&self) -> ArrayDensity {
        match self.ty.payload {
            Some(PayloadKind::Array(element)) => self.array_density.for_element(element),
            _ => self.array_density,
        }
    }

    /// The density of the array that either of two values holds. Why a value of a nullish-only
    /// type is skipped: it holds no array, so joining its unrecorded density would make every
    /// `cond ? array : null` and `return null` lose what the array's own density proved.
    pub fn joined_bounds(&self, other: &Value) -> ArrayBounds {
        match (self.ty.payload, other.ty.payload) {
            (None, _) => other.array_bounds,
            (_, None) => self.array_bounds,
            _ => self.array_bounds.join(other.array_bounds),
        }
    }

    pub fn joined_density(&self, other: &Value) -> ArrayDensity {
        match (self.ty.payload, other.ty.payload) {
            (None, _) => other.array_density,
            (_, None) => self.array_density,
            _ => self.array_density.join(other.array_density),
        }
    }

    pub fn absent(ty: ValueType) -> Self {
        Self {
            ty,
            payload: None,
            tag: None,
            array_bounds: ArrayBounds::UNKNOWN,
            array_density: ArrayDensity::Unknown,
        }
    }
    /// A singleton absence carried by the value's own static tag, with neither a
    /// payload nor a dynamic tag slot to inspect.
    pub fn fixed_absence(self) -> Option<ValueType> {
        (self.payload.is_none()
            && self.tag.is_none()
            && (self.ty == ValueType::NULL || self.ty == ValueType::UNDEFINED))
            .then_some(self.ty)
    }

    pub fn plain(self) -> Result<ScalarValue> {
        crate::numeric_contract::require_non_null_scalar(self.ty)?;
        Ok(ScalarValue {
            slot: self
                .payload
                .ok_or_else(|| anyhow::anyhow!("scalar payload required"))?,
            kind: match self.ty.payload {
                Some(PayloadKind::Scalar(kind)) => kind,
                Some(PayloadKind::Mixed(_)) => {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::MixedPrimitiveUnionsAreUnsupportedAsA,
                        format_args!(
                            "mixed primitive unions are unsupported as a whole value in this operation: it needs the kind the value holds; narrow it first (`typeof v === \"string\"` or `v === 1`) or compare it with `===`"
                        ),
                    ));
                }
                _ => bail!("scalar kind required"),
            },
        })
    }
    /// `plain` without building an error: callers that only branch on the
    /// outcome sit on hot paths, where each error captures a backtrace.
    pub fn plain_scalar(self) -> Option<ScalarValue> {
        if self.ty.nullable() {
            return None;
        }
        match (self.payload, self.ty.payload) {
            (Some(slot), Some(PayloadKind::Scalar(kind))) => Some(ScalarValue { slot, kind }),
            _ => None,
        }
    }
    pub fn present(self) -> Self {
        Self {
            ty: self.ty.present(),
            payload: self.payload,
            tag: None,
            array_bounds: self.array_bounds,
            array_density: self.array_density,
        }
    }
}

impl From<ScalarValue> for Value {
    fn from(value: ScalarValue) -> Self {
        Self {
            ty: ValueType::plain(value.kind),
            payload: Some(value.slot),
            tag: None,
            array_bounds: ArrayBounds::UNKNOWN,
            array_density: ArrayDensity::Unknown,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub value: Value,
    pub mutable: bool,
    pub stable_reference: bool,
    pub known_number: Option<u64>,
}
