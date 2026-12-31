//! The type of a heap cell as the passes read it. The emitted heap names it by a .NET type name
//! (`SystemInt32`), which is the output spelling only: it is parsed once when a cell is made, and
//! passes match on this enum instead of comparing the text.
use typeudon_externs::{Element, Scalar, Ty};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SlotType {
    /// A type the extern catalog names: the scalars, strings, objects, arrays of those, and the
    /// platform types its rows mention.
    Known(Ty),
    /// Any other type, by its .NET type name.
    Other(String),
}

impl SlotType {
    pub const BOOLEAN: Self = Self::Known(Ty::Scalar(Scalar::Boolean));
    pub const BYTE: Self = Self::Known(Ty::Scalar(Scalar::Byte));
    pub const INT32: Self = Self::Known(Ty::Scalar(Scalar::Int32));
    pub const UINT32: Self = Self::Known(Ty::Scalar(Scalar::UInt32));
    pub const INT64: Self = Self::Known(Ty::Scalar(Scalar::Int64));
    pub const UINT64: Self = Self::Known(Ty::Scalar(Scalar::UInt64));
    pub const SINGLE: Self = Self::Known(Ty::Scalar(Scalar::Single));
    pub const DOUBLE: Self = Self::Known(Ty::Scalar(Scalar::Double));
    pub const STRING: Self = Self::Known(Ty::String);
    pub const OBJECT: Self = Self::Known(Ty::Object);
    pub const OBJECT_ARRAY: Self = Self::Known(Ty::Array(Element::Object));

    pub fn parse(name: &str) -> Self {
        match Ty::from_heap_name(name) {
            Some(ty) => Self::Known(ty),
            None => Self::Other(name.to_owned()),
        }
    }

    /// The type name the heap section spells.
    pub fn name(&self) -> String {
        match self {
            Self::Known(ty) => ty.heap_name(),
            Self::Other(name) => name.clone(),
        }
    }

    pub fn ty(&self) -> Option<Ty> {
        match self {
            Self::Known(ty) => Some(*ty),
            Self::Other(_) => None,
        }
    }

    pub fn scalar(&self) -> Option<Scalar> {
        match self {
            Self::Known(Ty::Scalar(scalar)) => Some(*scalar),
            _ => None,
        }
    }

    /// A numeric or boolean cell: a value, never a reference, that an operation may take as
    /// operand or result. A `Char` is not one.
    pub fn is_arithmetic(&self) -> bool {
        self.scalar().is_some_and(|scalar| scalar != Scalar::Char)
    }

    /// The element a frame block stores unboxed because a restore rebuilds it by conversion: the
    /// scalars and strings. `None` for a cell held as `object`.
    pub fn converted(&self) -> Option<Element> {
        match self {
            Self::Known(Ty::Scalar(scalar)) => Some(Element::Scalar(*scalar)),
            Self::Known(Ty::String) => Some(Element::String),
            _ => None,
        }
    }

    /// Holds no reference an array could be reached through: the scalars, strings and Unity value
    /// types, and arrays of scalars.
    pub fn is_plain(&self) -> bool {
        match self {
            Self::Known(Ty::Scalar(_) | Ty::String) => true,
            Self::Known(Ty::Array(element)) => matches!(element, Element::Scalar(_)),
            Self::Known(Ty::Object | Ty::Void) => false,
            Self::Known(Ty::Named(_)) | Self::Other(_) => {
                let name = self.name();
                typeudon_externs::SCALAR_TYPES
                    .iter()
                    .any(|plain| name == *plain || name == format!("{plain}Array"))
            }
        }
    }
}

impl From<&str> for SlotType {
    fn from(name: &str) -> Self {
        Self::parse(name)
    }
}

impl From<String> for SlotType {
    fn from(name: String) -> Self {
        Self::parse(&name)
    }
}

impl From<&String> for SlotType {
    fn from(name: &String) -> Self {
        Self::parse(name)
    }
}

impl From<Ty> for SlotType {
    fn from(ty: Ty) -> Self {
        Self::Known(ty)
    }
}

impl std::fmt::Display for SlotType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name())
    }
}
