//! One-dimensional arrays of the element types Udon exposes, and `Array.Copy`.
//!
//! A fold may run these although they are not pure: the arrays they touch were created by the same
//! run, so the program's state outside the run is unchanged. The signatures follow the Udon naming of
//! a .NET `T[]` (`System<T>Array.__ctor__SystemInt32__System<T>Array`, `__Get__`, `__Set__`,
//! `__get_Length__`), so a family is recognised from its element name.
use super::*;
use typeudon_fold_core::udon_type::{Class, TYPES, UdonType};
use typeudon_fold_core::{Error, containers::Array};
use typeudon_fold_vm::registry::Handler;

/// An element type: a type `udon_type` knows that is copied as a whole, or `System.Object`.
#[derive(Clone, Copy)]
pub enum Element {
    Typed(&'static UdonType),
    Object,
}

impl Element {
    fn of(row: Option<&'static UdonType>) -> Option<Self> {
        row.filter(|row| matches!(row.class, Class::Primitive | Class::Text))
            .map(Self::Typed)
    }

    fn named(udon: &str) -> Option<Self> {
        if udon == "SystemObject" {
            return Some(Self::Object);
        }
        Self::of(UdonType::named(udon))
    }

    fn of_core(core: &str) -> Option<Self> {
        if core == "System.Object" {
            return Some(Self::Object);
        }
        Self::of(UdonType::of_core(core))
    }

    fn udon(self) -> &'static str {
        match self {
            Self::Typed(row) => row.udon,
            Self::Object => "SystemObject",
        }
    }

    fn zero(self) -> Value {
        match self {
            Self::Typed(row) => (row.zero)(),
            Self::Object => Value::Null,
        }
    }

    fn core(self) -> &'static str {
        match self {
            Self::Typed(row) => row.core,
            Self::Object => "System.Object",
        }
    }
}

/// The kind of call a signature is and the element it is for.
pub fn classify(signature: &str) -> Option<(Kind, Element)> {
    if signature.starts_with("SystemArray.__") && !signature.contains("get_Length") {
        return COPIES
            .iter()
            .find(|(text, _)| *text == signature)
            .map(|&(_, kind)| (kind, Element::Object));
    }
    let (owner, member) = signature.split_once(".__")?;
    // The length of an array of any element type, including those the run only ever receives.
    if member == "get_Length__SystemInt32" && (owner == "SystemArray" || owner.ends_with("Array")) {
        return Some((Kind::Length, Element::Object));
    }
    let element = Element::named(owner.strip_suffix("Array")?)?;
    let t = element.udon();
    let kind = if member == format!("ctor__SystemInt32__{t}Array") {
        Kind::Create
    } else if member == format!("Get__SystemInt32__{t}") {
        Kind::Get
    } else if member == format!("Set__SystemInt32_{t}__SystemVoid") {
        Kind::Set
    } else if member == "get_Length__SystemInt32" {
        Kind::Length
    } else {
        return None;
    };
    Some((kind, element))
}

const COPIES: &[(&str, Kind)] = &[
    (
        "SystemArray.__Copy__SystemArray_SystemArray_SystemInt32__SystemVoid",
        Kind::Copy,
    ),
    (
        "SystemArray.__Copy__SystemArray_SystemInt32_SystemArray_SystemInt32_SystemInt32__SystemVoid",
        Kind::CopyRanges,
    ),
    (
        "SystemArray.__ConstrainedCopy__SystemArray_SystemInt32_SystemArray_SystemInt32_SystemInt32__SystemVoid",
        Kind::CopyRanges,
    ),
    (
        "SystemArray.__Clear__SystemArray_SystemInt32_SystemInt32__SystemVoid",
        Kind::Clear,
    ),
    (
        "SystemArray.__Reverse__SystemArray__SystemVoid",
        Kind::Reverse,
    ),
    (
        "SystemArray.__Reverse__SystemArray_SystemInt32_SystemInt32__SystemVoid",
        Kind::ReverseRange,
    ),
    (
        "SystemArray.__Copy__SystemArray_SystemInt64_SystemArray_SystemInt64_SystemInt64__SystemVoid",
        Kind::CopyRanges64,
    ),
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Create,
    Get,
    Set,
    Length,
    Copy,
    CopyRanges,
    CopyRanges64,
    Clear,
    Reverse,
    ReverseRange,
}

impl Kind {
    /// The effects of the array operation, independent of the availability of a target extern.
    pub fn purity(self) -> typeudon_fold_vm::Purity {
        if self.writes() {
            typeudon_fold_vm::Purity::Writes
        } else {
            typeudon_fold_vm::Purity::Reads
        }
    }

    /// Whether the call changes an array.
    pub fn writes(self) -> bool {
        matches!(
            self,
            Kind::Create
                | Kind::Set
                | Kind::Copy
                | Kind::CopyRanges
                | Kind::CopyRanges64
                | Kind::Clear
                | Kind::Reverse
                | Kind::ReverseRange
        )
    }
}

/// Registers the handler for an array call.
pub fn register_array_extern(
    registry: &mut Registry<Context<()>>,
    signature: &str,
    kind: Kind,
    element: Element,
) -> Result<(), RegistrationError> {
    let (argument_count, handler): (usize, Handler<Context<()>>) = match kind {
        Kind::Create => (2, create_for(element)),
        Kind::Get => (3, get),
        Kind::Set => (3, set),
        Kind::Length => (2, length),
        Kind::Copy => (3, copy),
        Kind::CopyRanges => (5, copy_ranges::<false>),
        Kind::CopyRanges64 => (5, copy_ranges::<true>),
        Kind::Clear => (3, clear),
        Kind::Reverse => (1, reverse),
        Kind::ReverseRange => (3, reverse_range),
    };
    registry.register(Entry {
        signature: signature.into(),
        argument_count,
        handler,
    })
}

/// The most rows `TYPES` may have: a handler takes no data, so each row has its own `create`.
const ROWS: usize = 32;
const _: () = assert!(TYPES.len() <= ROWS);

macro_rules! by_row {
    ($($eight:literal)*) => {
        [$(
            create_row::<{ $eight * 8 }>,
            create_row::<{ $eight * 8 + 1 }>,
            create_row::<{ $eight * 8 + 2 }>,
            create_row::<{ $eight * 8 + 3 }>,
            create_row::<{ $eight * 8 + 4 }>,
            create_row::<{ $eight * 8 + 5 }>,
            create_row::<{ $eight * 8 + 6 }>,
            create_row::<{ $eight * 8 + 7 }>,
        )*]
    };
}

static CREATE: [Handler<Context<()>>; ROWS] = by_row!(0 1 2 3);

fn create_for(element: Element) -> Handler<Context<()>> {
    match element {
        Element::Object => create_objects,
        Element::Typed(row) => TYPES
            .iter()
            .zip(CREATE)
            .find(|(candidate, _)| std::ptr::eq(*candidate, row))
            .map_or_else(|| unreachable!("a row of the table"), |(_, create)| create),
    }
}

fn text(error: std::num::TryFromIntError) -> Error {
    error.to_string().into()
}

fn array_at(c: &Context<()>, address: u32) -> Result<Array, Error> {
    match c.heap.get_value(address)? {
        Value::Array(array) => Ok(array),
        Value::Null => Err("NullReferenceException".into()),
        _ => Err("expected an array".into()),
    }
}

fn int_at(c: &Context<()>, address: u32) -> Result<i64, Error> {
    match c.heap.get_value(address)? {
        Value::I32(n) => Ok(i64::from(n)),
        _ => Err("expected Int32".into()),
    }
}

/// An index operand: Int64 for the wide overloads.
fn index_at(c: &Context<()>, address: u32, wide: bool) -> Result<i64, Error> {
    match (c.heap.get_value(address)?, wide) {
        (Value::I64(n), true) => Ok(n),
        (Value::I32(n), false) => Ok(i64::from(n)),
        _ => Err("expected an index".into()),
    }
}

fn create_row<const ROW: usize>(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let row = TYPES.get(ROW).ok_or("unsupported element type")?;
    create(c, a, row.core, (row.zero)())
}

fn create_objects(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    create(c, a, Element::Object.core(), Element::Object.zero())
}

fn create(c: &mut Context<()>, a: &[u32], core: &str, zero: Value) -> Result<(), Error> {
    let length = int_at(c, a[0])?;
    let length = usize::try_from(length).map_err(|_| "OverflowException".to_string())?;
    typeudon_fold_core::limits::check_char_array_elements(length)?;
    c.heap.charge_work(length)?;
    let reservation = c.heap.reserve_array_for(core, length)?;
    let mut array = Array::filled(core, length, zero)?;
    array.set_reservation(reservation)?;
    store(
        c,
        a[1],
        Value::Array(array),
        Output::KeepDeclared(&format!("{core}[]")),
    )
}

fn element_of(array: &Array) -> Result<Element, Error> {
    Element::of_core(&array.element_type).ok_or_else(|| "unsupported element type".into())
}

fn get(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    let index = array.index(int_at(c, a[1])?)?;
    let element = element_of(&array)?;
    let value = array.get(index).ok_or("IndexOutOfRangeException")?;
    let output = match element {
        Element::Object => Output::ObjectElement,
        Element::Typed(row) => Output::KeepDeclared(row.core),
    };
    store(c, a[2], value, output)
}

/// The compiler reads object[] cells into slots of the elements' own types.
pub(super) fn element_fits(name: &str, value: &Value) -> bool {
    match value {
        Value::Null => true,
        Value::Array(array) => name == format!("{}[]", array.element_type),
        value => matches!(Element::of_core(name), Some(Element::Typed(row)) if (row.holds)(value)),
    }
}

fn set(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    let index = array.index(int_at(c, a[1])?)?;
    let element = element_of(&array)?;
    let value = c.heap.get_value(a[2])?;
    let fits = match element {
        Element::Object => true,
        Element::Typed(row) => (row.holds)(&value),
    };
    if !fits {
        return Err("element type mismatch".into());
    }
    array.set(index, value)
}

fn length(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    let length = i32::try_from(array.len()).map_err(text)?;
    crate::write(c, a[1], Value::I32(length), "System.Int32")
}

/// `Array.Copy` between element types converts or throws in .NET; the fold copies only between
/// equal types and leaves the rest to the program.
fn same_element_type(source: &Array, destination: &Array) -> Result<(), Error> {
    if source.element_type == destination.element_type {
        Ok(())
    } else {
        Err("ArrayTypeMismatchException".into())
    }
}

fn copy(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let (source, destination) = (array_at(c, a[0])?, array_at(c, a[1])?);
    let length = usize::try_from(int_at(c, a[2])?).map_err(|_| "ArgumentOutOfRangeException")?;
    same_element_type(&source, &destination)?;
    c.heap.charge_work(length.min(source.len()))?;
    destination.copy_range(&source, 0, 0, length)
}

fn copy_ranges<const WIDE: bool>(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let (source, destination) = (array_at(c, a[0])?, array_at(c, a[2])?);
    let range = |address| -> Result<usize, Error> {
        usize::try_from(index_at(c, address, WIDE)?)
            .map_err(|_| "ArgumentOutOfRangeException".into())
    };
    let (from, to, length) = (range(a[1])?, range(a[3])?, range(a[4])?);
    same_element_type(&source, &destination)?;
    c.heap.charge_work(length.min(source.len()))?;
    destination.copy_range(&source, from, to, length)
}

fn range_at(
    c: &Context<()>,
    array: &Array,
    start: u32,
    length: u32,
) -> Result<std::ops::Range<usize>, Error> {
    let start = usize::try_from(int_at(c, start)?).map_err(|_| "IndexOutOfRangeException")?;
    let length = usize::try_from(int_at(c, length)?).map_err(|_| "IndexOutOfRangeException")?;
    let end = start.checked_add(length).filter(|&end| end <= array.len());
    end.map(|end| start..end)
        .ok_or_else(|| "ArgumentException".into())
}

fn clear(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    let range = range_at(c, &array, a[1], a[2])?;
    let element = element_of(&array)?;
    c.heap.charge_work(range.len())?;
    array.fill_range(range, element.zero())
}

fn reverse(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    c.heap.charge_work(array.len())?;
    array.reverse_range(0..array.len())
}

fn reverse_range(c: &mut Context<()>, a: &[u32]) -> Result<(), Error> {
    let array = array_at(c, a[0])?;
    let range = range_at(c, &array, a[1], a[2])?;
    c.heap.charge_work(range.len())?;
    array.reverse_range(range)
}
