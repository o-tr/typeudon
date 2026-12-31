//! Host resource limits. They keep a program from exhausting host memory; they are
//! choices of this VM, not limits measured in Udon or .NET, so a program that reaches
//! one fails instead of running on.
use crate::error::{Error, ErrorKind, Result};

/// Bytes one array element is charged: the size of the value representation, so a
/// general array costs what it occupies. Compact typed arrays are charged the same, which
/// only makes the limit stricter.
pub const ELEMENT_BYTES: usize = std::mem::size_of::<crate::value::Value>();

/// Bytes one heap slot is charged.
pub const SLOT_BYTES: usize = std::mem::size_of::<Option<crate::heap::HeapSlot>>();

/// Bytes one UTF-16 unit of a string is charged.
pub const STRING_UNIT_BYTES: usize = 2;

/// Bytes one string costs beyond its UTF-16 payload: the `UStr` handle and its buffer
/// are two `Arc` allocations (counters plus the fat pointer), plus an allocator allowance
/// for each.
pub const STRING_HEADER_BYTES: usize = 4 * std::mem::size_of::<usize>()
    + std::mem::size_of::<std::sync::Arc<[u16]>>()
    + 4 * std::mem::size_of::<usize>();

/// Bytes a slot's type name costs beyond the name text: the `Rc<str>` counters plus an
/// allocator allowance. A name several slots share is charged once per slot, which only
/// makes the limit stricter.
pub const TYPE_NAME_HEADER_BYTES: usize =
    2 * std::mem::size_of::<usize>() + 2 * std::mem::size_of::<usize>();

/// Bytes a string of `units` UTF-16 code units is charged.
pub fn string_charge(units: usize) -> usize {
    units
        .saturating_mul(STRING_UNIT_BYTES)
        .saturating_add(STRING_HEADER_BYTES)
}

/// Maximum charged live bytes for a heap and its clones, including slots,
/// container backing capacity, object overhead and held string data.
pub const MAX_HEAP_BYTES: usize = 1 << 28;

/// Array elements one heap may hold at a time, summed over all its arrays.
pub const MAX_ARRAY_ELEMENTS: usize = MAX_HEAP_BYTES / ELEMENT_BYTES;

/// Elements and UTF-16 units that the operations of one heap may process in total. One
/// instruction can cost time proportional to the data it touches, so the instruction
/// budget alone does not bound host work; this counts what the operations touch.
pub const MAX_HOST_WORK: u64 = 1 << 31;

/// UTF-16 code units in one string.
pub const MAX_STRING_UNITS: usize = 1 << 24;

pub fn check_string_units(units: usize) -> Result<()> {
    if units > MAX_STRING_UNITS {
        return Err(Error::new(
            ErrorKind::ResourceLimit,
            "host memory limit (string length)",
        ));
    }
    Ok(())
}

pub fn check_char_array_elements(elements: usize) -> Result<()> {
    if elements > MAX_ARRAY_ELEMENTS {
        return Err(Error::new(
            ErrorKind::ResourceLimit,
            "host memory limit (array elements)",
        ));
    }
    Ok(())
}
