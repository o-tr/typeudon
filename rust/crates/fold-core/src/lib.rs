//! Value model, arrays and heap of the compile-time fold engine.
//!
//! The fold VM consumes the value model.

mod array_values;
mod budget;
pub mod code;
mod collect;
pub mod containers;
pub mod error;
pub mod heap;
pub mod initializer;
pub mod limits;
pub mod udon_type;
pub mod ustr;
pub mod value;

pub use budget::Reservation;
pub use error::{Error, ErrorKind, Result};
pub use heap::{Heap, HeapSlot};
pub use ustr::UStr;
pub use value::Value;
