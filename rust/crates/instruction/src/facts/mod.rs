//! The facts the passes share about the program. `effects` is the one table of what an extern does.
pub mod cells;
pub mod effects;
pub mod orderings;
pub mod rules;
pub mod signatures;
pub(crate) mod states;
pub mod unit;

pub use effects::{Effect, Faults, Reads, effect, inputs};
pub use unit::{Parts, Unit};
