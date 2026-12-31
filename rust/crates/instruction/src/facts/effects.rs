//! What an extern does: the catalog lives in `typeudon_externs` so the HIR, the backend and the
//! instruction passes read one table. This module re-exports the rows the passes ask.
pub use typeudon_externs::{Effect, Faults, Reads, SCALAR_TYPES, effect, inputs};
