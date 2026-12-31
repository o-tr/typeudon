//! The upper half of the checker: registration of the checked program, the views it needs and the
//! driver that runs them. It re-exports `typeudon-frontend-check`, whose modules it extends, so a
//! path names the same item from either crate.

/// The lower half: the parse, sites and the facts every check shares.
pub use typeudon_frontend_check::*;
pub mod check;
pub mod class_values;
