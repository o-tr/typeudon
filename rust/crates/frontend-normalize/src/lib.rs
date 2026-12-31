//! One layer of the frontend, a crate of its own so the layers build in parallel.
pub use typeudon_frontend_registration::check::TypeScriptDiagnostics;
pub use typeudon_frontend_registration::shared::*;
pub use typeudon_frontend_registration::{LineIndex, Location, serialize_path_lossy};
pub use typeudon_frontend_registration::{
    check, class_values, hir, integer_keys, location, shared, shared_parse, tsrs_session,
};
pub use typeudon_frontend_support::{definite_assignment, definite_defaults};
pub mod tsnormalize;
