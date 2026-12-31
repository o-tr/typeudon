//! One layer of the frontend, a crate of its own so the layers build in parallel.
pub use typeudon_frontend_normalize::tsnormalize;
pub use typeudon_frontend_registration::check::TypeScriptDiagnostics;
pub use typeudon_frontend_registration::shared::*;
pub use typeudon_frontend_registration::{FileSite, LineIndex, Location, serialize_path_lossy};
pub use typeudon_frontend_registration::{
    check, class_values, hir, integer_keys, location, shared, shared_parse, tsrs_session,
};
pub use typeudon_frontend_support::{
    definite_assignment, generics, initialization, method_interfaces, nesting, unproven_assertions,
};
pub mod project;
