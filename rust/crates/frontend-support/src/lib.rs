//! One layer of the frontend, a crate of its own so the layers build in parallel.
pub use typeudon_frontend_registration::check::TypeScriptDiagnostics;
pub use typeudon_frontend_registration::shared::*;
pub use typeudon_frontend_registration::{FileSite, LineIndex, Location, serialize_path_lossy};
pub use typeudon_frontend_registration::{
    check, class_values, hir, integer_keys, location, shared, shared_parse, syntax_effects,
    tsrs_session,
};
pub mod definite_assignment;
pub mod definite_defaults;
pub mod extended_constructor;
pub mod generics;
pub mod host_import_bindings;
pub mod initialization;
pub mod lift_plan;
pub mod literal_constructor;
pub mod method_interfaces;
pub mod nesting;
pub mod tsnormalize;
pub mod unproven_assertions;
