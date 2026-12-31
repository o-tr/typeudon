//! One layer of the frontend, a crate of its own so the layers build in parallel.
pub use typeudon_frontend_normalize::tsnormalize;
pub use typeudon_frontend_registration::check::TypeScriptDiagnostics;
pub use typeudon_frontend_registration::shared::*;
pub use typeudon_frontend_registration::{LineIndex, Location, serialize_path_lossy};
pub use typeudon_frontend_registration::{
    check, class_values, hir, integer_keys, library, location, shared, shared_parse, syntax_edits,
    tsrs_session,
};
pub mod argument_snapshots;
pub mod bare_parentheses;
pub mod class_expressions;
pub mod class_literals;
pub mod computed_binding_keys;
pub mod const_arrays;
pub mod held_javascript;
pub mod literal_keys;
pub mod loop_targets;
pub mod namespaces;
pub mod settled_chains;
