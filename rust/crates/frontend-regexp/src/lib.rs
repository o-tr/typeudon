//! One layer of the frontend, a crate of its own so the layers build in parallel.
pub use typeudon_frontend_check::check::TypeScriptDiagnostics;
pub use typeudon_frontend_check::shared::*;
pub use typeudon_frontend_check::{LineIndex, Location, serialize_path_lossy};
pub use typeudon_frontend_check::{
    check, hir, integer_keys, location, shared, shared_parse, tsrs_session,
};
pub mod regexp_code;
pub mod regexp_constants;
pub mod regexp_dfa;
pub mod regexp_lower;
pub mod regexp_program;
pub mod regexp_properties;
mod regexp_search;
pub mod regexp_test;
pub mod regexp_value;
