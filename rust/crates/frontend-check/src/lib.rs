//! Type checking of the original TypeScript. Re-export the shared syntax layer so downstream
//! passes can keep using the same parse and source locations.
pub use typeudon_frontend_syntax::{
    completions, held_body, lexical_arguments, lexical_identity, location, module_reach,
    mutable_cell, rewrite_preconditions, shared_parse, spelled_names, statement_order, top_level,
};
pub mod behaviour_names;
pub mod check;
pub mod edit_set;
mod field_defaults;
pub mod files;
mod fixed_files;
pub mod integer_keys;
pub mod library;
pub mod library_merges;
pub use location::{FileSite, LineIndex, Location, serialize_path_lossy};
pub mod site;
pub mod source_action;
pub mod static_receivers;
pub mod symbol_uses;
pub mod syntax_edits;
pub mod syntax_effects;
pub mod tsrs_session;
pub mod type_arguments;
pub use type_arguments::type_arguments;
pub mod unsafe_assertions;
pub mod unsafe_syntax;
pub mod wrappers;

pub use typeudon_hir as hir;

/// A class the source uses as a value, carried on a check failure so the caller reports that
/// use when the program is otherwise refused during the check.
#[derive(Debug)]
pub struct ClassValueUse(pub String);

impl std::fmt::Display for ClassValueUse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "class {} used as a value", self.0)
    }
}

impl std::error::Error for ClassValueUse {}
pub mod shared;
