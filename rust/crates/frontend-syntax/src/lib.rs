//! Shared parsing and syntax queries independent of the type checker.
pub mod completions;
pub mod held_body;
pub mod lexical_arguments;
pub mod lexical_identity;
pub mod location;
pub mod module_reach;
pub mod mutable_cell;
pub mod rewrite_preconditions;
pub mod shared_parse;
pub mod spelled_names;
pub mod statement_order;
pub mod top_level;

pub mod syntax_effects;
