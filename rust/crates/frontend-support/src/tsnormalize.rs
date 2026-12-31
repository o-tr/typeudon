//! Standalone AST passes that do not need the normalization pipeline’s binding state.
pub mod array_append;
pub mod class_instanceof;
pub mod const_table_keys;
pub mod date_now;
pub mod integer_keys;
pub mod labeled_blocks;
pub mod private_names;
pub mod sequences;
pub mod wrapped_functions;
