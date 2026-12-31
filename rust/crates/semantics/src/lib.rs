// ECMAScript value semantics that analyses and code generation both need. These
// are pure functions of constants; they depend on neither `emit` nor `analysis`.
pub mod constant;
pub mod integer_keys;
pub mod js_value;
pub mod property_name;
