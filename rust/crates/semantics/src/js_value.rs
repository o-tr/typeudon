//! Constant evaluation of ECMAScript string and number operations.
/// ECMAScript's largest safe integer.
pub const MAX_SAFE_INTEGER: f64 = 9_007_199_254_740_991.0;
/// [`MAX_SAFE_INTEGER`] for integer arithmetic.
pub const MAX_SAFE_INTEGER_I64: i64 = MAX_SAFE_INTEGER as i64;

pub use typeudon_hir::constant::TRIM_UNITS;
