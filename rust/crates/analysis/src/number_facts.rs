//! Properties of an actual Number value, independent of its chosen storage.
//!
//! An integer interval excludes NaN but does not distinguish the signed
//! zeros. The sign proof is the shared negative-zero solve; an absent proof
//! about either property says nothing about the other.
use crate::{integer_range::IntegerKind, integer_ranges, negative_zero};
use typeudon_hir::{Expr, constant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NumberFacts {
    pub may_nan: bool,
    pub may_negative_zero: bool,
}

impl NumberFacts {
    pub const UNKNOWN: Self = Self {
        may_nan: true,
        may_negative_zero: true,
    };

    /// Facts about the source expression, not its emitted Int32 or Double
    /// carrier. An authenticated Number interval excludes NaN. Otherwise
    /// the shared closed-value evaluator can supply an exact IEEE Number,
    /// including infinities. The sign proof remains independent.
    pub fn at(
        expression: &Expr,
        ranges: &integer_ranges::Analysis,
        signs: &negative_zero::Analysis,
    ) -> Self {
        let ordered = ranges
            .get(expression.id)
            .is_some_and(|range| range.kind == IntegerKind::Number)
            || constant::closed(expression)
                .and_then(|value| value.number())
                .is_some_and(|value| !value.is_nan());
        Self {
            may_nan: !ordered,
            may_negative_zero: !signs.never_negative_zero(expression, ranges),
        }
    }
}
