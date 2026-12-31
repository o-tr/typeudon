//! The families of arrays the backend holds in a narrower backing than Double: arrays of Numbers whose every element is provably an exact Int32 that is never `-0`
//! (`values[i] = integer`), which a backend can hold in an Int32 backing.
//!
//! The decision is made per family (`families`): the places that may hold one array object share
//! a backing type. The range each family is assumed to hold, and how it settles against the stores,
//! is `integer_ranges::element_hypotheses`; the ranges of its last solve are the published ones.
pub(crate) mod collect;

use crate::hir::*;
use crate::integer_range::Range;
use crate::integer_ranges;
use typeudon_hir::diagnostics::Diagnostics;
use typeudon_hir::{HashMap, HashSet};

/// The families that qualify, with the range of the elements of each.
#[derive(Default)]
pub struct Analysis {
    pub(crate) families: Families,
    /// By family; `None` for one that did not qualify.
    pub(crate) ranges: Vec<Option<Range>>,
    /// Whether the rows of the arrays of arrays qualify, which makes every array of Number rows
    /// one of Int32 rows.
    pub(crate) int32_rows: bool,
    /// The carrier of each family, for `record_census`; empty without the `census` feature.
    census: Vec<&'static str>,
}

impl Analysis {
    pub(crate) fn new(
        families: Families,
        ranges: Vec<Option<Range>>,
        solved: &integer_ranges::Analysis,
        diagnostics: &Diagnostics,
    ) -> Self {
        let int32_rows = families
            .rows
            .iter()
            .zip(&ranges)
            .any(|(rows, range)| *rows && range.is_some());
        let census = census(&families, &ranges, solved, diagnostics);
        Self {
            census,
            families,
            ranges,
            int32_rows,
        }
    }
    /// Counts the families in the census. Why not when the analysis is built: the range solve is
    /// built again for each program the backend rewrites, and only the last one is the output's.
    pub fn record_census(&self, diagnostics: &Diagnostics) {
        for cell in &self.census {
            diagnostics
                .census
                .record("array_families", "array_family", cell, 1);
        }
    }
    /// The range of a family of Numbers; a family of bigints has none, so no Int32 consumer sees it.
    fn range(&self, family: Option<&usize>) -> Option<Range> {
        let family = *family?;
        self.ranges[family].filter(|_| !self.families.bigints[family])
    }
    /// The range of a family of bigints, which an Int64 backing holds.
    fn big_range(&self, family: Option<&usize>) -> Option<Range> {
        let family = *family?;
        self.ranges[family].filter(|_| self.families.bigints[family])
    }
    /// The range of the elements of the bigint array family that holds the binding.
    pub fn int64_binding(&self, id: BindingId) -> Option<Range> {
        self.big_range(self.families.bindings.get(&id))
    }
    /// The range of the elements of the bigint array family that holds the field.
    pub fn int64_field(&self, id: FieldId) -> Option<Range> {
        self.big_range(self.families.fields.get(&id))
    }
    /// The range of the elements of the bigint array family that holds what the function returns.
    pub fn int64_function_return(&self, id: FunctionId) -> Option<Range> {
        self.big_range(self.families.returns.get(&id))
    }
    /// The range of the elements of the bigint array family the allocation creates an array of.
    pub fn int64_allocation(&self, id: ExprId) -> Option<Range> {
        self.big_range(self.families.allocations.get(&id))
    }
    /// The range of the elements of the bigint array family the expression evaluates to an array of.
    pub fn int64_operand(&self, id: ExprId) -> Option<Range> {
        self.big_range(self.families.operands.get(&id))
    }
    /// The range of the elements of the family that holds the binding.
    pub fn binding(&self, id: BindingId) -> Option<Range> {
        self.range(self.families.bindings.get(&id))
    }
    /// The range of the elements of the family that holds the field.
    pub fn field(&self, id: FieldId) -> Option<Range> {
        self.range(self.families.fields.get(&id))
    }
    /// The range of the elements of the family that holds what the function returns.
    pub fn function_return(&self, id: FunctionId) -> Option<Range> {
        self.range(self.families.returns.get(&id))
    }
    /// The range of the elements of the family the allocation expression creates an array of.
    pub fn allocation(&self, id: ExprId) -> Option<Range> {
        self.range(self.families.allocations.get(&id))
    }
    /// The range of the elements of the family the expression evaluates to an array of, where it
    /// is the array operand of an index read, an index store, `push`, `fill` or a `for...of`.
    pub fn operand(&self, id: ExprId) -> Option<Range> {
        self.range(self.families.operands.get(&id))
    }
    /// The array operands whose Number families qualified for the Int32 backing.
    pub fn int32_array_operands(&self) -> HashSet<ExprId> {
        self.families.int32_operands(&self.ranges)
    }
    /// The array operands of the families of bigints that qualify, whose elements an Int64
    /// backing holds.
    pub fn int64_operands(&self) -> HashSet<ExprId> {
        self.families
            .operands
            .iter()
            .filter(|(_, family)| self.big_range(Some(family)).is_some())
            .map(|(expr, _)| *expr)
            .collect()
    }
    /// The number of elements the arrays read through each array operand have at least at any
    /// time, for the families that qualified: every position below it holds an element, as the
    /// literals that allocate the family give it and nothing shortens or reorders it.
    pub fn prefix_operands(&self) -> HashMap<ExprId, u32> {
        self.families
            .operands
            .iter()
            .filter(|(_, family)| {
                self.families.prefix[**family] > 0
                    && self.families.typed[**family].is_none()
                    && !self.families.bigints[**family]
                    && self.ranges[**family].is_some()
            })
            .map(|(expr, family)| (*expr, self.families.prefix[*family]))
            .collect()
    }
}

/// Counts the families by the carrier their elements get. A family that is not held as Int32 is
/// counted `UInt32Candidate` when every store has a range inside `0..=u32::MAX`; that is an upper
/// bound for a UInt32 element carrier, because a family that an escape or a hole refused is not
/// told apart from one that a range refused.
fn census(
    families: &Families,
    ranges: &[Option<Range>],
    solved: &integer_ranges::Analysis,
    diagnostics: &Diagnostics,
) -> Vec<&'static str> {
    if !diagnostics.census.enabled() {
        return Vec::new();
    }
    let mut cells = Vec::new();
    for (family, range) in ranges.iter().enumerate() {
        if families.typed[family].is_some() {
            continue;
        }
        let cell = match (families.bigints[family], range.is_some()) {
            (true, true) => "Int64",
            (false, true) => "Int32",
            (true, false) => "Double",
            (false, false) => {
                let stores = &families.stores[family];
                let unsigned = !stores.is_empty()
                    && stores.iter().all(|store| {
                        solved
                            .get(*store)
                            .is_some_and(|range| range.min >= 0 && range.max <= i64::from(u32::MAX))
                    });
                if unsigned {
                    "UInt32Candidate"
                } else {
                    "Double"
                }
            }
        };
        cells.push(cell);
    }
    cells
}

impl Families {
    pub(crate) fn set_caps(&mut self, caps: HashMap<BindingId, u32>) {
        self.caps = caps;
    }
    /// The array operands of the Number families that settled inside Int32, the ones the backend
    /// can hold in an Int32 backing.
    pub(crate) fn int32_operands(&self, ranges: &[Option<Range>]) -> HashSet<ExprId> {
        self.operands
            .iter()
            .filter_map(|(expr, family)| {
                (ranges.get(*family).copied().flatten().is_some()
                    && self.typed[*family].is_none()
                    && !self.bigints[*family])
                    .then_some(*expr)
            })
            .collect()
    }
}

pub(crate) use collect::{Families, collect};
