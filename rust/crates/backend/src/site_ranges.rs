//! The argument ranges of the inlined call being expanded; the narrowing itself is
//! `integer_ranges::Analysis::instantiate`.
use super::*;
use integer_range::Range;

impl Emitter<'_> {
    /// The ranges of the arguments of the call being emitted, for `invoke_with_receiver` to take.
    /// Only parameters that the callee never writes are recorded.
    pub(super) fn site_parameter_ranges(
        &self,
        function: FunctionId,
        arguments: &[Expr],
    ) -> HashMap<BindingId, Range> {
        let mut ranges = HashMap::default();
        for (parameter, argument) in self.methods[&function].parameters.iter().zip(arguments) {
            if self.facts.assigned_locals.contains(&parameter.binding) {
                continue;
            }
            if let Some(range) = self.refined_range(argument) {
                ranges.insert(parameter.binding, range);
            }
        }
        ranges
    }

    /// The published range of `expression`, narrowed by the parameter ranges of the inlined call
    /// being expanded.
    pub(super) fn refined_range(&self, expression: &Expr) -> Option<Range> {
        match self.call.site_ranges.last() {
            Some((function, parameters)) if self.call.calls.last() == Some(function) => self
                .facts
                .integer_ranges
                .instantiate(expression, parameters),
            _ => self.facts.integer_ranges.get(expression.id),
        }
    }

    /// The published integer range of `expression`, of any kind, narrowed by the parameter ranges
    /// of the inlined call being expanded.
    pub(super) fn refined_raw_range(&self, expression: &Expr) -> Option<Range> {
        match self.call.site_ranges.last() {
            Some((function, parameters)) if self.call.calls.last() == Some(function) => self
                .facts
                .integer_ranges
                .instantiate_raw(expression, parameters),
            _ => self.facts.integer_ranges.raw(expression.id),
        }
    }
}
