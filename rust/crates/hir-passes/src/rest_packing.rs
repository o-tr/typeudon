//! Whether a call written against one method can be handed to another that takes its place.
//!
//! The lowering packs the rest arguments of a call into one array by the declaration the call is
//! written against. A pass that then sends the call to an override asks here first: an override
//! whose rest parameter begins elsewhere would take that array for a parameter of its own, or a
//! plain argument for its array.
use anyhow::Result;
use typeudon_hir::{FunctionId, HashMap, HashSet, MemberName, Program, Unsupported};

/// Where the rest parameter of each function begins, `None` for one without.
pub(super) struct RestPacking(HashMap<FunctionId, Option<usize>>);

impl RestPacking {
    pub(super) fn of(program: &Program, rest_parameters: &HashSet<FunctionId>) -> Self {
        Self(
            program
                .functions
                .iter()
                .map(|(id, function)| {
                    // The rest parameter is the last one.
                    let begins = rest_parameters
                        .contains(id)
                        .then(|| function.parameters.len().saturating_sub(1));
                    (*id, begins)
                })
                .collect(),
        )
    }

    /// Refuses to send a call written against `declared` to `resolved` where the two take the
    /// rest arguments at different positions. A function not known here is refused too.
    pub(super) fn check(
        &self,
        name: &MemberName,
        declared: FunctionId,
        resolved: FunctionId,
    ) -> Result<()> {
        let (source, actual) = (self.0.get(&declared), self.0.get(&resolved));
        if declared == resolved || source.is_some() && source == actual {
            return Ok(());
        }
        Err(Unsupported::reject(format!(
            "`{}` is overridden by a method whose rest parameter begins at another position, or that only one of the two has: declare the same parameters before the rest parameter in both",
            name.property().unwrap_or("a member")
        )))
    }
}
