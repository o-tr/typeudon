//! Reusable admission and frame contracts for state-independent scalar bodies.
use super::*;

/// What validating one function in isolation learned. The contracts and invoked bodies of the
/// summarized callees it met are referenced, not copied: a copy would carry every transitive
/// callee, so a chain of N functions would hold O(N^2) entries. A consumer merges each reachable
/// summary once, however many paths reach it.
pub(super) struct Summary {
    arguments: Vec<ValueContract>,
    result: Option<ValueContract>,
    contracts: HashMap<FunctionId, FrameContract>,
    invoked: HashSet<FunctionId>,
    callees: Vec<Arc<Summary>>,
}

fn scalar(ty: ValueType) -> bool {
    !ty.nullable() && matches!(ty.payload, Some(PayloadKind::Scalar(_)))
}

/// The functions whose validation is the same from every caller: they take and give scalars, have
/// no receiver, and keep to their own frame.
fn candidates(program: &Program, facts: &ProgramFacts<'_>) -> HashSet<FunctionId> {
    program
        .functions
        .iter()
        .filter(|&(&id, function)| {
            let result = match function.return_kind {
                ReturnKind::Void => true,
                ReturnKind::Value(ty) => scalar(ty),
            };
            !facts.call_graph.recursive(id)
                && !matches!(function.kind, CallableKind::ObjectMethod | CallableKind::Constructor)
                && function.object_shape.is_none()
                && function.object_fields.is_none()
                && result
                // Present required parameters have one generic input signature.
                // Optional/default domains retain contextual analysis for now.
                && function
                    .parameters
                    .iter()
                    .all(|p| scalar(p.ty) && matches!(p.initialization, ParameterInit::Required))
                && facts.module_calls.keeps_to_its_frame(id)
        })
        .map(|(&id, _)| id)
        .collect()
}

pub(super) fn build<'p>(
    program: &'p Program,
    facts: &'p ProgramFacts<'p>,
    optimize: bool,
    extern_supported: Option<fn(&str) -> bool>,
    diagnostics: &'p typeudon_hir::diagnostics::Diagnostics,
) {
    let candidates = candidates(program, facts);
    let mut ids: Vec<_> = candidates.iter().copied().collect();
    ids.sort_unstable();
    let mut seen = HashSet::default();
    let mut order = Vec::new();
    for root in ids {
        let mut pending = vec![(root, false)];
        while let Some((id, exit)) = pending.pop() {
            if exit {
                order.push(id);
                continue;
            }
            if !seen.insert(id) {
                continue;
            }
            pending.push((id, true));
            let mut children: Vec<_> = facts
                .call_graph
                .callees(id)
                .iter()
                .copied()
                .filter(|child| candidates.contains(child))
                .collect();
            children.sort_unstable();
            pending.extend(children.into_iter().rev().map(|child| (child, false)));
        }
    }
    // Field storage is the same for every function; allocating it for each one costs the fields
    // times the functions, so a clone of one sharing heap starts each validator.
    let mut template = Emitter::new(program, facts, optimize);
    template.extern_supported = extern_supported;
    template.diagnostics = diagnostics;
    template.mode.validating = true;
    template.mode.collecting_contracts = true;
    template.buffer.heap.share();
    for id in order {
        if !facts
            .call_graph
            .callees(id)
            .iter()
            .all(|child| facts.scalar_summaries.lock().unwrap().contains_key(child))
        {
            continue;
        }
        let mut validator = template.clone();
        let arguments: Vec<_> = program.functions[&id]
            .parameters
            .iter()
            .map(|parameter| validator.allocate(parameter.ty))
            .collect();
        let signature: Vec<_> = arguments.iter().copied().map(Into::into).collect();
        // This speculative pass cannot reject a context-dependent body. The
        // ordinary validator and strict root checks still run afterward.
        let Ok(result) = validator.invoke(id, arguments) else {
            continue;
        };
        if validator.unresolved() {
            continue;
        }
        let Some(contract) = validator.call.contracts.get(&id) else {
            continue;
        };
        if contract.arguments != signature {
            continue;
        }
        record_stored_entries(validator.call.contracts.len());
        let summary = Summary {
            arguments: signature,
            result: result.map(Into::into),
            contracts: std::mem::take(&mut validator.call.contracts),
            invoked: std::mem::take(&mut validator.call.invoked),
            callees: std::mem::take(&mut validator.call.summary_callees),
        };
        facts
            .scalar_summaries
            .lock()
            .unwrap()
            .insert(id, Arc::new(summary));
    }
}

impl Emitter<'_> {
    /// Merges the contracts and invoked bodies of a summary and of every summary it references,
    /// each once per expansion.
    fn merge_summary(&mut self, summary: &Arc<Summary>) -> Result<()> {
        // A validator only checks that a body can be emitted: it reads neither the contracts nor
        // the invoked set it would collect. Walking every reachable summary for each of them made
        // validating a chain of N functions visit O(N^2) summaries.
        if self.mode.validating {
            return Ok(());
        }
        let mut pending = vec![summary.clone()];
        while let Some(summary) = pending.pop() {
            if !self
                .call
                .merged_summaries
                .insert(Arc::as_ptr(&summary) as usize)
            {
                continue;
            }
            record_summary_visit();
            self.call.invoked.extend(&summary.invoked);
            for (&id, new) in &summary.contracts {
                if self.frame_is_fixed(id) {
                    continue;
                }
                if let Some(old) = self.call.contracts.get_mut(&id) {
                    for (a, b) in old.arguments.iter_mut().zip(&new.arguments) {
                        a.merge(*b)?;
                    }
                    match (&mut old.result, new.result) {
                        (Some(a), Some(b)) => a.merge(b)?,
                        (None, None) => {}
                        _ => bail!("inconsistent callable result contract"),
                    }
                    old.merge_storage(&new.storage);
                } else {
                    self.call.contracts.insert(id, new.clone());
                }
            }
            pending.extend(summary.callees.iter().cloned());
        }
        Ok(())
    }
    pub(super) fn scalar_summary(
        &mut self,
        identity: FunctionId,
        arguments: &[Value],
        receiver: bool,
    ) -> Result<Option<Option<Value>>> {
        if receiver || self.mode.unreachable || self.call.calls.contains(&identity) {
            return Ok(None);
        }
        let summary = self
            .facts
            .scalar_summaries
            .lock()
            .unwrap()
            .get(&identity)
            .cloned();
        let Some(summary) = summary else {
            return Ok(None);
        };
        if arguments.len() != summary.arguments.len()
            || arguments
                .iter()
                .copied()
                .map(ValueContract::from)
                .ne(summary.arguments.iter().copied())
        {
            return Ok(None);
        }
        if self.mode.collecting_contracts {
            // The summary being built keeps a reference; merging here would copy the whole chain.
            if self
                .call
                .merged_summaries
                .insert(Arc::as_ptr(&summary) as usize)
            {
                self.call.summary_callees.push(summary.clone());
            }
        } else {
            self.merge_summary(&summary)?;
        }
        Ok(Some(summary.result.map(|contract| {
            let mut value = self.allocate(contract.ty);
            value.array_bounds = contract.array_bounds;
            value.array_density = contract.array_density;
            value
        })))
    }
}

// Counts the contract entries the summaries store (feature `expansion-counter`), which a chain of
// calls must keep linear in the number of functions.
#[cfg(feature = "expansion-counter")]
thread_local! {
    static STORED_ENTRIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(feature = "expansion-counter")]
fn record_stored_entries(count: usize) {
    STORED_ENTRIES.with(|total| total.set(total.get() + count));
}
#[cfg(not(feature = "expansion-counter"))]
fn record_stored_entries(_: usize) {}
#[cfg(feature = "expansion-counter")]
pub fn reset_stored_entries() {
    STORED_ENTRIES.with(|total| total.set(0));
}
#[cfg(feature = "expansion-counter")]
pub fn stored_entries() -> usize {
    STORED_ENTRIES.with(std::cell::Cell::get)
}

// Counts the summaries `merge_summary` walks (feature `expansion-counter`), which a chain of calls
// must keep linear in the number of functions.
#[cfg(feature = "expansion-counter")]
thread_local! {
    static SUMMARY_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(feature = "expansion-counter")]
fn record_summary_visit() {
    SUMMARY_VISITS.with(|total| total.set(total.get() + 1));
}
#[cfg(not(feature = "expansion-counter"))]
fn record_summary_visit() {}
#[cfg(feature = "expansion-counter")]
pub fn reset_summary_visits() {
    SUMMARY_VISITS.with(|total| total.set(0));
}
#[cfg(feature = "expansion-counter")]
pub fn summary_visits() -> usize {
    SUMMARY_VISITS.with(std::cell::Cell::get)
}

// Counts call-analysis expansions so a test can bound them (feature `expansion-counter`).
#[cfg(feature = "expansion-counter")]
thread_local! {
    static EXPANSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(feature = "expansion-counter")]
pub(super) fn record_expansion() {
    EXPANSIONS.with(|count| count.set(count.get() + 1));
}
#[cfg(feature = "expansion-counter")]
pub fn reset_expansions() {
    EXPANSIONS.with(|count| count.set(0));
}
#[cfg(feature = "expansion-counter")]
pub fn expansions() -> usize {
    EXPANSIONS.with(std::cell::Cell::get)
}
