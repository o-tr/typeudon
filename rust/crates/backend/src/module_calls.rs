//! What each function needs from the behaviour and from module bindings, itself and through its
//! callees. Whether a binding is read before it is made is `Evaluation`'s, in the frontend.
use super::*;
use std::sync::Arc;
use typeudon_analysis::effects;

pub(super) struct Analysis {
    effects: effects::Analysis,
    /// The module bindings of each function, sorted.
    modules: HashMap<FunctionId, Arc<[BindingId]>>,
}

pub(super) fn analyze(
    program: &Program,
    index: &crate::hir::flow::Index<'_>,
    budget: &typeudon_hir::budget::CompilationBudget,
) -> Analysis {
    let effects = effects::Analysis::new_with_budget(program, index, budget);
    // Functions of one cycle share a footprint, so its list is sorted and stored once.
    let mut sorted: HashMap<*const effects::Effects, Arc<[BindingId]>> = HashMap::default();
    let modules = program
        .functions
        .keys()
        .map(|&id| {
            let found = effects.get(id).expect("every function has effects");
            let list = sorted.entry(std::ptr::from_ref(found)).or_insert_with(|| {
                let mut list: Vec<_> = found.reads.modules.union(&found.modules).copied().collect();
                list.sort_unstable();
                list.into()
            });
            (id, Arc::clone(list))
        })
        .collect();
    Analysis { effects, modules }
}

impl Analysis {
    pub(super) fn module_contracts(
        &self,
        function: FunctionId,
        initialized: &HashMap<BindingId, Option<StoragePlace>>,
    ) -> Vec<(BindingId, Option<ValueContract>)> {
        self.modules[&function]
            .iter()
            .map(|id| {
                (
                    *id,
                    initialized
                        .get(id)
                        .copied()
                        .flatten()
                        .map(|place| place.value.into()),
                )
            })
            .collect()
    }

    /// `Effects::keeps_to_its_frame` of `function` and its callees.
    pub(super) fn keeps_to_its_frame(&self, function: FunctionId) -> bool {
        self.effects
            .get(function)
            .is_some_and(effects::Effects::keeps_to_its_frame)
    }

    /// The refusal of a module initializer that reaches behaviour instance state. It reads the
    /// program alone, so the admission pass decides it before any body is emitted.
    pub(super) fn check_behavior_access(&self, expression: &Expr) -> Result<()> {
        if self.effects.evaluation(expression).needs_instance {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::ModuleInitializersCannotAccessBehaviorInstanceState,
                format_args!("module initializers cannot access behavior instance state"),
            ));
        };
        Ok(())
    }
}
