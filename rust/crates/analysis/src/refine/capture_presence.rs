//! A selected capture's nullable physical slot may contain a present scalar at
//! every actual call. This is an entry value fact, not a source annotation,
//! a replacement for snapshot timing, or a reason to change its storage.
use super::*;
use std::sync::Arc;
use typeudon_hir::{
    actions::direct_binding_read,
    call_graph::{self, CaptureEntries},
    definitions::Definitions,
};

#[derive(Default)]
pub(super) struct Candidates<'p> {
    observations: ObserveEntries<'p>,
    calls: HashMap<BindingId, EntryCalls>,
    /// Selected snapshots and their actual immutable transport dependencies.
    /// Both require their own complete anchored entry proof; the source
    /// annotation and physical nullable carrier remain unchanged.
    consumers: HashSet<BindingId>,
    /// Ordinary source inputs used only by the entry observation walk.
    /// All parameters of the same closed body share the actual call IDs.
    ordinary_inputs: HashMap<BindingId, Arc<[ExprId]>>,
    recursive_components: HashMap<usize, Vec<BindingId>>,
    caller_first: Vec<FunctionId>,
}

enum EntryCalls {
    Acyclic(Vec<ExprId>),
    Recursive {
        component: usize,
        external: Vec<ExprId>,
        dependencies: Vec<BindingId>,
    },
}

fn nullable_scalar(ty: ValueType) -> bool {
    ty.null && !ty.undefined && ty.ordinary_capture_payload()
}

impl<'p> Candidates<'p> {
    pub(super) fn of(index: &flow::Index<'p>) -> Self {
        let program = index.program();
        let mut result = Self::default();
        if !program.checked_direct_calls.has_free()
            || !program
                .capture_parameters
                .values()
                .any(|entry| matches!(entry, CaptureEntry::Snapshot(_)))
        {
            return result;
        }
        let nominated: Vec<_> = program
            .functions
            .values()
            .flat_map(|function| &function.parameters)
            .filter(|parameter| {
                matches!(
                    program.capture_parameters.get(&parameter.binding),
                    Some(CaptureEntry::Snapshot(_))
                ) && matches!(parameter.initialization, ParameterInit::Required)
                    && nullable_scalar(parameter.ty)
            })
            .map(|parameter| parameter.binding)
            .collect();
        if nominated.is_empty() {
            return result;
        }
        let entries = CaptureEntries::from_index(index);
        let graph = index.project_call_graph();
        let definitions = Definitions::of(program);
        let parameters: HashMap<_, _> = program
            .functions
            .values()
            .flat_map(|function| &function.parameters)
            .map(|parameter| (parameter.binding, parameter))
            .collect();
        result.consumers.extend(nominated.iter().copied());
        let mut pending = nominated;
        let mut visited = HashSet::default();
        // Discover an ordinary full-domain capture only through the actual
        // internal argument of a nominated snapshot. Its own complete closed
        // entry proof is required, never inferred from the capture marker.
        while let Some(binding) = pending.pop() {
            if !visited.insert(binding) || definitions.assigned(binding).is_some() {
                continue;
            }
            let Some(parameter) = parameters.get(&binding) else {
                continue;
            };
            if !matches!(parameter.initialization, ParameterInit::Required)
                || !nullable_scalar(parameter.ty)
            {
                continue;
            }
            let Some((owner, arguments)) = entries.call_arguments(binding) else {
                continue;
            };
            let recursive = graph.recursive(owner);
            let component = graph.component(owner);
            let sites = arguments
                .map(|(call, argument)| {
                    let source = direct_binding_read(argument?)?;
                    if definitions.assigned(source).is_some() {
                        return None;
                    }
                    let ty = parameters
                        .get(&source)
                        .map(|parameter| parameter.ty)
                        .or_else(|| definitions.declaration(source).map(|d| d.binding.declared))?;
                    // A present value in another carrier is not the selected
                    // payload. No conversion or tag removal is inferred here.
                    if ty.payload != parameter.ty.payload || ty.undefined {
                        return None;
                    }
                    let unit = index.expr_unit(call.id)?;
                    let flow::UnitKind::Function(caller) = index.unit(unit).kind else {
                        return None;
                    };
                    Some((call, caller, source))
                })
                .collect::<Option<Vec<_>>>();
            let Some(sites) = sites.filter(|sites| !sites.is_empty()) else {
                continue;
            };
            let mut external = Vec::new();
            let mut dependencies = Vec::new();
            let mut supported = true;
            for &(call, caller, source) in &sites {
                if recursive && graph.component(caller) == component {
                    // An internal edge may inductively carry only another
                    // actual immutable capture parameter of this caller.
                    // Its own complete entry proof is required below.
                    if entries
                        .call_arguments(source)
                        .is_none_or(|(source_owner, _)| source_owner != caller)
                        || !matches!(
                            program.capture_parameters.get(&source),
                            Some(CaptureEntry::Snapshot(_) | CaptureEntry::Unfollowed)
                        )
                        || parameters.get(&source).is_none_or(|parameter| {
                            !matches!(parameter.initialization, ParameterInit::Required)
                                || !nullable_scalar(parameter.ty)
                        })
                    {
                        supported = false;
                        break;
                    }
                    dependencies.push(source);
                } else {
                    external.push(call.id);
                }
            }
            if !supported {
                continue;
            }
            pending.extend(
                dependencies
                    .iter()
                    .copied()
                    .filter(|source| !visited.contains(source)),
            );
            result.observations.scalar_parameters.insert(binding);
            for &(call, caller, _) in &sites {
                result.observe_call(caller, call);
            }
            let calls = if recursive {
                result
                    .recursive_components
                    .entry(component)
                    .or_default()
                    .push(binding);
                EntryCalls::Recursive {
                    component,
                    external,
                    dependencies,
                }
            } else {
                EntryCalls::Acyclic(external)
            };
            result.calls.insert(binding, calls);
            result.consumers.insert(binding);
        }
        result.observe_ordinary_inputs(index, &graph, &entries, &definitions);
        // The same indexed call graph supplies caller-before-callee component
        // order. Every external entrance is observed before any owner in a
        // recursive component consumes its induction receipt.
        result.caller_first = index
            .callee_first()
            .filter(|id| result.observations.callers.contains(id))
            .collect();
        result.caller_first.reverse();
        if result.caller_first.len() != result.observations.callers.len() {
            return Self::default();
        }
        result
    }

    fn observe_call(&mut self, caller: FunctionId, call: &'p Expr) {
        self.observations.callers.insert(caller);
        self.observations.nodes.insert(call.id, call);
    }

    /// A selected capture may be established in a body whose ordinary source
    /// arguments are dynamic. Walk its actual closed ancestor entrances once
    /// and seed only present required ordinary parameters proven at every
    /// fixed call. A declared type by itself is not an observation, and an
    /// ordinary recursive cycle cannot authenticate its own initial values.
    fn observe_ordinary_inputs(
        &mut self,
        index: &flow::Index<'p>,
        graph: &call_graph::Analysis,
        entries: &CaptureEntries<'p>,
        definitions: &Definitions<'p>,
    ) {
        let program = index.program();
        let mut pending: Vec<_> = self.observations.callers.iter().copied().collect();
        let mut visited = HashSet::default();
        while let Some(owner) = pending.pop() {
            if !visited.insert(owner) || graph.recursive(owner) {
                continue;
            }
            let Some(function) = program.functions.get(&owner) else {
                continue;
            };
            let inputs: Vec<_> = function
                .parameters
                .iter()
                .filter(|parameter| {
                    program.source_parameters.contains(&parameter.binding)
                        && !program.capture_parameters.contains_key(&parameter.binding)
                        && matches!(parameter.initialization, ParameterInit::Required)
                        && !parameter.ty.nullable()
                        && parameter.ty.ordinary_capture_payload()
                        && definitions.assigned(parameter.binding).is_none()
                })
                .collect();
            if inputs.is_empty() {
                continue;
            }
            let Some(calls) = entries.fixed_body_calls(owner) else {
                continue;
            };
            let sites = calls
                .iter()
                .map(|&(call, _)| {
                    let unit = index.expr_unit(call.id)?;
                    let flow::UnitKind::Function(caller) = index.unit(unit).kind else {
                        return None;
                    };
                    Some((call, caller))
                })
                .collect::<Option<Vec<_>>>();
            let Some(sites) = sites.filter(|sites| !sites.is_empty()) else {
                continue;
            };
            let ids: Arc<[ExprId]> = sites
                .iter()
                .map(|(call, _)| call.id)
                .collect::<Vec<_>>()
                .into();
            for parameter in inputs {
                self.ordinary_inputs
                    .insert(parameter.binding, Arc::clone(&ids));
                self.observations
                    .scalar_parameters
                    .insert(parameter.binding);
            }
            for (call, caller) in sites {
                self.observe_call(caller, call);
                pending.push(caller);
            }
        }
    }

    /// Complete actual external callers precede each nominated component.
    /// The shared walk therefore establishes an entry once from observations
    /// already available, without another whole-program pass.
    pub(super) fn caller_first(&self) -> &[FunctionId] {
        &self.caller_first
    }

    pub(super) fn present_at(&self, binding: BindingId, observed: &mut Analysis) -> bool {
        if let Some(calls) = self.ordinary_inputs.get(&binding) {
            return observed_present(binding, calls, observed);
        }
        if !self.consumers.contains(&binding) {
            return false;
        }
        match self.calls.get(&binding) {
            Some(EntryCalls::Acyclic(calls)) => observed_present(binding, calls, observed),
            Some(EntryCalls::Recursive { component, .. }) => {
                if !observed.recursive_capture_entries.contains_key(component) {
                    let present = self.prove_recursive(*component, observed);
                    observed
                        .recursive_capture_entries
                        .insert(*component, present);
                }
                observed.recursive_capture_entries[component].contains(&binding)
            }
            None => false,
        }
    }

    /// All external entrances must be actually observed as present. An
    /// internal forwarded argument is justified only by another admitted
    /// immutable capture in this same component. Remove invalid dependencies
    /// transitively, then require a real external anchor for every remaining
    /// member; a cycle cannot prove its own initial value.
    fn prove_recursive(&self, component: usize, observed: &Analysis) -> HashSet<BindingId> {
        let Some(group) = self.recursive_components.get(&component) else {
            return HashSet::default();
        };
        let mut admitted: HashSet<_> = group.iter().copied().collect();
        let mut dependents: HashMap<BindingId, Vec<BindingId>> = HashMap::default();
        let mut invalid = Vec::new();
        let mut anchors = Vec::new();
        for &binding in group {
            let Some(EntryCalls::Recursive {
                component: owner,
                external,
                dependencies,
            }) = self.calls.get(&binding)
            else {
                invalid.push(binding);
                continue;
            };
            if *owner != component
                || !observed_present(binding, external, observed)
                || dependencies.iter().any(|source| !admitted.contains(source))
            {
                invalid.push(binding);
            } else if !external.is_empty() {
                anchors.push(binding);
            }
            for &source in dependencies {
                dependents.entry(source).or_default().push(binding);
            }
        }
        discard_invalid(&mut admitted, &dependents, invalid);
        let mut reached = HashSet::default();
        while let Some(binding) = anchors.pop() {
            if admitted.contains(&binding) && reached.insert(binding) {
                anchors.extend(dependents.get(&binding).into_iter().flatten().copied());
            }
        }
        // Even an anchored receiver cannot depend on an unanchored cycle.
        // Both removal walks are bounded by the actual parameter edges.
        let unanchored = admitted.difference(&reached).copied().collect();
        discard_invalid(&mut admitted, &dependents, unanchored);
        admitted
    }

    pub(super) fn establish(
        &self,
        observe: impl FnOnce(&ObserveEntries<'p>, &Self) -> Analysis,
    ) -> HashSet<BindingId> {
        if self.calls.is_empty() {
            return HashSet::default();
        }
        let mut observed = observe(&self.observations, self);
        self.consumers
            .iter()
            .copied()
            .filter(|&binding| self.present_at(binding, &mut observed))
            .collect()
    }
}

fn observed_present(binding: BindingId, calls: &[ExprId], observed: &Analysis) -> bool {
    calls.iter().all(|call| {
        observed
            .entry_present
            .get(call)
            .is_some_and(|parameters| parameters.contains(&binding))
    })
}

fn discard_invalid(
    admitted: &mut HashSet<BindingId>,
    dependents: &HashMap<BindingId, Vec<BindingId>>,
    mut pending: Vec<BindingId>,
) {
    while let Some(binding) = pending.pop() {
        if admitted.remove(&binding) {
            pending.extend(dependents.get(&binding).into_iter().flatten().copied());
        }
    }
}
