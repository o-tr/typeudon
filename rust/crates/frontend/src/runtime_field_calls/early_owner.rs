//! Consumption of an erased-owner construction receipt at the actual bootstrap root.
use super::*;
use typeudon_analysis::construction_timing;
use typeudon_frontend_registration::check::EarlyOwnerField;

const EARLY: &str =
    "a helper's call of the behaviour that built it could run before that behaviour's first event";

pub(super) fn refusal(error: impl std::fmt::Display) -> anyhow::Error {
    typeudon_hir::Unsupported::reject(format!("{EARLY}: {error}"))
}

fn checked_constructor(program: &h::Program, shape: h::ShapeId, actual: h::FunctionId) -> bool {
    program.objects.constructors.get(&shape) == Some(&actual)
        && program
            .functions
            .get(&actual)
            .is_some_and(|body| body.kind == h::CallableKind::Constructor)
}

pub(super) struct Proof {
    remaining: HashMap<h::FieldId, EarlyOwnerField>,
    factory_fields: HashSet<h::FieldId>,
    analysis: Option<effects::Analysis>,
    // Look up the actual expression through the shared exception-flow authority, not its spelling.
    raises: Option<exception_flow::Analysis>,
}

impl Proof {
    pub(super) fn new(
        program: &h::Program,
        roots: &HashMap<h::FieldId, EarlyOwnerField>,
    ) -> Result<Self> {
        let mut seen = HashSet::default();
        for object in program
            .objects
            .persistent
            .iter()
            .filter(|_| !roots.is_empty())
        {
            if roots.contains_key(&object.identity) && !seen.insert(object.identity) {
                return Err(refusal("a unique persistent construction is required"));
            }
        }
        Ok(Self {
            remaining: roots.clone(),
            factory_fields: checked_factory_fields(program, roots),
            analysis: (!roots.is_empty()).then(|| effects::Analysis::of(program)),
            raises: (!roots.is_empty()).then(|| exception_flow::analyze_unproven(program)),
        })
    }

    pub(super) fn requires(&self, object: &h::PersistentObject) -> bool {
        self.remaining.contains_key(&object.identity)
    }

    /// Readiness follows the actual completed persistent construction,
    /// not the declared shape or an importer-filled reference.
    pub(super) fn ready_predecessor(
        &self,
        program: &h::Program,
        object: &h::PersistentObject,
        established_reads: impl FnOnce() -> bool,
    ) -> bool {
        let (Some(initializer), Some(analysis), Some(raises)) =
            (&object.initializer, &self.analysis, &self.raises)
        else {
            return false;
        };
        if !object.child_slots.is_empty() || raises.expression(initializer) {
            return false;
        }
        if let Some(value) = object.direct_ready_construction(&program.objects) {
            // The generic write census sees the new backing allocation as
            // unknown; this exact constructorless Ready allocation runs
            // no user code or argument evaluation.
            return construction_timing::starting_value_runs_nothing(program, value);
        }
        if initializer.direct_construction().is_none() {
            return false;
        }
        let Action::Enter(actual, h::flow::CallKind::New) =
            action_with(initializer, &program.objects.constructors)
        else {
            return false;
        };
        if !checked_constructor(program, object.shape, actual) {
            return false;
        }
        let effect = analysis.evaluation(initializer);
        construction_timing::sensitive_expression(program, initializer).is_none()
            && !effect.writes_storage()
            && !effect.emits
            && !effect.suspends
            && !effect.reads.unknown
            && (construction_timing::starting_value_runs_nothing(program, initializer)
                || established_reads())
    }

    pub(super) fn prove(
        &mut self,
        program: &h::Program,
        object: &h::PersistentObject,
        initializer: &h::Expr,
        established: &HashSet<h::FieldId>,
        prior_early_write: bool,
    ) -> Result<()> {
        let Some(root) = self.remaining.remove(&object.identity) else {
            return Err(refusal("a unique persistent construction is required"));
        };
        let shape = root.helper;
        let function = program.objects.constructors.get(&shape).copied();
        let actual = match root.factory {
            None => match action_with(initializer, &program.objects.constructors) {
                Action::Enter(function, h::flow::CallKind::New) => Some(function),
                _ => None,
            },
            Some(_) if self.factory_fields.contains(&object.identity) => function,
            Some(_) => None,
        };
        let Some(actual) = actual else {
            return Err(refusal(
                "the actual field initializer must enter a checked object construction",
            ));
        };
        if object.shape != shape || !checked_constructor(program, shape, actual) {
            return Err(refusal(
                "the actual construction must preserve the checked field and helper identity",
            ));
        }
        // A provisionally admitted store cannot change the historical first
        // refusal if the remainder of the construction proof fails.
        let rejected = |reason| {
            refusal(if established.is_empty() && !prior_early_write {
                reason
            } else {
                WRITE
            })
        };
        if let Some(reason) = construction_timing::sensitive_expression(program, initializer) {
            return Err(rejected(&reason));
        }
        // A checked root may update only its actual earlier scalar behaviour
        // storage in addition to fresh storage. No other existing storage,
        // publication, or unknown/host effect travels with that receipt.
        let effect = self.analysis.as_ref().unwrap().evaluation(initializer);
        if effect.writes_storage_except_behaviour(established)
            || effect.emits
            || effect.suspends
            || effect.reads.unknown
        {
            return Err(rejected(
                "construction may observe or change storage beyond the newly built object",
            ));
        }
        if self.raises.as_ref().unwrap().expression(initializer) {
            return Err(rejected(
                "construction may end abruptly before the object is published",
            ));
        }
        Ok(())
    }

    pub(super) fn finish(self) -> Result<()> {
        if !self.remaining.is_empty() {
            return Err(refusal(
                "the checked early construction has no persistent bootstrap root",
            ));
        }
        Ok(())
    }
}

/// The checked source entrance is only a demand. Reuse the actual flow index and
/// normal return census to authenticate the same persistent invocation, all
/// other lowered entrances, and a fresh result from the checked constructor.
/// Existing bootstrap timing and effects then examine the entire call.
fn checked_factory_fields(
    program: &h::Program,
    roots: &HashMap<h::FieldId, EarlyOwnerField>,
) -> HashSet<h::FieldId> {
    let mut selected: HashMap<h::ShapeId, Vec<(&h::PersistentObject, h::FunctionId)>> =
        HashMap::default();
    for object in &program.objects.persistent {
        if let Some(&root) = roots.get(&object.identity)
            && let Some(factory) = root.factory
        {
            selected
                .entry(root.helper)
                .or_default()
                .push((object, factory));
        }
    }
    if selected.is_empty() {
        return HashSet::default();
    }
    let index = h::flow::Index::build(program);
    let returns = h::completion_flow::direct_return_sources_matching(program, |function| {
        function.kind == h::CallableKind::InstanceMethod
            && matches!(function.return_kind, h::ReturnKind::Value(ty)
                if matches!(ty.payload, Some(h::PayloadKind::Object(shape)) if selected.contains_key(&shape)))
    });
    let definitions = h::definitions::Definitions::of(program);
    let mut calls: HashMap<h::FunctionId, Vec<(h::ExprId, h::flow::CallKind)>> = HashMap::default();
    for site in index.project_calls() {
        calls
            .entry(site.callee)
            .or_default()
            .push((site.expr, site.kind));
    }
    let sources = FactorySources {
        index,
        returns,
        definitions,
        calls,
    };
    let mut valid = HashSet::default();
    for (shape, fields) in selected {
        if sources.proves(program, shape, &fields) {
            valid.extend(fields.into_iter().map(|(object, _)| object.identity));
        }
    }
    valid
}

/// A returned call contributes an entrance only at its actual checked occurrence.
/// The shared Index already authenticates the receiverless current instance call.
struct FactorySources<'p> {
    index: h::flow::Index<'p>,
    returns: HashMap<h::FunctionId, h::completion_flow::ReturnSources<'p>>,
    definitions: h::definitions::Definitions<'p>,
    calls: HashMap<h::FunctionId, Vec<(h::ExprId, h::flow::CallKind)>>,
}

impl FactorySources<'_> {
    fn checked_own_call(&self, expr: &h::Expr) -> Option<h::FunctionId> {
        let actual = self.index.checked_direct_project_call(expr.id)?;
        if !std::ptr::eq(actual, expr) {
            return None;
        }
        let call = h::actions::project_invocation(actual)?;
        (call.kind == h::CallableKind::InstanceMethod && call.receiver.is_none())
            .then_some(call.function)
    }

    /// A group of actual persistent fields may share a selected result suffix.
    /// Walk only returned call edges, settling each body once and rejecting
    /// a cycle even when another return directly constructs the object.
    fn proves(
        &self,
        program: &h::Program,
        shape: h::ShapeId,
        fields: &[(&h::PersistentObject, h::FunctionId)],
    ) -> bool {
        let Some(&constructor) = program.objects.constructors.get(&shape) else {
            return false;
        };
        let mut entrances: HashMap<h::FunctionId, HashSet<h::ExprId>> = HashMap::default();
        for &(object, factory) in fields {
            let Some(initializer) = object.initializer.as_ref() else {
                return false;
            };
            if object.shape != shape
                || self.checked_own_call(initializer) != Some(factory)
                || !entrances.entry(factory).or_default().insert(initializer.id)
            {
                return false;
            }
        }

        // The stack is a bounded walk over actual synchronous result sources,
        // not a recursive call-graph reconstruction. A finish marks a body
        // only after every selected result suffix established its constructor.
        let mut pending: Vec<_> = entrances.keys().map(|&factory| (factory, false)).collect();
        let mut visiting = HashSet::default();
        let mut settled = HashSet::default();
        while let Some((factory, finish)) = pending.pop() {
            if finish {
                visiting.remove(&factory);
                settled.insert(factory);
                continue;
            }
            if settled.contains(&factory) {
                continue;
            }
            if !visiting.insert(factory) || program.is_entry(factory) {
                return false;
            }
            let Some(sources) = self.returns.get(&factory) else {
                return false;
            };
            if sources.undefined || sources.values.is_empty() {
                return false;
            }
            let Some(unit) = self.index.function_unit(factory) else {
                return false;
            };
            let mut children = HashSet::default();
            if !sources.values.iter().all(|value| {
                h::literals::all_conditional_values(self.definitions.resolve(value), &mut |value| {
                    let value = self.definitions.resolve(value);
                    if self.index.expr_unit(value.id) != Some(unit) {
                        return false;
                    }
                    if matches!(action_with(value, &program.objects.constructors),
                        Action::Enter(entered, h::flow::CallKind::New) if entered == constructor)
                    {
                        return true;
                    }
                    let Some(callee) = self.checked_own_call(value) else {
                        return false;
                    };
                    entrances.entry(callee).or_default().insert(value.id);
                    children.insert(callee);
                    true
                })
            }) {
                return false;
            }
            pending.push((factory, true));
            pending.extend(children.into_iter().map(|callee| (callee, false)));
        }

        // A direct call elsewhere in a body, an extra event entry, another
        // receiver or an unrelated retained call cannot borrow this receipt.
        entrances.iter().all(|(factory, expected)| {
            self.calls.get(factory).is_some_and(|actual| {
                actual.len() == expected.len()
                    && actual
                        .iter()
                        .all(|(id, kind)| *kind == h::flow::CallKind::Call && expected.contains(id))
            })
        })
    }
}
