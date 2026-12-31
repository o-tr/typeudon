//! A checked collection's current cardinality, in the common interval state.
//! The origin is a real local allocation reached in this walk, not the
//! spelling or the type of a receiver. A materialized keys/values array
//! takes the current minimum, not a relation to a later size of the Map.
use super::*;
use crate::host_effects::host_effect;
use typeudon_hir::MapIteration;
use typeudon_hir::actions::{self, Action};
use typeudon_hir::definitions::Definitions;

#[derive(Clone, Copy)]
struct Origin {
    allocation: ExprId,
    unit: flow::UnitId,
    kind: MapType,
}

#[derive(Default)]
pub(super) struct Origins {
    aliases: HashMap<BindingId, Origin>,
    allocations: HashMap<ExprId, Origin>,
}

impl Origins {
    pub(super) fn new(
        program: &Program,
        definitions: &Definitions<'_>,
        index: &flow::Index<'_>,
    ) -> Self {
        if !index.repeated().is_empty() {
            return Self::default();
        }
        // Reuse the actual immutable declaration order and checked local
        // mention census. No second walk resolves names or collects stores.
        let aliases = definitions.derive(|declaration, found| {
            let Some(PayloadKind::Map(kind)) = declaration.binding.declared.payload else {
                return None;
            };
            if declaration.binding.declared != ValueType::map(kind) {
                return None;
            }
            let initializer = &declaration.initializer;
            let unit = index.expr_unit(initializer.id)?;
            let flow::UnitKind::Function(function) = index.unit(unit).kind else {
                return None;
            };
            if program.functions.get(&function)?.is_async {
                return None;
            }
            let mentions = index.mentions(declaration.binding.id);
            if mentions
                .reads
                .iter()
                .any(|read| read.unit != unit || matches!(read.role, flow::Role::Captured))
                || mentions.writes.len() != 1
                || !mentions.writes.iter().all(|write| {
                    write.unit == unit && matches!(write.kind, flow::WriteKind::Initialiser)
                })
            {
                return None;
            }
            let origin = Self::source(initializer, found, kind, |expr, kind| {
                Some(Origin {
                    allocation: expr.id,
                    unit: index.expr_unit(expr.id)?,
                    kind,
                })
            })?;
            (origin.unit == unit && origin.kind == kind).then_some(origin)
        });
        let allocations = aliases
            .values()
            .map(|origin| (origin.allocation, *origin))
            .collect();
        Self {
            aliases,
            allocations,
        }
    }

    /// A checked Set call returns its actual receiver, including chains.
    /// Other calls, rebindings, fields and arbitrary conversions are unknown.
    fn source(
        mut value: &Expr,
        aliases: &HashMap<BindingId, Origin>,
        expected: MapType,
        allocation: impl Fn(&Expr, MapType) -> Option<Origin>,
    ) -> Option<Origin> {
        loop {
            if let Some(binding) = value.direct_local() {
                return aliases
                    .get(&binding)
                    .copied()
                    .filter(|origin| origin.kind == expected);
            }
            match actions::action(value) {
                Action::Construct(NewTarget::Map(kind)) if *kind == expected => {
                    return allocation(value, *kind);
                }
                Action::Host(HostCall::Map(kind, MapMember::Set)) if *kind == expected => {
                    value = actions::call_invocation(value)?.receiver?;
                }
                Action::Nothing
                | Action::Write(_)
                | Action::Enter(..)
                | Action::Host(_)
                | Action::Construct(_)
                | Action::NativeRead(_)
                | Action::Wait
                | Action::Register
                | Action::ReplaceCaught(_) => return None,
            }
        }
    }

    fn root(&self, receiver: &Expr, kind: MapType) -> Option<ExprId> {
        Self::source(receiver, &self.aliases, kind, |expr, _| {
            self.allocations.get(&expr.id).copied()
        })
        .map(|origin| origin.allocation)
    }

    pub(super) fn size(&self, receiver: &Expr, kind: MapType, state: &State) -> Range {
        self.root(receiver, kind)
            .and_then(|origin| state.collection_sizes().get(&origin).copied())
            .unwrap_or_else(unknown_size)
    }

    pub(super) fn snapshot_minimum(&self, value: &Expr, state: &State) -> Option<i64> {
        if self.allocations.is_empty() {
            return None;
        }
        let (kind, receiver) = snapshot_call(value)?;
        Some(self.size(receiver, kind, state).min)
    }

    /// Called after the actual operands ran. Only an executed allocation
    /// introduces a root into this state; stable aliases never invent one.
    pub(super) fn observe(&self, value: &Expr, state: &mut State) {
        if self.allocations.is_empty() {
            return;
        }
        match actions::action(value) {
            Action::Construct(NewTarget::Map(_)) => {
                if self.allocations.contains_key(&value.id) {
                    state
                        .collection_sizes_mut()
                        .insert(value.id, unknown_size());
                    state.collection_sizes_active = true;
                }
            }
            Action::Host(HostCall::Map(kind, member)) => {
                if !state.collection_sizes_active {
                    return;
                }
                let origin = actions::call_invocation(value)
                    .and_then(|call| call.receiver)
                    .and_then(|receiver| self.root(receiver, *kind));
                match member {
                    MapMember::Set => {
                        if let Some(origin) = origin
                            && state.collection_sizes().get(&origin).is_some()
                        {
                            state.collection_sizes_mut().insert(
                                origin,
                                Range {
                                    min: 1,
                                    ..unknown_size()
                                },
                            );
                        }
                    }
                    MapMember::Delete | MapMember::Clear => {
                        if let Some(origin) = origin
                            && state.collection_sizes().get(&origin).is_some()
                        {
                            state.collection_sizes_mut().insert(origin, unknown_size());
                        } else {
                            clear(state);
                        }
                    }
                    MapMember::Get | MapMember::GetPresent | MapMember::Has => {}
                }
            }
            Action::Host(host) => {
                if state.collection_sizes_active {
                    let effect = host_effect(host);
                    if effect.runs_project_code
                        || matches!(
                            effect.map_iteration,
                            MapIteration::Removes | MapIteration::Unknown
                        )
                    {
                        clear(state);
                    }
                }
            }
            // The common action classification owns the full IR census.
            // An unproved construction, write, native read or entered body
            // is not a guarantee that the current collection survives.
            Action::Enter(..)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Write(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => clear(state),
            Action::Nothing => {}
        }
    }
}

/// The checked materialization itself, with no callback/extra operands.
pub(super) fn snapshot_call(value: &Expr) -> Option<(MapType, &Expr)> {
    let call = actions::call_invocation(value)?;
    match call.target {
        CallTarget::Host(HostCall::MapToArray(kind, _)) if call.arguments.is_empty() => {
            Some((*kind, call.receiver?))
        }
        CallTarget::Host(_) | CallTarget::Project { .. } => None,
    }
}

fn unknown_size() -> Range {
    Range {
        kind: IntegerKind::Number,
        min: 0,
        max: i64::from(i32::MAX),
    }
}

pub(super) fn clear(state: &mut State) {
    if state.collection_sizes_active {
        state.collection_sizes_mut().clear();
        state.collection_sizes_active = false;
    }
}

pub(super) fn join(left: &mut State, right: &State) {
    if left.collection_sizes_active {
        if right.collection_sizes_active {
            left.collection_sizes_mut()
                .join_values(right.collection_sizes());
        } else {
            clear(left);
        }
    }
}
