//! Agreement at a Map's value boundary. Keys (including unknown keys and
//! overwrites) select entries, never a narrower array representation.
use super::flow::{Collect, Sink};
use crate::array_kinds::{Kind, Kinds};
use crate::escape::{Escape, NO_FUNCTION};
use crate::hir::{
    actions::{Action, action},
    visit::{self, Visit},
    *,
};
use crate::host_effects::{MapValues, host_effect};
use crate::integer_ranges::lengths::call_operands;
use typeudon_hir::{HashMap, HashSet};

/// What an absent position inside the logical length can mean. A nullable
/// element's null payload is present in all three cases.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapArraySlots {
    Dense,
    Holes,
    StoredUndefined,
}

/// A keyed pool projection whose every actual value origin keeps a physical presence cell.
/// A semantic slot class alone cannot construct this receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapArrayDescriptor {
    slots: MapArraySlots,
}
impl MapArrayDescriptor {
    pub fn slots(self) -> MapArraySlots {
        self.slots
    }
}

/// One checked projection. A key is the operand identity, never a proof
/// of equality with another key. Only GetPresent presupposes membership.
#[derive(Debug, PartialEq, Eq)]
pub struct MapArrayProjection {
    pub call: ExprId,
    pub holder: ExprId,
    pub member: MapMember,
    pub key: Option<ExprId>,
    /// The value operand and every allocation it can supply at this key.
    pub incoming: Option<(ExprId, Vec<ExprId>)>,
}

/// Source requirements only. A physical descriptor still has to support
/// these requirements at every holder before a sparse store can be emitted.
#[derive(Debug, PartialEq, Eq)]
pub struct MapArrayPool {
    pub kind: MapType,
    pub slots: MapArraySlots,
    pub allocations: Vec<ExprId>,
    pub projections: Vec<MapArrayProjection>,
}

#[derive(Default)]
pub(super) struct Storage {
    pub projections: HashMap<ExprId, MapArrayDescriptor>,
    pub slots: HashMap<ExprId, MapArraySlots>,
}

struct Pools<'a> {
    escape: &'a Escape,
    storage: &'a Collect,
    kinds: &'a Kinds,
    function: FunctionId,
    candidates: HashMap<ExprId, MapArrayPool>,
    carriers: HashMap<ExprId, Kind>,
    aliases: Vec<(ExprId, Vec<ExprId>)>,
}

impl Pools<'_> {
    fn project(&mut self, call: ExprId, host: &HostCall, receiver: &Expr, args: &[Expr]) {
        let keyed = match host_effect(host).map_values {
            MapValues::Untouched => return,
            MapValues::Keyed(kind, member) => Some((kind, member)),
            MapValues::Whole | MapValues::Unknown => None,
        };
        let (owners, closed) = self.escape.map_owners(self.function, receiver);
        // Bulk projection and a holder shared between Maps need agreement
        // beyond a single owner's keyed projections.
        let ([owner], Some((kind, member)), true) = (&owners[..], keyed, closed) else {
            for id in owners {
                self.candidates.remove(&id);
            }
            return;
        };
        let Some(pool) = self.candidates.get_mut(owner) else {
            return;
        };
        if pool.kind != kind {
            self.candidates.remove(owner);
            return;
        }
        let incoming = if member == MapMember::Set {
            let value = &args[1];
            let absence = self.storage.stores.absence(value);
            let Some(mut arrays) =
                self.escape
                    .unchanged_arrays(self.function, value)
                    .filter(|_| {
                        !absence.stored
                            && absence.elements.is_empty()
                            && self
                                .kinds
                                .expr(value)
                                .array_view_into(Kind::of(kind.value_type()))
                    })
            else {
                self.candidates.remove(owner);
                return;
            };
            arrays.sort_by_key(|id| id.0);
            pool.allocations.extend(&arrays);
            Some((value.id, arrays))
        } else {
            None
        };
        pool.projections.push(MapArrayProjection {
            call,
            holder: receiver.id,
            member,
            key: args.first().map(|key| key.id),
            incoming,
        });
    }
}

impl Visit for Pools<'_> {
    fn expr(&mut self, expr: &Expr) {
        let kind = self.kinds.expr(expr);
        if matches!(kind, Kind::Array(element) if element.has_record_slot_state_tags())
            && let Some(arrays) = self.escape.unchanged_arrays(self.function, expr)
        {
            self.aliases.push((expr.id, arrays));
        }
        if self.storage.reference_arrays.contains(&expr.id) {
            self.carriers.insert(expr.id, kind);
        }
        if let Action::Host(host) = action(expr)
            && let (Some(receiver), arguments) = call_operands(expr)
        {
            self.project(expr.id, host, receiver, arguments);
        }
        visit::walk_expr(self, expr);
    }
}

pub(super) fn pools(
    program: &Program,
    escape: &Escape,
    storage: &Collect,
    flagged: impl Fn(ExprId) -> bool,
) -> (HashMap<ExprId, MapArrayPool>, Storage) {
    let Some(kinds) = &storage.kinds else {
        return Default::default();
    };
    let mut facts = Pools {
        escape,
        storage,
        kinds,
        function: NO_FUNCTION,
        carriers: HashMap::default(),
        aliases: Vec::new(),
        candidates: storage
            .map_arrays
            .iter()
            .map(|(&id, &kind)| {
                (
                    id,
                    MapArrayPool {
                        kind,
                        slots: MapArraySlots::Dense,
                        allocations: Vec::new(),
                        projections: Vec::new(),
                    },
                )
            })
            .collect(),
    };
    visit::initializers(&mut facts, program);
    for function in program.functions.values() {
        facts.function = function.id;
        visit::function(&mut facts, function);
    }
    // A copied indexed read needs the source's coverage. Do not infer a
    // present element from a literal's length or the absence of a direct write.
    let mut unknown: HashSet<_> = storage.spreads.iter().map(|(id, ..)| *id).collect();
    for (sink, _) in &storage.conditional {
        if let Sink::Literal(id) = sink {
            unknown.insert(*id);
        }
    }
    facts.candidates.retain(|_, pool| {
        pool.projections.sort_by_key(|p| p.call.0);
        pool.allocations.sort_by_key(|id| id.0);
        pool.allocations.dedup();
        let element = Kind::of(pool.kind.value_type());
        for id in &pool.allocations {
            if !facts
                .carriers
                .get(id)
                .is_some_and(|kind| kind.array_view_into(element))
                || unknown.contains(id)
            {
                return false;
            }
            let slots = if storage.constructed.contains(id) {
                MapArraySlots::Holes
            } else if storage.undefined_literals.contains(id) {
                MapArraySlots::StoredUndefined
            } else {
                MapArraySlots::Dense
            };
            if slots != MapArraySlots::Dense {
                if pool.slots != MapArraySlots::Dense && pool.slots != slots {
                    return false;
                }
                pool.slots = slots;
            }
        }
        !pool.allocations.is_empty()
    });
    let descriptors = descriptors(&facts.candidates, flagged, facts.aliases);
    (facts.candidates, descriptors)
}

/// A descriptor crosses the token boundary by reference. Restoring its
/// presence cell is sound only when every possible input actually has one.
/// A dense input under another key or a prior overwrite still counts.
fn descriptors(
    pools: &HashMap<ExprId, MapArrayPool>,
    flagged: impl Fn(ExprId) -> bool,
    aliases: Vec<(ExprId, Vec<ExprId>)>,
) -> Storage {
    let mut storage = Storage::default();
    let mut allocations = HashMap::default();
    for pool in pools.values() {
        if pool.slots == MapArraySlots::Dense
            || !matches!(
                pool.kind.value,
                MapValueKind::Array(element) if element.has_record_slot_state_tags()
            )
            || !pool.allocations.iter().all(|&id| flagged(id))
        {
            continue;
        }
        allocations.extend(pool.allocations.iter().map(|&id| (id, pool.slots)));
        for projection in &pool.projections {
            if matches!(
                projection.member,
                MapMember::Set | MapMember::Get | MapMember::GetPresent
            ) {
                storage
                    .projections
                    .insert(projection.call, MapArrayDescriptor { slots: pool.slots });
            }
        }
    }
    // An alias can join results from unrelated Maps. Its unset flags
    // have a meaning only when every unchanged origin agrees.
    for (id, arrays) in aliases {
        if let Some(slots) = arrays.first().and_then(|first| allocations.get(first))
            && arrays
                .iter()
                .all(|array| allocations.get(array) == Some(slots))
        {
            storage.slots.insert(id, *slots);
        }
    }
    storage
}
