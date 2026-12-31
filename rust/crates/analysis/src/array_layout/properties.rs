//! Non-index own properties belong to an allocation, even when several
//! different names are used to create and observe them.
use super::Inputs;
use super::density::Places;
use super::flow::{Flow, Location, Source};
use crate::escape::Escape;
use typeudon_hir::flow::{Index, Role, UnitKind, order};
use typeudon_hir::{Expr, ExprId, HashMap, HashSet, Program};

#[derive(Default)]
pub(super) struct Absence {
    lifetime: Places,
    observations: HashSet<ExprId>,
}

impl Absence {
    pub(super) fn holds_at(&self, array: &Expr) -> bool {
        self.lifetime.holds_at(array) || self.observations.contains(&array.id)
    }
}

pub(super) fn analyze<'a>(
    program: &Program,
    index: Option<&Index<'_>>,
    flow: &Flow,
    inputs: &Inputs<'_>,
    private: &dyn Fn() -> &'a Escape,
) -> Absence {
    let Flow {
        collected, origins, ..
    } = flow;
    let mut writes = HashMap::<ExprId, Vec<ExprId>>::default();
    let mut unknown = HashSet::default();
    for (sources, array, key, _) in &collected.writes {
        if inputs.loops.contains(*array, *key)
            || inputs.index_text.holds(*key)
            || inputs
                .ranges
                .get(*key)
                .is_some_and(|range| range.array_index())
        {
            continue;
        }
        if !collected.property_indices.contains(key) {
            unknown.insert(*array);
        }
        // An untraced destination can be any allocation, even alongside
        // other, traced alternatives.
        for source in sources {
            match source {
                Source::Allocation(id) | Source::Hole(id) => {
                    writes.entry(*id).or_default().push(*array);
                }
                Source::Location(location) => {
                    let Some(sites) = origins.get(location) else {
                        return Absence::default();
                    };
                    for site in sites {
                        let Some(id) = site else {
                            return Absence::default();
                        };
                        writes.entry(*id).or_default().push(*array);
                    }
                }
                Source::Copy(_) | Source::Unknown => return Absence::default(),
            }
        }
    }

    let mut result = Absence::default();
    for (location, sites) in origins {
        if sites.is_empty()
            || !sites
                .iter()
                .all(|site| site.is_some_and(|id| !writes.contains_key(&id)))
        {
            continue;
        }
        match location {
            Location::Local(id) => result.lifetime.locals.insert(*id),
            Location::Field(id) => result.lifetime.fields.insert(*id),
            Location::ObjectField(id) => result.lifetime.object_fields.insert(*id),
            _ => false,
        };
    }

    let mut candidates = HashMap::default();
    for &(point, binding) in &collected.property_observations {
        if !result.lifetime.locals.contains(&binding)
            && let Some(sites) = origins.get(&Location::Local(binding))
            && !sites.is_empty()
            && !sites.contains(&None)
        {
            candidates.insert(point, (binding, sites));
        }
    }
    if candidates.is_empty() {
        return result;
    }

    let built;
    let index = match index {
        Some(index) => index,
        None => {
            built = Index::build(program);
            &built
        }
    };
    // The store receiver is evaluated before the key and value. Treating
    // that read as the write can only move the effect earlier.
    let stores: Vec<_> = writes.values().flatten().copied().collect();
    let points = candidates.keys().copied().collect();
    let Some(order) = order(index, &stores, &points, &HashSet::default()) else {
        return result;
    };
    let locals = origins
        .keys()
        .filter_map(|location| match location {
            Location::Local(id) => Some(*id),
            _ => None,
        })
        .collect();
    let holders = private().local_holders(&locals);
    for (point, (binding, sites)) in candidates {
        let Some(unit) = index.expr_unit(point) else {
            continue;
        };
        // Separate entries need not have an order. Require all holders
        // and allocations to belong to this invocation.
        if matches!(index.unit(unit).kind, UnitKind::Function(_))
            && holders.get(&binding).is_some_and(|names| {
                names.iter().all(|name| {
                    let mentions = index.mentions(*name);
                    mentions
                        .reads
                        .iter()
                        .all(|read| read.unit == unit && !matches!(read.role, Role::Captured))
                        && mentions.writes.iter().all(|write| write.unit == unit)
                })
            })
            && sites.iter().flatten().all(|site| {
                index.expr_unit(*site) == Some(unit)
                    && writes.get(site).into_iter().flatten().all(|store| {
                        index.expr_unit(*store) == Some(unit)
                            && !unknown.contains(store)
                            && !order.may_follow(point, *store)
                    })
            })
        {
            result.observations.insert(point);
        }
    }
    result
}
