//! Configuration-tagged points-to and escape facts. The bit is a configuration identity, not
//! a property of the object. A query only sees the facts that contain its own bit.
use super::*;

pub(super) type Mask = u64;

#[derive(Default)]
struct TaggedPoints {
    present: Mask,
    sources: HashMap<ReferenceFact, Mask>,
    sites: HashMap<Site, Mask>,
    /// Only sets with multiple sites need an insertion order. The independent solver reads
    /// an FxHashSet; preserving its insertion order also preserves dependency wake order.
    orders: Vec<(Mask, Vec<Site>)>,
}

impl TaggedPoints {
    fn add(&mut self, bit: Mask, points: &Points, mut new_site: impl FnMut(Site)) -> bool {
        self.present |= bit;
        let mut changed = false;
        for &fact in &points.sources {
            let mask = self.sources.entry(fact).or_default();
            if *mask & bit == 0 {
                *mask |= bit;
                if let ReferenceFact::Map(id) = fact {
                    new_site(Site::map(id));
                }
                changed = true;
            }
        }
        for site in &points.sites {
            if self.sites.get(site).is_some_and(|mask| *mask & bit != 0) {
                continue;
            }
            if let Some((_, order)) = self.orders.iter_mut().find(|(lane, _)| *lane == bit) {
                order.push(*site);
            } else if let Some(first) = self
                .sites
                .iter()
                .find_map(|(site, mask)| (mask & bit != 0).then_some(*site))
            {
                self.orders.push((bit, vec![first, *site]));
            }
            *self.sites.entry(*site).or_default() |= bit;
            new_site(*site);
            changed = true;
        }
        changed
    }

    fn project(&self, bit: Mask) -> Option<Points> {
        if self.present & bit == 0 {
            return None;
        }
        let mut sites = HashSet::default();
        if let Some((_, order)) = self.orders.iter().find(|(lane, _)| *lane == bit) {
            for site in order {
                sites.insert(*site);
            }
        } else {
            for (site, mask) in &self.sites {
                if mask & bit != 0 {
                    sites.insert(*site);
                }
            }
        }
        Some(Points {
            sources: self
                .sources
                .iter()
                .filter_map(|(fact, mask)| (mask & bit != 0).then_some(*fact))
                .collect(),
            sites,
        })
    }
}

#[derive(Default)]
pub(super) struct TaggedFacts {
    points: HashMap<Key, TaggedPoints>,
    fields: HashSet<Key>,
    escaped: HashMap<Site, Mask>,
}

pub(super) struct Lane {
    pub(super) bit: Mask,
    pub(super) facts: TaggedFacts,
}

impl Lane {
    pub(super) fn get(&self, key: Key) -> Option<Points> {
        self.facts.points.get(&key)?.project(self.bit)
    }

    pub(super) fn add(&mut self, key: Key, points: &Points, new_site: impl FnMut(Site)) -> bool {
        let facts = &mut self.facts;
        if matches!(key, Key::This(_) | Key::Field(..)) {
            facts.fields.insert(key);
        }
        facts
            .points
            .entry(key)
            .or_default()
            .add(self.bit, points, new_site)
    }

    pub(super) fn escape(&mut self, site: Site) -> bool {
        let facts = &mut self.facts;
        let mask = facts.escaped.entry(site).or_default();
        let changed = *mask & self.bit == 0;
        *mask |= self.bit;
        changed
    }

    pub(super) fn is_escaped(&self, site: &Site) -> bool {
        self.facts
            .escaped
            .get(site)
            .is_some_and(|mask| mask & self.bit != 0)
    }

    pub(super) fn field_holds(&self, points: &Points) -> bool {
        let facts = &self.facts;
        facts.fields.iter().any(|key| {
            let held = &facts.points[key];
            points.sites.iter().any(|site| {
                held.sites
                    .get(site)
                    .is_some_and(|mask| mask & self.bit != 0)
            })
        })
    }
}

impl TaggedFacts {
    /// Return a normal, independent answer for the consumer. The shared solve's other lanes
    /// are not visible to it, even after the solve is dropped.
    pub(super) fn project(&self, bit: Mask, escape: &mut Escape) {
        for (key, points) in &self.points {
            if let Some(points) = points.project(bit) {
                *escape.points_entry(*key) = points;
            }
        }
        escape.escaped = self
            .escaped
            .iter()
            .filter_map(|(site, mask)| (mask & bit != 0).then_some(*site))
            .collect();
    }
}
