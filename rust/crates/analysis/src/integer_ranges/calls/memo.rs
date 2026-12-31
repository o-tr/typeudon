//! The walks of the solves of an analysis, kept so that a later solve of the same analysis takes
//! a walk again only where something it read moved. Why this is exact: a walk is a function of the program, of the
//! inputs `solve` passes every walk alike, and of what it reads through `Observed`; when every
//! read gives what it gave in the earlier walk, the walk reads the same things in the same order
//! and ends in the same state. The caller checks the shared inputs (`Memo` is offered only where
//! they are equal) and `recall` checks the reads.
//!
//! Why not restart from the earlier fixpoint instead: when an assumption tightens, a summary that
//! was joined under the looser one stays wider than a fresh solve finds. Resetting the functions
//! that depend on a moved input would reset nearly all of them (in a measured program of 1274
//! functions, the dependency closure of a moved cap held 1125) though the fixpoints differed in two
//! summaries; replaying finds the walks that really change.
use super::*;

/// What one walk produced.
pub(super) struct Walked {
    pub(super) dead_statements: HashSet<StmtId>,
    pub(super) never_live: HashSet<ExprId>,
    pub(super) returns: ResultRange,
    pub(super) defined_returns: ResultRange,
    pub(super) result_pieces: points::PieceSet,
    pub(super) result_bits: Option<bits::Bits>,
    pub(super) true_returns: Option<Vec<ResultRange>>,
    pub(super) false_returns: Option<Vec<ResultRange>>,
    pub(super) true_facts: Option<Vec<TrueFact>>,
    pub(super) bounds: Option<Vec<(usize, i64)>>,
    pub(super) exits: Option<Vec<(lengths::Reference, Argument)>>,
    pub(super) links: Option<Vec<LengthLink>>,
    pub(super) effects: Option<Vec<LengthEffect>>,
    pub(super) result_links: Option<Vec<ResultLink>>,
    pub(super) object_links: Option<Vec<ObjectLink>>,
    pub(super) result_full: Option<bool>,
    pub(super) result_presence: Option<super::super::coverage::Presence>,
    pub(super) parameter_presence: Option<super::super::coverage::Presence>,
    pub(super) deltas: Vec<FieldDelta>,
    pub(super) calls: HashMap<ExprId, Site>,
    pub(super) reads: HashSet<FunctionId>,
    pub(super) analysis: std::sync::Arc<Analysis>,
    pub(super) fields: HashSet<(ShapeId, FieldId)>,
}

/// A walk with the values of everything it read through `Observed`.
pub(super) struct Trace {
    /// The versions of the walked function's own contract and of the contracts it read, the
    /// latter in order of function (`Contracts`).
    own: Option<u32>,
    inputs: ReadValues,
    pub(super) walked: Walked,
    /// Set for the walk that publishes a function no call reaches.
    pub(super) unreached: bool,
}

/// The values of everything a walk read through `Observed`, apart from the walked function's own
/// contract.
struct ReadValues {
    /// The versions of the contracts, in order of function (`Contracts`).
    contracts: Vec<(FunctionId, Option<u32>)>,
    caps: Vec<(BindingId, Option<u32>)>,
    fields: Vec<((ShapeId, FieldId), Option<Range>)>,
    given: GivenValues,
}

impl ReadValues {
    fn new(reads: Reads, observed: &Observed<'_>) -> Self {
        let mut contracts: Vec<_> = reads
            .contracts
            .into_iter()
            .map(|id| (id, observed.summaries.version(&id)))
            .collect();
        contracts.sort_unstable_by_key(|(id, _)| id.0);
        Self {
            contracts,
            caps: reads
                .caps
                .into_iter()
                .map(|id| (id, observed.caps.get(&id).copied()))
                .collect(),
            fields: reads
                .fields
                .into_iter()
                .map(|key| (key, observed.ranges.get(&key).copied()))
                .collect(),
            given: GivenValues::new(reads.given, observed.given, observed.arrays),
        }
    }
    fn hold(&self, observed: &Observed<'_>) -> bool {
        self.caps
            .iter()
            .all(|(id, cap)| observed.caps.get(id) == cap.as_ref())
            && self
                .fields
                .iter()
                .all(|(key, range)| observed.ranges.get(key) == range.as_ref())
            && self.given.hold(observed.given, observed.arrays)
            && self
                .contracts
                .iter()
                .all(|(id, version)| observed.summaries.version(id) == *version)
    }
}

/// A specialised walk with the values of everything it read.
struct SpecialisedTrace {
    inputs: ReadValues,
    found: std::sync::Arc<Specialised>,
}

/// The most walks kept of one callee and arguments. A dropped walk is taken again.
const KEPT_SPECIALISED: usize = 8;

/// The specialised walks, of the bodies of one program.
#[derive(Default)]
pub(in crate::integer_ranges) struct SpecialisedWalks(
    HashMap<SpecialisedKey, Vec<SpecialisedTrace>>,
);

impl SpecialisedWalks {
    /// An earlier specialised walk of `key` that a walk under `observed` would repeat.
    pub(super) fn specialised(
        &self,
        key: &SpecialisedKey,
        observed: &Observed<'_>,
    ) -> Option<std::sync::Arc<Specialised>> {
        self.0
            .get(key)?
            .iter()
            .rev()
            .find(|trace| trace.inputs.hold(observed))
            .map(|trace| trace.found.clone())
    }
    pub(super) fn keep_specialised(
        &mut self,
        key: SpecialisedKey,
        observed: &Observed<'_>,
        found: std::sync::Arc<Specialised>,
    ) {
        let inputs = ReadValues::new(found.reads.clone(), observed);
        let kept = self.0.entry(key).or_default();
        if kept.len() == KEPT_SPECIALISED {
            kept.remove(0);
        }
        kept.push(SpecialisedTrace { inputs, found });
    }
}

impl Trace {
    pub(super) fn new(
        id: FunctionId,
        reads: Reads,
        observed: &Observed<'_>,
        walked: Walked,
    ) -> Self {
        Self {
            own: observed.summaries.version(&id),
            inputs: ReadValues::new(reads, observed),
            walked,
            unreached: false,
        }
    }
    /// Whether a walk under `own` and `observed` reads what this one read.
    fn holds(&self, own: Option<u32>, observed: &Observed<'_>) -> bool {
        self.own == own && self.inputs.hold(observed)
    }
}

/// The distinct values the contracts of the functions have had in the solves of an analysis,
/// each with a version, so that walks compare what they read by version.
#[derive(Default)]
pub(in crate::integer_ranges) struct Versions {
    next: u32,
    /// By function and a hash of some of the value, which only narrows the comparisons.
    seen: HashMap<(FunctionId, u64), Seen>,
}

#[derive(Default)]
struct Seen {
    values: Vec<(u32, Summary)>,
    /// The value asked for last.
    at: usize,
}

impl Versions {
    fn of(&mut self, id: FunctionId, value: &Summary) -> u32 {
        let seen = self.seen.entry((id, value.fingerprint())).or_default();
        // Why these two first: a contract mostly stays as it is, and a later solve climbs
        // through the values of an earlier one in their order.
        let likely = [seen.at, seen.at + 1];
        let found = likely
            .into_iter()
            .chain(
                (0..seen.values.len())
                    .rev()
                    .filter(|at| !likely.contains(at)),
            )
            .find(|at| seen.values.get(*at).is_some_and(|(_, old)| old == value));
        seen.at = found.unwrap_or_else(|| {
            self.next += 1;
            seen.values.push((self.next, value.clone()));
            seen.values.len() - 1
        });
        seen.values[seen.at].0
    }
}

/// The contracts of the functions of a solve. Why the version is taken by `seal` and not where
/// a contract changes: a round joins one contract many times, and needs one version of it.
#[derive(Clone, Default)]
pub(in crate::integer_ranges) struct Contracts {
    values: HashMap<FunctionId, Summary>,
    versions: HashMap<FunctionId, u32>,
    /// The functions whose contract may differ from its version.
    stale: HashSet<FunctionId>,
}

/// The values alone: versions only say which of them are equal.
impl PartialEq for Contracts {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl std::fmt::Debug for Contracts {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.values.fmt(f)
    }
}

impl std::ops::Deref for Contracts {
    type Target = HashMap<FunctionId, Summary>;
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl From<HashMap<FunctionId, Summary>> for Contracts {
    fn from(values: HashMap<FunctionId, Summary>) -> Self {
        let stale = values.keys().copied().collect();
        Self {
            values,
            versions: HashMap::default(),
            stale,
        }
    }
}

impl Contracts {
    /// Changes the contract of `id` by `join`, which reports whether something the solve
    /// schedules by did, and returns that. Why the pieces are compared apart: a contiguous set
    /// of pieces moves without being reported (`PieceSet::join`), and a version follows the
    /// whole value.
    pub(super) fn update(
        &mut self,
        id: &FunctionId,
        join: impl FnOnce(&mut Summary) -> bool,
    ) -> bool {
        let summary = self.values.get_mut(id).expect("a function's contract");
        #[cfg(debug_assertions)]
        let before = summary.clone();
        let pieces = summary.pieces();
        let changed = join(summary);
        let moved = changed || pieces != summary.pieces();
        #[cfg(debug_assertions)]
        assert!(
            moved || before == *summary,
            "a change of a contract went unreported"
        );
        if moved {
            self.stale.insert(*id);
        }
        changed
    }
    /// Forgets the versions, which another analysis of the walks may have given.
    pub(super) fn invalidate(&mut self) {
        self.stale.extend(self.values.keys().copied());
    }
    /// Gives each contract that may have changed the version of its value.
    pub(super) fn seal(&mut self, versions: &std::sync::Mutex<Versions>) {
        let mut versions = versions.lock().unwrap();
        for id in self.stale.drain() {
            match self.values.get(&id) {
                Some(value) => self.versions.insert(id, versions.of(id, value)),
                None => self.versions.remove(&id),
            };
        }
    }
    fn version(&self, id: &FunctionId) -> Option<u32> {
        assert!(
            !self.stale.contains(id),
            "a contract read before it was sealed"
        );
        self.versions.get(id).copied()
    }
}

/// The most walks of one function kept from solve to solve, which bounds the records by the
/// functions of the program. Why above what a solve usually takes of one function: a later solve
/// climbs through the same states in the same order, so a memo that holds only part of a climb
/// drops each walk just before it is asked for. A dropped walk is taken again, never guessed.
const KEPT_WALKS: usize = 64;

/// The walks of one function.
#[derive(Clone, Default)]
struct Walks {
    /// In the order they were first recorded.
    traces: Vec<std::sync::Arc<Trace>>,
    /// The same walks by the functions whose contracts they read.
    reading: Vec<Reading>,
    /// The fields any walk recorded here read and the stores any of them reached, dropped walks
    /// included: the order of a watched solve follows them, and eviction must not change it.
    fields: HashSet<(ShapeId, FieldId)>,
    stores: HashSet<ExprId>,
}

/// The walks that read the contracts of the same functions.
#[derive(Clone)]
struct Reading {
    contracts: Vec<FunctionId>,
    /// By a hash of the versions of the walked function's contract and of `contracts`.
    by_versions: HashMap<u64, Vec<std::sync::Arc<Trace>>>,
}

fn versions_key(own: Option<u32>, contracts: impl Iterator<Item = Option<u32>>) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    own.hash(&mut hasher);
    contracts.for_each(|version| version.hash(&mut hasher));
    hasher.finish()
}

impl Walks {
    /// Keeps `KEPT_WALKS` of the walks, those `used` holds after the others.
    fn evict(&mut self, used: &HashSet<*const Trace>) {
        if self.traces.len() <= KEPT_WALKS {
            return;
        }
        self.reading.clear();
        let mut traces = std::mem::take(&mut self.traces);
        traces.sort_by_key(|trace| used.contains(&std::sync::Arc::as_ptr(trace)));
        for trace in traces.split_off(traces.len() - KEPT_WALKS) {
            self.add(trace);
        }
    }
    fn add(&mut self, trace: std::sync::Arc<Trace>) {
        let contracts = || trace.inputs.contracts.iter().map(|(id, _)| *id);
        let at = self
            .reading
            .iter()
            .position(|reading| reading.contracts.iter().copied().eq(contracts()))
            .unwrap_or_else(|| {
                self.reading.push(Reading {
                    contracts: contracts().collect(),
                    by_versions: HashMap::default(),
                });
                self.reading.len() - 1
            });
        let key = versions_key(trace.own, trace.inputs.contracts.iter().map(|(_, v)| *v));
        // Why not for an unreached function: a watched solve would hold it back for the
        // stores, though no round walks it, and stop with no walk to save.
        if !trace.unreached {
            self.fields
                .extend(trace.inputs.fields.iter().map(|(key, _)| *key));
            self.stores.extend(trace.walked.analysis.known_stores());
        }
        self.reading[at]
            .by_versions
            .entry(key)
            .or_default()
            .push(trace.clone());
        self.traces.push(trace);
    }
}

/// The walks of one or more solves, by function.
#[derive(Clone, Default)]
pub(in crate::integer_ranges) struct Memo {
    walks: HashMap<FunctionId, Walks>,
    /// Shared by every memo whose walks may join this one.
    pub(super) versions: std::sync::Arc<std::sync::Mutex<Versions>>,
    /// Shared likewise.
    pub(super) specialised: std::sync::Arc<std::sync::Mutex<SpecialisedWalks>>,
}

impl Memo {
    /// A memo for the walks of a solve that will join those of `earlier`.
    pub(super) fn joining(earlier: Option<&Memo>) -> Self {
        Self {
            walks: HashMap::default(),
            versions: earlier
                .map(|memo| memo.versions.clone())
                .unwrap_or_default(),
            specialised: earlier
                .map(|memo| memo.specialised.clone())
                .unwrap_or_default(),
        }
    }
    /// An earlier walk of `id` that a walk under `observed` would repeat. Why the first that
    /// holds: any that holds ended in the state the walk would end in.
    pub(super) fn recall(
        &self,
        id: FunctionId,
        observed: &Observed<'_>,
    ) -> Option<std::sync::Arc<Trace>> {
        let own = observed.summaries.version(&id);
        // Why the latest set of contracts first: a solve climbs to reading more of them.
        self.walks
            .get(&id)?
            .reading
            .iter()
            .rev()
            .find_map(|reading| {
                let versions = reading
                    .contracts
                    .iter()
                    .map(|id| observed.summaries.version(id));
                reading
                    .by_versions
                    .get(&versions_key(own, versions))?
                    .iter()
                    .find(|trace| trace.holds(own, observed))
                    .cloned()
            })
    }
    /// Whether earlier walks of `id` read one of `fields` and none of them stored into one of
    /// `stores`.
    pub(in crate::integer_ranges) fn only_reads(
        &self,
        id: FunctionId,
        fields: &HashSet<(ShapeId, FieldId)>,
        stores: &HashSet<ExprId>,
    ) -> bool {
        let Some(walks) = self.walks.get(&id) else {
            return false;
        };
        !walks.fields.is_disjoint(fields) && walks.stores.is_disjoint(stores)
    }
    /// Adds the walks of a later solve, leaving out the ones both hold (a walk replayed is
    /// recorded again), and then drops the walks of a function beyond `KEPT_WALKS`, those the
    /// later solve did not take first.
    pub(in crate::integer_ranges) fn absorb(&mut self, later: Memo) {
        if self.walks.is_empty() {
            self.versions = later.versions.clone();
            self.specialised = later.specialised.clone();
        }
        assert!(std::sync::Arc::ptr_eq(&self.versions, &later.versions));
        for (id, walks) in later.walks {
            let kept = self.walks.entry(id).or_default();
            let held: HashSet<_> = kept.traces.iter().map(std::sync::Arc::as_ptr).collect();
            let used: HashSet<_> = walks.traces.iter().map(std::sync::Arc::as_ptr).collect();
            for trace in walks.traces {
                if !held.contains(&std::sync::Arc::as_ptr(&trace)) {
                    kept.add(trace);
                }
            }
            kept.evict(&used);
        }
    }

    pub(super) fn record(&mut self, id: FunctionId, trace: std::sync::Arc<Trace>) {
        self.walks.entry(id).or_default().add(trace);
    }
}

/// Which of the `Given` values one walk read, by key where the walk asks for one entry and as a
/// whole where it takes a whole collection.
#[derive(Clone, Default)]
pub(in crate::integer_ranges) struct GivenReads {
    pub(super) elements: HashSet<ExprId>,
    pub(super) cells: HashSet<ExprId>,
    pub(super) prefixes: HashSet<ExprId>,
    pub(super) dense: HashSet<ExprId>,
    pub(super) pieces: HashSet<(ShapeId, FieldId)>,
    pub(super) array_fields: HashSet<(ShapeId, FieldId)>,
    pub(super) array_lengths: HashSet<BindingId>,
    pub(super) relations: HashSet<ShapeId>,
    pub(in crate::integer_ranges) loops: HashSet<bool>,
}

impl GivenReads {
    /// Adds what `other` read.
    pub(super) fn absorb(&mut self, other: &GivenReads) {
        // Destructured so that a field added to `GivenReads` is not forgotten here.
        let GivenReads {
            elements,
            cells,
            prefixes,
            dense,
            pieces,
            array_fields,
            array_lengths,
            relations,
            loops,
        } = other;
        self.elements.extend(elements.iter().copied());
        self.cells.extend(cells.iter().copied());
        self.prefixes.extend(prefixes.iter().copied());
        self.dense.extend(dense.iter().copied());
        self.pieces.extend(pieces.iter().copied());
        self.array_fields.extend(array_fields.iter().copied());
        self.array_lengths.extend(array_lengths.iter().copied());
        self.relations.extend(relations.iter().copied());
        self.loops.extend(loops.iter().copied());
    }
}

type Entries<K, V> = Vec<(K, Option<V>)>;

fn entries<K: Copy + Eq + std::hash::Hash, V: Clone>(
    keys: HashSet<K>,
    map: &HashMap<K, V>,
) -> Entries<K, V> {
    keys.into_iter()
        .map(|key| (key, map.get(&key).cloned()))
        .collect()
}

fn entries_hold<K: Eq + std::hash::Hash, V: PartialEq>(
    entries: &Entries<K, V>,
    map: &HashMap<K, V>,
) -> bool {
    entries
        .iter()
        .all(|(key, value)| map.get(key) == value.as_ref())
}

fn shape_relations(given: &Given, shape: ShapeId) -> Vec<field_relations::Invariant> {
    given
        .assumed
        .relations
        .iter()
        .filter(|relation| relation.shape == shape)
        .copied()
        .collect()
}

/// The values of the `Given` entries one walk read.
pub(in crate::integer_ranges) struct GivenValues {
    elements: Entries<ExprId, Range>,
    cells: Entries<ExprId, element_cells::Ranges>,
    prefixes: Entries<ExprId, u32>,
    dense: Vec<(ExprId, bool)>,
    pieces: Entries<(ShapeId, FieldId), points::Shape>,
    array_fields: Entries<(ShapeId, FieldId), (u32, u32)>,
    array_lengths: Entries<BindingId, u32>,
    relations: Vec<(ShapeId, Vec<field_relations::Invariant>)>,
    loops: Vec<(bool, bool)>,
}

impl GivenValues {
    pub(in crate::integer_ranges) fn new(
        reads: GivenReads,
        given: &Given,
        arrays: &super::super::super::array_lengths::Analysis,
    ) -> Self {
        Self {
            elements: entries(reads.elements, &given.elements),
            cells: entries(reads.cells, &given.cells),
            prefixes: entries(reads.prefixes, &given.prefixes),
            dense: reads
                .dense
                .into_iter()
                .map(|id| (id, given.dense.contains(&id)))
                .collect(),
            pieces: entries(reads.pieces, &given.assumed.pieces),
            array_fields: entries(reads.array_fields, &arrays.fields),
            array_lengths: entries(reads.array_lengths, &arrays.lengths),
            relations: reads
                .relations
                .into_iter()
                .map(|shape| (shape, shape_relations(given, shape)))
                .collect(),
            loops: reads
                .loops
                .into_iter()
                .map(|outer| (outer, given.effort.searches_relations(outer)))
                .collect(),
        }
    }
    pub(in crate::integer_ranges) fn hold(
        &self,
        given: &Given,
        arrays: &super::super::super::array_lengths::Analysis,
    ) -> bool {
        self.hold_with_relations(given, arrays, |shape, held| {
            shape_relations(given, shape).as_slice() == held
        })
    }

    fn hold_with_relations(
        &self,
        given: &Given,
        arrays: &super::super::super::array_lengths::Analysis,
        holds: impl Fn(ShapeId, &[field_relations::Invariant]) -> bool,
    ) -> bool {
        entries_hold(&self.elements, &given.elements)
            && entries_hold(&self.cells, &given.cells)
            && entries_hold(&self.prefixes, &given.prefixes)
            && self
                .dense
                .iter()
                .all(|(id, dense)| given.dense.contains(id) == *dense)
            && entries_hold(&self.pieces, &given.assumed.pieces)
            && entries_hold(&self.array_fields, &arrays.fields)
            && entries_hold(&self.array_lengths, &arrays.lengths)
            && self
                .relations
                .iter()
                .all(|(shape, held)| holds(*shape, held))
            && self
                .loops
                .iter()
                .all(|(outer, searched)| given.effort.searches_relations(*outer) == *searched)
    }
}
