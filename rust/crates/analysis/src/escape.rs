//! Which objects only one invocation can reach.
//!
//! One flow-insensitive points-to analysis over the allocation sites of the reachable functions.
//! A site is a `new` of a flat shape (or of a `Ready` layout with its child objects) and stands
//! for every object that expression builds. Locals, parameters, `this`, returns and the fields of
//! sites hold sets of sites; a site is *private* when none of its objects can be named by anything
//! but the invocation that built it, that is when it never reaches a position this module counts
//! as handing it out (a shared place, a host call, a handler closure, `throw`, an argument that
//! another invocation can still reach). Why one analysis: each consumer used to re-derive the same
//! fact with its own list of permitted uses, and a use one list missed was an unsoundness
//! (a child object read through its parent).
//!
//! The analysis answers "which sites can this expression name, and can anything else reach them".
//! What a consumer may do with a private object, and what else counts as shared state, is the
//! consumer's decision.
use crate::array_kinds::{CopySources, Kind, Kinds, copies_elements, copy_sources};
use crate::effects::Reference;
use crate::hir::{visit, *};
use crate::host_effects::{HostEffect, Length, Reach, ResultKind, host_effect};
use std::borrow::Cow;
use std::collections::VecDeque;
use std::sync::{Arc, Mutex};
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir_passes::context_clones;

mod carried;
pub(crate) mod components;
pub(crate) mod cut;
pub(crate) mod lengths;
mod solve;
mod tagged;
pub use solve::EscapePlan;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Site {
    expr: ExprId,
    /// Zero for the allocation itself, then the child objects or decoded row levels.
    part: u32,
    kind: SiteKind,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum SiteKind {
    Array,
    Object,
    Origin,
    Map,
}

impl SiteKind {
    fn aggregate(object: bool) -> Self {
        if object { Self::Object } else { Self::Array }
    }
}

impl Site {
    fn is_object(self) -> bool {
        self.kind == SiteKind::Object
    }
    fn array_like(self) -> bool {
        matches!(self.kind, SiteKind::Array | SiteKind::Origin)
    }
    fn map(expr: ExprId) -> Self {
        Self {
            expr,
            part: 0,
            kind: SiteKind::Map,
        }
    }
}

/// The parts of the sites `Escape::analyze_origins` makes for code outside the program. Why
/// numbers this high: no allocation has one.
const ORIGIN_PARAMETER: u32 = 0x2000_0000;
const ORIGIN_FIELD: u32 = ORIGIN_PARAMETER + 1;
const ORIGIN_CALL: u32 = ORIGIN_PARAMETER + 2;
/// What every map hands back: one site for all maps, as the values of any map can come out of any.
const ORIGIN_MAP: u32 = ORIGIN_PARAMETER + 3;
/// What a read of an element of an array this analysis does not follow answers.
const ORIGIN_ELEMENTS: u32 = ORIGIN_PARAMETER + 4;
/// What outside code stored in a serialized or synced behaviour field.
const ORIGIN_STATIC: u32 = ORIGIN_PARAMETER + 5;
/// What a `catch` receives, and what a promise settles with and a `then` handler receives.
const ORIGIN_EXCEPTION: u32 = ORIGIN_PARAMETER + 6;
const ORIGIN_PROMISE: u32 = ORIGIN_PARAMETER + 7;
/// A particular extraction whose unresolved result may be observed by a
/// later consumer. The origin is not a storage allocation.
const ORIGIN_EXTRACTION: u32 = ORIGIN_PARAMETER + 8;

fn is_extraction(site: Site) -> bool {
    is_origin(&site) && site.part == ORIGIN_EXTRACTION
}
/// The parts of the sites `Escape::analyze_received` makes for what a parameter receives. Why not
/// an origin part: an origin site counts as shared from the start, and these are what the analysis
/// asks that about.
const RECEIVED: u32 = 0x4000_0000;

/// Whether an argument of this type is an array code outside the program may supply.
pub(crate) fn has_origin(ty: &ValueType) -> bool {
    matches!(
        ty.payload,
        Some(
            PayloadKind::Array(_)
                | PayloadKind::TypedArray(_)
                | PayloadKind::Unknown
                | PayloadKind::OpaqueNonThenable
        )
    )
}

fn is_origin(site: &Site) -> bool {
    site.kind == SiteKind::Origin
}

/// The site that stands for the arrays a peer puts there.
fn peer_origin(place: PeerArray) -> Site {
    match place {
        PeerArray::Input(field) => origin(field.0, ORIGIN_STATIC),
        PeerArray::Slot(field) => origin(field.0, ORIGIN_FIELD),
    }
}

fn origin(id: u32, part: u32) -> Site {
    Site {
        expr: ExprId(id),
        part,
        kind: SiteKind::Origin,
    }
}

/// Whether a value of this type can name an object or array, as a site stands for one.
pub(crate) fn names_objects(ty: &ValueType) -> bool {
    match Held::of(ty) {
        Some(Held::Nothing) => false,
        Some(Held::Object(_) | Held::Array(_) | Held::Leaf) | None => true,
    }
}

/// What a value of a received tree is to the sites that stand for it.
#[derive(Clone, Copy)]
enum Held {
    /// A primitive or a host reference: no object of the program.
    Nothing,
    Object(ShapeId),
    Array(ArrayElementKind),
    /// An object nothing is read out of.
    Leaf,
}

impl Held {
    fn of(ty: &ValueType) -> Option<Self> {
        Some(match ty.payload {
            None | Some(PayloadKind::Scalar(_)) => Self::Nothing,
            Some(PayloadKind::Object(shape)) => Self::Object(shape),
            Some(PayloadKind::Array(element)) => Self::Array(element),
            Some(PayloadKind::TypedArray(_)) => Self::Leaf,
            Some(_) => return None,
        })
    }

    fn element(element: ArrayElementKind) -> Option<Self> {
        Some(match element {
            ArrayElementKind::Object(shape)
            | ArrayElementKind::NullableObject(shape)
            | ArrayElementKind::UndefinedObject(shape)
            | ArrayElementKind::NullableUndefinedObject(shape) => Self::Object(shape),
            ArrayElementKind::Array(nested) => Self::Array(nested.element()),
            ArrayElementKind::TypedArray(_) => Self::Leaf,
            ArrayElementKind::NullOnly
            | ArrayElementKind::Scalar(_)
            | ArrayElementKind::Mixed(_)
            | ArrayElementKind::NullableMixed(_)
            | ArrayElementKind::Int32Number
            | ArrayElementKind::Int64BigInt
            | ArrayElementKind::NullHoles(_)
            | ArrayElementKind::SparseNullableScalar(_)
            | ArrayElementKind::NullableScalar(_)
            | ArrayElementKind::External(_)
            | ArrayElementKind::NullableExternal(_)
            | ArrayElementKind::Vector(_) => Self::Nothing,
            ArrayElementKind::View(_)
            | ArrayElementKind::NullableView(_)
            | ArrayElementKind::List(_)
            | ArrayElementKind::NullableList(_)
            | ArrayElementKind::UndefinedList(_)
            | ArrayElementKind::NullableUndefinedList(_)
            | ArrayElementKind::Promise => return None,
        })
    }
}

/// What a site holds: one field of an object, or the elements of an array together.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Slot {
    Field(FieldId),
    Element,
}

/// A place the whole program shares: one behaviour field or module binding, not one per object.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Static {
    Field(FieldId),
    Module(BindingId),
}

/// The actual storage entrance, not the spelling of a later access.
#[derive(Clone, Copy, PartialEq, Eq)]
enum InitialResidence {
    Host,
    Kept,
    ReadyRoot,
}

/// The closed transferred allocation tree and its historical local names.
pub(crate) struct ExclusiveTree {
    sites: HashSet<Site>,
    pub(crate) names: Vec<BindingId>,
}

#[derive(Clone, Copy)]
enum TreeRoots {
    Typed(ValueType),
    Known,
}

/// A piece of solver state a unit of constraint generation can read; a change to it is what makes
/// the units that read it run again.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Key {
    Local(BindingId),
    This(FunctionId),
    Return(FunctionId),
    /// The delivered value of an async result, not the Promise handle.
    Settled(FunctionId),
    Static(Static),
    Field(Site, Slot),
    Escaped(Site),
    /// What stores through an object this analysis did not build put into a field.
    Foreign(FieldId),
    /// What any owner of an outside-built field holds, in the wire query.
    Union(FieldId),
    /// Any field or `this` set: read by the array-member rule that asks whether a field holds it.
    Fields,
}

/// A Map has identity even where the storage analysis sees only an unknown
/// reference or a pool. Neither projection implies an external receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ReferenceFact {
    External,
    Map(ExprId),
    /// A started Promise may yield any of its producer's returned sites. The
    /// actual call occurrence is not an equality or single-invocation proof.
    Promise {
        call: ExprId,
        producer: FunctionId,
    },
    /// Independent of External: a direct Map projects to top, while the
    /// same Map returned by set projects to the call site in origins mode.
    StorageTop,
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Points {
    /// Storage sites only. Adding Map identities here would let them act as arrays.
    sites: HashSet<Site>,
    sources: HashSet<ReferenceFact>,
}
impl Points {
    fn direct(source: ReferenceFact) -> Self {
        let mut points = Self::default();
        points.sources.extend([source, ReferenceFact::StorageTop]);
        points
    }
    fn unknown() -> Self {
        Self::direct(ReferenceFact::External)
    }

    fn storage_top(&self) -> bool {
        self.sources.contains(&ReferenceFact::StorageTop)
    }

    fn may_alias(&self, other: &Self) -> bool {
        let nonempty = |p: &Self| p.storage_top() || !p.sites.is_empty();
        nonempty(self)
            && nonempty(other)
            && (self.storage_top() || other.storage_top() || !self.sites.is_disjoint(&other.sites))
    }

    fn unknown_contents(&self) -> Self {
        let mut contents = Self::default();
        if self.storage_top() {
            contents = Self::unknown();
        } else if self.sources.contains(&ReferenceFact::External) {
            contents.sources.insert(ReferenceFact::External);
        }
        contents.sites.extend(
            self.sites
                .iter()
                .copied()
                .filter(|site| is_extraction(*site)),
        );
        contents
    }

    /// Observe subsequent uses of an unknown extracted reference without
    /// changing its storage-top classification or making an allocation.
    fn trace_extraction(&mut self, id: ExprId) -> Site {
        let origin = origin(id.0, ORIGIN_EXTRACTION);
        self.sites.insert(origin);
        origin
    }

    fn via_origin(&mut self, site: Site) {
        self.sites.insert(site);
        self.sources.remove(&ReferenceFact::StorageTop);
    }

    // A direct Map has StorageTop even when its identity is fully known.
    fn has_foreign_map_origin(&self) -> bool {
        self.sources.contains(&ReferenceFact::External)
            || !self.sites.is_empty()
            || self.has_promise()
    }

    fn promise_producers(&self) -> impl Iterator<Item = FunctionId> + '_ {
        self.sources.iter().filter_map(|source| match source {
            ReferenceFact::Promise { producer, .. } => Some(*producer),
            ReferenceFact::External | ReferenceFact::Map(_) | ReferenceFact::StorageTop => None,
        })
    }

    fn has_promise(&self) -> bool {
        self.promise_producers().next().is_some()
    }

    fn only_cell_handles(&self) -> bool {
        self.sites.is_empty()
            && self.has_promise()
            && self
                .sources
                .iter()
                .all(|source| !matches!(source, ReferenceFact::Map(_)))
    }

    fn without_promises(mut self) -> Self {
        self.sources
            .retain(|source| !matches!(source, ReferenceFact::Promise { .. }));
        self
    }

    fn map_result(mut self, call: Option<ExprId>) -> Self {
        if self.sites.iter().any(|site| !is_origin(site)) {
            self.sources.insert(ReferenceFact::External);
        }
        self.sites.retain(|site| is_extraction(*site));
        if let Some(id) = call {
            self.via_origin(origin(id.0, ORIGIN_CALL));
        } else {
            self.sources.insert(ReferenceFact::StorageTop);
        }
        self
    }

    fn site(site: Site) -> Self {
        let mut points = Self::default();
        if is_origin(&site) {
            points.sources.insert(ReferenceFact::External);
        }
        points.sites.insert(site);
        points
    }
    fn add(&mut self, other: &Points) -> bool {
        self.add_recording(other, |_| {})
    }
    /// `add`, calling `new_site` for each site `self` did not hold.
    fn add_recording(&mut self, other: &Points, mut new_site: impl FnMut(Site)) -> bool {
        let mut changed = false;
        for &fact in &other.sources {
            if self.sources.insert(fact) {
                if let ReferenceFact::Map(id) = fact {
                    new_site(Site::map(id));
                }
                changed = true;
            }
        }
        for site in &other.sites {
            if self.sites.insert(*site) {
                new_site(*site);
                changed = true;
            }
        }
        changed
    }
    fn union(mut self, other: Points) -> Points {
        self.add(&other);
        self
    }
}

#[derive(Clone, Copy)]
pub struct Config<'a> {
    /// The functions whose bodies are analysed. A call of any other function hands its arguments
    /// to code this module did not see.
    pub reachable: &'a HashSet<FunctionId>,
    /// The shapes whose objects are tracked. An object of any other shape is unknown.
    pub shapes: &'a HashSet<ShapeId>,
    /// The functions code outside `reachable` can start: their parameters hold anything.
    pub external: &'a HashSet<FunctionId>,
    /// Retained or otherwise uncalled bodies need an unknown parameter seed
    /// without claiming that an outside caller can receive their return.
    pub unknown_inputs: Option<&'a HashSet<FunctionId>>,
    /// Calls that hand their arguments over: no name for them survives in the caller (not the
    /// argument expression alone, also no alias), so passing them to code this analysis does not
    /// follow shares nothing. Flows into callees it does follow are kept. A caller that cannot
    /// show that must leave the call out. Why an input and not derived: "no later use" is a liveness fact
    /// of the structured body, which does not belong in a points-to analysis.
    pub handed: &'a HashSet<ExprId>,
    /// Answer may-alias for the whole program: follow what behaviour fields and module bindings
    /// hold (initialisers included), what `slice`, `concat` and the receiver-returning list
    /// operations build, and every argument of a call even where the value is already shared.
    /// Off, those read as an unknown object, which is all a consumer that refuses shared state
    /// needs.
    pub aliasing: bool,
    pub array_members: ArrayMembers,
    /// Whether what a behaviour field's or module binding's initialiser builds stays inside the
    /// behaviour until something stores it elsewhere or another behaviour reads the field. Off,
    /// an initialiser's value counts as shared. Why a choice: a consumer that refuses shared
    /// state wants the initialiser to count, while one that only reads a table the behaviour
    /// builds for itself needs it not to. A serialized or synced field is never private: the
    /// inspector or the network can replace its value. Needs `aliasing`.
    pub private_statics: bool,
}

/// The one configuration for questions about the whole program: every function analysed, behaviour
/// fields and the fields of every object layout followed. Why every layout: an object of a layout
/// left out reads as an unknown value, and so does every array one of its fields holds. Why
/// `Private` members: `grid_rows` needs them to leave an array private, and for the other
/// consumers they only make the answer more precise. The parameters of a constructor stay unknown:
/// `open_functions` counts it as entered from outside.
pub struct WholeProgram {
    reachable: HashSet<FunctionId>,
    shapes: HashSet<ShapeId>,
    external: HashSet<FunctionId>,
    handed: HashSet<ExprId>,
}

impl WholeProgram {
    pub fn of(program: &Program) -> Self {
        Self {
            reachable: program.functions.keys().copied().collect(),
            shapes: program.objects.shapes.keys().copied().collect(),
            external: crate::call_graph::open_functions(program),
            handed: HashSet::default(),
        }
    }

    pub fn config(&self) -> Config<'_> {
        Config {
            reachable: &self.reachable,
            shapes: &self.shapes,
            external: &self.external,
            unknown_inputs: None,
            handed: &self.handed,
            aliasing: true,
            array_members: ArrayMembers::Private,
            private_statics: true,
        }
    }
}

/// Whether `push`, `pop`, `shift`, `unshift`, `slice`, `splice`, `indexOf`, `includes`,
/// `lastIndexOf` and `join` leave the array they are called on private. Why a choice: a caller
/// that only asks whether another name can reach the array wants them to, while the async
/// budget's effect rules treat such a call on an array a field holds as a shared effect and rely
/// on it counting as sharing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArrayMembers {
    Share,
    Private,
    /// Private for an array that no field, element or `this` holds, sharing otherwise.
    PrivateOutsideFields,
}

/// How something changes an array after it was built.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WriteKind {
    /// `a[i] = v`, which replaces an element or, past the end, grows a scalar array.
    Store,
    /// `push` or `unshift`: the array only grows.
    Push,
    /// `pop`, `shift` or `splice`: elements leave.
    Shrink,
    /// `fill`, which puts its first operand into positions the array already has.
    Fill,
    /// Elements change in a way this module does not follow.
    Unknown,
}

/// A name that lasts as long as its owner and can keep an array.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Name {
    /// One field, in whichever object holds it.
    ObjectField(FieldId),
    BehaviorField(FieldId),
    Module(BindingId),
    /// A local or a parameter.
    Local(BindingId),
}

/// An array this analysis built, and what changes it.
#[derive(Clone)]
pub struct ArraySite {
    /// The expression that builds it.
    pub expr: ExprId,
    /// The array operands of the changes, by kind.
    pub writes: Vec<(ExprId, WriteKind)>,
}

/// An allocation held by one persistent name and optionally by locals.
pub(crate) struct NamedArraySite {
    pub array: ArraySite,
    pub local_aliases: Vec<BindingId>,
    /// Every allocation in its closed choice component. A holder of one site
    /// never becomes a second persistent owner of another site.
    pub choices: Option<Arc<ArrayNameChoices>>,
}

/// Distinct allocations selected by closed local holders, all with the same
/// write operands. Physical layout compatibility remains a consumer proof.
pub(crate) struct ArrayNameChoices {
    pub representative: ExprId,
    pub origins: HashSet<ExprId>,
    pub owners: HashMap<FieldId, ExprId>,
}

type ExecutionContext = (FunctionId, Vec<StmtId>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum OwnershipMode {
    Ordinary,
    ExclusiveTree,
}

struct Holders {
    named: HashMap<Site, Option<Vec<Name>>>,
    held: HashMap<Name, Points>,
}

pub struct Escape {
    /// Present only while solving a batch; projected before the answer leaves the solver.
    lane: Option<tagged::Lane>,
    reachable: HashSet<FunctionId>,
    /// Closed ordinary array result carriers whose actual settled sites are followed.
    async_arrays: HashSet<FunctionId>,
    shapes: HashSet<ShapeId>,
    /// The functions whose `this` is the object a call or construction names.
    receivers: HashSet<FunctionId>,
    handed: HashSet<ExprId>,
    aliasing: bool,
    private_statics: bool,
    ownership_mode: OwnershipMode,
    /// Set once a solve that judges a tree has run (`carried.rs`).
    carried: carried::Carried,
    /// What an async function returns is read by nothing (see `analyze_unread_results`).
    results_unread: bool,
    /// The locals each function declares, when returning one gives the caller the unknown value
    /// and records nothing about it (see `analyze_names`).
    ends_with_return: HashSet<(FunctionId, BindingId)>,
    clone_sites: HashMap<FunctionId, context_clones::Site>,
    /// The places only the behaviour itself can replace the value of.
    kept: HashSet<Static>,
    /// The functions code outside the analysis can start, whose results it receives.
    external: HashSet<FunctionId>,
    unknown_inputs: HashSet<FunctionId>,
    /// Whether the arrays code outside the program supplies get a site each (see `origin`).
    origins: bool,
    /// Follow Map values in their owners' element slots for private array queries.
    /// Storage still requires the global pool, including unknown and foreign owners.
    container_values: bool,
    /// Track retention of received trees independently of static-storage eligibility.
    checking_received: bool,
    /// With `origins`: what every object holds in each field together, which is what a read of the
    /// field through any owner can give.
    field_union: HashMap<FieldId, Points>,
    statics: HashMap<Static, Points>,
    array_members: ArrayMembers,
    /// The loops each allocation sits in, outermost first, with the function that holds it.
    contexts: HashMap<ExprId, ExecutionContext>,
    /// Exact checked fields whose values cannot name an allocation, even on a foreign owner.
    scalar_object_fields: Arc<HashSet<(ShapeId, FieldId)>>,
    /// An allocation of an array whose elements cannot name other objects.
    scalar_arrays: HashSet<ExprId>,
    /// A native array, list or typed array shares the array site model,
    /// but never the ordinary array's length and presence storage.
    other_storage: HashSet<ExprId>,
    /// For each site, the expressions that store it into a slot and their execution
    /// contexts: one slot entry cannot tell one store from two.
    stores: HashMap<Site, HashMap<ExprId, ExecutionContext>>,
    locals: HashMap<BindingId, Points>,
    this: HashMap<FunctionId, Points>,
    returns: HashMap<FunctionId, Points>,
    settled: HashMap<FunctionId, Points>,
    fields: HashMap<(Site, Slot), Points>,
    /// Everything a read this analysis does not follow can name, with all it holds, except a
    /// result that `results_unread` or `ends_with_return` leaves out. The pools below only say
    /// which kind of read gives a site back, and hold nothing that is not here.
    escaped: HashSet<Site>,
    /// The sites handed to something that may keep a reference and give it back from a later
    /// read, as opposed to one that only reads them or stores them in a field of its own.
    retained: HashSet<Site>,
    /// The sites handed to the pools a read of unknown origin draws from (see `consume_pool`).
    pooled_in: HashSet<Site>,
    /// The sites put into a map, which any read of a map can give back.
    map_in: HashSet<Site>,
    /// The sites stored into an array this analysis does not follow.
    elements_in: HashSet<Site>,
    /// The expressions whose value such a store takes.
    stored_values: HashSet<ExprId>,
    /// The sites a `throw` raises and a promise settles with.
    exception_in: HashSet<Site>,
    promise_in: HashSet<Site>,
    /// What stores through an object this analysis did not build put into each field: a read of
    /// that field through such an object can give it back.
    foreign_fields: HashMap<FieldId, Points>,
    /// The sites each site holds in some slot, kept beside `fields` so closing needs no scan.
    held_sites: HashMap<Site, Vec<Site>>,
    /// Sites that escaped or gained a held site since `close` last expanded them.
    frontier: Vec<Site>,
    /// Foreign writes can outlive the publishing call. Unlike an ordinary
    /// escape, they are writes even if no local writer was ever observed.
    foreign_writable: HashSet<Site>,
    /// The sites whose elements or fields something replaces or removes after they were built.
    written: HashSet<Site>,
    /// With `analyze_parameters`: the parameters of one call receive the array of another.
    parameter_edges: Option<HashSet<(BindingId, BindingId)>>,
    /// What changed each such site: the array operand of the change and how.
    writes: HashMap<Site, HashSet<(ExprId, WriteKind)>>,
    /// The functions that perform the changes of `written`, by site.
    write_functions: HashMap<Site, HashSet<FunctionId>>,
    /// The functions that write an object (`true`) or an array through a
    /// value this analysis does not follow.
    unnamed_writes: HashSet<(FunctionId, bool)>,
    /// While solving, what the unit being generated reads. Why a lock: the finished analysis is
    /// shared between threads, and a read through `&self` has to record into it.
    recording: bool,
    reads: Mutex<Vec<Key>>,
    /// The state that changed since the solver last looked.
    dirty: Vec<Key>,
    /// How many units were executed, counting every rerun.
    runs: usize,
}

impl Escape {
    /// The may-alias answer for the configuration of `WholeProgram`.
    pub fn whole_program(program: &Program) -> Self {
        EscapePlan::new(program).analyze(&WholeProgram::of(program).config())
    }

    pub fn analyze(program: &Program, config: &Config<'_>) -> Self {
        Self::build(program, config, false, None)
    }

    /// `analyze` that names each array code outside the program supplies: the arguments of the
    /// functions it starts and what a host call answers.
    /// Why sites and not the unknown value: a consumer asking which names can reach what crosses a
    /// boundary must tell one outside array from another, and the unknown value joins them all.
    /// An outside array is shared, and answers to every question as an escaped array.
    pub fn analyze_origins(program: &Program, config: &Config<'_>) -> Self {
        Self::build(program, config, true, None)
    }

    /// The semantic run follows constructor arguments and defaults. Seeding a
    /// called constructor as external as well would invent foreign elements in
    /// an otherwise empty container. Field/persistent bootstrap calls are
    /// separate from event and module roots, but their actual arguments flow
    /// through this same transfer program. Keep uncalled, omitted and implicit
    /// entries open.
    pub(crate) fn container_values(
        &self,
        program: &Program,
        calls: &crate::call_graph::Analysis,
    ) -> Self {
        let dispatch =
            calls.closed_lowered_dispatch_members(program, |id| self.reachable.contains(&id));
        let mut external = crate::call_graph::open_functions_following_new(program);
        external.retain(|id| !dispatch.contains(id));
        let initialised = std::cell::OnceCell::new();
        let open = |id: &FunctionId| {
            !dispatch.contains(id)
                && program.functions.get(id).is_some_and(|function| {
                    function.kind != CallableKind::Constructor
                        || (!calls.entry_reachable(*id)
                            && !initialised
                                .get_or_init(|| {
                                    calls.reachable_from_initialisers(|id| {
                                        self.reachable.contains(&id)
                                    })
                                })
                                .contains(id))
                })
        };
        external.extend(self.external.iter().copied().filter(open));
        let unknown_inputs = self.unknown_inputs.iter().copied().filter(open).collect();
        let config = Config {
            reachable: &self.reachable,
            shapes: &self.shapes,
            external: &external,
            unknown_inputs: Some(&unknown_inputs),
            handed: &self.handed,
            aliasing: self.aliasing,
            array_members: self.array_members,
            private_statics: self.private_statics,
        };
        let mut escape = Self::seed(program, &config, false, None);
        escape.container_values = true;
        escape.solve(program, &config);
        escape
    }

    /// Map identities are separate from storage sites. Keep the known owners
    /// even for a mixed receiver so a foreign write invalidates each pool.
    pub(crate) fn map_owners(&self, function: FunctionId, receiver: &Expr) -> (Vec<ExprId>, bool) {
        self.owners_of(self.points(function, receiver))
    }

    pub(crate) fn module_map_owners(&self, binding: BindingId) -> (Vec<ExprId>, bool) {
        self.owners_of(self.read_static(Static::Module(binding)))
    }

    fn owners_of(&self, points: Points) -> (Vec<ExprId>, bool) {
        let mut closed = self.container_values && !points.has_foreign_map_origin();
        let mut owners = Vec::new();
        for source in points.sources {
            if let ReferenceFact::Map(id) = source {
                closed &= !self.is_escaped(&Site::map(id));
                owners.push(id);
            }
        }
        (owners, closed)
    }

    fn map_values(&self, owner: Points) -> Points {
        let mut values = Points::default();
        if owner.has_foreign_map_origin() {
            values = owner.unknown_contents();
            values.add(&Points::unknown());
        }
        for source in owner.sources {
            if let ReferenceFact::Map(id) = source {
                let site = Site::map(id);
                if self.is_escaped(&site) {
                    values.add(&Points::unknown());
                }
                if let Some(held) = self.held_points(site, Slot::Element) {
                    values.add(&held);
                }
            }
        }
        values
    }

    /// `analyze` for the question what else holds a value while the async invocation that built
    /// it still runs: what an async function returns reaches its readers only after it ends, so
    /// nothing they do with it counts. The answer says nothing about a value an invocation got
    /// from another one.
    pub fn analyze_unread_results(program: &Program, config: &Config<'_>) -> Self {
        let mut escape = Self::seed(program, config, false, None);
        escape.results_unread = true;
        escape.solve(program, config);
        escape
    }

    /// `whole_program` for the question what a name holds alone while the activation that
    /// declares it runs: a function that returns its own local ends that activation, so what the
    /// caller then does with the array is no second name for it. The caller reads the unknown
    /// value there, so nothing is claimed about it.
    pub(crate) fn analyze_names(program: &Program) -> Self {
        let mut declared = HashSet::default();
        for (id, function) in &program.functions {
            for statement in &function.body.statements {
                let definitions = Definitions::of_statement(statement);
                declared.extend(definitions.iter().map(|d| (*id, d.binding.id)));
            }
        }
        EscapePlan::new(program).whole_program_ending(declared)
    }

    /// `analyze_origins` for the question which array parameters nothing changes (see
    /// `unchanged_parameters`): every function in `external` gives its array parameters a site of
    /// its own, and a call passes on what it passes by an edge between the two parameters, not by
    /// the site. Why not the site: a chain of n calls would give the parameter at depth k a
    /// set of k sites, n squared in all.
    pub fn analyze_parameters(program: &Program, config: &Config<'_>) -> Self {
        let mut escape = Self::seed(program, config, true, None);
        escape.parameter_edges = Some(HashSet::default());
        escape.solve(program, config);
        escape
    }

    /// `analyze` for what another behaviour's method receives in `parameters`: each gets a tree of
    /// sites of its own, one for the value and one for each object and array its type holds. The
    /// answer also lists each tree, or `None` where the type holds something a site does not
    /// stand for.
    pub(crate) fn analyze_received(
        program: &Program,
        config: &Config<'_>,
        parameters: &[&Parameter],
    ) -> (Self, Vec<Option<Vec<Site>>>) {
        let mut escape = Self::seed(program, config, false, None);
        escape.checking_received = true;
        let trees = parameters
            .iter()
            .map(|parameter| {
                let mut sites = Vec::new();
                let root = escape.received(
                    program,
                    parameter.binding,
                    Held::of(&parameter.ty)?,
                    &mut Vec::new(),
                    &mut sites,
                )?;
                if let Some(root) = root {
                    // Why not also the unknown value `seed` gave it as a method outside code
                    // starts: the tree is what outside code sends.
                    escape.locals.remove(&parameter.binding);
                    escape.flow_local(parameter.binding, &Points::site(root));
                }
                Some(sites)
            })
            .collect();
        escape.solve(program, config);
        (escape, trees)
    }

    /// The site for one value of a received tree, with those below it. `Some(None)` is a value
    /// that names no object, and `None` one this cannot stand for.
    fn received(
        &mut self,
        program: &Program,
        binding: BindingId,
        held: Held,
        above: &mut Vec<ShapeId>,
        sites: &mut Vec<Site>,
    ) -> Option<Option<Site>> {
        if let Held::Nothing = held {
            return Some(None);
        }
        let site = Site {
            expr: ExprId(binding.0),
            part: RECEIVED + u32::try_from(sites.len()).ok()?,
            kind: SiteKind::aggregate(matches!(held, Held::Object(_))),
        };
        sites.push(site);
        match held {
            Held::Object(shape) => {
                if above.contains(&shape) {
                    return None;
                }
                above.push(shape);
                for field in program.objects.shapes.get(&shape)? {
                    let held = match field {
                        ReadyField::Scalar(_) => continue,
                        ReadyField::Object(child) => Held::Object(child.shape),
                        ReadyField::ConstructedValue { ty, .. } => Held::of(ty)?,
                    };
                    if let Some(child) = self.received(program, binding, held, above, sites)? {
                        self.flow_field(site, Slot::Field(field.identity()), &Points::site(child));
                    }
                }
                above.pop();
            }
            Held::Array(element) => {
                let held = Held::element(element)?;
                if let Some(child) = self.received(program, binding, held, above, sites)? {
                    self.flow_field(site, Slot::Element, &Points::site(child));
                }
            }
            Held::Leaf | Held::Nothing => {}
        }
        Some(Some(site))
    }

    /// Whether something keeps or changes a part of `tree`, which `function` received: it reaches
    /// what this analysis does not follow or what outlives the call, it is part of what
    /// `function` returns, or a field, an element or a length of it is written.
    pub(crate) fn keeps_or_changes(&self, function: FunctionId, tree: &[Site]) -> bool {
        let mut out = self.escaped.clone();
        let mut pending: Vec<Site> = self
            .returns
            .get(&function)
            .into_iter()
            .chain(self.settled.get(&function))
            .flat_map(|returned| returned.sites.iter().copied())
            .collect();
        while let Some(site) = pending.pop() {
            if out.insert(site) {
                pending.extend(self.storage_children(&site).copied());
            }
        }
        tree.iter()
            .any(|site| out.contains(site) || self.written.contains(site))
    }

    /// Whether a function of `scope` may write what exists outside one call of them and could
    /// be the original of `tree`: an unknown value, or a site something holds or is handed. Only
    /// an object can be the original of an object of the tree, and an array of an array.
    pub(crate) fn writes_shared(&self, scope: &HashSet<FunctionId>, tree: &[Site]) -> bool {
        let part_of = |object: bool| tree.iter().any(|site| site.is_object() == object);
        if self
            .unnamed_writes
            .iter()
            .any(|(function, object)| part_of(*object) && scope.contains(function))
        {
            return true;
        }
        self.write_functions.iter().any(|(site, writers)| {
            part_of(site.is_object())
                && self.escaped.contains(site)
                && writers.iter().any(|writer| scope.contains(writer))
        })
    }

    fn build(
        program: &Program,
        config: &Config<'_>,
        origins: bool,
        plan: Option<&EscapePlan<'_>>,
    ) -> Self {
        let mut escape = Self::seed(program, config, origins, None);
        if let Some(plan) = plan {
            plan.solve(&mut escape, config);
        } else {
            escape.solve(program, config);
        }
        escape
    }

    fn checked_scalar_object_fields(objects: &Objects) -> HashSet<(ShapeId, FieldId)> {
        let mut scalar_fields = HashSet::default();
        let mut fields_in_shape = HashMap::default();
        for (&shape, fields) in &objects.shapes {
            for field in fields {
                let is_scalar = !matches!(field, ReadyField::Object(_))
                    && field
                        .writable_value()
                        .is_ok_and(|(ty, _)| matches!(ty.payload, Some(PayloadKind::Scalar(_))));
                // A layout that lists the field more than once is not an unambiguous
                // source of its type. Do not rely on the order of conflicting entries.
                fields_in_shape
                    .entry(field.identity())
                    .and_modify(|unique_scalar| *unique_scalar = false)
                    .or_insert(is_scalar);
            }
            scalar_fields.extend(
                fields_in_shape
                    .drain()
                    .filter_map(|(field, unique_scalar)| unique_scalar.then_some((shape, field))),
            );
        }
        scalar_fields
    }

    fn seed(
        program: &Program,
        config: &Config<'_>,
        origins: bool,
        lane: Option<tagged::Lane>,
    ) -> Self {
        let receivers = config
            .reachable
            .iter()
            .copied()
            .filter(|id| {
                let function = &program.functions[id];
                // Why not every constructor and method: an object of an untracked shape has no
                // site, so no points would read as "no object" rather than as an unknown one.
                !function.is_async
                    && matches!(
                        function.kind,
                        CallableKind::Constructor | CallableKind::ObjectMethod
                    )
                    && function
                        .object_shape
                        .is_some_and(|shape| config.shapes.contains(&shape))
            })
            .collect();
        let mut escape = Self {
            lane,
            reachable: config.reachable.clone(),
            async_arrays: config
                .reachable
                .iter()
                .copied()
                .filter(|id| {
                    let function = &program.functions[id];
                    function.is_async
                        && config.aliasing
                        && !origins
                        && matches!(function.return_kind, ReturnKind::Value(ty)
                            if matches!(ty.payload, Some(PayloadKind::Array(_))))
                })
                .collect(),
            shapes: config.shapes.clone(),
            receivers,
            handed: config.handed.clone(),
            aliasing: config.aliasing,
            private_statics: config.private_statics && config.aliasing,
            ownership_mode: OwnershipMode::Ordinary,
            results_unread: false,
            ends_with_return: HashSet::default(),
            carried: carried::Carried::default(),
            clone_sites: HashMap::default(),
            external: config.external.clone(),
            unknown_inputs: config.unknown_inputs.cloned().unwrap_or_default(),
            kept: program
                .fields
                .iter()
                .filter(|field| !field.host_writable())
                .map(|field| Static::Field(field.identity))
                .chain(
                    program
                        .modules
                        .iter()
                        .map(|module| Static::Module(module.binding.id)),
                )
                .collect(),
            origins,
            container_values: false,
            checking_received: false,
            parameter_edges: None,
            field_union: HashMap::default(),
            statics: HashMap::default(),
            array_members: config.array_members,
            contexts: HashMap::default(),
            scalar_object_fields: Arc::new(if !origins {
                Self::checked_scalar_object_fields(&program.objects)
            } else {
                HashSet::default()
            }),
            scalar_arrays: HashSet::default(),
            other_storage: HashSet::default(),
            stores: HashMap::default(),
            locals: HashMap::default(),
            this: HashMap::default(),
            returns: HashMap::default(),
            settled: HashMap::default(),
            fields: HashMap::default(),
            escaped: HashSet::default(),
            retained: HashSet::default(),
            pooled_in: HashSet::default(),
            map_in: HashSet::default(),
            elements_in: HashSet::default(),
            stored_values: HashSet::default(),
            exception_in: HashSet::default(),
            promise_in: HashSet::default(),
            foreign_fields: HashMap::default(),
            held_sites: HashMap::default(),
            frontier: Vec::new(),
            foreign_writable: HashSet::default(),
            written: HashSet::default(),
            writes: HashMap::default(),
            write_functions: HashMap::default(),
            unnamed_writes: HashSet::default(),
            recording: false,
            reads: Mutex::new(Vec::new()),
            dirty: Vec::new(),
            runs: 0,
        };
        for id in config.external.iter().chain(
            config
                .unknown_inputs
                .into_iter()
                .flatten()
                .filter(|id| !config.external.contains(id)),
        ) {
            if escape.reachable.contains(id) {
                for parameter in &program.functions[id].parameters {
                    // An externally supplied scalar is not a known value, but its
                    // checked carrier cannot point to any allocation. The origin
                    // analysis still follows inputs for its separate purpose.
                    if !escape.origins
                        && matches!(parameter.ty.payload, Some(PayloadKind::Scalar(_)))
                    {
                        continue;
                    }
                    let points = if escape.origins && has_origin(&parameter.ty) {
                        Points::site(origin(parameter.binding.0, ORIGIN_PARAMETER))
                    } else {
                        Points::unknown()
                    };
                    escape.flow_local(parameter.binding, &points);
                }
            }
        }
        if config.aliasing && !escape.origins {
            // Such a field can hold a value supplied by the host even without a runtime
            // initializer. Do not let an empty points-to set prove it has no reference.
            for field in &program.fields {
                if field.host_writable() {
                    escape.flow_static(Static::Field(field.identity), &Points::unknown());
                }
            }
        }
        if escape.origins {
            // Unlike a local literal, a replacement allocated in the peer
            // has no expression here. Feed its ordinary field origin into
            // the same points-to union as all locally held alternatives.
            for place in program.peer_arrays() {
                let site = peer_origin(place);
                match place {
                    PeerArray::Slot(field) => {
                        escape.flow_foreign(field, &Points::site(site));
                        escape.publish(site);
                    }
                    // With the inputs that are no such array, below.
                    PeerArray::Input(_) => {}
                }
            }
            if let Some(exports) = &program.behaviour_export_abi {
                for &field in &exports.foreign_inputs {
                    let site = origin(field.0, ORIGIN_STATIC);
                    escape.flow_static(Static::Field(field), &Points::site(site));
                    escape.publish(site);
                }
            }
            // Code outside the program sets a serialized or synced field before any code of the
            // program runs.
            // Why not a scalar field: its checked carrier cannot point to any allocation, so a
            // site there names no array and only travels along every call that passes the value.
            for field in &program.fields {
                if field.host_writable()
                    && !matches!(field.ty.payload, Some(PayloadKind::Scalar(_)))
                {
                    escape.flow_static(
                        Static::Field(field.identity),
                        &Points::site(origin(field.identity.0, ORIGIN_STATIC)),
                    );
                }
            }
        }
        escape
    }

    /// A site that escapes takes everything it holds with it.
    /// Why a worklist over `frontier`: only a site that escaped or gained a held site since the
    /// last call can add anything, so the cost follows the changes and not the whole state.
    fn close(&mut self) {
        while let Some(site) = self.frontier.pop() {
            if let Some(held) = self.held_sites.get(&site) {
                for inner in held.clone() {
                    if self.foreign_writable.contains(&site) {
                        self.publish(inner);
                    } else {
                        self.escape_site(inner);
                    }
                }
            }
        }
    }

    fn publish(&mut self, site: Site) {
        if self.foreign_writable.insert(site) {
            self.record_write(site);
            // A previously escaped site may have been expanded before the
            // publishing edge was discovered. Revisit it exactly once.
            if self.is_escaped(&site) {
                self.frontier.push(site);
            } else {
                self.escape_site(site);
            }
        }
    }

    fn storage_children(&self, site: &Site) -> impl Iterator<Item = &Site> {
        self.held_sites
            .get(site)
            .into_iter()
            .flatten()
            .filter(|s| s.kind != SiteKind::Map)
    }

    fn escape_site(&mut self, site: Site) {
        if match &mut self.lane {
            Some(lane) => lane.escape(site),
            None => self.escaped.insert(site),
        } {
            self.frontier.push(site);
            self.dirty.push(Key::Escaped(site));
        }
    }

    fn note(&self, key: Key) {
        if self.recording {
            self.reads
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(key);
        }
    }
    fn points_entry(&mut self, key: Key) -> &mut Points {
        match key {
            Key::Local(id) => self.locals.entry(id).or_default(),
            Key::This(id) => self.this.entry(id).or_default(),
            Key::Return(id) => self.returns.entry(id).or_default(),
            Key::Settled(id) => self.settled.entry(id).or_default(),
            Key::Static(place) => self.statics.entry(place).or_default(),
            Key::Field(site, slot) => self.fields.entry((site, slot)).or_default(),
            Key::Foreign(field) => self.foreign_fields.entry(field).or_default(),
            Key::Union(field) => self.field_union.entry(field).or_default(),
            Key::Escaped(_) | Key::Fields => unreachable!("not a points-to key"),
        }
    }

    fn read_points(&self, key: Key) -> Option<Cow<'_, Points>> {
        self.note(key);
        if let Some(lane) = &self.lane {
            return lane.get(key).map(Cow::Owned);
        }
        match key {
            Key::Local(id) => self.locals.get(&id),
            Key::This(id) => self.this.get(&id),
            Key::Return(id) => self.returns.get(&id),
            Key::Settled(id) => self.settled.get(&id),
            Key::Static(place) => self.statics.get(&place),
            Key::Field(site, slot) => self.fields.get(&(site, slot)),
            Key::Foreign(field) => self.foreign_fields.get(&field),
            Key::Union(field) => self.field_union.get(&field),
            Key::Escaped(_) | Key::Fields => unreachable!("not a points-to key"),
        }
        .map(Cow::Borrowed)
    }

    fn add_points(&mut self, key: Key, points: &Points) -> bool {
        let changed = match &mut self.lane {
            Some(lane) => lane.add(key, points, |_| {}),
            None => self.points_entry(key).add(points),
        };
        if changed {
            self.dirty.push(key);
        }
        changed
    }

    fn local_points(&self, id: BindingId) -> Points {
        self.read_points(Key::Local(id))
            .map(Cow::into_owned)
            .unwrap_or_default()
    }

    fn held_points(&self, site: Site, slot: Slot) -> Option<Cow<'_, Points>> {
        self.read_points(Key::Field(site, slot))
    }

    /// Whether code outside the analysis reaches the site: it was handed out, or it is one that
    /// code outside the program supplied.
    fn is_escaped(&self, site: &Site) -> bool {
        if is_origin(site) {
            return true;
        }
        self.observed_escape(site)
    }

    /// Unlike the external-origin default, a concrete observation records
    /// an actual consumer of this origin and is a fixed-point dependency.
    fn observed_escape(&self, site: &Site) -> bool {
        self.note(Key::Escaped(*site));
        match &self.lane {
            Some(lane) => lane.is_escaped(site),
            None => self.escaped.contains(site),
        }
    }

    fn record_write(&mut self, site: Site) {
        self.written.insert(site);
        if is_extraction(site) {
            self.escape_site(site);
        }
    }

    fn flow_local(&mut self, id: BindingId, points: &Points) {
        self.add_points(Key::Local(id), points);
    }

    fn flow_this(&mut self, function: FunctionId, points: &Points) {
        if self.add_points(Key::This(function), points) {
            self.dirty.push(Key::Fields);
        }
    }

    fn flow_static(&mut self, place: Static, points: &Points) {
        let points = self.cell_storage(points);
        self.add_points(Key::Static(place), &points);
    }

    fn read_static(&self, place: Static) -> Points {
        if self.aliasing {
            self.read_points(Key::Static(place))
                .map(Cow::into_owned)
                .unwrap_or_default()
        } else {
            Points::unknown()
        }
    }

    fn flow_return(&mut self, function: FunctionId, points: &Points) {
        self.add_points(Key::Return(function), points);
    }

    fn tracks_settled(&self, function: FunctionId) -> bool {
        !self.results_unread && self.async_arrays.contains(&function)
    }

    fn settled_result(&self, function: FunctionId) -> Option<Points> {
        self.tracks_settled(function).then(|| {
            self.read_points(Key::Settled(function))
                .map(Cow::into_owned)
                .unwrap_or_default()
        })
    }

    fn settled_handles(&self, handles: &Points) -> Option<Points> {
        if !handles.has_promise() {
            return None;
        }
        let mut result = Points::default();
        if !handles.only_cell_handles() || handles.sources.contains(&ReferenceFact::External) {
            // An await can also return a selected non-cell operand unchanged. Do not lose
            // those sites merely because another alternative is a known started cell.
            result.add(&handles.clone().without_promises().union(Points::unknown()));
        }
        for producer in handles.promise_producers() {
            result.add(
                &self
                    .settled_result(producer)
                    .unwrap_or_else(Points::unknown),
            );
        }
        Some(result)
    }

    fn publish_promises(&mut self, points: &Points) {
        for producer in points.promise_producers() {
            if let Some(settled) = self.settled_result(producer) {
                self.publish_settled(&settled);
            }
        }
    }

    /// Cell handles stored outside a tracked lexical name are not followed.
    /// The underlying sites must become shared before the handle fact is lost.
    fn cell_storage<'a>(&mut self, points: &'a Points) -> Cow<'a, Points> {
        if points.has_promise() {
            self.publish_promises(points);
            Cow::Owned(points.clone().without_promises().union(Points::unknown()))
        } else {
            Cow::Borrowed(points)
        }
    }

    fn publish_settled(&mut self, points: &Points) {
        self.consume(points);
        self.pool_promise(points);
    }

    fn flow_settled(&mut self, function: FunctionId, points: &Points) {
        // An ordinary array site cannot be a thenable waiting to adopt another value.
        // A different/unknown source has no such receipt; keep the old publication.
        let direct = points.sources.is_empty()
            && points.sites.iter().all(|site| {
                site.kind == SiteKind::Array && !self.other_storage.contains(&site.expr)
            });
        if !direct || self.external.contains(&function) || self.unknown_inputs.contains(&function) {
            self.publish_settled(points);
        }
        let unknown = Points::unknown();
        self.add_points(
            Key::Settled(function),
            if direct { points } else { &unknown },
        );
    }

    fn flow_stored(
        &mut self,
        site: Site,
        slot: Slot,
        points: &Points,
        store: ExprId,
        function: FunctionId,
        loops: &[StmtId],
    ) {
        for child in &points.sites {
            self.stores
                .entry(*child)
                .or_default()
                .insert(store, (function, loops.to_vec()));
        }
        self.flow_field(site, slot, points);
    }
    fn flow_foreign(&mut self, field: FieldId, points: &Points) {
        let points = self.cell_storage(points);
        self.add_points(Key::Foreign(field), &points);
    }

    fn flow_field(&mut self, site: Site, slot: Slot, points: &Points) {
        let points = self.cell_storage(points);
        let points = points.as_ref();
        if self.origins
            && let Slot::Field(field) = slot
        {
            self.add_points(Key::Union(field), points);
        }
        let record = |inner| self.held_sites.entry(site).or_default().push(inner);
        let changed = match &mut self.lane {
            Some(lane) => lane.add(Key::Field(site, slot), points, record),
            None => self
                .fields
                .entry((site, slot))
                .or_default()
                .add_recording(points, record),
        };
        if changed {
            self.dirty.push(Key::Field(site, slot));
            self.dirty.push(Key::Fields);
        }
        if self.is_escaped(&site) && self.held_sites.contains_key(&site) {
            self.frontier.push(site);
        }
    }

    fn field_holds(&self, points: &Points) -> bool {
        match &self.lane {
            Some(lane) => lane.field_holds(points),
            None => self
                .this
                .values()
                .chain(self.fields.values())
                .any(|held| points.sites.iter().any(|site| held.sites.contains(site))),
        }
    }
    /// The value is handed to something this analysis does not follow.
    fn consume(&mut self, points: &Points) {
        self.consume_kept(points);
        self.retain(points);
    }
    /// `consume` for a value handed to a host call that keeps it, a promise, a `throw` or an
    /// array this analysis does not follow: the pool a later read of any of them draws from.
    fn consume_pool(&mut self, points: &Points) {
        self.consume(points);
        self.pool(points);
    }
    /// What a promise settles with: the unknown value, or with `origins` the one site that
    /// stands for every promise.
    fn unknown_promise(&self) -> Points {
        if self.origins {
            Points::site(origin(0, ORIGIN_PROMISE))
        } else {
            Points::unknown()
        }
    }
    fn pool_exception(&mut self, points: &Points) {
        for site in &points.sites {
            self.exception_in.insert(*site);
        }
    }
    fn pool_promise(&mut self, points: &Points) {
        for site in &points.sites {
            self.promise_in.insert(*site);
        }
    }
    fn pool_elements(&mut self, points: &Points) {
        for site in &points.sites {
            self.elements_in.insert(*site);
        }
    }
    fn pool_map(&mut self, points: &Points) {
        for site in &points.sites {
            self.map_in.insert(*site);
        }
    }
    fn pool(&mut self, points: &Points) {
        for site in &points.sites {
            self.pooled_in.insert(*site);
        }
    }
    fn retain(&mut self, points: &Points) {
        if self.container_values {
            for &source in &points.sources {
                if let ReferenceFact::Map(id) = source {
                    self.retained.insert(Site::map(id));
                }
            }
        }
        for site in &points.sites {
            self.retained.insert(*site);
        }
    }
    /// `consume` for a value the receiver reads or compares and does not keep: it is shared
    /// but no read can give it back.
    fn consume_kept(&mut self, points: &Points) {
        self.publish_promises(points);
        for &source in &points.sources {
            if let ReferenceFact::Map(id) = source {
                self.escape_site(Site::map(id));
            }
        }
        for site in &points.sites {
            self.escape_site(*site);
        }
    }

    /// Code outside this analysis can store into a site that escaped, so what it holds is
    /// not only what this analysis saw flow in.
    fn reachable_by_others(&self, owner: &Points) -> bool {
        owner.sites.iter().any(|site| self.is_escaped(site))
    }

    /// Whether a `slice`, `concat` or `Array.from` of private arrays is an array of its own that holds what the source
    /// holds, and not something this analysis does not know.
    fn slice_is_site(&self) -> bool {
        self.array_members == ArrayMembers::Private
    }

    /// Whether the fresh array a copying call answers is a site. Why only the semantic container
    /// solve for a call that also takes elements out of its receiver: the other solves send
    /// what was removed to the unknown pool.
    fn copy_is_site(&self, host: &HostCall) -> bool {
        self.slice_is_site()
            && copies_elements(host)
            && (self.container_values || host_effect(host).length == Length::Same)
    }

    /// Removing an element leaves its old aliases live. Only the container
    /// solve follows them through later stores into an identified holder.
    fn follows_removal(&self, host: &HostCall) -> bool {
        self.container_values
            && self.array_members == ArrayMembers::Private
            && host_effect(host).length == Length::RemovesOne
    }

    fn keeps(&self, place: Static) -> bool {
        self.private_statics && self.kept.contains(&place)
    }

    /// What the elements of the arrays `owner` names can be.
    fn elements(&self, owner: &Points) -> Points {
        let mut held = owner.unknown_contents();
        for site in &owner.sites {
            if let Some(points) = self.held_points(*site, Slot::Element) {
                held.add(&points);
            }
        }
        if self.reachable_by_others(owner) {
            held.add(&Points::unknown());
        }
        if self.origins && held.storage_top() {
            held.via_origin(origin(0, ORIGIN_ELEMENTS));
        }
        held
    }

    fn private_points(&self, points: &Points) -> bool {
        !points.storage_top()
            && !points.sites.is_empty()
            && points.sites.iter().all(|site| !self.is_escaped(site))
    }

    /// The container identity can remain private when an element's identity
    /// is unknown. A mixed/untracked owner or an escaped allocation cannot.
    fn private_array_points(&self, points: &Points) -> bool {
        self.private_points(points)
            && points
                .sites
                .iter()
                .all(|site| site.array_like() && site.part == 0)
    }

    /// Whether every object the parameter or local can hold is one this invocation alone reaches.
    pub fn private_binding(&self, id: BindingId) -> bool {
        self.locals
            .get(&id)
            .is_some_and(|points| self.private_points(points))
    }

    /// Whether every object `expr` can name, evaluated in `function`, is private.
    pub fn private(&self, function: FunctionId, expr: &Expr) -> bool {
        self.private_points(&self.points(function, expr))
    }

    /// Whether the two expressions can name one object or array: they share a site, or either
    /// can name something this analysis did not build.
    pub fn may_alias(&self, function: FunctionId, first: &Expr, second: &Expr) -> bool {
        self.may_alias_between((function, first), (function, second))
    }

    /// `may_alias` for two expressions of different functions.
    pub fn may_alias_between(
        &self,
        first: (FunctionId, &Expr),
        second: (FunctionId, &Expr),
    ) -> bool {
        let (first, second) = (
            self.points(first.0, first.1),
            self.points(second.0, second.1),
        );
        first.may_alias(&second)
    }

    /// The expressions that build the arrays `expr` can name when each is an array that nothing
    /// outside the analysis reaches and no element of which is replaced or removed once built.
    /// `None` when `expr` can name anything else.
    pub fn unchanged_arrays(&self, function: FunctionId, expr: &Expr) -> Option<Vec<ExprId>> {
        let points = self.points(function, expr);
        if !self.private_points(&points) {
            return None;
        }
        points
            .sites
            .iter()
            .map(|site| {
                (site.array_like() && !self.written.contains(site) && site.part == 0)
                    .then_some(site.expr)
            })
            .collect()
    }

    /// The sites `expr` of `function` can name.
    pub(crate) fn sites(&self, function: FunctionId, expr: &Expr) -> HashSet<Site> {
        self.points(function, expr).sites
    }

    /// The sites the `this` of `function` can name.
    pub(crate) fn this_sites(&self, function: FunctionId) -> HashSet<Site> {
        self.this_points(function).sites
    }

    /// Whether a function other than `initializing` replaces or removes an element of the array at
    /// `site`; the initializer of a variable is no function.
    pub(crate) fn written_outside(&self, site: &Site, initializing: &HashSet<FunctionId>) -> bool {
        self.foreign_writable.contains(site)
            || self.written.contains(site)
                && self.write_functions.get(site).is_none_or(|writers| {
                    writers
                        .iter()
                        .any(|writer| *writer != NO_FUNCTION && !initializing.contains(writer))
                })
    }

    /// The module publication relation proves exact dynamic appends before the
    /// first publication. This checks the existing static write authority
    /// against those receivers and allocation sites, not merely the writer
    /// function. Unnamed field writes and other changes do not have a witness.
    pub(crate) fn prepublication_array_writes(
        &self,
        site: &Site,
        provider: FunctionId,
        pushes: &HashSet<(ExprId, ExprId)>,
        dead_pushes: &HashSet<ExprId>,
    ) -> bool {
        site.kind == SiteKind::Array
            && site.part == 0
            && !self.foreign_writable.contains(site)
            && self
                .write_functions
                .get(site)
                .is_some_and(|functions| functions.len() == 1 && functions.contains(&provider))
            && self.writes.get(site).is_some_and(|writes| {
                !writes.is_empty()
                    && writes.iter().all(|(receiver, kind)| {
                        *kind == WriteKind::Push
                            && (pushes.contains(&(site.expr, *receiver))
                                || dead_pushes.contains(receiver))
                    })
            })
    }

    pub(crate) fn allocation_expression(site: &Site) -> Option<ExprId> {
        (site.part == 0 && matches!(site.kind, SiteKind::Array | SiteKind::Object))
            .then_some(site.expr)
    }

    /// Every site the module variable holds, directly or inside another.
    pub(crate) fn module_sites(&self, binding: BindingId) -> HashSet<Site> {
        let mut held = HashSet::default();
        let mut pending: Vec<Site> = self
            .read_static(Static::Module(binding))
            .sites
            .into_iter()
            .collect();
        while let Some(site) = pending.pop() {
            if held.insert(site) {
                pending.extend(self.storage_children(&site));
            }
        }
        held
    }

    /// `module_sites`; `None` when the variable can hold an object this analysis did not build,
    /// or one of them is handed to something it does not follow.
    pub(crate) fn module_tree(&self, binding: BindingId) -> Option<HashSet<Site>> {
        if self.read_static(Static::Module(binding)).storage_top() {
            return None;
        }
        let tree = self.module_sites(binding);
        tree.is_disjoint(&self.escaped).then_some(tree)
    }

    /// Module allocations whose entire reachable array graph stays unchanged after initialization.
    /// A constant binding alone says nothing about the contents. Even an unmodified outer array
    /// cannot justify substituting a cell if a row was written or handed to unknown code.
    pub fn unchanged_module_array_trees(program: &Program) -> HashSet<BindingId> {
        let escape = Self::whole_program(program);
        program
            .modules
            .iter()
            .filter_map(|module| {
                let root = Site {
                    expr: module.initializer.id,
                    part: 0,
                    kind: SiteKind::Array,
                };
                if module.binding.mutable
                    || !matches!(module.initializer.kind, ExprKind::Array { .. })
                    || escape.read_static(Static::Module(module.binding.id)) != Points::site(root)
                {
                    return None;
                }
                escape
                    .unchanged_array_tree(root)
                    .then_some(module.binding.id)
            })
            .collect()
    }

    fn unchanged_array_tree(&self, root: Site) -> bool {
        let mut visited = HashSet::default();
        let mut pending = vec![root];
        while let Some(site) = pending.pop() {
            if !visited.insert(site) {
                continue;
            }
            if site.is_object()
                || site.part != 0
                || self.escaped.contains(&site)
                || self.written.contains(&site)
            {
                return false;
            }
            if let Some(elements) = self.held_points(site, Slot::Element) {
                if elements.storage_top() {
                    return false;
                }
                pending.extend(elements.sites.iter().copied());
            }
        }
        true
    }

    /// The parameters among `candidates` whose array nothing changes: no write or hand-over
    /// through the parameter, through a name it is passed on under, or through an argument
    /// alias that reaches it, and none through a parameter it is passed on to. Needs
    /// `analyze_parameters`. Each candidate is its function, whether that function can suspend,
    /// and its binding. `graph` bounds the writers an argument alias can meet: a synchronous
    /// function and what it calls run before it returns, so a caller that filled an array before
    /// the call is no change through the parameter.
    pub fn unchanged_parameters(
        &self,
        candidates: impl Iterator<Item = (FunctionId, bool, BindingId)>,
        graph: &crate::call_graph::Analysis,
    ) -> HashSet<BindingId> {
        let edges = self.parameter_edges.as_ref();
        let mut callers: HashMap<BindingId, Vec<BindingId>> = HashMap::default();
        for (from, to) in edges.into_iter().flatten() {
            callers.entry(*to).or_default().push(*from);
        }
        let mut changed: HashSet<BindingId> = HashSet::default();
        let mut pending = Vec::new();
        let candidates: Vec<(FunctionId, bool, BindingId)> = candidates.collect();
        for (function, suspends, id) in &candidates {
            let site = origin(id.0, ORIGIN_PARAMETER);
            let reachable = (!suspends).then(|| graph.reachable_from([*function]));
            let may_write = |site: &Site| {
                self.written.contains(site)
                    && self.write_functions.get(site).is_none_or(|writers| {
                        reachable.as_ref().is_none_or(|reachable| {
                            writers.iter().any(|writer| reachable.contains(writer))
                        })
                    })
            };
            // Why the parameter's own points and not only the origin site: a caller may pass a
            // field or local that another name also holds, and a write through that name changes
            // this array without writing the parameter site. A top point is an outside array
            // whose aliases this analysis does not name, so it is no read-only parameter.
            let aliased = self.locals.get(id).is_none_or(|points| {
                points.storage_top()
                    || points
                        .sites
                        .iter()
                        .any(|site| self.escaped.contains(site) || may_write(site))
            });
            if self.escaped.contains(&site) || self.written.contains(&site) || aliased {
                changed.insert(*id);
                pending.push(*id);
            }
        }
        while let Some(id) = pending.pop() {
            for caller in callers.get(&id).into_iter().flatten() {
                if changed.insert(*caller) {
                    pending.push(*caller);
                }
            }
        }
        candidates
            .into_iter()
            .map(|(_, _, id)| id)
            .filter(|id| !changed.contains(id))
            .collect()
    }

    /// The arrays `expr` can name, when each is one this analysis built that nothing outside it
    /// reaches. `None` when `expr` can name anything else.
    pub fn private_arrays(&self, function: FunctionId, expr: &Expr) -> Option<Vec<ArraySite>> {
        let points = self.points(function, expr);
        self.private_array_points(&points).then(|| {
            points
                .sites
                .iter()
                .map(|site| self.array_site(site))
                .collect()
        })
    }

    /// The arrays the local or parameter `id` can name, when nothing this analysis does not
    /// follow reaches any of them. `None` when it can name anything else.
    pub(crate) fn binding_arrays(
        &self,
        id: BindingId,
        projects: impl Fn(ExprId) -> bool,
    ) -> Option<Vec<ArraySite>> {
        let points = self.locals.get(&id)?;
        // A consumer following the decoded row levels may use each
        // unmodified projection, but never a child of an unrelated site.
        (self.private_points(points)
            && points
                .sites
                .iter()
                .all(|site| site.array_like() && (site.part == 0 || projects(site.expr))))
        .then(|| {
            points
                .sites
                .iter()
                .map(|site| self.array_site(site))
                .collect()
        })
    }

    /// For each of `names` whose arrays have no second name, those arrays. An array has none when
    /// `holders` finds no other name for it and at most one expression stores it into a field (two
    /// would be two objects naming it through the same field). Why that alone is not enough for an
    /// object field: one expression runs once per object and can store what another object's field
    /// holds, so every store into the field must also build its value. Answers about every object
    /// are meant for a whole-program `Config` that tracks the shapes holding the fields.
    pub(crate) fn only_names(
        &self,
        program: &Program,
        names: &HashSet<Name>,
    ) -> HashMap<Name, Vec<ArraySite>> {
        self.array_name_groups(program, names, false)
            .into_iter()
            .map(|(name, sites)| (name, sites.into_iter().map(|site| site.array).collect()))
            .collect()
    }

    /// For each named storage location, the allocations it alone holds, optionally
    /// with private locals selecting distinct, independently owned arrays.
    /// A second persistent name for one allocation or an untracked holder
    /// invalidates the group. Local aliases never imply exclusive ownership.
    pub(crate) fn array_name_groups(
        &self,
        program: &Program,
        names: &HashSet<Name>,
        include_locals: bool,
    ) -> HashMap<Name, Vec<NamedArraySite>> {
        let copied = crate::private_arrays::fields_given_held_values(program);
        let mut considered = names.clone();
        if include_locals {
            considered.extend(self.locals.keys().copied().map(Name::Local));
        }
        let holders = self.holders(&considered);
        // Choice components are solved once, not once per persistent owner.
        let mut closed = HashMap::<Site, Arc<ArrayNameChoices>>::default();
        names
            .iter()
            .filter_map(|name| {
                let points = holders.held.get(name)?;
                if matches!(name, Name::ObjectField(field) if copied.contains(field))
                    || !self.private_points(points)
                {
                    return None;
                }
                let sites = points
                    .sites
                    .iter()
                    .map(|site| {
                        let local_aliases =
                            self.array_local_aliases(*name, *site, &holders, include_locals)?;
                        let mixed = local_aliases
                            .iter()
                            .any(|binding| holders.held[&Name::Local(*binding)].sites.len() > 1);
                        let choices = if mixed {
                            if let Some(group) = closed.get(site) {
                                Some(Arc::clone(group))
                            } else {
                                let (group, sites) =
                                    self.closed_array_choices(*name, *site, names, &holders)?;
                                let group = Arc::new(group);
                                if matches!(name, Name::BehaviorField(_)) {
                                    for site in sites {
                                        closed.insert(site, Arc::clone(&group));
                                    }
                                }
                                Some(group)
                            }
                        } else {
                            None
                        };
                        Some(NamedArraySite {
                            array: self.array_site(site),
                            local_aliases,
                            choices,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some((*name, sites))
            })
            .collect()
    }

    fn private_array_name_site(&self, site: Site) -> bool {
        site.array_like()
            && site.part == 0
            && !self.is_escaped(&site)
            && self
                .stores
                .get(&site)
                .is_none_or(|stores| stores.len() <= 1)
    }

    fn array_local_aliases(
        &self,
        owner: Name,
        site: Site,
        holders: &Holders,
        include_locals: bool,
    ) -> Option<Vec<BindingId>> {
        if !self.private_array_name_site(site) {
            return None;
        }
        let named = holders.named.get(&site)?.as_ref()?;
        if !named.contains(&owner) {
            return None;
        }
        let mut aliases = Vec::new();
        for holder in named.iter().filter(|holder| **holder != owner) {
            let Name::Local(binding) = holder else {
                return None;
            };
            let points = holders.held.get(holder)?;
            if !include_locals || points.storage_top() || !points.sites.contains(&site) {
                return None;
            }
            aliases.push(*binding);
        }
        Some(aliases)
    }

    /// Follow both directions of the actual local holder relation. Every
    /// alternate persistent owner must be eligible and own precisely its
    /// distinct allocation; neither matching value types nor a may-write
    /// union can supply this certificate.
    fn closed_array_choices(
        &self,
        owner: Name,
        primary: Site,
        eligible: &HashSet<Name>,
        holders: &Holders,
    ) -> Option<(ArrayNameChoices, HashSet<Site>)> {
        let mut pending = vec![primary];
        let mut sites = HashSet::default();
        let mut seen_locals = HashSet::default();
        let mut owners = HashMap::default();
        while let Some(site) = pending.pop() {
            if !sites.insert(site) {
                continue;
            }
            if !self.private_array_name_site(site)
                || self.writes.get(&site) != self.writes.get(&primary)
            {
                return None;
            }
            let mut persistent = None;
            for &holder in holders.named.get(&site)?.as_ref()? {
                let points = holders.held.get(&holder)?;
                if !points.sites.contains(&site) {
                    return None;
                }
                if let Name::Local(binding) = holder {
                    if seen_locals.insert(binding) {
                        if !self.private_points(points) {
                            return None;
                        }
                        pending.extend(points.sites.iter().copied());
                    }
                    continue;
                }
                if !self.private_points(points) {
                    return None;
                }
                if holder != owner
                    && !(matches!(owner, Name::BehaviorField(_))
                        && matches!(holder, Name::BehaviorField(_))
                        && eligible.contains(&holder))
                {
                    return None;
                }
                if persistent.replace(holder).is_some() || points.sites.len() != 1 {
                    return None;
                }
                if let Name::BehaviorField(field) = holder
                    && owners.insert(field, site.expr).is_some()
                {
                    return None;
                }
            }
        }
        let origins: HashSet<_> = sites.iter().map(|site| site.expr).collect();
        if origins.len() != sites.len() {
            return None;
        }
        let representative = origins.iter().copied().min_by_key(|id| id.0)?;
        Some((
            ArrayNameChoices {
                representative,
                origins,
                owners,
            },
            sites,
        ))
    }

    /// For each local of `locals` whose arrays only locals of `locals` hold, those holders: the
    /// names a change of its array can be seen through. A local that something else than a local
    /// can name, or whose array is not one this analysis built, is absent.
    pub(crate) fn local_holders(
        &self,
        locals: &HashSet<BindingId>,
    ) -> HashMap<BindingId, Vec<BindingId>> {
        let names = locals.iter().map(|&id| Name::Local(id)).collect();
        let Holders { named, held } = self.holders(&names);
        locals
            .iter()
            .filter_map(|&id| {
                let points = held.get(&Name::Local(id))?;
                if !self.private_points(points) {
                    return None;
                }
                let mut holders = Vec::new();
                for site in &points.sites {
                    if site.is_object() || site.part != 0 {
                        return None;
                    }
                    for name in named.get(site)?.as_ref()? {
                        match name {
                            Name::Local(holder) => holders.push(*holder),
                            Name::BehaviorField(_) | Name::Module(_) | Name::ObjectField(_) => {
                                return None;
                            }
                        }
                    }
                }
                Some((id, holders))
            })
            .collect()
    }

    /// Which of `names` hold each site, and what each of them holds.
    fn holders(&self, names: &HashSet<Name>) -> Holders {
        // `None` once `this`, a return, an element, a name outside `names` or code this analysis
        // does not follow can hold the site too.
        let mut named: HashMap<Site, Option<Vec<Name>>> = HashMap::default();
        let mut held: HashMap<Name, Points> = HashMap::default();
        let mut hold = |name: Option<Name>, points: &Points| {
            for site in &points.sites {
                let holders = named.entry(*site).or_insert_with(|| Some(Vec::new()));
                match (name, holders.as_mut()) {
                    (Some(name), Some(holders)) => {
                        if !holders.contains(&name) {
                            holders.push(name);
                        }
                    }
                    _ => *holders = None,
                }
            }
            if let Some(name) = name {
                held.entry(name).or_default().add(points);
            }
        };
        for (binding, points) in &self.locals {
            let name = Name::Local(*binding);
            hold(names.contains(&name).then_some(name), points);
        }
        for points in self
            .this
            .values()
            .chain(self.returns.values())
            .chain(self.settled.values())
        {
            hold(None, points);
        }
        for (place, points) in &self.statics {
            let name = match place {
                Static::Module(binding) => Some(Name::Module(*binding)),
                Static::Field(field) => Some(Name::BehaviorField(*field)),
            };
            hold(name, points);
        }
        for ((_, slot), points) in &self.fields {
            let name = match slot {
                Slot::Field(field) => Some(Name::ObjectField(*field)),
                Slot::Element => None,
            };
            hold(name, points);
        }
        for (field, points) in &self.foreign_fields {
            hold(Some(Name::ObjectField(*field)), points);
        }
        for site in &self.escaped {
            named.insert(*site, None);
        }
        Holders { named, held }
    }

    /// The allocation sites exposed by checked reference inputs. A copy
    /// has its own site, even when it still holds a published child.
    fn foreign_storage(&self) -> impl Iterator<Item = &Site> {
        self.foreign_writable.iter().filter(|site| {
            site.kind == SiteKind::Array
                && site.part == 0
                && !self.other_storage.contains(&site.expr)
        })
    }

    pub(crate) fn foreign_arrays(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.foreign_storage().map(|site| site.expr)
    }

    /// The array built at `array`, when nothing outside this analysis reaches it.
    pub fn private_array(&self, array: ExprId) -> Option<ArraySite> {
        let site = Site {
            expr: array,
            part: 0,
            kind: SiteKind::Array,
        };
        (!self.is_escaped(&site)).then(|| self.array_site(&site))
    }

    /// The arrays that a read of some array's elements or of something this analysis hands values
    /// to can name: one stored into an element of an array, or handed to code that may keep it and
    /// give it back (a host call by its effect row, a map, a promise). Why not every escaped array: one stored into a field of another object is
    /// found again only by reading that field.
    pub fn pooled_arrays(&self) -> HashSet<ExprId> {
        self.pooled_sites()
            .iter()
            .filter(|site| site.array_like() && site.part == 0)
            .map(|site| site.expr)
            .collect()
    }

    /// The array allocations this analysis sees a field, element or pool hold. A read the origin
    /// flow cannot name can hand back any of them, so an unplaced store through such a read may
    /// reach each one.
    pub(crate) fn held_arrays(&self) -> HashSet<ExprId> {
        let mut found: HashSet<ExprId> = self
            .pooled_sites_all()
            .iter()
            .filter(|site| site.array_like() && site.part == 0)
            .map(|site| site.expr)
            .collect();
        found.extend(
            self.fields
                .values()
                .chain(self.foreign_fields.values())
                .chain(self.field_union.values())
                .chain(self.statics.values())
                .flat_map(|held| held.sites.iter())
                .filter(|site| site.array_like() && site.part == 0)
                .map(|site| site.expr),
        );
        found
    }

    /// Every site something put into a pool a read of unknown origin draws from.
    fn pooled_sites_all(&self) -> HashSet<Site> {
        let mut pooled = self.pooled_sites();
        for sites in [
            &self.pooled_in,
            &self.map_in,
            &self.elements_in,
            &self.exception_in,
            &self.promise_in,
        ] {
            pooled.extend(sites.iter().copied());
        }
        pooled
    }

    fn pooled_sites(&self) -> HashSet<Site> {
        let mut pooled: HashSet<Site> = self.retained.clone();
        pooled.extend(
            self.fields
                .iter()
                .filter(|((_, slot), _)| *slot == Slot::Element)
                .flat_map(|(_, held)| held.sites.iter().copied()),
        );
        self.storage_closure(pooled)
    }

    /// A tracked replacement also escapes for lifetime purposes. Only an
    /// untracked holder, unlike an observation, can give a reference back
    /// without passing through the indexed stores. Include children added
    /// after the owner was handed out as well as its former contents.
    pub(crate) fn untracked_storage(&self) -> HashSet<Site> {
        let mut roots = self.pooled_sites_all();
        for values in self.foreign_fields.values() {
            roots.extend(&values.sites);
        }
        self.storage_closure(roots)
    }

    /// The read must name only locally built, unchanged objects. In
    /// particular, dropping unknown alternatives from a mixed set would
    /// certify the initializer of a different receiver.
    pub(crate) fn selected_unmodified_objects(
        &self,
        function: FunctionId,
        receiver: &Expr,
        untracked: &HashSet<Site>,
    ) -> Option<Vec<ExprId>> {
        let points = self.points(function, receiver);
        if points.sites.is_empty() || !points.sources.is_empty() {
            return None;
        }
        points
            .sites
            .iter()
            .map(|site| {
                (site.is_object()
                    && site.part == 0
                    && !self.written.contains(site)
                    && !self.foreign_writable.contains(site)
                    && !untracked.contains(site))
                .then_some(site.expr)
            })
            .collect()
    }

    fn storage_closure(&self, mut pooled: HashSet<Site>) -> HashSet<Site> {
        // What a pooled object holds is found through it.
        let mut pending: Vec<Site> = pooled.iter().copied().collect();
        while let Some(owner) = pending.pop() {
            for inner in self.storage_children(&owner) {
                if pooled.insert(*inner) {
                    pending.push(*inner);
                }
            }
        }
        pooled
    }

    /// The arrays an array built at `array` holds, when every element is one such array.
    pub fn element_arrays(&self, array: ExprId) -> Option<Vec<ArraySite>> {
        let owner = Site {
            expr: array,
            part: 0,
            kind: SiteKind::Array,
        };
        let Some(held) = self.fields.get(&(owner, Slot::Element)) else {
            return Some(Vec::new());
        };
        if held.storage_top() || held.sites.iter().any(|site| self.is_escaped(site)) {
            return None;
        }
        held.sites
            .iter()
            .map(|site| (site.array_like() && site.part == 0).then(|| self.array_site(site)))
            .collect()
    }

    fn array_site(&self, site: &Site) -> ArraySite {
        let mut writes: Vec<_> = self
            .writes
            .get(site)
            .into_iter()
            .flatten()
            .copied()
            .collect();
        writes.sort_by_key(|(expr, kind)| (expr.0, *kind as u8));
        ArraySite {
            expr: site.expr,
            writes,
        }
    }

    /// Whether the local or parameter can name anything at all: an object this analysis built or
    /// one it did not.
    pub fn binding_names_anything(&self, id: BindingId) -> bool {
        self.locals
            .get(&id)
            .is_some_and(|points| points.storage_top() || !points.sites.is_empty())
    }

    /// Whether `expr`, evaluated in `function`, can name an object the local or parameter can.
    pub fn may_alias_binding(&self, id: BindingId, function: FunctionId, expr: &Expr) -> bool {
        self.locals
            .get(&id)
            .is_some_and(|held| held.may_alias(&self.points(function, expr)))
    }

    /// A positive disjointness answer for two private, nonempty sets of possible allocations.
    /// No answer follows merely because a may-alias query for an untracked binding returns false.
    pub(crate) fn private_disjoint_from_binding(
        &self,
        id: BindingId,
        function: FunctionId,
        receiver: &Expr,
    ) -> bool {
        let Some(held) = self.locals.get(&id) else {
            return false;
        };
        if !self.private_points(held) {
            return false;
        }
        let receiver = self.points(function, receiver);
        self.private_points(&receiver)
            && !held.sites.iter().any(|site| receiver.sites.contains(site))
    }

    /// `private_disjoint_from_binding` for two locals or parameters.
    pub(crate) fn private_disjoint_bindings(&self, first: BindingId, second: BindingId) -> bool {
        let (Some(first), Some(second)) = (self.locals.get(&first), self.locals.get(&second))
        else {
            return false;
        };
        self.private_points(first)
            && self.private_points(second)
            && !first.sites.iter().any(|site| second.sites.contains(site))
    }

    /// The one local that holds every object `expr` can name, when nothing else does: no other
    /// local or parameter, no field or element of another site, no function return, no `this`,
    /// and no code outside the analysis (an escaped site). Only meaningful over a whole-program
    /// `Config`, where the caller filled `external`.
    pub fn sole_holder(&self, function: FunctionId, expr: &Expr) -> Option<BindingId> {
        let points = self.points(function, expr);
        if points.storage_top() || points.sites.is_empty() {
            return None;
        }
        let mut holder = None;
        for site in &points.sites {
            let in_state = self
                .this
                .values()
                .chain(self.returns.values())
                .chain(self.settled.values())
                .chain(self.fields.values())
                .any(|held| held.sites.contains(site));
            let mut locals = self
                .locals
                .iter()
                .filter(|(_, held)| held.sites.contains(site))
                .map(|(binding, _)| *binding);
            let (Some(local), None) = (locals.next(), locals.next()) else {
                return None;
            };
            if in_state || self.is_escaped(site) || *holder.get_or_insert(local) != local {
                return None;
            }
        }
        holder
    }

    /// The locals that hold some node, when the objects and arrays `expr` names form a tree that
    /// one transfer can carry: each node below the root is held by exactly one slot of one node of
    /// the tree and by no parameter, return value or `this`, the root by no slot, and nothing of
    /// it is shared. The locals are the only other names the tree has; the caller shows that none
    /// is used after the transfer. Why the loops: a flow-insensitive slot cannot tell one child from
    /// many, so a child is accepted only when it is built by the same function in at least the loops
    /// that surround its parent, which builds one child for each parent.
    pub(crate) fn exclusive_tree(
        &self,
        function: FunctionId,
        expr: &Expr,
        ty: ValueType,
    ) -> Option<ExclusiveTree> {
        self.exclusive_tree_impl(&self.points(function, expr), ty, false)
    }

    /// The actual selected local value, when the pooled known origins
    /// differ. This is a read receipt only: the solver's pooled names,
    /// escapes, storage children and exclusivity checks are unchanged.
    fn selected_points(
        &self,
        values: &flow::LocalValues<'_, '_>,
        function: FunctionId,
        expr: &Expr,
    ) -> Points {
        let pooled = self.points(function, expr);
        if pooled.sites.len() <= 1 || !pooled.sources.is_empty() {
            return pooled;
        }
        let mut current = expr;
        let mut seen = HashSet::default();
        while let Some(value) = values.at_read(function, current.under_view_casts()) {
            if !seen.insert(current.id) {
                return pooled;
            }
            current = value;
        }
        let selected = self.points(function, current);
        if !selected.sites.is_empty()
            && selected.sources.is_empty()
            && selected.sites.is_subset(&pooled.sites)
        {
            selected
        } else {
            pooled
        }
    }

    pub(crate) fn exclusive_tree_at_read(
        &self,
        values: &flow::LocalValues<'_, '_>,
        function: FunctionId,
        expr: &Expr,
        ty: ValueType,
    ) -> Option<ExclusiveTree> {
        self.exclusive_tree_impl(&self.selected_points(values, function, expr), ty, false)
    }

    /// The same closed storage tree, without a type-based shortcut for the
    /// replacement's roots. Unknown source alternatives cannot certify
    /// that a local no longer reaches the transferred tree.
    pub(crate) fn disjoint_replacement(
        &self,
        values: &flow::LocalValues<'_, '_>,
        function: FunctionId,
        value: &Expr,
        tree: &ExclusiveTree,
    ) -> bool {
        self.private_tree_with(
            &self.selected_points(values, function, value),
            TreeRoots::Known,
        )
        .is_some_and(|replacement| replacement.is_disjoint(&tree.sites))
    }

    /// A historical frame name cannot name a node of this invocation's
    /// selected argument tree. Both sets must be positively known and private;
    /// an unknown root or child cannot remove a frame-liveness obligation.
    pub(crate) fn disjoint_binding_from_tree(
        &self,
        values: &flow::LocalValues<'_, '_>,
        function: FunctionId,
        argument: &Expr,
        binding: BindingId,
    ) -> bool {
        self.locals.get(&binding).is_some_and(|held| {
            held.sources.is_empty()
                && self.private_points(held)
                && self
                    .private_tree_with(
                        &self.selected_points(values, function, argument),
                        TreeRoots::Known,
                    )
                    .is_some_and(|tree| held.sites.is_disjoint(&tree))
        })
    }

    /// Actual returned slots that can supply any known node of this tree,
    /// including a stored child pooled with another invocation's escaped allocation.
    /// This is demand only: all copied alternatives must pass the complete tree proof.
    pub(crate) fn result_producers(
        &self,
        function: FunctionId,
        expr: &Expr,
    ) -> impl Iterator<Item = FunctionId> + '_ {
        let points = self.points(function, expr);
        (!points.storage_top() && !points.sites.is_empty())
            .then(|| {
                let sites = self.storage_closure(points.sites);
                self.returns.iter().filter_map(move |(id, returned)| {
                    (!sites.is_disjoint(&returned.sites)).then_some(*id)
                })
            })
            .into_iter()
            .flatten()
    }

    /// A returned fresh root may also have a local name: the export's fresh-return
    /// proof establishes that the local cannot keep the root after the return.
    pub fn exclusive_return_tree(&self, function: FunctionId, expr: &Expr, ty: ValueType) -> bool {
        self.exclusive_tree_impl(&self.points(function, expr), ty, true)
            .is_some()
    }

    /// Every tracked allocation reachable through the stored object tree. An unknown
    /// child provides no closed-tree proof, and a scalar array has no child object.
    fn private_tree(&self, points: &Points, ty: ValueType) -> Option<HashSet<Site>> {
        self.private_tree_with(points, TreeRoots::Typed(ty))
    }

    fn private_tree_with(&self, points: &Points, roots: TreeRoots) -> Option<HashSet<Site>> {
        let known = matches!(roots, TreeRoots::Known);
        if !self.private_points(points) || known && !points.sources.is_empty() {
            return None;
        }
        let mut tree: HashSet<Site> = points.sites.clone();
        // Why the type: an array of scalars has no node below it, also where it copies an
        // array that others reach and so whose elements this analysis does not know.
        let mut pending: Vec<Site> = match roots {
            TreeRoots::Typed(ValueType {
                payload: Some(PayloadKind::Array(element)),
                ..
            }) if scalar_elements(element) => Vec::new(),
            _ => points.sites.iter().copied().collect(),
        };
        while let Some(owner) = pending.pop() {
            if self.scalar_arrays.contains(&owner.expr) {
                continue;
            }
            for ((holder, _), held) in &self.fields {
                if *holder != owner {
                    continue;
                }
                if held.storage_top() || known && !held.sources.is_empty() {
                    return None;
                }
                for child in &held.sites {
                    if tree.insert(*child) {
                        pending.push(*child);
                    }
                }
            }
        }
        tree.iter()
            .all(|site| !self.is_escaped(site))
            .then_some(tree)
    }

    fn exclusive_tree_impl(
        &self,
        points: &Points,
        ty: ValueType,
        returning: bool,
    ) -> Option<ExclusiveTree> {
        let tree = self.private_tree(points, ty)?;
        let mut names: Vec<BindingId> = Vec::new();
        for site in &tree {
            let slots: Vec<Site> = self
                .fields
                .iter()
                .filter(|((owner, _), held)| {
                    !self.scalar_arrays.contains(&owner.expr) && held.sites.contains(site)
                })
                .map(|((owner, _), _)| *owner)
                .collect();
            let locals: Vec<BindingId> = self
                .locals
                .iter()
                .filter(|(_, held)| held.sites.contains(site))
                .map(|(binding, _)| *binding)
                .collect();
            let receiver = self.this.values().any(|held| held.sites.contains(site));
            // A clone's result goes to its one caller only, where it is followed on as any value.
            let returned = self.returns.iter().any(|(function, held)| {
                !self.clone_sites.contains_key(function) && held.sites.contains(site)
            }) || self.settled.values().any(|held| held.sites.contains(site));
            let state = receiver || returned;
            let sound = if points.sites.contains(site) {
                // A root is the result of a function that builds it, or is named by locals.
                // Why `this` refuses: the method it is the receiver of can write it after the
                // transfer, under no local's name.
                slots.is_empty() && !receiver && (returning || !returned || locals.is_empty())
            } else {
                matches!(slots.as_slice(), [owner] if tree.contains(owner)
                    && self.built_per(*owner, *site))
                    && !state
                    && self.stored_once(*site)
            };
            if !sound {
                return None;
            }
            names.extend(locals);
        }
        names.sort_by_key(|binding| binding.0);
        names.dedup();
        Some(ExclusiveTree { sites: tree, names })
    }

    /// Whether one expression stores `child` into a slot, and it runs no more often than `child`
    /// is built: every loop around the store also surrounds the allocation.
    fn stored_once(&self, child: Site) -> bool {
        let (Some(stores), Some(built)) = (self.stores.get(&child), self.contexts.get(&child.expr))
        else {
            return false;
        };
        let mut stores = stores.iter();
        matches!((stores.next(), stores.next()), (Some((&at, stored)), None)
            if self.same_store(child, built, at, stored))
    }

    fn lifted(&self, (function, loops): &ExecutionContext) -> ExecutionContext {
        let (mut function, mut loops) = (*function, loops.clone());
        while let Some(site) = self.clone_sites.get(&function) {
            if let Some((_, outer)) = self.contexts.get(&site.call) {
                loops.extend(outer.iter().copied());
            }
            function = site.caller;
        }
        (function, loops)
    }

    fn same_store(
        &self,
        site: Site,
        built: &ExecutionContext,
        at: ExprId,
        stored: &ExecutionContext,
    ) -> bool {
        let child = site.expr;
        let evaluated_here = at == child || self.hands_back(child, built, at);
        // Loops around a call repeat a copy's allocation and store together, so they count only
        // between two functions.
        let ((builder, built), (function, loops)) = if built.0 == stored.0 {
            (built.clone(), stored.clone())
        } else {
            (self.lifted(built), self.lifted(stored))
        };
        // A loop can skip an assignment and repeat the store of what an earlier iteration
        // assigned, and a body several calls share can receive an earlier call's object.
        if !evaluated_here && self.carried.again(self, stored.0, at, site) {
            return false;
        }
        function == builder
            && loops.iter().all(|stmt| built.contains(stmt))
            && (loops.is_empty() || evaluated_here || self.carried.iteration.contains(&site))
    }

    /// Whether `at` is a call that returns what `child`'s copy builds, so that each evaluation of
    /// `at` receives a new object. A copy a parameter brings `child` into can return an earlier one.
    fn hands_back(&self, child: ExprId, (builder, _): &ExecutionContext, at: ExprId) -> bool {
        let mut function = *builder;
        while let Some(site) = self.clone_sites.get(&function) {
            if site.parameters.iter().any(|parameter| {
                self.locals
                    .get(parameter)
                    .is_some_and(|held| held.sites.iter().any(|held| held.expr == child))
            }) {
                return false;
            }
            if site.call == at {
                return true;
            }
            function = site.caller;
        }
        false
    }

    /// Whether `child` is built by the function that builds `owner`, in every loop that holds
    /// `owner`, so that each object of `owner` has an object of `child` of its own.
    fn built_per(&self, owner: Site, child: Site) -> bool {
        let (Some(owner_context), Some(child_context)) = (
            self.contexts.get(&owner.expr),
            self.contexts.get(&child.expr),
        ) else {
            return false;
        };
        self.same_builder(owner.expr, owner_context, child.expr, child_context)
    }

    fn same_builder(
        &self,
        owner: ExprId,
        owner_context: &ExecutionContext,
        child: ExprId,
        child_context: &ExecutionContext,
    ) -> bool {
        let (owner_function, owner_loops) = self.lifted(owner_context);
        let (child_function, child_loops) = self.lifted(child_context);
        owner == child
            || (owner_function == child_function
                && owner_loops.iter().all(|stmt| child_loops.contains(stmt)))
    }

    /// Whether `expr` can name an array or object this analysis built and something else can
    /// also reach.
    pub fn shared(&self, function: FunctionId, expr: &Expr) -> bool {
        let points = self.points(function, expr);
        points.sites.iter().any(|site| self.is_escaped(site))
    }

    /// A field access needs an actual receiver before it can supply a value.
    /// Unknown, external and pooled inputs must not count as an empty receiver set.
    pub(crate) fn no_receiver(
        &self,
        function: FunctionId,
        shape: ShapeId,
        receiver: &Expr,
    ) -> bool {
        if !self.shapes.contains(&shape) || !self.reachable.contains(&function) {
            return false;
        }
        let points = self.points(function, receiver);
        points.sites.is_empty() && points.sources.is_empty()
    }

    /// Whether `expr` can name an object of a tracked shape this analysis built.
    pub fn names_object(&self, function: FunctionId, expr: &Expr) -> bool {
        self.points(function, expr)
            .sites
            .iter()
            .any(|site| site.is_object())
    }

    /// The expressions that built the objects `expr` of `function` can be, or `None` when it may
    /// also be an object this analysis did not build.
    pub(crate) fn objects(&self, function: Option<FunctionId>, expr: &Expr) -> Option<Vec<ExprId>> {
        // Why any function: only `this` reads it, and code outside a function has no `this`.
        Self::built(self.points(function.unwrap_or(FunctionId(u32::MAX)), expr))
    }

    /// Adds to `held` what `field` of an object this analysis cannot name may answer.
    fn add_unnamed_field(&self, field: FieldId, held: &mut Points) {
        if let Some(points) = self.read_points(Key::Foreign(field)) {
            held.add(&points);
        }
    }

    /// `objects` of `this` in `function`.
    pub(crate) fn this_objects(&self, function: FunctionId) -> Option<Vec<ExprId>> {
        if self.receivers.contains(&function) {
            Self::built(self.this_points(function))
        } else {
            None
        }
    }

    fn built(points: Points) -> Option<Vec<ExprId>> {
        (!points.storage_top()).then(|| points.sites.iter().map(|site| site.expr).collect())
    }

    /// Whether `this` of `function` is private.
    pub fn private_this(&self, function: FunctionId) -> bool {
        self.receivers.contains(&function)
            && self
                .this
                .get(&function)
                .is_some_and(|points| self.private_points(points))
    }

    fn this_points(&self, function: FunctionId) -> Points {
        if self.receivers.contains(&function) {
            self.read_points(Key::This(function))
                .map(Cow::into_owned)
                .unwrap_or_default()
        } else {
            Points::unknown()
        }
    }

    fn allocation(&self, expr: &Expr) -> Option<Site> {
        // `await Promise.all(...)` yields an array of what its calls resolved with, as a literal
        // of them would: a read of an element is a read of the array a call returned.
        if collects_results(expr) {
            return Some(Site {
                expr: expr.id,
                part: 0,
                kind: SiteKind::Array,
            });
        }
        let shape = match &expr.kind {
            ExprKind::New {
                target: NewTarget::Ready(shape),
                ..
            }
            | ExprKind::New {
                target:
                    NewTarget::Constructor {
                        shape: Some(shape), ..
                    },
                ..
            } => *shape,
            ExprKind::Record { shape, fields }
                if fields.iter().all(|field| {
                    matches!(
                        field,
                        RecordItem::Field(..)
                            | RecordItem::Presence(..)
                            | RecordItem::Spread { .. }
                    )
                }) =>
            {
                *shape
            }
            // An array is a site too: handing one out shares its elements.
            ExprKind::Array { .. }
            | ExprKind::New {
                target:
                    NewTarget::TypedArray(_)
                    | NewTarget::TypedArrayLiteral(_)
                    | NewTarget::NativeArray(_)
                    | NewTarget::List(_)
                    | NewTarget::ListOf(_)
                    | NewTarget::ListFromNative(..)
                    | NewTarget::ArrayFromNative(_)
                    | NewTarget::NativeArrayOfElements(_)
                    | NewTarget::NativeArrayOfPositions(_)
                    | NewTarget::NativeArrayOfNulls
                    | NewTarget::Array(_)
                    | NewTarget::ArrayFromNativeNulls
                    | NewTarget::ArrayFromNativeElements(_)
                    | NewTarget::ArrayFromBoxedElements(_)
                    | NewTarget::ArrayFromJagged(_),
                ..
            } => {
                return Some(Site {
                    expr: expr.id,
                    part: 0,
                    kind: SiteKind::Array,
                });
            }
            _ => return None,
        };
        self.shapes.contains(&shape).then_some(Site {
            expr: expr.id,
            part: 0,
            kind: SiteKind::Object,
        })
    }

    /// What a `?:`, `&&`, `||` or `??` can name: all its operands that can be the result. Why one
    /// set they are all added to, and not a set per operator joined into the one above it: a chain
    /// of n would copy its sites at every link.
    fn chosen_points(&self, function: FunctionId, expr: &Expr) -> Points {
        let mut held = Points::default();
        let mut pending = vec![expr];
        while let Some(operand) = pending.pop() {
            match &operand.kind {
                ExprKind::Conditional { yes, no, .. } => pending.extend([&**no, &**yes]),
                // `a && b` is `b` when it is an object: a falsy `a` is never one.
                ExprKind::Logical {
                    operator: LogicalOperator::And,
                    right,
                    ..
                } => pending.push(right),
                ExprKind::Logical { left, right, .. } => pending.extend([&**right, &**left]),
                _ => {
                    held.add(&self.points(function, operand));
                }
            }
        }
        held
    }

    /// What a read of `receiver.field` of an object can name.
    fn object_field(
        &self,
        function: FunctionId,
        shape: ShapeId,
        field: FieldId,
        receiver: Option<&Expr>,
    ) -> Points {
        // A foreign owner may hide aliases in a reference field. It cannot make an exact
        // checked scalar field (including its absence states) carry a reference. This does
        // not change the effect of reading it.
        if !self.origins && self.scalar_object_fields.contains(&(shape, field)) {
            return Points::default();
        }
        let owner = match receiver {
            Some(receiver) => self.points(function, receiver),
            None => self.this_points(function),
        };
        if self.origins {
            // Why every owner: the answer is which arrays can be read from the field at all.
            let mut held = self
                .read_points(Key::Union(field))
                .map(Cow::into_owned)
                .unwrap_or_default();
            if let Some(points) = self.read_points(Key::Foreign(field)) {
                held.add(&points);
            }
            // The field union decides layout, but it cannot identify the Map
            // of a particular owner. A foreign owner can also supply its own.
            if owner.storage_top()
                || owner.sources.contains(&ReferenceFact::External)
                || self.reachable_by_others(&owner)
            {
                held.sources.insert(ReferenceFact::External);
            } else {
                held.sources
                    .retain(|fact| *fact == ReferenceFact::StorageTop);
                for site in &owner.sites {
                    if let Some(slot) = self.held_points(*site, Slot::Field(field)) {
                        held.sources.extend(slot.sources.iter().copied());
                    }
                }
            }
            return held;
        }
        let mut held = owner.unknown_contents();
        for site in &owner.sites {
            if let Some(points) = self.held_points(*site, Slot::Field(field)) {
                held.add(&points);
            }
        }
        if self.reachable_by_others(&owner) {
            held.add(&Points::unknown());
        }
        if held.storage_top() {
            self.add_unnamed_field(field, &mut held);
        }
        held
    }

    fn points(&self, function: FunctionId, expr: &Expr) -> Points {
        if !self.async_arrays.is_empty() && !self.results_unread {
            use typeudon_hir_passes::lift_promise_handlers::{cell_read, started_project_call};
            if let Some(call) = started_project_call(expr)
                && self.tracks_settled(call.function)
            {
                return Points::direct(ReferenceFact::Promise {
                    call: call.expression.id,
                    producer: call.function,
                });
            }
            if let Some(cell) = cell_read(expr)
                && let Some(points) = self.settled_handles(&self.points(function, cell))
            {
                return points;
            }
        }
        match &expr.kind {
            // An operator answers a number, a string or a boolean, never an object or an array.
            ExprKind::Literal(_)
            | ExprKind::Template { .. }
            | ExprKind::Unary { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Binary { .. } => Points::default(),
            ExprKind::Local(id) => self.local_points(*id),
            ExprKind::This => self.this_points(function),
            ExprKind::Module(id) => self.read_static(Static::Module(*id)),
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                ..
            } => self.read_static(Static::Field(*field)),
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. } => self.points(function, value),
            ExprKind::Await(inner) => {
                let points = self.points(function, inner);
                self.settled_handles(&points).unwrap_or(points)
            }
            ExprKind::Conditional { .. } | ExprKind::Logical { .. } => {
                self.chosen_points(function, expr)
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.points(function, value),
            // `x ??= v` answers `x` when it did not store.
            ExprKind::Assign {
                operator:
                    AssignmentOperator::LogicalAnd
                    | AssignmentOperator::LogicalOr
                    | AssignmentOperator::LogicalNullish,
                target,
                value,
            } if self.aliasing => {
                // Why not `unknown` alone: it names no site, so what the place already held
                // would be lost to whoever keeps the answer.
                let kept = match target {
                    Place::Local(id) => self.local_points(*id),
                    Place::Module(id) => self.read_static(Static::Module(*id)),
                    Place::Field {
                        target: FieldTarget::Behavior(field),
                        ..
                    } => self.read_static(Static::Field(*field)),
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        receiver,
                    } => self.object_field(function, *shape, *field, receiver.as_deref()),
                    Place::Index { array, .. } => self
                        .elements(&self.points(function, array))
                        .union(Points::unknown()),
                    Place::Field { .. } => Points::unknown(),
                };
                kept.union(self.points(function, value))
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => self.object_field(function, *shape, *field, receiver.as_deref()),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                self.elements(&self.points(function, array))
            }
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function: callee, ..
                    },
                ..
            } if self.reachable.contains(callee) => {
                if self.tracks_settled(*callee) {
                    Points::direct(ReferenceFact::Promise {
                        call: expr.id,
                        producer: *callee,
                    })
                } else {
                    self.read_points(Key::Return(*callee))
                        .map(Cow::into_owned)
                        .unwrap_or_default()
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(HostCall::List(operation)),
                receiver,
                ..
            } if self.aliasing
                && matches!(
                    operation,
                    ListOp::Fill | ListOp::Reverse | ListOp::Sort | ListOp::Slice | ListOp::Concat
                ) =>
            {
                match operation {
                    // These answer the receiver itself.
                    ListOp::Fill | ListOp::Reverse | ListOp::Sort => receiver
                        .as_deref()
                        .map_or_else(Points::unknown, |receiver| self.points(function, receiver)),
                    _ => Points::site(Site {
                        expr: expr.id,
                        part: 0,
                        kind: SiteKind::Array,
                    }),
                }
            }
            // These answer the receiver itself.
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::ArrayFill | HostCall::ArrayReverse | HostCall::ArrayCopyWithin,
                    ),
                receiver: Some(receiver),
                ..
            } => self.points(function, receiver),
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(_),
                ..
            } if self.copy_is_site(host) => Points::site(Site {
                expr: expr.id,
                part: 0,
                kind: SiteKind::Array,
            }),
            ExprKind::New {
                target: NewTarget::Map(..),
                ..
            } => Points::direct(ReferenceFact::Map(expr.id)),
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::MapLoop(_, MapProjection::Values, _)
                        | HostCall::MapToArray(_, MapProjection::Values),
                    ),
                ..
            } if self.container_values => Points::site(Site {
                kind: SiteKind::Array,
                expr: expr.id,
                part: 0,
            }),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Map(_, MapMember::Get | MapMember::GetPresent)),
                receiver: Some(receiver),
                ..
            } if self.container_values => self.map_values(self.points(function, receiver)),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Map(_, MapMember::Set)),
                receiver,
                ..
            } => receiver
                .as_deref()
                .map_or_else(Points::unknown, |value| self.points(function, value))
                .map_result(self.origins.then_some(expr.id)),
            ExprKind::New { .. } | ExprKind::Record { .. } | ExprKind::Array { .. } => {
                match self.allocation(expr) {
                    Some(site) => Points::site(site),
                    None => Points::unknown(),
                }
            }
            // These answer their receiver, or an element of it.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(_) | HostCall::OpaqueFunction(_)),
                receiver: Some(receiver),
                ..
            } if self.origins => self.points(function, receiver),
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(receiver),
                ..
            } if self.follows_removal(host)
                || self.origins
                    && !matches!(
                        host,
                        HostCall::Native(_)
                            | HostCall::Map(..)
                            | HostCall::MapFirstKey(_)
                            | HostCall::MapToArray(..)
                            | HostCall::MapLoop(..)
                    )
                    && host_effect(host).result == ResultKind::Element =>
            {
                self.elements(&self.points(function, receiver))
            }
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::Map(_, MapMember::Get | MapMember::GetPresent)
                        | HostCall::MapFirstKey(_),
                    ),
                ..
            } if self.origins => Points::site(origin(0, ORIGIN_MAP)),
            ExprKind::Caught(_) if self.origins => Points::site(origin(0, ORIGIN_EXCEPTION)),
            _ if collects_results(expr) => self
                .allocation(expr)
                .map_or_else(Points::unknown, Points::site),
            ExprKind::PromiseThen { .. } if self.origins => Points::site(origin(0, ORIGIN_PROMISE)),
            // A Promise, or what one settled with, which is in the pool.
            ExprKind::Call {
                target: CallTarget::Host(host),
                ..
            } if self.origins && is_promise_call(host) => Points::site(origin(0, ORIGIN_PROMISE)),
            // A host call that is not a native member answers an array of its own or an operand
            // it was given; its result is joined to what it was given only through the pools.
            ExprKind::Call {
                target: CallTarget::Host(host),
                ..
            } if self.origins && !matches!(host, HostCall::Native(_)) => {
                Points::site(origin(expr.id.0, ORIGIN_CALL))
            }
            // These answer a number or a boolean, or a property no object or array is read from.
            ExprKind::ViewIs { .. } | ExprKind::Update { .. } | ExprKind::Assign { .. }
                if self.origins =>
            {
                Points::default()
            }
            ExprKind::Get { target, .. }
                if self.origins && !matches!(target, FieldTarget::Native(_)) =>
            {
                Points::default()
            }
            _ => Points::unknown(),
        }
    }
}

/// The owner of code outside any function: module, field and persistent-object initialisers.
pub(crate) const NO_FUNCTION: FunctionId = FunctionId(u32::MAX);

struct Generate<'a> {
    program: &'a Program,
    escape: &'a mut Escape,
    kinds: &'a Kinds,
    function: FunctionId,
    /// Calls that are the operand of an `await`: the caller waits, so nothing else of the
    /// invocation runs beside the callee.
    awaited: HashSet<ExprId>,
    /// How many promise handlers the traversal is inside; their `return` is not the function's.
    handlers: usize,
    /// The loops the traversal is inside, outermost first.
    loops: Vec<StmtId>,
    /// Whether the iterable must be consumed after its own transfers, decided before them.
    for_of_consumes: Vec<ExtractionUse>,
}
impl<'a> Generate<'a> {
    fn new(
        program: &'a Program,
        escape: &'a mut Escape,
        function: FunctionId,
        kinds: &'a Kinds,
    ) -> Self {
        Self {
            program,
            escape,
            kinds,
            function,
            awaited: HashSet::default(),
            handlers: 0,
            loops: Vec::new(),
            for_of_consumes: Vec::new(),
        }
    }

    fn points(&self, expr: &Expr) -> Points {
        self.escape.points(self.function, expr)
    }
    fn consume(&mut self, expr: &Expr) {
        let points = self.points(expr);
        self.escape.consume(&points);
    }
    fn consume_pool(&mut self, expr: &Expr) {
        let points = self.points(expr);
        self.escape.consume_pool(&points);
    }
    /// `consume` for an operand of a host call that keeps it: a map keeps its keys and values for
    /// any read of a map, anything else for any read of an unknown value.
    fn consume_host(&mut self, host: &HostCall, expr: &Expr) {
        let points = self.points(expr);
        if matches!(
            host,
            HostCall::Map(..)
                | HostCall::MapFirstKey(_)
                | HostCall::MapToArray(..)
                | HostCall::MapLoop(..)
        ) {
            self.escape.consume(&points);
            self.escape.pool_map(&points);
        } else if is_promise_call(host) {
            self.escape.consume(&points);
            self.escape.pool_promise(&points);
        } else if matches!(
            host,
            HostCall::ArrayPush
                | HostCall::ArrayUnshift
                | HostCall::ArraySplice
                | HostCall::ArrayFill
                | HostCall::ArrayCopyWithin
                | HostCall::ArrayConcat { .. }
        ) {
            self.escape.consume(&points);
            self.escape.pool_elements(&points);
        } else {
            self.escape.consume_pool(&points);
        }
    }
    /// `consume` for a value stored into an array this analysis does not follow.
    fn consume_elements(&mut self, expr: &Expr) {
        self.escape.stored_values.insert(expr.id);
        let points = self.points(expr);
        self.escape.consume(&points);
        self.escape.pool_elements(&points);
    }
    fn consume_kept(&mut self, expr: &Expr) {
        let points = self.points(expr);
        self.escape.consume_kept(&points);
    }
    /// Why the answer may turn from private to sharing between rounds and not back: fields only
    /// gain sites, and a round that adds one is followed by another.
    fn members_private(&self, array: &Expr) -> bool {
        match self.escape.array_members {
            ArrayMembers::Share => false,
            ArrayMembers::Private => true,
            ArrayMembers::PrivateOutsideFields => {
                let points = self.points(array);
                // Record the dependency even before any site reaches the receiver.
                self.escape.note(Key::Fields);
                !points.storage_top()
                    && !points.sites.is_empty()
                    && !self.escape.field_holds(&points)
            }
        }
    }

    fn current(&self) -> Option<&'a Function> {
        self.program.functions.get(&self.function)
    }

    fn shared_initial(&mut self, place: Static, value: &Expr, residence: InitialResidence) {
        let held = self.points(value);
        // A constructorless retained Ready root is allocated for that
        // physical field before an argument can be received. Its creation
        // does not itself hand it out. Ordinary kept storage keeps its
        // lifetime rule, and actual publication and later stores still
        // flow through the ordinary escape census.
        let kept = residence != InitialResidence::Host && self.escape.private_statics;
        let new_root = residence == InitialResidence::ReadyRoot && self.escape.checking_received;
        if !(kept || new_root) {
            self.escape.consume(&held);
        }
        self.escape.flow_static(place, &held);
    }

    /// `owner.field = value`.
    fn store(&mut self, owner: &Points, field: FieldId, value: &Points, at: ExprId) {
        if owner.storage_top() {
            self.escape.consume_kept(value);
            self.escape.flow_foreign(field, value);
        }
        for site in &owner.sites {
            let loops = self.loops.clone();
            self.escape
                .flow_stored(*site, Slot::Field(field), value, at, self.function, &loops);
        }
    }

    /// The objects and arrays a `Ready` layout builds together with its parent: its child objects
    /// and the values of its constructed fields.
    fn ready_children(&mut self, expr: &Expr, shape: ShapeId) {
        let mut next = 1;
        let mut pending = vec![(0, shape)];
        while let Some((part, shape)) = pending.pop() {
            let owner = Site {
                expr: expr.id,
                part,
                kind: SiteKind::Object,
            };
            for field in self
                .program
                .objects
                .shapes
                .get(&shape)
                .into_iter()
                .flatten()
            {
                let (identity, child) = match field {
                    ReadyField::Object(child) => (child.identity, Some(child.shape)),
                    ReadyField::ConstructedValue { identity, ty, .. }
                        if !matches!(ty.payload, None | Some(PayloadKind::Scalar(_))) =>
                    {
                        let shape = match ty.payload {
                            Some(PayloadKind::Object(shape)) => Some(shape),
                            _ => None,
                        };
                        (*identity, shape)
                    }
                    _ => continue,
                };
                let site = Site {
                    expr: expr.id,
                    part: next,
                    kind: SiteKind::aggregate(child.is_some()),
                };
                let loops = self.loops.clone();
                self.escape.flow_stored(
                    owner,
                    Slot::Field(identity),
                    &Points::site(site),
                    expr.id,
                    self.function,
                    &loops,
                );
                if let Some(child) = child {
                    pending.push((next, child));
                }
                next += 1;
            }
        }
    }

    fn arguments(&mut self, handed: bool, callee: FunctionId, awaited: bool, arguments: &[Expr]) {
        let function = &self.program.functions[&callee];
        for (index, argument) in arguments.iter().enumerate() {
            let mut value = self.points(argument);
            // Why only a parameter with a site: any other receives no site to write through, so
            // the argument's own site must stay in the value for the writes through it to count.
            if let (Some(parameter), Some(edges)) = (
                function.parameters.get(index).filter(|p| has_origin(&p.ty)),
                self.escape.parameter_edges.as_mut(),
            ) {
                value.sites.retain(|site| {
                    let parameter_site = site.part == ORIGIN_PARAMETER;
                    if parameter_site {
                        edges.insert((BindingId(site.expr.0), parameter.binding));
                    }
                    !parameter_site
                });
            }
            match function.parameters.get(index) {
                Some(parameter)
                    if !function.is_async
                        || awaited
                        || (parameter.ty.payload
                            == Some(PayloadKind::Builtin(BuiltinKind::Promise))
                            && value.only_cell_handles()) =>
                {
                    self.escape.flow_local(parameter.binding, &value);
                }
                _ => {
                    if let Some(parameter) = function.parameters.get(index) {
                        // The body runs up to its first await before the caller continues. Why
                        // not only where names are followed: a parameter left empty names
                        // nothing, so what the body reads out of it would look unshared.
                        self.escape.flow_local(parameter.binding, &value);
                    }
                    if !handed {
                        self.escape.consume(&value);
                    }
                }
            }
        }
    }

    fn written(&mut self, array: &Expr, kind: WriteKind) {
        self.written_points(array.id, self.points(array), kind);
    }

    fn written_points(&mut self, array: ExprId, owner: Points, kind: WriteKind) {
        if owner.storage_top() {
            self.escape.unnamed_writes.insert((self.function, false));
        }
        for site in owner.sites {
            self.escape.record_write(site);
            self.escape
                .writes
                .entry(site)
                .or_default()
                .insert((array, kind));
            self.escape
                .write_functions
                .entry(site)
                .or_default()
                .insert(self.function);
        }
    }

    /// The array a copying call builds holds what its sources hold, and the operands appended
    /// to it.
    fn copy_sources(&mut self, copy: &Expr, sources: &CopySources<'_>) {
        for array in &sources.arrays {
            self.copy_elements(copy, array);
        }
        let result = Site {
            expr: copy.id,
            part: 0,
            kind: SiteKind::Array,
        };
        for argument in sources.appended() {
            let value = self.points(argument);
            let loops = self.loops.clone();
            self.escape.flow_stored(
                result,
                Slot::Element,
                &value,
                argument.id,
                self.function,
                &loops,
            );
        }
    }

    /// The array a `slice` builds holds what the array it copies holds.
    fn copy_elements(&mut self, copy: &Expr, array: &Expr) {
        let owner = self.points(array);
        let held = self.escape.elements(&owner);
        let result = Site {
            expr: copy.id,
            part: 0,
            kind: SiteKind::Array,
        };
        self.escape.flow_field(result, Slot::Element, &held);
    }

    /// The elements of every array `array` can name are replaced or read by code this module
    /// does not follow.
    fn elements_unknown(&mut self, array: &Expr) {
        self.written(array, WriteKind::Unknown);
        self.escape_held_elements(array);
        let owner = self.points(array);
        for site in &owner.sites {
            self.escape
                .flow_field(*site, Slot::Element, &Points::unknown());
        }
    }

    /// When the result is not followed, a removed element can reappear
    /// through an unknown name even though the receiver stays private.
    fn escape_held_elements(&mut self, array: &Expr) {
        let owner = self.points(array);
        for site in &owner.sites {
            if let Some(held) = self
                .escape
                .held_points(*site, Slot::Element)
                .map(Cow::into_owned)
            {
                self.escape.consume(&held);
                self.escape.pool_elements(&held);
            }
        }
    }

    fn call(
        &mut self,
        expr: &Expr,
        callee: FunctionId,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        built: Option<Points>,
    ) {
        // A retained reference can be changed after the helper returns.
        // Mark the actual sites even in runs that omit transport helpers
        // or assume handover for a different argument of the same call.
        if let Some(abi) = self.program.behaviour_call_abis.get(&callee) {
            for &position in &abi.foreign_element_writes {
                if let Some(argument) = arguments.get(position + 1) {
                    let points = self.points(argument);
                    for &site in &points.sites {
                        self.escape.publish(site);
                    }
                    self.escape.consume(&points);
                    self.written_points(argument.id, points, WriteKind::Unknown);
                }
            }
        }
        let handed = self.escape.handed.contains(&expr.id);
        if !self.escape.reachable.contains(&callee) {
            if !handed {
                for argument in arguments {
                    self.consume(argument);
                }
                if let Some(receiver) = receiver {
                    self.consume(receiver);
                }
            }
            return;
        }
        let awaited = self.awaited.contains(&expr.id);
        self.arguments(handed, callee, awaited, arguments);
        let owner = built.or_else(|| receiver.map(|receiver| self.points(receiver)));
        if let Some(owner) = owner {
            if self.escape.receivers.contains(&callee) {
                self.escape.flow_this(callee, &owner);
            } else {
                self.escape.consume(&owner);
            }
        }
    }
}
/// A conservative unknown receiver read, or a semantic extraction whose
/// actual downstream consumption is tracked by the same points-to graph.
#[derive(Clone, Copy)]
enum ExtractionUse {
    None,
    Conservative,
    Observed(Site),
}

impl Generate<'_> {
    fn expr(&mut self, expr: &Expr) {
        let cloned_call = matches!(&expr.kind, ExprKind::Call { target: CallTarget::Project { function, .. }, .. } if self.escape.clone_sites.contains_key(function));
        if cloned_call {
            self.escape
                .contexts
                .insert(expr.id, (self.function, self.loops.clone()));
        }
        if let Some(site) = self.escape.allocation(expr) {
            if self.escape.origins
                && site.kind == SiteKind::Array
                && matches!(self.kinds.expr(expr), Kind::Typed | Kind::Other)
            {
                self.escape.other_storage.insert(expr.id);
            }
            self.escape
                .contexts
                .insert(expr.id, (self.function, self.loops.clone()));
            let scalar_array = match &expr.kind {
                ExprKind::Array { element, .. } => scalar_elements(*element),
                ExprKind::New { target, .. } => match target {
                    NewTarget::Array(element) => scalar_elements(*element),
                    NewTarget::ArrayFromNative(_)
                    | NewTarget::ArrayFromNativeElements(_)
                    | NewTarget::ArrayFromNativeNulls
                    | NewTarget::NativeArray(_)
                    | NewTarget::NativeArrayOfElements(_)
                    | NewTarget::NativeArrayOfPositions(_)
                    | NewTarget::NativeArrayOfNulls
                    | NewTarget::TypedArray(_)
                    | NewTarget::TypedArrayLiteral(_) => true,
                    _ => false,
                },
                _ => false,
            };
            if scalar_array {
                self.escape.scalar_arrays.insert(expr.id);
            }
        }
        self.expression(expr);
    }

    /// A binary operator, or the comparison a `case` makes.
    fn compare(&mut self, operator: BinaryOperator, left: &Expr, right: &Expr) {
        let strict = matches!(
            operator,
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
        );
        let loose = matches!(
            operator,
            BinaryOperator::Equality | BinaryOperator::Inequality
        );
        let against_absence = [left, right].into_iter().any(|operand| {
            matches!(
                operand.kind,
                ExprKind::Literal(Literal::Null | Literal::Undefined)
            )
        });
        // A test against absence keeps no reference, with either equality.
        let observes_only =
            (strict || loose) && against_absence || strict && self.escape.private_statics;
        if !observes_only {
            self.consume_kept(left);
            self.consume_kept(right);
        }
    }

    fn for_of(&mut self, binding: &Binding, iterable: &Expr) {
        // An element the loop binds as a number, a string or a boolean is no object.
        let (element, consume_iterable) = if matches!(
            binding.declared.payload,
            None | Some(PayloadKind::Scalar(_))
        ) {
            (Points::default(), ExtractionUse::None)
        } else if self.escape.origins
            && matches!(
                iterable.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::MapLoop(..)),
                    ..
                }
            )
        {
            (Points::site(origin(0, ORIGIN_MAP)), ExtractionUse::None)
        } else {
            // The loop hands its binding the elements the array holds, not
            // the container itself. An unknown element can be mutated or
            // published by the body, but cannot name a private array merely
            // by being stored in it. Actual references from an element back
            // to a container remain in the shared held-site graph.
            let owner = self.points(iterable);
            let mut element = self.escape.elements(&owner);
            let needs_proof = element.storage_top()
                && !(self.escape.array_members == ArrayMembers::Private
                    && self.escape.private_array_points(&owner));
            let consumption = if !needs_proof {
                ExtractionUse::None
            } else if self.escape.container_values
                && self.escape.array_members == ArrayMembers::Private
            {
                ExtractionUse::Observed(element.trace_extraction(iterable.id))
            } else {
                ExtractionUse::Conservative
            };
            (element, consumption)
        };
        self.escape.flow_local(binding.id, &element);
        self.for_of_consumes.push(consume_iterable);
    }

    fn end_for_of(&mut self, iterable: &Expr) {
        let consumes = match self.for_of_consumes.pop().unwrap() {
            ExtractionUse::None => false,
            ExtractionUse::Conservative => true,
            ExtractionUse::Observed(origin) => self.escape.observed_escape(&origin),
        };
        if consumes {
            self.consume(iterable);
        }
    }

    fn return_value(&mut self, value: &Expr) {
        if let Some(Reference::Local(id)) = crate::private_arrays::reference(value)
            && self.escape.ends_with_return.contains(&(self.function, id))
        {
            let unknown = Points::unknown();
            self.escape.flow_return(self.function, &unknown);
            if self.escape.tracks_settled(self.function) {
                self.escape.flow_settled(self.function, &unknown);
            }
            return;
        }
        let points = self.points(value);
        // What a function that outside code starts returns is handed to that code.
        if (self.escape.external.contains(&self.function)
            && (self.escape.private_statics || points.has_promise()))
            || (self.escape.unknown_inputs.contains(&self.function) && points.has_promise())
        {
            self.escape.consume(&points);
        }
        if self.handlers == 0 && !self.current().is_some_and(|function| function.is_async) {
            self.escape.flow_return(self.function, &points);
        } else {
            // The caller names the returned value through a promise or past a handler, so
            // what it receives is an object this analysis cannot follow.
            let unknown = self.escape.unknown_promise();
            self.escape.flow_return(self.function, &unknown);
            if self.handlers == 0 && self.escape.tracks_settled(self.function) {
                self.escape.flow_settled(self.function, &points);
                return;
            }
            if self.escape.results_unread && self.handlers == 0 {
                return;
            }
            // The promise is a pool the caller reads the value back from, and what the caller
            // then does with it names no site. Why not only pooled: every query would have to ask
            // for what was returned beside what escaped.
            self.escape.consume(&points);
            self.escape.pool_promise(&points);
        }
    }

    fn enter_handler(&mut self, handler: &PromiseHandler, fulfilled_from: Option<&Expr>) {
        for capture in &handler.captures {
            let held = self.escape.local_points(*capture);
            self.escape.consume(&held);
        }
        if handler.captures_this {
            let held = self.escape.this_points(self.function);
            self.escape.consume(&held);
        }
        for (at, parameter) in handler.parameters.iter().enumerate() {
            let held = (at == 0)
                .then(|| {
                    fulfilled_from
                        .and_then(|value| self.escape.settled_handles(&self.points(value)))
                })
                .flatten()
                .unwrap_or_else(|| self.escape.unknown_promise());
            self.escape.flow_local(parameter.id, &held);
        }
        self.handlers += 1;
    }

    fn expression(&mut self, expr: &Expr) {
        match &expr.kind {
            // Positions that keep the reference inside the invocation: the node's own consumer
            // decides what its value is used for.
            ExprKind::Get {
                target: FieldTarget::Behavior(_),
                receiver: Some(receiver),
            } if (self.escape.private_statics || self.escape.checking_received)
                && !matches!(receiver.kind, ExprKind::This) =>
            {
                // Another behaviour's field: what it holds is read by code outside this one.
                self.consume(expr);
            }
            ExprKind::Get { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            // This writes only an immutable String into a private lexical packet.
            | ExprKind::SetCaughtScalar { .. } => {}
            ExprKind::Await(inner) => {
                if matches!(inner.kind, ExprKind::Call { .. }) {
                    self.awaited.insert(inner.id);
                }
            }
            // A test of truth keeps no reference.
            ExprKind::Conditional { .. } => {}
            ExprKind::Index(typeudon_hir::IndexRead { index, .. }) => self.consume_kept(index),
            ExprKind::Assign {
                operator,
                target,
                value,
            } => self.assign(*operator, target, value),
            ExprKind::Update { target, .. } => {
                self.write_place(target);
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call_expression(expr, target, receiver.as_deref(), arguments),
            ExprKind::New { target, arguments } => self.new_expression(expr, target, arguments),
            ExprKind::PromiseThen { promise, fulfilled, .. } => {
                let held = self.points(promise);
                let held = if fulfilled.is_some() { held.without_promises() } else { held };
                self.escape.consume(&held);
                self.escape.pool_promise(&held);
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                ..
            } => {}
            // Every other operand is read for a value this analysis does not follow.
            ExprKind::Unary { argument, .. } => self.consume_kept(argument),
            ExprKind::NumberText { value, .. } => self.consume_kept(value),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.compare(*operator, left, right),
            // The value is one of the operands, which flows to wherever the result goes.
            ExprKind::Logical { .. } => {}
            // A literal's values are what the new object or array holds: they escape with it, not
            // at the literal.
            ExprKind::Record { fields, .. } => self.record_literal(expr, fields),
            ExprKind::Array { items, element } => self.array_literal(expr, items, *element),
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.consume(value);
                }
            }
        }
    }
    /// The existing started/read cell operations transport the handle or
    /// deliver its value, not a publication of the fulfilled array.
    fn cell_transport(&mut self, expr: &Expr, receiver: Option<&Expr>) -> bool {
        use typeudon_hir_passes::lift_promise_handlers::{cell_read, started_project_call};
        let Some(receiver) = receiver else {
            return false;
        };
        if started_project_call(expr).is_none() && cell_read(expr).is_none() {
            return false;
        }
        let held = self.points(receiver);
        if !held.has_promise() {
            return false;
        }
        self.escape.consume(&held.without_promises());
        true
    }

    fn call_expression(
        &mut self,
        expr: &Expr,
        target: &CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) {
        match target {
            CallTarget::Project { function, .. } => {
                self.call(expr, *function, receiver, arguments, None);
            }
            CallTarget::Host(_) if self.escape.handed.contains(&expr.id) => {}
            CallTarget::Host(_) if self.cell_transport(expr, receiver) => {}
            CallTarget::Host(
                HostCall::MapFirstKey(_)
                | HostCall::MapLoop(_, MapProjection::Keys, _)
                | HostCall::MapToArray(_, MapProjection::Keys),
            ) if self.escape.container_values => {
                // Key projections cannot publish the Map or its values.
                // The insertion has already escaped every reference key.
            }
            CallTarget::Host(
                HostCall::MapLoop(_, MapProjection::Values, _)
                | HostCall::MapToArray(_, MapProjection::Values),
            ) if self.escape.container_values => {
                // Values are the same references as an individual read,
                // even in a fresh array.
                let owner = receiver.map_or_else(Points::unknown, |r| self.points(r));
                let held = self.escape.map_values(owner);
                let result = Site {
                    kind: SiteKind::Array,
                    expr: expr.id,
                    part: 0,
                };
                self.escape.flow_field(result, Slot::Element, &held);
            }
            CallTarget::Host(HostCall::Map(_, member)) if self.escape.container_values => {
                // A Map operation does not publish the receiver. Keys
                // are not followed, so aliases of keys must still escape.
                if let Some(key) = arguments.first() {
                    self.consume(key);
                }
                if *member == MapMember::Set
                    && let Some(value) = arguments.get(1)
                {
                    let owner = receiver.map_or_else(Points::unknown, |r| self.points(r));
                    let held = self.points(value);
                    if owner.has_foreign_map_origin() {
                        self.escape.consume(&held);
                    }
                    for source in owner.sources {
                        if let ReferenceFact::Map(id) = source {
                            self.escape.flow_field(Site::map(id), Slot::Element, &held);
                        }
                    }
                }
            }
            // The fresh array holds what its sources hold, and no source is kept or changed.
            CallTarget::Host(host)
                if receiver.is_some()
                    && self.escape.copy_is_site(host)
                    && host_effect(host).length == Length::Same =>
            {
                let array = receiver.unwrap_or(expr);
                if let Some(sources) = copy_sources(self.kinds, host, array, arguments) {
                    self.copy_sources(expr, &sources);
                    for operand in &sources.undecided {
                        self.consume_kept(operand);
                    }
                }
            }
            // Members that change or read the array they are called on and keep no reference
            // to it: the array stays private, and what they add or take out is followed.
            CallTarget::Host(
                host @ (HostCall::ArrayPush
                | HostCall::ArrayUnshift
                | HostCall::ArrayPop
                | HostCall::ArrayShift
                | HostCall::ArraySplice
                | HostCall::ArraySlice
                | HostCall::ArrayIndexOf
                | HostCall::ArrayIncludes
                | HostCall::ArrayIndexOccupied
                | HostCall::ArrayLastIndexOf
                | HostCall::ArrayFill
                | HostCall::ArrayReverse
                | HostCall::ArrayJoin),
            ) if receiver.is_some_and(|array| self.members_private(array)) => {
                let array = receiver.unwrap_or(expr);
                self.private_array_call(expr, host, array, arguments);
            }
            // Leaving a hole changes the destination's length, not the source it reads.
            CallTarget::Host(HostCall::ArrayPushHole) => {
                if let Some(receiver) = receiver {
                    self.written(receiver, WriteKind::Push);
                }
            }
            // The catalog's compile-time layout proofs do not hand over an array.
            CallTarget::Host(host) if host_effect(host).array_layout_requirement => {}
            CallTarget::Host(host) => {
                let effect = host_effect(host);
                // Why the catalog: a call that changes its array through no place of the program
                // writes it like one.
                if effect.reach == Reach::Contained
                    && !effect.native_container
                    && let Some(change) = crate::effects::named_change(expr)
                {
                    self.written(change.array, WriteKind::Unknown);
                }
                self.flow_host_result(expr, host, receiver, arguments);
                self.consume_host_operands(host, receiver, arguments);
            }
        }
    }

    fn private_array_call(
        &mut self,
        expr: &Expr,
        host: &HostCall,
        array: &Expr,
        arguments: &[Expr],
    ) {
        let effect = host_effect(host);
        let fill = *host == HostCall::ArrayFill;
        if effect.writes_elements || effect.length != Length::Same {
            let kind = if fill {
                WriteKind::Fill
            } else {
                match effect.length {
                    Length::Appends | Length::Inserts => WriteKind::Push,
                    Length::RemovesOne | Length::Shrinks | Length::Changes => WriteKind::Shrink,
                    _ => WriteKind::Unknown,
                }
            };
            self.written(array, kind);
        }
        // `splice` stores its operands after the start and count; other calls store
        // from the first operand onward.
        let stored: Vec<_> = effect.stores.operands(arguments).collect();
        let stored_empty = stored.is_empty();
        if !stored_empty {
            let owner = self.points(array);
            for argument in &stored {
                let value = self.points(argument);
                if owner.storage_top() {
                    self.escape.stored_values.insert(argument.id);
                    self.escape.consume(&value);
                    self.escape.pool_elements(&value);
                }
                let loops = self.loops.clone();
                for site in &owner.sites {
                    self.escape.flow_stored(
                        *site,
                        Slot::Element,
                        &value,
                        argument.id,
                        self.function,
                        &loops,
                    );
                    // `fill` puts its one operand in every position, which the
                    // tree proof must count as more than one store.
                    if fill {
                        self.escape.flow_stored(
                            *site,
                            Slot::Element,
                            &value,
                            expr.id,
                            self.function,
                            &loops,
                        );
                    }
                }
            }
        }
        match host {
            _ if self.escape.copy_is_site(host) => {
                if let Some(sources) = copy_sources(self.kinds, host, array, arguments) {
                    self.copy_sources(expr, &sources);
                }
            }
            // The result already reads the receiver's element slot. Keep the
            // shrink above and the old edges for aliases of the removed value.
            _ if self.escape.follows_removal(host) => {}
            HostCall::ArrayPop | HostCall::ArrayShift | HostCall::ArraySplice => {
                self.escape_held_elements(array)
            }
            _ => match effect.result {
                ResultKind::Element | ResultKind::Fresh | ResultKind::Unknown => {
                    self.elements_unknown(array);
                }
                ResultKind::Scalar | ResultKind::Receiver => {}
            },
        }
        if stored_empty || effect.length == Length::RemovesOne {
            for argument in arguments {
                self.consume_elements(argument);
            }
        }
    }

    fn flow_host_result(
        &mut self,
        expr: &Expr,
        host: &HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) {
        if self.escape.aliasing && matches!(host, HostCall::List(ListOp::Slice | ListOp::Concat)) {
            // The new list's elements come from lists this module does not follow.
            let site = Site {
                expr: expr.id,
                part: 0,
                kind: SiteKind::Array,
            };
            self.escape
                .flow_field(site, Slot::Element, &Points::unknown());
        }
        if self.escape.origins
            && let Some(receiver) = receiver
            && let Some(sources) = copy_sources(self.kinds, host, receiver, arguments)
        {
            let result = origin(expr.id.0, ORIGIN_CALL);
            let mut held = Points::default();
            for array in &sources.arrays {
                held.add(&self.escape.elements(&self.points(array)));
            }
            for operand in sources.appended() {
                held.add(&self.points(operand));
            }
            self.escape.flow_field(result, Slot::Element, &held);
        }
        if self.escape.origins && matches!(host, HostCall::MapToArray(..)) {
            // The array of a map's keys or values holds what any map holds.
            let result = origin(expr.id.0, ORIGIN_CALL);
            self.escape
                .flow_field(result, Slot::Element, &Points::site(origin(0, ORIGIN_MAP)));
        }
        if collects_results(expr)
            && let Some(site) = self.escape.allocation(expr)
        {
            // Over an array value the one argument is the array of the Promises, not a value one
            // of them settles with.
            let over_array = results_call(expr).is_some_and(|(_, held)| held.is_some());
            for argument in arguments {
                let held = if over_array {
                    self.escape.unknown_promise()
                } else {
                    self.points(argument)
                };
                let loops = self.loops.clone();
                self.escape.flow_stored(
                    site,
                    Slot::Element,
                    &held,
                    argument.id,
                    self.function,
                    &loops,
                );
            }
        }
    }

    fn consume_host_operands(
        &mut self,
        host: &HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) {
        // Why the row: a call that keeps an operand in memory or reaches beyond its operands
        // can give it back from a later read; one that does not only shares it.
        let effect = host_effect(host);
        let keeps = keeps_operands(host, &effect);
        if let Some(receiver) = receiver {
            if keeps && !returns_receiver(host) {
                self.consume_host(host, receiver);
            } else if self.escape.results_unread && matches!(host, HostCall::ArraySlice) {
                // Why `slice` only shares what the array holds here: it counts as
                // sharing an array a field holds, and the field of a result not yet
                // returned has no reader. The copy holds the same elements.
                let points = self.points(receiver);
                let held = self.escape.elements(&points);
                self.escape.consume_kept(&held);
            } else {
                self.consume_kept(receiver);
            }
        }
        let copied =
            receiver.and_then(|receiver| copy_sources(self.kinds, host, receiver, arguments));
        for (index, argument) in arguments.iter().enumerate() {
            if !reads_array_only(host, index) {
                // Why: an operand the call does not spread is an element of the fresh result.
                let single_element = copied.as_ref().is_some_and(|sources| {
                    sources.appended().any(|operand| operand.id == argument.id)
                });
                if keeps || single_element {
                    self.consume_host(host, argument);
                } else {
                    self.consume_kept(argument);
                }
            } else if effect.written_argument == Some(index) {
                // A copy replaces the destination's elements without a visible store.
                // Its source is only read: `SystemArray` takes arrays of numbers and
                // booleans, so no element is an object the destination could share.
                self.elements_unknown(argument);
            }
        }
    }

    fn new_expression(&mut self, expr: &Expr, target: &NewTarget, arguments: &[Expr]) {
        let built = self.escape.allocation(expr);
        match (target, built) {
            (NewTarget::Constructor { function, .. }, Some(site)) => {
                self.call(expr, *function, None, arguments, Some(Points::site(site)));
            }
            (NewTarget::Ready(shape), Some(_)) => self.ready_children(expr, *shape),
            // The closed container solve follows the newly decoded tree
            // instead of injecting an unknown element. The positions
            // identify all scalar leaves separately from their parent.
            (NewTarget::ArrayFromJagged(kind), Some(site))
                if self.escape.container_values && arguments.len() == 2 =>
            {
                let positions = &arguments[0];
                for argument in arguments {
                    self.consume_kept(argument);
                }
                let mut owner = site;
                let mut element = *kind;
                while let ArrayElementKind::Array(child) = element {
                    element = child.element();
                    let row = Site {
                        expr: if element.is_reference() {
                            expr.id
                        } else {
                            positions.id
                        },
                        part: if element.is_reference() {
                            owner.part + 1
                        } else {
                            0
                        },
                        kind: SiteKind::Array,
                    };
                    self.escape
                        .flow_field(owner, Slot::Element, &Points::site(row));
                    owner = row;
                }
            }

            // The object is untracked, but its constructor's parameters still hold the arguments.
            (NewTarget::Constructor { function, .. }, None) => {
                self.call(expr, *function, None, arguments, None);
            }
            _ => {
                // Elements the arguments supply are not followed.
                if let Some(site) = built.filter(|site| site.array_like()) {
                    self.escape
                        .flow_field(site, Slot::Element, &Points::unknown());
                }
                for argument in arguments {
                    if matches!(target, NewTarget::Native(_)) {
                        self.consume_pool(argument);
                    } else {
                        self.consume_kept(argument);
                    }
                }
            }
        }
    }
    fn record_literal(&mut self, expr: &Expr, fields: &[RecordItem]) {
        let built = self.escape.allocation(expr);
        let shape = match expr.kind {
            ExprKind::Record { shape, .. } => Some(shape),
            _ => None,
        };
        for field in fields {
            match (built, field) {
                (Some(site), RecordItem::Field(identity, value)) => {
                    let mut held = self.points(value);
                    // An extern's answer is unknown, but not to a field that holds only scalars.
                    if shape.is_some_and(|shape| {
                        self.escape
                            .scalar_object_fields
                            .contains(&(shape, *identity))
                    }) {
                        held.sources.clear();
                    }
                    let loops = self.loops.clone();
                    self.escape.flow_stored(
                        site,
                        Slot::Field(*identity),
                        &held,
                        value.id,
                        self.function,
                        &loops,
                    );
                }
                // A spread reads the source's fields and keeps no reference to the source;
                // what the fields hold is held by the new object too.
                (Some(site), RecordItem::Spread { value, fields, .. }) => {
                    let source = self.points(value);
                    for (from, to) in fields {
                        // Why as a read of the field: what others stored through a reference to
                        // the source is copied too.
                        let mut held = source.unknown_contents();
                        for owner in &source.sites {
                            if let Some(points) =
                                self.escape.held_points(*owner, Slot::Field(*from))
                            {
                                held.add(&points);
                            }
                        }
                        if self.escape.reachable_by_others(&source) {
                            held.add(&Points::unknown());
                        }
                        if held.storage_top() {
                            self.escape.add_unnamed_field(*from, &mut held);
                        }
                        let loops = self.loops.clone();
                        self.escape.flow_stored(
                            site,
                            Slot::Field(*to),
                            &held,
                            value.id,
                            self.function,
                            &loops,
                        );
                    }
                }
                (None, RecordItem::Field(identity, value)) if self.escape.origins => {
                    // A record this analysis does not track still stores what it is given
                    // in the field every read of it names.
                    let held = self.points(value);
                    self.escape.flow_foreign(*identity, &held);
                    self.consume(value);
                }
                (None, RecordItem::Spread { value, fields, .. }) if self.escape.origins => {
                    for (from, to) in fields {
                        let held = self
                            .escape
                            .field_union
                            .get(from)
                            .cloned()
                            .unwrap_or_default();
                        self.escape.flow_foreign(*to, &held);
                    }
                    self.consume(value);
                }
                _ => self.consume(field.value()),
            }
        }
    }
    fn array_literal(&mut self, expr: &Expr, items: &[ArrayItem], element: ArrayElementKind) {
        let built = self.escape.allocation(expr);
        for item in items {
            match (built, item) {
                (Some(site), ArrayItem::Element(value) | ArrayItem::Guarded { value, .. }) => {
                    let held = self.points(value);
                    let loops = self.loops.clone();
                    self.escape.flow_stored(
                        site,
                        Slot::Element,
                        &held,
                        value.id,
                        self.function,
                        &loops,
                    );
                }
                (Some(_), ArrayItem::Spread(value)) if self.escape.container_values => {
                    self.copy_elements(expr, value);
                }
                (site, ArrayItem::Spread(value)) => {
                    // The spread's elements are not tracked into this array.
                    if let Some(site) = site {
                        self.escape
                            .flow_field(site, Slot::Element, &Points::unknown());
                    }
                    // Copying scalar elements out of an array keeps no reference to it.
                    if !((self.escape.private_statics || self.escape.checking_received)
                        && scalar_elements(element))
                    {
                        self.consume(value);
                    }
                }
                (None, ArrayItem::Element(value) | ArrayItem::Guarded { value, .. }) => {
                    self.consume(value);
                }
            }
        }
    }
}
/// Whether an array of this element kind holds no object or array of the program. A host object
/// or a behaviour is a handle that a copy of the array holds too.
fn scalar_elements(kind: ArrayElementKind) -> bool {
    matches!(
        kind,
        ArrayElementKind::Scalar(_)
            | ArrayElementKind::Int32Number
            | ArrayElementKind::Int64BigInt
            | ArrayElementKind::NullHoles(_)
            | ArrayElementKind::SparseNullableScalar(_)
            | ArrayElementKind::NullableScalar(_)
            | ArrayElementKind::External(_)
            | ArrayElementKind::NullableExternal(_)
    )
}
/// The `Promise.all` call that builds the array of results `expr` is, or is a Promise of: the call
/// itself, the read of the Promise it answers, or the `await` of either. Over an array value of
/// Promises it comes with the type of the array it builds.
pub(crate) fn results_call(expr: &Expr) -> Option<(&Expr, Option<ValueType>)> {
    match &expr.kind {
        ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseCombinator {
                    race: false,
                    results: true,
                    held,
                }),
            ..
        } => Some((expr, *held)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseCellValue(..)),
            receiver: Some(read),
            ..
        }
        | ExprKind::Await(read) => results_call(read),
        _ => None,
    }
}
/// A `Promise.all` call whose results are read. What each element settles with is a store into
/// the array it builds.
fn collects_results(expr: &Expr) -> bool {
    results_call(expr).is_some_and(|(call, _)| call.id == expr.id)
}
/// A value built at the expression itself, which nothing else names yet.
fn is_allocation(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::New { .. } | ExprKind::Record { .. } | ExprKind::Array { .. }
    )
}
/// Whether nothing else holds the value of `expr`: it is built here, or every `return` of the
/// function it calls gives such a value.
pub fn builds_unheld(program: &Program, expr: &Expr) -> bool {
    unheld(program, expr, &mut HashSet::default())
}

/// `builds_unheld` with the functions whose returns are being asked already. Why not a returned
/// local: an earlier statement may have
/// stored it elsewhere.
fn unheld(program: &Program, expr: &Expr, assumed: &mut HashSet<FunctionId>) -> bool {
    match &expr.kind {
        ExprKind::Conditional { yes, no, .. } => {
            unheld(program, yes, assumed) && unheld(program, no, assumed)
        }
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => {
            // A recursive return adds no value of its own.
            if !assumed.insert(*function) {
                return true;
            }
            let Some(callee) = program.functions.get(function).filter(|f| !f.is_async) else {
                return false;
            };
            struct Returns<'a> {
                program: &'a Program,
                assumed: &'a mut HashSet<FunctionId>,
                unheld: bool,
            }
            impl visit::Visit for Returns<'_> {
                fn stmt(&mut self, stmt: &Stmt) {
                    if let StmtKind::Return(Some(value)) = &stmt.kind {
                        self.unheld &= unheld(self.program, value, self.assumed);
                    }
                    visit::walk_stmt(self, stmt);
                }
            }
            let mut returns = Returns {
                program,
                assumed,
                unheld: true,
            };
            visit::function(&mut returns, callee);
            returns.unheld
        }
        _ => is_allocation(expr),
    }
}

/// Host calls that make, settle or read a Promise: what they are given and what they answer is in
/// the pool of what Promises settle with. The calls on a caught reason packet are not listed: what
/// they are given goes to every pool.
fn is_promise_call(host: &HostCall) -> bool {
    matches!(
        host,
        HostCall::PromiseResolve(_)
            | HostCall::PromiseReject
            | HostCall::PromiseCellReason
            | HostCall::PromiseCellReasonValue(_)
            | HostCall::PromiseExecutorCell { .. }
            | HostCall::PromiseExecutorSettle { .. }
            | HostCall::PromiseExecutorAdopt
            | HostCall::PromiseExecutorPending
            | HostCall::PromiseExecutorResult
            | HostCall::PromiseAdopt(_)
            | HostCall::PromiseAdoptThenable { .. }
            | HostCall::PromiseStart
            | HostCall::PromiseCellValue(..)
            | HostCall::PromiseCombinator { .. }
    )
}

/// Whether a host call can keep an operand and give it back from a later read: it stores it, the
/// host holds it, or the row says it reaches further than its operands.
fn keeps_operands(host: &HostCall, effect: &HostEffect) -> bool {
    is_promise_call(host)
        || match host {
            HostCall::Native(_)
            | HostCall::Map(..)
            | HostCall::MapFirstKey(_)
            | HostCall::MapToArray(..)
            | HostCall::MapLoop(..) => true,
            // Copies the elements of its operands into a new array: the arrays they hold stay where
            // they were stored.
            HostCall::ArrayConcat { .. } => false,
            _ => effect.retains || effect.reach != Reach::Contained,
        }
}
/// Calls that answer their receiver: they store their operands in it, and the receiver itself is
/// only shared, since the result names it.
fn returns_receiver(host: &HostCall) -> bool {
    matches!(
        host,
        HostCall::ArrayFill | HostCall::ArrayReverse | HostCall::ArrayCopyWithin
    )
}
/// Host calls that read or write the elements of the array argument and keep no reference to it.
fn reads_array_only(host: &HostCall, index: usize) -> bool {
    match host {
        HostCall::SystemByteArray(
            ByteArrayCall::Get | ByteArrayCall::Set | ByteArrayCall::Length,
        )
        | HostCall::SystemNativeByteArray(
            ByteArrayCall::Get | ByteArrayCall::Set | ByteArrayCall::Length,
        )
        | HostCall::BitConverter(_) => index == 0,
        HostCall::SystemArray(call) => call.array_arguments().contains(&index),
        _ => false,
    }
}
impl Generate<'_> {
    fn write_place(&mut self, place: &Place) {
        match place {
            Place::Index { array, .. } => self.written(array, WriteKind::Store),
            Place::Field {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } => self.written(array, WriteKind::Unknown),
            // Why not a constructor's write of its own object: it builds the value, and no one
            // else names it yet.
            Place::Field {
                target: FieldTarget::Object { .. } | FieldTarget::ObjectPresence { .. },
                receiver,
            } if !self.constructs(receiver.as_deref()) => {
                let owner = match receiver {
                    Some(receiver) => self.points(receiver),
                    None => self.escape.this_points(self.function),
                };
                if owner.storage_top() {
                    self.escape.unnamed_writes.insert((self.function, true));
                }
                for site in owner.sites {
                    self.escape.record_write(site);
                    self.escape
                        .write_functions
                        .entry(site)
                        .or_default()
                        .insert(self.function);
                }
            }
            _ => {}
        }
    }

    /// Whether `receiver` is the object the running constructor builds.
    fn constructs(&self, receiver: Option<&Expr>) -> bool {
        receiver.is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
            && self
                .current()
                .is_some_and(|function| function.kind == CallableKind::Constructor)
    }

    fn assign(&mut self, operator: AssignmentOperator, target: &Place, value: &Expr) {
        self.write_place(target);
        // `||=`, `&&=` and `??=` store the value into the target like `=` when they store at all.
        if !matches!(
            operator,
            AssignmentOperator::Assign
                | AssignmentOperator::LogicalAnd
                | AssignmentOperator::LogicalOr
                | AssignmentOperator::LogicalNullish
        ) {
            self.consume(value);
            return;
        }
        let held = self.points(value);
        match target {
            Place::Local(id) => {
                if self.current().is_some_and(|function| {
                    function
                        .parameters
                        .iter()
                        .any(|parameter| parameter.binding == *id)
                }) {
                    // The caller still names the object the parameter was bound to.
                    self.escape.consume(&held);
                }
                self.escape.flow_local(*id, &held);
            }
            Place::Field {
                target: FieldTarget::Object { field, .. },
                receiver,
            } => {
                let owner = match receiver {
                    Some(receiver) => self.points(receiver),
                    None => self.escape.this_points(self.function),
                };
                // Only a constructor sets what an object holds, and only on itself: a field
                // replaced later would leave names for the old value that nothing here follows.
                let own = self.constructs(receiver.as_deref());
                // The exclusive-tree/container solves follow every old and new value stored
                // into an identified owner's slot. Unknown owners still publish their values,
                // and the escape closure publishes every value held by an escaped owner.
                let followed = (self.escape.ownership_mode == OwnershipMode::ExclusiveTree
                    || self.escape.container_values)
                    && !owner.storage_top();
                if !own && !followed {
                    // Why numbers are told apart: a number array holds no other site, so
                    // escaping it covers every old name the replacement leaves.
                    if matches!(
                        self.kinds.field(*field),
                        Kind::Array(
                            ArrayElementKind::Int32Number
                                | ArrayElementKind::Scalar(ScalarKind::Number)
                        )
                    ) {
                        for site in &held.sites {
                            self.escape.escape_site(*site);
                        }
                    } else {
                        self.escape.consume_kept(&held);
                    }
                }
                self.store(&owner, *field, &held, value.id);
            }
            Place::Index { array, .. } => {
                let owner = self.points(array);
                if owner.storage_top() {
                    self.escape.consume(&held);
                    self.escape.pool_elements(&held);
                }
                for site in &owner.sites {
                    let loops = self.loops.clone();
                    self.escape.flow_stored(
                        *site,
                        Slot::Element,
                        &held,
                        value.id,
                        self.function,
                        &loops,
                    );
                }
            }
            Place::Field {
                target: FieldTarget::Behavior(field),
                receiver,
            } => {
                self.escape.flow_static(Static::Field(*field), &held);
                // Only the behaviour's own code reads or replaces a kept field; another
                // behaviour's reads consume at the read.
                let own = receiver
                    .as_deref()
                    .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
                if !(own && self.escape.keeps(Static::Field(*field))) {
                    self.escape.consume(&held);
                }
            }
            Place::Module(id) => {
                self.escape.flow_static(Static::Module(*id), &held);
                if !self.escape.keeps(Static::Module(*id)) {
                    self.escape.consume(&held);
                }
            }
            Place::Field {
                target: FieldTarget::Native(_),
                ..
            } => self.escape.consume_pool(&held),
            Place::Field { .. } => self.escape.consume(&held),
        }
    }
}
