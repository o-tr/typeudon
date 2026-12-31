//! Presence certificates for local and global reads in owned IR. An ordinary callee can
//! receive a field fact only when every indexed entry observes it on that evaluated argument.
//! No proof names a concrete runtime heap slot or depends on code emission order.
use crate::completion_flow::{LiteralKey, SwitchWalk, switch_exit};
use crate::effects::{self, runs_no_project_code};
use crate::element_values::exhaustive_switches;
use crate::escape::Escape;
use crate::hir::*;
use crate::host_effects::is_valid_member;
use std::sync::Arc;
use typeudon_hir::constant::{literal_equals_nothing, literal_truthy};
use typeudon_hir::{HashMap, HashSet};
mod capture_presence;
mod stored;
mod writes;
pub(crate) use stored::Stores;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Presence(u8);
impl Presence {
    const NONE: Self = Self(0);
    const PRESENT: Self = Self(1);
    const NULL: Self = Self(2);
    const UNDEFINED: Self = Self(4);
    const ABSENT: Self = Self(6);
    const ALL: Self = Self(7);
    /// What a value of the declared type `ty` can be.
    fn declared(ty: ValueType) -> Self {
        let null = if ty.null { Self::NULL } else { Self::NONE };
        let undefined = if ty.undefined {
            Self::UNDEFINED
        } else {
            Self::NONE
        };
        // A type of `undefined` or `null` alone never holds a present value.
        let present = match ty.payload {
            Some(_) => Self::PRESENT,
            None => Self::NONE,
        };
        present.union(null).union(undefined)
    }
    fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
    fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
    fn allows(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}
/// What each function's returns stay within, for those whose declared type excludes `undefined`.
type Returns = HashMap<FunctionId, Presence>;
#[derive(Default)]
pub struct Analysis {
    runtime_dead: HashSet<StmtId>,
    runtime_live: HashSet<StmtId>,
    reads: HashMap<ExprId, Presence>,
    /// What the place of a compound assignment or an update holds when the operator reads it,
    /// by the id of that expression, which has no read expression of its own.
    targets: HashMap<ExprId, Presence>,
    projections: HashMap<ExprId, bool>,
    /// A view receiver known to hold exactly one concrete layout on every visit.
    view_receivers: HashMap<ExprId, Option<ShapeId>>,
    copy_sources: HashMap<ExprId, Option<HashSet<BindingId>>>,
    /// Whether every visit of a read found its variable stored with a type that admits
    /// `undefined`.
    by_flow: HashMap<ExprId, bool>,
    /// What every visit of an expression found it to hold.
    values: HashMap<ExprId, Presence>,
    dispatch_fields: HashMap<ExprId, HashSet<ParameterField>>,
    /// Present evaluated scalar arguments at the exact observed call on every live visit.
    entry_present: HashMap<ExprId, HashSet<BindingId>>,
    /// Proved recursive capture entries, once per actual caller component.
    recursive_capture_entries: HashMap<usize, HashSet<BindingId>>,
    /// What the stored-value walk found each expression to hand on.
    handed: HashMap<ExprId, stored::Handed>,
    /// The array and index of the element reads that `handed` names.
    element_reads: HashMap<ExprId, (Expr, Expr)>,
    /// A conservative walk encountered an incoming presence fact for a written local.
    revisit_invariants: bool,
    loop_facts: usize,
}
impl Analysis {
    /// How many facts about locals the loops and other barriers were asked to carry over, which
    /// is the work their count of preceding locals could make quadratic.
    pub fn loop_facts_examined(&self) -> usize {
        self.loop_facts
    }
    /// The expressions that hold neither `null` nor `undefined` on every visit. Why from the
    /// walk and not from declared types: an indexed read or a native getter can be absent
    /// under a non-nullable annotation, so a value is present only where the flow shows it.
    /// A call of a function counts only when every return of its body is present.
    pub fn present_values(&self) -> HashSet<ExprId> {
        self.values
            .iter()
            .filter(|(_, presence)| **presence == Presence::PRESENT)
            .map(|(id, _)| *id)
            .collect()
    }
    /// The expressions that no visit found `undefined`, and those that none found `null`: a test
    /// in front of an expression rules out only the one it compares with.
    pub fn never_absent_values(&self) -> (HashSet<ExprId>, HashSet<ExprId>) {
        let never = |absent: Presence| {
            self.values
                .iter()
                .filter(|(_, presence)| !presence.allows(absent))
                .map(|(id, _)| *id)
                .collect()
        };
        (never(Presence::UNDEFINED), never(Presence::NULL))
    }
    /// The exact value had a certificate on every visit and none was null.
    pub(crate) fn never_null_value(&self, id: ExprId) -> bool {
        self.values
            .get(&id)
            .is_some_and(|presence| !presence.allows(Presence::NULL))
    }
    /// True only when the flow walk saw a present value at this exact expression on every visit.
    pub fn present_value(&self, id: ExprId) -> bool {
        self.values.get(&id) == Some(&Presence::PRESENT)
    }

    /// A copy can only strip absence tags, and never for an opaque payload.
    /// Once flow already gives the same answer, consulting a source would
    /// introduce a spurious dependency on the emitting visit and its scopes.
    pub fn local_read(
        &self,
        read: ExprId,
        storage: ValueType,
    ) -> (ValueType, Option<&HashSet<BindingId>>) {
        let ty = self.refined_type(read, storage).unwrap_or(storage);
        if ty.is_opaque() || ty.present() == ty {
            return (ty, None);
        }
        let sources = self.copy_sources.get(&read).and_then(Option::as_ref);
        (ty, sources.filter(|sources| !sources.is_empty()))
    }
    /// The reads of a variable whose stored type admits `undefined` that no path leaves
    /// `undefined`. Why exposed: the density analysis asks whether a stored value is `undefined`,
    /// and the backend types the read by this certificate, so the two cannot disagree. Why only
    /// a stored type that admits it: a variable stored as present is present by its type, which
    /// is not a flow fact.
    pub fn defined_reads(&self) -> HashSet<ExprId> {
        self.reads
            .iter()
            .filter(|(id, presence)| {
                !presence.allows(Presence::UNDEFINED) && self.by_flow.get(id) == Some(&true)
            })
            .map(|(id, _)| *id)
            .collect()
    }
    pub fn view_receiver(&self, id: ExprId) -> Option<ShapeId> {
        self.view_receivers.get(&id).copied().flatten()
    }
    pub fn permits_projection(&self, id: ExprId) -> bool {
        self.projections.get(&id) == Some(&true)
    }
    pub fn refined_type(&self, read: ExprId, ty: ValueType) -> Option<ValueType> {
        Self::narrow(*self.reads.get(&read)?, ty)
    }
    /// `refined_type` of the place that the compound assignment or update `id` reads.
    pub fn refined_target(&self, id: ExprId, ty: ValueType) -> Option<ValueType> {
        Self::narrow(*self.targets.get(&id)?, ty)
    }
    /// The actual read of a compound store's target was defined on every visit.
    /// This is a program-point receipt, not a claim about the declared type.
    pub(crate) fn defined_targets(&self) -> HashSet<ExprId> {
        self.targets
            .iter()
            .filter(|(_, presence)| !presence.allows(Presence::UNDEFINED))
            .map(|(id, _)| *id)
            .collect()
    }
    /// Whether no path brings `null` to the read `id`.
    pub fn excludes_null(&self, id: ExprId) -> bool {
        self.reads
            .get(&id)
            .is_some_and(|presence| !presence.allows(Presence::NULL))
    }
    fn narrow(presence: Presence, mut ty: ValueType) -> Option<ValueType> {
        if !presence.allows(Presence::PRESENT) {
            ty.payload = None;
        }
        ty.null &= presence.allows(Presence::NULL);
        ty.undefined &= presence.allows(Presence::UNDEFINED);
        // A contradictory test has no reachable value. Do not use it as a
        // certificate for unsupported code which is still validated in full.
        (ty.payload.is_some() || ty.null || ty.undefined).then_some(ty)
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum FieldRoot {
    Binding(BindingId),
    /// A slot of an array named by a local or module binding: the record a read returns is the
    /// value stored in it, so its present fields are those of the stored record.
    Element {
        array: BindingId,
        index: u32,
    },
}
#[derive(Clone, PartialEq, Eq, Hash)]
struct FieldPlace {
    root: Option<FieldRoot>,
    fields: Vec<Slot>,
}
impl FieldPlace {
    fn holds_element(&self) -> bool {
        self.fields
            .iter()
            .any(|slot| matches!(slot, Slot::Element(_) | Slot::ElementOf(_)))
    }
}

impl FieldPlace {
    /// A separate root is insufficient for a nested field: both roots could reach one child.
    fn single_object_field(&self) -> Option<(BindingId, ShapeId, FieldId)> {
        match (self.root, self.fields.as_slice()) {
            (Some(FieldRoot::Binding(root)), [Slot::Object(shape, field)]) => {
                Some((root, *shape, *field))
            }
            _ => None,
        }
    }
}
#[derive(Clone, Copy)]
enum IndexTarget {
    Exact { array: BindingId, index: u32 },
    Array(BindingId),
    Unknown,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    Object(ShapeId, FieldId),
    Behavior(FieldId),
    /// An element at a literal index of the array a field or a local holds. Why it does not
    /// outlive any call, element store or field store: none of them says which array it wrote.
    Element(u32),
    /// The element at the index a local holds, for the array the place is rooted at. It ends
    /// where an element at a literal index does, and where the local is written.
    ElementOf(BindingId),
}

type ParameterField = (BindingId, Slot);
type EntryFields = HashMap<FunctionId, HashSet<ParameterField>>;

#[derive(Default)]
struct ObserveEntries<'p> {
    callers: HashSet<FunctionId>,
    nodes: HashMap<ExprId, &'p Expr>,
    object_parameters: HashMap<BindingId, ShapeId>,
    scalar_parameters: HashSet<BindingId>,
}

#[derive(Clone, Copy)]
struct IndexWitness<'p> {
    flow: &'p flow::Index<'p>,
    integers: &'p HashMap<BindingId, i64>,
}

#[derive(Clone, Copy, Default)]
struct EntryInputs<'p> {
    observe: Option<&'p ObserveEntries<'p>>,
    established: Option<&'p EntryFields>,
    capture_presence: Option<&'p capture_presence::Candidates<'p>>,
    immutable_integers: Option<IndexWitness<'p>>,
    object_owners: Option<&'p Escape>,
    ordinary_writes: Option<&'p effects::OrdinaryLeafWrites<'p, 'p>>,
    /// Whether a read of an external object, as well as a write, ends what is known of fields
    /// and module variables, because it can raise an event of this behaviour.
    external_reads: bool,
    stores: Option<stored::Mode<'p>>,
    non_null_indices: Option<&'p HashSet<ExprId>>,
}

/// What a labeled jump proved where lowering set its flag. The guard tests of that flag
/// carry these facts only on the flag's true path; joining that path with the loop's normal
/// exit cannot lose them. Cleanup filters the facts it can prove stable and drops heap facts,
/// as the shared pending-completion transport does for breaks.
#[derive(Clone, Default)]
struct FlowFacts {
    facts: HashMap<BindingId, Presence>,
    fields: HashMap<FieldPlace, Presence>,
    variants: HashMap<BindingId, HashSet<HeaderId>>,
    field_variants: HashMap<FieldPlace, HashSet<HeaderId>>,
}
impl FlowFacts {
    fn capture(
        state: &State,
        globals: &HashSet<BindingId>,
        label_flags: &HashSet<BindingId>,
    ) -> Self {
        let local =
            |binding: &BindingId| !globals.contains(binding) && !label_flags.contains(binding);
        let kept_place = |place: &FieldPlace| match place.root {
            None => true,
            Some(FieldRoot::Binding(binding)) => local(&binding),
            Some(FieldRoot::Element { array, .. }) => local(&array),
        };
        Self {
            facts: state
                .facts
                .iter()
                .filter(|(binding, _)| local(binding))
                .map(|(&binding, &presence)| (binding, presence))
                .collect(),
            fields: state
                .fields
                .iter()
                .filter(|(place, _)| kept_place(place))
                .map(|(place, &presence)| (place.clone(), presence))
                .collect(),
            variants: state
                .variants
                .iter()
                .filter(|(binding, _)| local(binding))
                .map(|(&binding, variants)| (binding, variants.clone()))
                .collect(),
            field_variants: state
                .field_variants
                .iter()
                .filter(|(place, _)| kept_place(place))
                .map(|(place, variants)| (place.clone(), variants.clone()))
                .collect(),
        }
    }
    fn assign(&mut self, binding: BindingId) {
        self.facts.remove(&binding);
        self.variants.remove(&binding);
        let indexed_by = |place: &FieldPlace| place.fields.contains(&Slot::ElementOf(binding));
        let rooted = |root: Option<FieldRoot>| match root {
            Some(FieldRoot::Binding(id)) | Some(FieldRoot::Element { array: id, .. }) => {
                id == binding
            }
            None => false,
        };
        self.fields
            .retain(|place, _| !rooted(place.root) && !indexed_by(place));
        self.field_variants
            .retain(|place, _| !rooted(place.root) && !indexed_by(place));
    }
    fn retire(&mut self, binding: BindingId) {
        self.facts.remove(&binding);
        self.variants.remove(&binding);
    }
    fn leave_scope(&mut self, binding: BindingId) {
        self.facts.remove(&binding);
        self.variants.remove(&binding);
    }
    fn after_cleanup(&mut self, writes: &effects::ScopedWrites, globals: &HashSet<BindingId>) {
        let kept =
            |binding: &BindingId| !globals.contains(binding) && writes.preserves_local(*binding);
        self.facts.retain(|binding, _| kept(binding));
        self.variants.retain(|binding, _| kept(binding));
        self.fields.clear();
        self.field_variants.clear();
    }
    fn join(mut a: Self, b: Self) -> Self {
        a.facts.retain(|binding, left| {
            let right = b.facts.get(binding).copied().unwrap_or(Presence::ALL);
            *left = left.union(right);
            *left != Presence::ALL
        });
        a.variants.retain(|binding, left| {
            let Some(right) = b.variants.get(binding) else {
                return false;
            };
            left.extend(right);
            true
        });
        a.fields.retain(|place, left| {
            let right = b.fields.get(place).copied().unwrap_or(Presence::ALL);
            *left = left.union(right);
            *left != Presence::ALL
        });
        a.field_variants.retain(|place, left| {
            let Some(right) = b.field_variants.get(place) else {
                return false;
            };
            left.extend(right);
            true
        });
        a
    }
    fn apply(&self, state: &mut State) {
        for (&binding, &filter) in &self.facts {
            let before = state.facts.get(&binding).copied().unwrap_or(Presence::ALL);
            let after = before.intersect(filter);
            if after == Presence::ALL || after == Presence::NONE {
                state.facts.remove(&binding);
            } else {
                state.facts.insert(binding, after);
            }
        }
        for (binding, variants) in &self.variants {
            match state.variants.get_mut(binding) {
                Some(current) => current.retain(|header| variants.contains(header)),
                None => {
                    state.variants.insert(*binding, variants.clone());
                }
            }
        }
        for (place, &presence) in &self.fields {
            state.refine_field(place.clone(), presence);
        }
        for (place, variants) in &self.field_variants {
            match state.field_variants.get_mut(place) {
                Some(current) => current.retain(|header| variants.contains(header)),
                None => {
                    state.field_variants.insert(place.clone(), variants.clone());
                }
            }
        }
    }
}

#[derive(Clone)]
struct State {
    facts: HashMap<BindingId, Presence>,
    fields: HashMap<FieldPlace, Presence>,
    variants: HashMap<BindingId, HashSet<HeaderId>>,
    /// The classes a field place holds since a store or a guard established them. Writes to
    /// any field in the place invalidate the fact across all possible aliases.
    field_variants: HashMap<FieldPlace, HashSet<HeaderId>>,
    aliases: HashSet<(BindingId, BindingId)>,
    /// Locals and modules that hold the same array, so that what one name learns of an element
    /// holds for the others. Why it never says which facts a store ends: two names missing here
    /// can still be one array.
    array_aliases: HashSet<(BindingId, BindingId)>,
    copy_sources: HashMap<BindingId, HashSet<BindingId>>,
    /// Constants and locals that hold the result of a test, with the test, for as long as neither
    /// they nor a local the test reads has been written since.
    tests: HashMap<BindingId, TestAlias>,
    /// What each labeled-jump flag's true path proved, for the flag's guard tests.
    pending_flags: HashMap<BindingId, FlowFacts>,
    live: bool,
}
#[derive(Clone, PartialEq)]
struct TestAlias {
    /// Whether the held value is a boolean, which a comparison with a boolean literal needs.
    boolean: bool,
    /// What the test proves of the locals it reads where it is true and where it is false.
    yes: Vec<(BindingId, Presence)>,
    no: Vec<(BindingId, Presence)>,
    reads: Vec<BindingId>,
    /// The held value is the tag of a union member: which classes of a variable each value means.
    tag: Option<HeldTag>,
}
/// A discriminator read kept in a variable, so that a later test of the variable narrows the object
/// as a test of the read itself does.
#[derive(Clone)]
struct HeldTag {
    /// The variables that held the object when its tag was read, in order. Why all of them: the
    /// name a pattern reads through dies at once, and its aliases are not carried around loops.
    subjects: Vec<BindingId>,
    /// The one the read named.
    tested: BindingId,
    /// The classes each class test of the read asks for, in order.
    tests: Vec<HashSet<HeaderId>>,
    /// The value the read gives where each test is the first to hold; the last is the value
    /// where none does.
    literals: Vec<Literal>,
}
impl PartialEq for HeldTag {
    fn eq(&self, other: &Self) -> bool {
        self.subjects == other.subjects
            && self.tested == other.tested
            && self.tests == other.tests
            && self
                .literals
                .iter()
                .map(LiteralKey::of)
                .eq(other.literals.iter().map(LiteralKey::of))
    }
}
impl HeldTag {
    fn arm_of(&self, header: HeaderId) -> usize {
        self.tests
            .iter()
            .position(|test| test.contains(&header))
            .unwrap_or(self.tests.len())
    }
}
impl Slot {
    fn of(target: FieldTarget) -> Option<Self> {
        match target {
            FieldTarget::Object { shape, field } => Some(Self::Object(shape, field)),
            FieldTarget::Behavior(field) => Some(Self::Behavior(field)),
            _ => None,
        }
    }
}
impl State {
    fn new() -> Self {
        Self {
            facts: HashMap::default(),
            fields: HashMap::default(),
            variants: HashMap::default(),
            field_variants: HashMap::default(),
            aliases: HashSet::default(),
            array_aliases: HashSet::default(),
            copy_sources: HashMap::default(),
            tests: HashMap::default(),
            pending_flags: HashMap::default(),
            live: true,
        }
    }
    fn join(mut a: Self, b: Self) -> Self {
        if !a.live {
            return b;
        }
        if !b.live {
            return a;
        }
        a.aliases.retain(|pair| b.aliases.contains(pair));
        a.array_aliases
            .retain(|pair| b.array_aliases.contains(pair));
        a.tests
            .retain(|binding, alias| b.tests.get(binding).is_some_and(|other| other == alias));
        a.copy_sources.retain(|binding, sources| {
            let Some(other) = b.copy_sources.get(binding) else {
                return false;
            };
            sources.extend(other);
            true
        });
        a.variants.retain(|binding, left| {
            let Some(right) = b.variants.get(binding) else {
                return false;
            };
            left.extend(right);
            true
        });
        a.field_variants.retain(|place, left| {
            let Some(right) = b.field_variants.get(place) else {
                return false;
            };
            left.extend(right);
            true
        });
        a.fields.retain(|place, left| {
            let right = b.fields.get(place).copied().unwrap_or(Presence::ALL);
            *left = left.union(right);
            *left != Presence::ALL
        });
        a.facts.retain(|binding, left| {
            let right = b.facts.get(binding).copied().unwrap_or(Presence::ALL);
            *left = left.union(right);
            *left != Presence::ALL
        });
        let mut pending = std::mem::take(&mut a.pending_flags);
        let mut other = b.pending_flags;
        for (binding, facts) in pending.iter_mut() {
            if let Some(right) = other.remove(binding) {
                *facts = FlowFacts::join(std::mem::take(facts), right);
            }
        }
        pending.extend(other);
        a.pending_flags = pending;
        a
    }
    fn assign(&mut self, binding: BindingId, presence: Presence) {
        let indexed_by = |place: &FieldPlace| place.fields.contains(&Slot::ElementOf(binding));
        self.fields.retain(|place, _| !indexed_by(place));
        self.field_variants.retain(|place, _| !indexed_by(place));
        self.copy_sources.remove(&binding);
        self.variants.remove(&binding);
        self.aliases.retain(|(a, b)| *a != binding && *b != binding);
        self.array_aliases
            .retain(|(a, b)| *a != binding && *b != binding);
        self.forget_tests(binding);
        self.facts.remove(&binding);
        if presence != Presence::ALL {
            self.facts.insert(binding, presence);
        }
        self.pending_flags.remove(&binding);
        for facts in self.pending_flags.values_mut() {
            facts.assign(binding);
        }
    }
    /// Drops what is kept about a local that nothing names again, so the work at a later loop or
    /// branch does not grow with the locals before it. Why the field and alias facts stay: another
    /// name of the same object reads them through the dead one.
    fn retire(&mut self, binding: BindingId) {
        self.facts.remove(&binding);
        self.variants.remove(&binding);
        self.copy_sources.remove(&binding);
        self.tests.remove(&binding);
        self.pending_flags.remove(&binding);
        for facts in self.pending_flags.values_mut() {
            facts.retire(binding);
        }
    }
    /// Normal and abrupt paths leave the same lexical bindings. The source of
    /// a fixed storage contract remains a source even after its own local dies.
    fn leave_scope(&mut self, binding: BindingId) {
        self.facts.remove(&binding);
        self.copy_sources.remove(&binding);
        self.variants.remove(&binding);
        self.aliases.retain(|(a, b)| *a != binding && *b != binding);
        self.array_aliases
            .retain(|(a, b)| *a != binding && *b != binding);
        self.forget_tests(binding);
        self.pending_flags.remove(&binding);
        for facts in self.pending_flags.values_mut() {
            facts.leave_scope(binding);
        }
    }
    /// What a pending completion still knows without replaying the cleanup.
    /// The shared effects authority positively proves which locals keep their
    /// value, including the unknown-write effects of calls and suspensions.
    /// Neither heap facts nor new facts established in the cleanup follow it.
    fn after_cleanup(
        mut self,
        writes: &effects::ScopedWrites,
        globals: &HashSet<BindingId>,
    ) -> Self {
        let kept =
            |binding: &BindingId| !globals.contains(binding) && writes.preserves_local(*binding);
        self.facts.retain(|binding, _| kept(binding));
        self.variants.retain(|binding, _| kept(binding));
        self.fields.clear();
        self.field_variants.clear();
        self.aliases.clear();
        self.array_aliases.clear();
        self.copy_sources.clear();
        self.tests.clear();
        for facts in self.pending_flags.values_mut() {
            facts.after_cleanup(writes, globals);
        }
        self
    }
    fn forget_tests(&mut self, binding: BindingId) {
        self.tests.retain(|held, alias| {
            if *held == binding {
                return false;
            }
            // A held tag is of the object, which its other names still hold.
            if let Some(tag) = &mut alias.tag
                && tag.subjects.contains(&binding)
            {
                tag.subjects.retain(|subject| *subject != binding);
                alias.reads.retain(|read| *read != binding);
                return !tag.subjects.is_empty();
            }
            !alias.reads.contains(&binding)
        });
    }
    fn clear(&mut self) {
        self.tests.clear();
        self.facts.clear();
        self.fields.clear();
        self.variants.clear();
        self.field_variants.clear();
        self.aliases.clear();
        self.array_aliases.clear();
        self.copy_sources.clear();
        self.pending_flags.clear();
    }
    fn forget_fields(&mut self) {
        self.fields.clear();
        self.field_variants.clear();
    }
    /// Element facts name the slot of a particular array, so an operation that may write any
    /// array drops them while keeping object field facts.
    fn forget_element_facts(&mut self) {
        let element = |place: &FieldPlace| {
            matches!(place.root, Some(FieldRoot::Element { .. })) || place.holds_element()
        };
        self.fields.retain(|place, _| !element(place));
        self.field_variants.retain(|place, _| !element(place));
    }
    /// Ends what a store at `index`, or at an unknown one, may change: that element of every
    /// array but those proven `distinct` from the stored one.
    fn forget_element_slot(&mut self, index: Option<u32>, distinct: impl Fn(BindingId) -> bool) {
        let target = |root: Option<FieldRoot>| {
            matches!(
                root,
                Some(FieldRoot::Element { array, index: at })
                    if index.is_none_or(|wanted| wanted == at) && !distinct(array)
            )
        };
        self.fields
            .retain(|place, _| !target(place.root) && !place.holds_element());
        self.field_variants
            .retain(|place, _| !target(place.root) && !place.holds_element());
    }
    /// Keeps the facts about fields that a call cannot assign: `function` is the project function
    /// called, and `None` a host call that runs no project code, which assigns no object field.
    /// A place names a chain of fields, so any field of the chain that may change ends the fact.
    /// Why a behaviour field's presence ends at every call but its variants do not: the network
    /// or an event can change a synced field's presence between calls, which the write footprints does
    /// not name, where the classes a store established change only where a store writes them;
    /// a call that may run an event is one whose summary is unknown, and the write footprints names
    /// every field assigned elsewhere for those, behaviour fields included.
    fn forget_fields_written_by(
        &mut self,
        function: Option<FunctionId>,
        writes: &effects::Analysis,
        preserved: impl FnMut(BindingId, ShapeId, FieldId, Presence) -> bool,
    ) {
        let may_write = |slot: &Slot| {
            let field = match slot {
                Slot::Behavior(field) | Slot::Object(_, field) => field,
                Slot::Element(_) | Slot::ElementOf(_) => return true,
            };
            function.is_some_and(|function| writes.may_write(function, *field))
        };
        self.forget_elements_of_fields();
        self.forget_fields_where(
            |slot| matches!(slot, Slot::Behavior(_)) || may_write(slot),
            may_write,
            preserved,
        );
    }
    /// Keeps the facts a construction by `new` of `constructor` cannot change: the constructor
    /// assigns the object it builds, which no fact held before can name.
    fn forget_fields_constructed(&mut self, constructor: FunctionId, writes: &effects::Analysis) {
        self.forget_elements_of_fields();
        self.forget_fields_where(
            |slot| match slot {
                Slot::Behavior(_) | Slot::Element(_) | Slot::ElementOf(_) => true,
                Slot::Object(_, field) => writes.may_write_by_new(constructor, *field),
            },
            |slot| match slot {
                Slot::Behavior(_) | Slot::Element(_) | Slot::ElementOf(_) => true,
                Slot::Object(_, field) => writes.may_write_by_new(constructor, *field),
            },
            |_, _, _, _| false,
        );
    }
    /// Keeps the facts that code no summary names cannot change: that of a field assigned only
    /// where its object is built, as `effects::Analysis::unnamed_may_write` says.
    fn forget_fields_written_unnamed(&mut self, writes: &effects::Analysis) {
        let may_write = |slot: &Slot| match slot {
            Slot::Behavior(field) | Slot::Object(_, field) => writes.unnamed_may_write(*field),
            Slot::Element(_) | Slot::ElementOf(_) => true,
        };
        self.forget_elements_of_fields();
        self.forget_fields_where(may_write, may_write, |_, _, _, _| false);
    }
    fn forget_elements_of_fields(&mut self) {
        self.fields.retain(|place, _| !place.holds_element());
        self.field_variants
            .retain(|place, _| !place.holds_element());
    }
    fn forget_fields_where(
        &mut self,
        presence_written: impl Fn(&Slot) -> bool,
        variants_written: impl Fn(&Slot) -> bool,
        mut preserved: impl FnMut(BindingId, ShapeId, FieldId, Presence) -> bool,
    ) {
        self.fields.retain(|place, presence| {
            !place.fields.iter().any(&presence_written)
                || place
                    .single_object_field()
                    .is_some_and(|(root, shape, field)| preserved(root, shape, field, *presence))
        });
        self.field_variants
            .retain(|place, _| !place.fields.iter().any(&variants_written));
    }
    fn forget_fields_named(&mut self, slot: Slot, distinct: impl Fn(BindingId) -> bool) {
        let names_slot = |other: &Slot| *other == slot;
        self.forget_fields_where(names_slot, names_slot, |root, _, _, _| distinct(root));
    }
    /// Writing a local changes what a field read through it names, and no other field.
    fn forget_fields_through(&mut self, binding: BindingId) {
        let through = |root: Option<FieldRoot>| match root {
            Some(FieldRoot::Binding(id)) | Some(FieldRoot::Element { array: id, .. }) => {
                id == binding
            }
            None => false,
        };
        self.fields.retain(|place, _| !through(place.root));
        self.field_variants.retain(|place, _| !through(place.root));
    }
    fn refine_field(&mut self, place: FieldPlace, filter: Presence) {
        let before = self.fields.get(&place).copied().unwrap_or(Presence::ALL);
        // A test that contradicts the fact guards code that never runs, but the backend still
        // compiles it and types a read there by the test, so the fact gives way to the test
        // instead of being dropped: dropping it leaves the declared nullable type where the
        // guarded code stores the read into a type that excludes null.
        let after = match before.intersect(filter) {
            Presence(0) => filter,
            narrowed => narrowed,
        };
        if after == Presence::ALL {
            self.fields.remove(&place);
        } else {
            self.fields.insert(place, after);
        }
    }
    fn equivalents(&self, binding: BindingId) -> HashSet<BindingId> {
        let mut result = HashSet::from_iter([binding]);
        loop {
            let before = result.len();
            for (a, b) in &self.aliases {
                if result.contains(a) || result.contains(b) {
                    result.extend([*a, *b]);
                }
            }
            if result.len() == before {
                return result;
            }
        }
    }
    fn array_equivalents(&self, binding: BindingId) -> HashSet<BindingId> {
        let mut result = HashSet::from_iter([binding]);
        loop {
            let before = result.len();
            for (a, b) in &self.array_aliases {
                if result.contains(a) || result.contains(b) {
                    result.extend([*a, *b]);
                }
            }
            if result.len() == before {
                return result;
            }
        }
    }
    fn refine(&mut self, binding: BindingId, filter: Presence) {
        for binding in self.equivalents(binding) {
            self.refine_one(binding, filter);
        }
    }
    /// `refine` for a branch of a comparison with `null` or `undefined`. Why the filter wins over
    /// a contradicting fact, as in `refine_field`: the branch never runs (`x == null ? a : x.length`
    /// with `x` known nullish) but is still compiled, and a read there typed by the declared
    /// nullable type reaches an operation that needs its receiver present.
    fn assume(&mut self, binding: BindingId, filter: Presence) {
        for binding in self.equivalents(binding) {
            match self.facts.get(&binding).copied().unwrap_or(Presence::ALL) {
                before if before.intersect(filter) == Presence(0) => {
                    self.facts.insert(binding, filter);
                }
                _ => self.refine_one(binding, filter),
            }
        }
    }
    fn refine_one(&mut self, binding: BindingId, filter: Presence) {
        let before = self.facts.get(&binding).copied().unwrap_or(Presence::ALL);
        let after = before.intersect(filter);
        if after.0 == 0 || after == Presence::ALL {
            self.facts.remove(&binding);
        } else {
            self.facts.insert(binding, after);
        }
    }
}
struct RuntimeReachability<'a> {
    assumed_ends: &'a HashSet<StmtId>,
    nonreturning: &'a HashSet<FunctionId>,
    carrier_params: HashSet<BindingId>,
}

struct Walk<'a> {
    immutable_integers: Option<IndexWitness<'a>>,
    runtime: Option<&'a RuntimeReachability<'a>>,
    non_null_indices: Option<&'a HashSet<ExprId>>,
    /// The `switch` statements without a `default` that no value of the discriminant leaves
    /// unmatched (`element_values::exhaustive_switches`).
    exhaustive: &'a HashSet<StmtId>,
    writes: writes::Writes,
    write_values: Option<&'a HashMap<ExprId, Presence>>,
    analysis: &'a mut Analysis,
    types: HashMap<BindingId, ValueType>,
    globals: HashSet<BindingId>,
    /// The Boolean flags that lowering synthesized for labeled jumps.
    label_flags: HashSet<BindingId>,
    /// Fixed module storage whose binding the program cannot reassign.
    immutable_globals: &'a HashSet<BindingId>,
    field_types: &'a HashMap<Slot, ValueType>,
    views: &'a HashMap<ViewId, View>,
    view_methods: &'a HashMap<FunctionId, ViewId>,
    objects: &'a Objects,
    /// The join of the states at the breaks so far that leave the innermost loop or switch.
    /// Labeled jumps reach HIR as chains of these breaks.
    breaks: Option<State>,
    /// The functions that only build a fresh value, which a call of leaves the state alone.
    builders: &'a HashSet<FunctionId>,
    /// The fields each function may assign, which decide what a call leaves of the field facts.
    field_writes: &'a effects::Analysis,
    object_owners: Option<(&'a Escape, FunctionId)>,
    ordinary_writes: Option<&'a effects::OrdinaryLeafWrites<'a, 'a>>,
    external_reads: bool,
    /// Set when the array stores ask: see [`stored`].
    stores: Option<stored::Mode<'a>>,
    /// The functions whose returns stay within what their declared type says, which excludes
    /// `undefined`, with what that is: a call of one returns no more.
    declared_returns: &'a HashMap<FunctionId, Presence>,
    /// The classes a call of a function returns, from the walk of its body in an earlier pass.
    summaries: &'a HashMap<FunctionId, HashSet<HeaderId>>,
    /// The classes of the values the function being walked returns so far: `None` before the
    /// first return, and `Some(None)` once a return is of a value the walk cannot name.
    returned: Option<Option<HashSet<HeaderId>>>,
    /// What the returns the walk reached give back.
    returned_presence: Presence,
    /// Whether an untracked field read is as present as its declared type says. Why not for the
    /// values that array stores rely on: a declared non-nullable field can still hold `undefined`
    /// (an Inspector field, or a read before the constructor assigns it).
    trust_declared_fields: bool,
    /// The parameters of each function, in order.
    parameters: &'a HashMap<FunctionId, Vec<BindingId>>,
    observe_entries: Option<&'a ObserveEntries<'a>>,
    /// The parameters some call passes an argument that is not present for.
    absent_params: HashSet<BindingId>,
    unreachable: u32,
    /// Whether the function walked is a constructor, whose fields start undefined.
    constructing: bool,
}
/// The classes a variable holds, split by the arm of a tag dispatch that each one takes.
struct ArmClasses {
    binding: BindingId,
    present: bool,
    arms: Vec<Vec<HeaderId>>,
}
struct TagDispatch<'e> {
    /// The class tests of the chain, each with the literal the tag takes when it is the first
    /// to hold; the last literal is the tag when none of them does.
    tests: Vec<(&'e Expr, Literal)>,
    last: Literal,
    labels: Vec<Option<Literal>>,
}
/// The arms of a tag dispatch by their literal, built once so that asking for the arms of each
/// label of a switch does not grow with the number of arms.
struct TagArms<'e> {
    by_literal: HashMap<LiteralKey<'e>, Vec<usize>>,
    /// The kind every arm's literal has; `None` when they differ, and no label then determines
    /// the arms.
    kind: Option<std::mem::Discriminant<Literal>>,
}
impl<'e> TagArms<'e> {
    fn new(dispatch: &'e TagDispatch<'_>) -> Self {
        Self::of(
            dispatch
                .tests
                .iter()
                .map(|(_, literal)| literal)
                .chain([&dispatch.last]),
        )
    }
    /// The table of the literals of the arms, in arm order.
    fn of(literals: impl Iterator<Item = &'e Literal>) -> Self {
        let mut by_literal: HashMap<LiteralKey<'e>, Vec<usize>> = HashMap::default();
        let mut kinds = HashSet::default();
        for (arm, literal) in literals.enumerate() {
            let key = LiteralKey::of(literal);
            kinds.insert(key.as_ref().map(|_| std::mem::discriminant(literal)));
            if let Some(key) = key {
                by_literal.entry(key).or_default().push(arm);
            }
        }
        let kind = (kinds.len() == 1)
            .then(|| kinds.into_iter().next().flatten())
            .flatten();
        Self { by_literal, kind }
    }
    /// The arms whose literal a label equals.
    fn hit<'a>(&'a self, label: &'a Literal) -> Option<&'a [usize]> {
        let key = LiteralKey::of(label)?;
        if self.kind != Some(std::mem::discriminant(label)) {
            return None;
        }
        if literal_equals_nothing(label) {
            return Some(&[]);
        }
        Some(self.by_literal.get(&key).map_or(&[][..], Vec::as_slice))
    }
}
impl<'e> TagDispatch<'e> {
    /// The arms that can hold on entering the body of case `index` by its label; `None` when
    /// the label does not determine them. Arm `tests.len()` is the one no test holds for.
    fn remaining(&self, arms: &TagArms<'_>, index: usize) -> Option<Vec<usize>> {
        // Why a label is matched against every literal: two arms that share a literal are not told
        // apart by it, so a label that hits more than one arm determines no test.
        match &self.labels[index] {
            Some(label) => arms.hit(label).map(<[usize]>::to_vec),
            // The default is chosen when no label matched: the arms no label names are left.
            None => {
                let mut named: HashSet<usize> = HashSet::default();
                for label in self.labels.iter().flatten() {
                    named.extend(arms.hit(label)?);
                }
                Some(
                    (0..=self.tests.len())
                        .filter(|arm| !named.contains(arm))
                        .collect(),
                )
            }
        }
    }
    /// The variable every test of the chain reads, when it is one and the same.
    fn tested_binding(&self) -> Option<BindingId> {
        let binding = |test: &Expr| match &test.kind {
            ExprKind::ViewIs { value, .. } => match Walk::through_upcasts(value).kind {
                ExprKind::Local(binding) | ExprKind::Module(binding) => Some(binding),
                _ => None,
            },
            _ => None,
        };
        let first = binding(self.tests.first()?.0)?;
        self.tests
            .iter()
            .all(|(test, _)| binding(test) == Some(first))
            .then_some(first)
    }
    /// The ways the tests of the chain can hold when one of the arms `remaining` does, each as
    /// `(test, truth)` to apply in order; `None` when there is no test to apply.
    fn paths(&self, remaining: Vec<usize>) -> Option<Vec<Vec<(&'e Expr, bool)>>> {
        // Why one path per remaining arm: the tag is the literal of the first test that holds, so
        // the tag of arm `r` means the tests before `r` failed and `r` held, and the tag of the
        // last arm means every test failed. The value took one of these paths, so the facts of
        // the paths are joined; asking the arms in the order of the chain would leave a default
        // unnarrowed whenever an arm the labels name comes after one it does not.
        let mut paths: Vec<Vec<(&Expr, bool)>> = Vec::new();
        for arm in remaining {
            let failed = self.tests[..arm.min(self.tests.len())]
                .iter()
                .map(|(test, _)| (*test, false));
            let mut path: Vec<(&Expr, bool)> = failed.collect();
            if let Some((test, _)) = self.tests.get(arm) {
                path.push((*test, true));
            }
            paths.push(path);
        }
        paths.iter().any(|path| !path.is_empty()).then_some(paths)
    }
}
/// A `switch` walked from the state that holds wherever it is: with nothing left of what it writes.
struct Cases<'w, 'a, 'c> {
    walk: &'w mut Walk<'a>,
    discriminant: &'c Expr,
    cases: &'c [SwitchCase],
    /// Whether every value was proved to match a case, so that no `default` was needed.
    exhaustive: bool,
    tag: Option<TagDispatch<'c>>,
    classes: Option<ArmClasses>,
    /// The variable switched over. Where it keeps a tag, the label it took says which values it
    /// holds.
    held: Option<BindingId>,
}
impl SwitchWalk for Cases<'_, '_, '_> {
    type State = State;
    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }
    /// Why the state from before the label goes on: a label may change the variable that keeps the
    /// tag, after its value was taken, and what it then holds is not what the match tells.
    fn test(&mut self, case: usize, state: Option<State>) -> Option<State> {
        if let Some((test, state)) = self.cases[case].test.as_ref().zip(state.as_ref()) {
            self.walk.expr(test, &mut state.clone());
        }
        state
    }
    fn select(&mut self, matched: &mut [Option<State>], missed: &mut Option<State>) {
        // The tag that selected a label also selects the class.
        if let Some(tag) = &self.tag {
            let arms = TagArms::new(tag);
            for (index, case) in self.cases.iter().enumerate() {
                let state = if case.test.is_some() {
                    matched[index].as_mut()
                } else {
                    missed.as_mut()
                };
                if let Some((remaining, state)) = tag.remaining(&arms, index).zip(state) {
                    self.walk
                        .enter_arms(tag, self.classes.as_ref(), remaining, state);
                }
            }
        }
        if let Some(holder) = self.held {
            let labels: Vec<Option<Literal>> = self
                .cases
                .iter()
                .filter_map(|case| case.test.as_ref())
                .map(Walk::label_literal)
                .collect();
            let tested = self.cases.iter().zip(matched.iter_mut());
            for ((_, state), label) in tested.filter(|(case, _)| case.test.is_some()).zip(&labels) {
                if let Some((state, label)) = state.as_mut().zip(label.as_ref()) {
                    self.walk.narrow_held_tag(holder, &[label], true, state);
                }
            }
            // That no label matched is known only when every label is a literal.
            let named: Option<Vec<_>> = labels.iter().map(Option::as_ref).collect();
            if let Some((state, named)) = missed.as_mut().zip(named) {
                self.walk.narrow_held_tag(holder, &named, false, state);
            }
        }
        // Why only literal labels: another could write what the discriminant read.
        let literal = |label: &Expr| Walk::label_literal(label).is_some();
        let mut labels = self.cases.iter().filter_map(|case| case.test.as_ref());
        if labels.all(literal) {
            for (case, state) in self.cases.iter().zip(matched) {
                let Some(label) = &case.test else { continue };
                let operator = BinaryOperator::StrictEquality;
                for (state, equal) in [(state.as_mut(), true), (missed.as_mut(), false)] {
                    if let Some(state) = state {
                        self.walk
                            .compared(operator, self.discriminant, label, equal, state);
                    }
                }
            }
        }
        if self.exhaustive {
            *missed = None;
        }
    }
    fn body(&mut self, case: usize, state: Option<State>) -> Option<State> {
        let mut state = state?;
        for statement in &self.cases[case].body {
            self.walk.stmt(statement, &mut state);
        }
        state.live.then_some(state)
    }
    fn join(&self, left: Option<State>, right: Option<State>) -> Option<State> {
        join_paths(left, right)
    }
}
fn join_paths(left: Option<State>, right: Option<State>) -> Option<State> {
    match (left, right) {
        (Some(left), Some(right)) => Some(State::join(left, right)),
        (state, None) | (None, state) => state,
    }
}
/// The functions with no parameter whose body returns a record or array built from literals and
/// calls of such functions (a bare `undefined` or `null` is not a present value): a call reads and writes nothing, so it keeps what the caller has proved, and
/// the value it returns is always present. The frontend generates one per record shape for the
/// fallback of a read through a shared layout, in place of a tree that grows with the product of
/// the levels.
fn value_builders(program: &Program) -> HashSet<FunctionId> {
    fn builds(expression: &Expr, builders: &HashSet<FunctionId>) -> bool {
        match &expression.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Record { fields, .. } => {
                fields.iter().all(|field| builds(field.value(), builders))
            }
            ExprKind::Array { items, .. } => items.iter().all(|item| match item {
                ArrayItem::Element(value) | ArrayItem::Spread(value) => builds(value, builders),
                ArrayItem::Guarded { .. } => false,
            }),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::UdonConvert(_)),
                receiver: None,
                arguments,
            } => arguments.iter().all(|argument| builds(argument, builders)),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } => arguments.is_empty() && builders.contains(function),
            _ => false,
        }
    }
    let mut builders = HashSet::default();
    loop {
        let before = builders.len();
        for function in program.functions.values() {
            if let [statement] = function.body.statements.as_slice()
                && let StmtKind::Return(Some(value)) = &statement.kind
                && function.parameters.is_empty()
                && function.body.bindings.is_empty()
                && matches!(value.kind, ExprKind::Record { .. } | ExprKind::Array { .. })
                && builds(value, &builders)
            {
                builders.insert(function.id);
            }
        }
        if builders.len() == before {
            return builders;
        }
    }
}
pub fn analyze(program: &Program) -> Analysis {
    let exhaustive = exhaustive_switches(&flow::Answers::new(program));
    solve(program, true, None, EntryInputs::default(), &exhaustive.0)
}

/// Final HIR admission, with the checked call identities of this same immutable program.
pub fn analyze_with_index(index: &flow::Index<'_>) -> Analysis {
    let exhaustive = exhaustive_switches(index.answers());
    let inputs = EntryInputs::default();
    solve(index.program(), true, Some(index), inputs, &exhaustive.0)
}

/// `object_owners` is `Escape::whole_program` of the same indexed HIR.
pub fn analyze_with_object_owners(index: &flow::Index<'_>, object_owners: &Escape) -> Analysis {
    let inputs = EntryInputs {
        object_owners: Some(object_owners),
        ..EntryInputs::default()
    };
    let exhaustive = exhaustive_switches(index.answers());
    solve(index.program(), true, Some(index), inputs, &exhaustive.0)
}

/// The facts that hold where a handler must not be skipped by a native fault. Why apart from
/// [`analyze_with_object_owners`]: an access of an external object can raise an event of this
/// behaviour, so no fact about a field or a module variable may outlive one there.
pub fn analyze_for_handlers(index: &flow::Index<'_>, object_owners: &Escape) -> Analysis {
    let inputs = EntryInputs {
        object_owners: Some(object_owners),
        external_reads: true,
        ..EntryInputs::default()
    };
    let exhaustive = exhaustive_switches(index.answers());
    solve(index.program(), true, Some(index), inputs, &exhaustive.0)
}

/// [`analyze_stored_values`] of the program of `answers`.
pub fn stored_values(answers: &flow::Answers<'_>) -> Arc<StoredValues> {
    answers.of(|answers| StoredValues(analyze_stored_values(answers.program())))
}

/// The answer of [`stored_values`].
pub struct StoredValues(Analysis);
impl std::ops::Deref for StoredValues {
    type Target = Analysis;
    fn deref(&self) -> &Analysis {
        &self.0
    }
}

/// The presence of values for the stores of arrays: `analyze` without the declared types of fields.
pub fn analyze_stored_values(program: &Program) -> Analysis {
    // Why no `switch` is taken as exhaustive: these values are what the stored values that
    // answer it are filtered with.
    let walk = |indices| {
        solve(
            program,
            false,
            None,
            EntryInputs {
                non_null_indices: indices,
                ..EntryInputs::default()
            },
            &HashSet::default(),
        )
    };
    let initial = walk(None);
    // No benefit for a read that the flow never showed can be present while
    // still admitting null after it ruled out undefined.
    if !initial
        .values
        .values()
        .any(|presence| *presence == Presence::PRESENT.union(Presence::NULL))
    {
        return initial;
    }
    let sources = crate::element_values::IndexSources::of(program);
    if sources.non_null_indices(&initial).is_empty() {
        return initial;
    }
    // The ordinary solve is only a demand filter. A return or a class test
    // whose type was used by that walk is not a new array-source certificate.
    // Reuse the same independently settled runtime entry flow with no assumed
    // endings, return summaries, or exhaustive-switch assumptions.
    let runtime = RuntimeEntries::new(program)
        .settled(
            &HashSet::default(),
            &HashSet::default(),
            &HashSet::default(),
            &HashSet::default(),
        )
        .0;
    let non_null = sources.non_null_indices(&runtime);
    if non_null.is_empty() {
        initial
    } else {
        walk(Some(&non_null))
    }
}

fn field_types(program: &Program) -> HashMap<Slot, ValueType> {
    program
        .objects
        .shapes
        .iter()
        .flat_map(|(shape, fields)| {
            fields.iter().filter_map(move |field| match field {
                ReadyField::Scalar(field) => Some((Slot::Object(*shape, field.identity), field.ty)),
                ReadyField::ConstructedValue { identity, ty, .. } => {
                    Some((Slot::Object(*shape, *identity), *ty))
                }
                ReadyField::Object(_) => None,
            })
        })
        .chain(
            program
                .fields
                .iter()
                .map(|field| (Slot::Behavior(field.identity), field.ty)),
        )
        .collect()
}

/// Reachability is deliberately separate from checker presence claims: no
/// return or field summaries are assumed, and an artificial end is not an exit.
pub fn runtime_unreachable(
    program: &Program,
    assumed_ends: &HashSet<StmtId>,
    nonreturning: &HashSet<FunctionId>,
) -> HashSet<StmtId> {
    let exhaustive = exhaustive_switches(&flow::Answers::new(program));
    let exhaustive = &exhaustive.0;
    let entries = RuntimeEntries::new(program);
    let (mut analysis, lost) =
        entries.settled(assumed_ends, nonreturning, exhaustive, &HashSet::default());
    if lost {
        let sources = crate::element_values::IndexSources::of(program);
        let non_null = sources.non_null_indices(&analysis);
        if !non_null.is_empty() {
            analysis = entries
                .settled(assumed_ends, nonreturning, exhaustive, &non_null)
                .0;
        }
    }
    analysis
        .runtime_dead
        .retain(|id| !analysis.runtime_live.contains(id));
    analysis.runtime_dead
}

/// The shared conservative runtime parameter-entry solve. A consumer supplies
/// independent exact indexed source receipts, never a type or a summary of the
/// ordinary walk. The candidate set decreases, even through recursive calls.
struct RuntimeEntries<'p> {
    result_calls: crate::call_graph::FixedBodyEntries<'p>,
    program: &'p Program,
    field_types: HashMap<Slot, ValueType>,
    field_writes: effects::Analysis,
    parameters: HashMap<FunctionId, Vec<BindingId>>,
    present_params: HashSet<BindingId>,
}

impl<'p> RuntimeEntries<'p> {
    fn new(program: &'p Program) -> Self {
        let field_types = field_types(program);
        let index = flow::Index::build(program);
        let field_writes = effects::Analysis::new(program, &index);
        let mut result_calls = if program.checked_direct_calls.has_direct() {
            crate::call_graph::fixed_result_body_entries(&index)
        } else {
            HashMap::default()
        };
        result_calls.retain(|id, _| !index.recursive(*id));
        let parameters: HashMap<FunctionId, Vec<BindingId>> = program
            .functions
            .values()
            .map(|function| {
                (
                    function.id,
                    function.parameters.iter().map(|p| p.binding).collect(),
                )
            })
            .collect();
        let present_params = candidate_parameters(&index);
        Self {
            program,
            result_calls,
            field_types,
            field_writes,
            parameters,
            present_params,
        }
    }

    fn settled(
        &self,
        assumed_ends: &HashSet<StmtId>,
        nonreturning: &HashSet<FunctionId>,
        exhaustive: &HashSet<StmtId>,
        non_null_indices: &HashSet<ExprId>,
    ) -> (Analysis, bool) {
        let mut present_params = self.present_params.clone();
        loop {
            let runtime = RuntimeReachability {
                assumed_ends,
                nonreturning,
                carrier_params: present_params.clone(),
            };
            let (mut analysis, _, returns, absent) = pass(
                self.program,
                &self.field_types,
                &HashSet::default(),
                &self.field_writes,
                &HashMap::default(),
                &HashMap::default(),
                &self.parameters,
                &present_params,
                false,
                None,
                EntryInputs {
                    non_null_indices: Some(non_null_indices),
                    ..EntryInputs::default()
                },
                Some(&runtime),
                exhaustive,
            );
            let next: HashSet<_> = present_params.difference(&absent).copied().collect();
            if next == present_params {
                // Only the settled walk saw all parameter losses. Publish its
                // result at checked sites after the walk, so no result can
                // bootstrap an argument, a branch or another return proof.
                for function in returns.keys() {
                    if let Some(calls) = self.result_calls.get(function) {
                        for (call, _) in calls {
                            if let Some(value) = analysis.values.get_mut(&call.id) {
                                *value = Presence::PRESENT;
                            }
                        }
                    }
                }
                return (analysis, next.len() < self.present_params.len());
            }
            present_params = next;
        }
    }
}

fn solve(
    program: &Program,
    trust_declared_fields: bool,
    index: Option<&flow::Index<'_>>,
    inputs: EntryInputs<'_>,
    exhaustive: &HashSet<StmtId>,
) -> Analysis {
    let object_owners = inputs.object_owners;
    let external_reads = inputs.external_reads;
    let field_types = field_types(program);
    let integers = index.map(|_| crate::loop_summary::immutable_integer_locals(program));
    let immutable_integers = index
        .zip(integers.as_ref())
        .map(|(flow, integers)| IndexWitness { flow, integers });
    let builders = value_builders(program);
    let prepare = |flow: &flow::Index<'_>| {
        (
            effects::Analysis::new(program, flow),
            candidate_parameters(flow),
        )
    };
    let (field_writes, mut present_params) =
        index.map_or_else(|| prepare(&flow::Index::build(program)), prepare);
    let mut declared_returns: HashMap<FunctionId, Presence> = program
        .functions
        .values()
        .filter_map(|function| match function.return_kind {
            ReturnKind::Value(ty) if !function.is_async && !ty.undefined => {
                Some((function.id, Presence::declared(ty)))
            }
            ReturnKind::Value(_) | ReturnKind::Void => None,
        })
        .collect();
    let parameters: HashMap<FunctionId, Vec<BindingId>> = program
        .functions
        .values()
        .map(|function| {
            (
                function.id,
                function.parameters.iter().map(|p| p.binding).collect(),
            )
        })
        .collect();
    let mut entries = index
        .filter(|_| program.checked_direct_calls.has_free())
        .map(crate::call_graph::ordinary_body_entries)
        .unwrap_or_default();
    let ordinary_writes = index
        .filter(|_| object_owners.is_some() && !entries.is_empty())
        .map(|index| field_writes.ordinary_leaf_writes(index, entries.keys().copied()));
    entries.retain(|function, _| {
        program.functions[function]
            .parameters
            .iter()
            .any(|p| matches!(p.ty.payload, Some(PayloadKind::Object(_))))
    });
    let mut established = EntryFields::default();
    if let Some(index) = index
        && !entries.is_empty()
    {
        let mut observe = ObserveEntries::default();
        for function in entries.keys() {
            for parameter in &program.functions[function].parameters {
                if let Some(PayloadKind::Object(shape)) = parameter.ty.payload
                    && !parameter.ty.nullable()
                {
                    observe.object_parameters.insert(parameter.binding, shape);
                }
            }
        }
        for expression in entries.values().flatten() {
            let Some(unit) = index.expr_unit(expression.id) else {
                continue;
            };
            let flow::UnitKind::Function(caller) = index.unit(unit).kind else {
                continue;
            };
            observe.callers.insert(caller);
            observe.nodes.insert(expression.id, *expression);
        }
        // Reuse the same presence walk before supplying any field entry facts. In particular,
        // neither an annotation of the stored field nor an assumed return may witness a store.
        // Only bodies containing an indexed caller are walked for this collection.
        let (mut observed, _, _, _) = pass(
            program,
            &field_types,
            &builders,
            &field_writes,
            &HashMap::default(),
            &HashMap::default(),
            &parameters,
            &HashSet::default(),
            false,
            None,
            EntryInputs {
                observe: Some(&observe),
                established: None,
                capture_presence: None,
                immutable_integers,
                object_owners,
                ordinary_writes: ordinary_writes.as_ref(),
                external_reads,
                stores: None,
                non_null_indices: inputs.non_null_indices,
            },
            None,
            exhaustive,
        );
        for (callee, sites) in entries {
            let mut sites = sites
                .into_iter()
                .map(|site| observed.dispatch_fields.remove(&site.id));
            let Some(Some(mut every)) = sites.next() else {
                continue;
            };
            for incoming in sites {
                let Some(incoming) = incoming else {
                    every.clear();
                    break;
                };
                every.retain(|field| incoming.contains(field));
            }
            if !every.is_empty() {
                established.insert(callee, every);
            }
        }
    }
    let entry_inputs = EntryInputs {
        observe: None,
        established: Some(&established),
        capture_presence: None,
        immutable_integers,
        object_owners,
        ordinary_writes: ordinary_writes.as_ref(),
        external_reads,
        stores: inputs.stores,
        non_null_indices: inputs.non_null_indices,
    };
    // Start from no assumed nullable capture presence, nor any assumed
    // return. The exact ordinary entries are observed in caller-before-callee
    // order once, before the normal interprocedural walk.
    let capture_presence = index
        .map(|index| {
            capture_presence::Candidates::of(index).establish(|observe, candidates| {
                pass(
                    program,
                    &field_types,
                    &builders,
                    &field_writes,
                    &HashMap::default(),
                    &HashMap::default(),
                    &parameters,
                    &HashSet::default(),
                    false,
                    None,
                    EntryInputs {
                        observe: Some(observe),
                        established: None,
                        capture_presence: Some(candidates),
                        stores: None,
                        ..entry_inputs
                    },
                    None,
                    exhaustive,
                )
                .0
            })
        })
        .unwrap_or_default();
    present_params.extend(capture_presence);
    // Why passes: the classes a call returns come from the body of its callee, which the walk of
    // the caller may reach first. A pass that learns no more than the last one ends them. Each pass
    // settles at least the next function down a chain of calls that each return another's value.
    // The bound only stops a cycle that never settles, since a set can shrink in several passes.
    let mut summaries = HashMap::default();
    let mut passes = 0;
    loop {
        let (mut analysis, mut learned, mut verified, mut absent) = pass(
            program,
            &field_types,
            &builders,
            &field_writes,
            &declared_returns,
            &summaries,
            &parameters,
            &present_params,
            trust_declared_fields,
            None,
            entry_inputs,
            None,
            exhaustive,
        );
        if analysis.revisit_invariants {
            // The first walk assumes no facts about locals written by a region.
            // Its write results therefore prove an invariant without assuming
            // that same invariant on a loop's back edge. Do not reuse these
            // certificates across changes to the interprocedural assumptions.
            (analysis, learned, verified, absent) = pass(
                program,
                &field_types,
                &builders,
                &field_writes,
                &declared_returns,
                &summaries,
                &parameters,
                &present_params,
                trust_declared_fields,
                Some(&analysis.values),
                entry_inputs,
                None,
                exhaustive,
            );
        }
        passes += 1;
        // Why the declared set only shrinks: a function whose body returns an absent value is
        // dropped, and the calls that took its return as present are walked again. A cycle of
        // functions that each return the other's value keeps its declared presence, which is
        // sound by induction on the depth of the calls.
        let stable_params = absent
            .iter()
            .all(|binding| !present_params.contains(binding));
        let settled = learned == summaries && verified == declared_returns && stable_params;
        if settled {
            return analysis;
        }
        if passes > 4 * program.functions.len() + present_params.len() + 8 {
            // Why no values: the last pass assumed returns and parameters it had just disproved.
            analysis.values.clear();
            analysis.handed.clear();
            return analysis;
        }
        summaries = learned;
        declared_returns = verified;
        present_params.retain(|binding| !absent.contains(binding));
    }
}
/// Only calls and constructions in walked bodies can certify arguments. Initializers
/// outside those bodies aren't visited by every walk, even for a closed callee.
fn candidate_parameters(index: &flow::Index<'_>) -> HashSet<BindingId> {
    let program = index.program();
    let mut open = super::call_graph::open_functions_following_new(program);
    open.extend(
        index
            .module_calls()
            .iter()
            .chain(index.initialiser_calls())
            .chain(index.ready_calls())
            .map(|site| site.callee),
    );
    program
        .functions
        .values()
        .filter(|function| !open.contains(&function.id))
        .flat_map(|function| &function.parameters)
        .filter(|parameter| {
            matches!(parameter.initialization, ParameterInit::Required) && !parameter.ty.nullable()
        })
        .map(|parameter| parameter.binding)
        .collect()
}
#[allow(clippy::too_many_arguments)]
fn pass(
    program: &Program,
    field_types: &HashMap<Slot, ValueType>,
    builders: &HashSet<FunctionId>,
    field_writes: &effects::Analysis,
    declared_returns: &HashMap<FunctionId, Presence>,
    summaries: &HashMap<FunctionId, HashSet<HeaderId>>,
    parameters: &HashMap<FunctionId, Vec<BindingId>>,
    present_params: &HashSet<BindingId>,
    trust_declared_fields: bool,
    write_values: Option<&HashMap<ExprId, Presence>>,
    entry_inputs: EntryInputs<'_>,
    runtime: Option<&RuntimeReachability<'_>>,
    exhaustive: &HashSet<StmtId>,
) -> (
    Analysis,
    HashMap<FunctionId, HashSet<HeaderId>>,
    Returns,
    HashSet<BindingId>,
) {
    let mut analysis = Analysis::default();
    let mut learned = HashMap::default();
    let mut verified = HashMap::default();
    let mut absent = HashSet::default();
    let view_methods: HashMap<_, _> = program
        .objects
        .views
        .iter()
        .flat_map(|(id, view)| {
            view.members
                .values()
                .filter_map(move |member| match member {
                    ViewMember::Method {
                        function,
                        function_value: false,
                        ..
                    } => Some((*function, *id)),
                    _ => None,
                })
        })
        .collect();
    let immutable_globals = program
        .modules
        .iter()
        .filter(|d| !d.binding.mutable && !field_writes.module_is_assigned(d.binding.id))
        .map(|d| d.binding.id)
        .collect();
    // Reachability reads the module initializers first so their immutable presence facts can
    // establish what a function body receives; the ordinary solve keeps its function-first order.
    let runtime_bodies: Option<Vec<Option<&Function>>> = runtime.map(|_| {
        std::iter::once(None)
            .chain(program.functions.values().map(Some))
            .collect()
    });
    let mut runtime_module_facts: Option<HashMap<BindingId, Presence>> = None;
    // The bodies of the functions, and then the initializers of the module, which run in order as one.
    let ordered = entry_inputs
        .capture_presence
        .map(capture_presence::Candidates::caller_first);
    let bodies: Box<dyn Iterator<Item = Option<&Function>> + '_> =
        if let Some(bodies) = runtime_bodies {
            Box::new(bodies.into_iter())
        } else {
            Box::new(
                ordered
                    .into_iter()
                    .flatten()
                    .filter_map(|id| program.functions.get(id))
                    .chain(
                        ordered
                            .is_none()
                            .then(|| program.functions.values())
                            .into_iter()
                            .flatten(),
                    )
                    .map(Some)
                    .chain([None]),
            )
        };
    for body in bodies {
        if entry_inputs.observe.is_some_and(|entries| {
            body.is_none_or(|function| !entries.callers.contains(&function.id))
        }) {
            continue;
        }
        let mut walk = Walk {
            immutable_integers: entry_inputs.immutable_integers,
            runtime,
            non_null_indices: entry_inputs.non_null_indices,
            exhaustive,
            builders,
            field_writes,
            object_owners: entry_inputs
                .object_owners
                .zip(body.map(|function| function.id)),
            ordinary_writes: entry_inputs.ordinary_writes,
            external_reads: entry_inputs.external_reads,
            stores: entry_inputs.stores,
            declared_returns,
            summaries,
            returned: None,
            returned_presence: Presence::NONE,
            trust_declared_fields,
            parameters,
            observe_entries: entry_inputs.observe,
            absent_params: HashSet::default(),
            unreachable: 0,
            constructing: body
                .is_some_and(|function| matches!(function.kind, CallableKind::Constructor)),
            writes: body.map(writes::Writes::function).unwrap_or_default(),
            write_values,
            analysis: &mut analysis,
            field_types,
            views: &program.objects.views,
            view_methods: &view_methods,
            objects: &program.objects,
            breaks: None,
            globals: program.modules.iter().map(|d| d.binding.id).collect(),
            label_flags: HashSet::default(),
            immutable_globals: &immutable_globals,
            types: body
                .into_iter()
                .flat_map(|function| &function.parameters)
                .map(|p| (p.binding, p.ty))
                .chain(
                    program
                        .modules
                        .iter()
                        .map(|d| (d.binding.id, d.binding.declared)),
                )
                .collect(),
        };
        let mut state = State::new();
        if let Some(seed) = &runtime_module_facts {
            state.facts = seed.clone();
        }
        let Some(function) = body else {
            // The walks of stored values answer for every value an array can be given.
            if runtime.is_none() && !trust_declared_fields {
                for initializer in visit::entry_initializers(program) {
                    match initializer {
                        visit::EntryInitializer::Module(_) => {}
                        visit::EntryInitializer::RuntimeField { .. }
                        | visit::EntryInitializer::Persistent(_) => {
                            if let Some(value) = initializer.expression() {
                                walk.expr(value, &mut State::new());
                            }
                        }
                    }
                }
            }
            walk.declarations(&program.modules, &mut state);
            if runtime.is_some() {
                runtime_module_facts = Some(
                    state
                        .facts
                        .iter()
                        .filter(|(binding, _)| immutable_globals.contains(binding))
                        .map(|(&binding, &presence)| (binding, presence))
                        .collect(),
                );
            }
            absent.extend(std::mem::take(&mut walk.absent_params));
            continue;
        };
        for parameter in &function.parameters {
            if present_params.contains(&parameter.binding)
                || entry_inputs
                    .capture_presence
                    .is_some_and(|entries| entries.present_at(parameter.binding, walk.analysis))
            {
                state.assign(parameter.binding, Presence::PRESENT);
            }
        }
        if let Some(fields) = entry_inputs
            .established
            .and_then(|entries| entries.get(&function.id))
        {
            for &(binding, slot) in fields {
                state.refine_field(
                    FieldPlace {
                        root: Some(FieldRoot::Binding(binding)),
                        fields: vec![slot],
                    },
                    Presence::PRESENT,
                );
            }
        }
        if let Some(fields) = &function.object_fields {
            for field in fields {
                if let Some(value) = &field.initializer {
                    walk.expr(value, &mut state);
                }
            }
        }
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                // Explicit arguments skip default effects on earlier parameters.
                let mut taken = state.clone();
                walk.expr(value, &mut taken);
                state = State::join(state, taken);
            }
        }
        walk.block(&function.body, &mut state);
        // Why: a body whose end is reachable returns `undefined` there, whatever it declares.
        if state.live {
            walk.returned_presence = walk.returned_presence.union(Presence::UNDEFINED);
        }
        absent.extend(std::mem::take(&mut walk.absent_params));
        if runtime.is_some() {
            // An empty set of returns supplies no producer. Fallthrough
            // and bare returns have already contributed undefined.
            if walk.returned_presence == Presence::PRESENT {
                verified.insert(function.id, Presence::PRESENT);
            }
        } else if let Some(&declared) = declared_returns.get(&function.id)
            && walk.returned_presence.without(declared) == Presence::NONE
        {
            verified.insert(function.id, declared);
        }
        if let Some(Some(classes)) = walk.returned.take()
            && !classes.is_empty()
            && !function.is_async
            && matches!(
                function.kind,
                CallableKind::FreeFunction | CallableKind::StaticMethod
            )
            && matches!(function.return_kind, ReturnKind::Value(ty) if !ty.nullable())
        {
            learned.insert(function.id, classes);
        }
    }
    (analysis, learned, verified, absent)
}
impl Walk<'_> {
    /// Ends the facts about the module variables that a run of `function` may assign; with no
    /// function, those of every module variable that any function assigns.
    fn forget_globals_written_by(&self, function: Option<FunctionId>, state: &mut State) {
        let kept = |binding: &BindingId| {
            !self.globals.contains(binding)
                || function.map_or_else(
                    || !self.field_writes.module_is_assigned(*binding),
                    |function| !self.field_writes.may_write_module(function, *binding),
                )
        };
        state.facts.retain(|binding, _| kept(binding));
        state.variants.retain(|binding, _| kept(binding));
        state.aliases.retain(|(a, b)| kept(a) && kept(b));
        state.array_aliases.retain(|(a, b)| kept(a) && kept(b));
        state.fields.retain(|place, _| match place.root {
            Some(FieldRoot::Binding(binding)) => kept(&binding),
            // Why not `kept`: an array no function reassigns can still have its element replaced.
            Some(FieldRoot::Element { array, .. }) => {
                !self.globals.contains(&array)
                    || function.is_some_and(|function| {
                        !self.field_writes.may_write_module(function, array)
                    })
            }
            None => true,
        });
    }
    /// Walk a loop body and return the join of the states at the breaks that leave it.
    fn breakable(&mut self, run: impl FnOnce(&mut Self)) -> Option<State> {
        let outer = self.breaks.take();
        run(self);
        std::mem::replace(&mut self.breaks, outer)
    }
    /// A loop is left when its test is false or through a break, and both are the states at that
    /// moment, so the exit needs no fixed point over iterations. An unreachable exit keeps the
    /// incoming invariant, which unreachable code may use as before.
    fn loop_exit(invariant: State, test_false: State, breaks: Option<State>) -> State {
        let exit = match breaks {
            Some(breaks) => State::join(test_false, breaks),
            None => test_false,
        };
        if exit.live { exit } else { invariant }
    }
    fn block(&mut self, block: &Block, state: &mut State) {
        for binding in &block.bindings {
            self.declare(binding);
        }
        let mut ending: Vec<_> = block
            .bindings
            .iter()
            .map(|binding| (self.writes.last_mention(binding.id), binding.id))
            .collect();
        ending.sort_unstable();
        let mut ending = ending.into_iter().peekable();
        for statement in &block.statements {
            self.stmt(statement, state);
            let end = self.writes.end(statement.id);
            while let Some((_, binding)) = ending.next_if(|(last, _)| *last <= end) {
                state.retire(binding);
            }
        }
        let pending = self.breaks.as_mut();
        for binding in &block.bindings {
            state.leave_scope(binding.id);
        }
        if let Some(pending) = pending {
            for binding in &block.bindings {
                pending.leave_scope(binding.id);
            }
        }
    }
    /// Why the stored-value walk takes the generated `__item` and `__member` locals as declared
    /// present: a sparse source reads `undefined` into them, yet `filter` and `find` only push or
    /// return them once the position is known present.
    fn declare(&mut self, binding: &Binding) {
        let mut ty = binding.declared;
        ty.undefined &= self.stores.is_none() || !binding.generated;
        self.types.insert(binding.id, ty);
        if binding.label_jump_flag {
            self.label_flags.insert(binding.id);
        }
    }
    fn declarations(&mut self, declarations: &[Declaration], state: &mut State) {
        for declaration in declarations {
            self.declare(&declaration.binding);
            let presence = self.expr(&declaration.initializer, state);
            state.forget_fields_through(declaration.binding.id);
            state.assign(declaration.binding.id, presence);
            self.capture(declaration.binding.id, &declaration.initializer, state);
        }
    }
    fn invariant(&mut self, stmt: &Stmt, state: &State) -> State {
        let statement = stmt.id;
        // Heap contents and copied authority may change through calls. A local binding's own
        // presence and shape header survive this barrier; only an assignment changes them.
        let kept = |binding: &BindingId| {
            !self.globals.contains(binding) && !self.writes.contains(statement, *binding)
        };
        let mut invariant = State::new();
        // A fact about an object's field survives the barrier when nothing the statement runs
        // assigns the field, or rebinds the local it is read through. A behaviour field never
        // does: the network or an event can change it between any two statements.
        let written = self.field_writes.statement_writes(stmt);
        let arrays_written = written.writes_arrays();
        let held = |place: &FieldPlace| {
            place.root.is_none_or(|root| match root {
                FieldRoot::Binding(binding) => kept(&binding),
                FieldRoot::Element { array, .. } => kept(&array) && !arrays_written,
            }) && place.fields.iter().all(|slot| match slot {
                Slot::Behavior(_) | Slot::Element(_) | Slot::ElementOf(_) => false,
                Slot::Object(_, field) => !self.field_writes.may_assign(&written, *field),
            })
        };
        invariant.fields.extend(
            state
                .fields
                .iter()
                .filter(|(place, _)| held(place))
                .map(|(place, &presence)| (place.clone(), presence)),
        );
        self.analysis.loop_facts += state.facts.len();
        for (&binding, &presence) in &state.facts {
            if kept(&binding)
                || (!self.globals.contains(&binding)
                    && self.write_values.is_some_and(|values| {
                        self.writes.preserves(statement, binding, presence, values)
                    }))
            {
                invariant.facts.insert(binding, presence);
            } else if !self.globals.contains(&binding) && self.write_values.is_none() {
                self.analysis.revisit_invariants = true;
            }
        }
        invariant.variants.extend(
            state
                .variants
                .iter()
                .filter(|(binding, _)| kept(binding))
                .map(|(&binding, variants)| (binding, variants.clone())),
        );
        invariant.tests.extend(
            state
                .tests
                .iter()
                .filter(|(binding, alias)| kept(binding) && alias.reads.iter().all(&kept))
                .map(|(&binding, alias)| (binding, alias.clone())),
        );
        invariant
    }
    /// No path runs the code under this state. A statement walked as dead starts fresh live states
    /// in a try, a loop or a switch, so the walk's own depth counts as well.
    fn dead(&self, state: &State) -> bool {
        !state.live || self.unreachable > 0
    }
    fn stmt(&mut self, statement: &Stmt, state: &mut State) {
        if let Some(runtime) = self.runtime {
            if self.dead(state) {
                self.analysis.runtime_dead.insert(statement.id);
            } else {
                self.analysis.runtime_live.insert(statement.id);
            }
            if runtime.assumed_ends.contains(&statement.id) {
                return;
            }
        }
        if !state.live {
            // Why a dead statement is still walked: a call summary can rule out an arm the declared
            // type allows, and the backend lowers that arm's guarded reads all the same, so they
            // need the certificate an unreachable state gives. The walk works on a copy, so nothing
            // it learns reaches the code after it.
            let mut shadow = state.clone();
            // The exits a break records belong to the real paths only, so they are put back.
            let breaks = self.breaks.clone();
            self.unreachable += 1;
            self.live_stmt(statement, &mut shadow);
            self.unreachable -= 1;
            self.breaks = breaks;
            return;
        }
        self.live_stmt(statement, state);
    }
    fn attempt(
        &mut self,
        statement: &Stmt,
        body: &Block,
        catch: Option<&Block>,
        finalizer: Option<&Block>,
        state: &mut State,
    ) {
        // A break crossing the try leaves the innermost breakable that encloses it.
        // Breaks of inner loops and switches still leave those constructs normally.
        // Isolate just the pending completions that belong to this cleanup.
        let outer = finalizer.and_then(|_| self.breaks.take());
        let entry = self.invariant(statement, state);
        let mut normal = None;
        for (index, block) in std::iter::once(body).chain(catch).enumerate() {
            let mut end = if index == 0 {
                state.clone()
            } else {
                entry.clone()
            };
            self.block(block, &mut end);
            normal = Some(match normal {
                Some(prior) => State::join(prior, end),
                None => end,
            });
        }
        if let Some(finalizer) = finalizer {
            // Restore exits from before the try before walking its cleanup, which may
            // itself leave the same target. The conservative entry still covers an
            // exception, return or continue whose exact state is not carried here.
            let pending = std::mem::replace(&mut self.breaks, outer);
            self.block(finalizer, &mut entry.clone());
            if let Some(pending) = pending {
                let can_resume = crate::completion_flow::sequence(&finalizer.statements)
                    & crate::completion_flow::NORMAL
                    != 0;
                // The conservative visit above covers all abrupt exits of cleanup.
                // Preserve only positively stable local binding facts on its normal
                // paths; do not walk nested cleanup again per break.
                let leaving = crate::completion_flow::AbruptStates {
                    breaks: Some(pending),
                    ..Default::default()
                }
                .through_finalizer(|end| {
                    (can_resume && end.live).then(|| {
                        let writes = self.field_writes.scoped_writes(&finalizer.statements);
                        end.after_cleanup(&writes, &self.globals)
                    })
                });
                // Abrupt cleanup has already recorded its own exits; join only the
                // conservatively preserved normal paths of the pending break with them.
                self.breaks = join_paths(self.breaks.take(), leaving.breaks);
            }
        }
        state.clear();
        state.live = true;
        if let Some(mut joined) = normal
            && joined.live
        {
            if let Some(finalizer) = finalizer {
                self.block(finalizer, &mut joined);
            }
            if joined.live {
                *state = joined;
            }
        }
    }
    fn live_stmt(&mut self, statement: &Stmt, state: &mut State) {
        match &statement.kind {
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => self.attempt(statement, body, catch.as_ref(), finalizer.as_ref(), state),
            StmtKind::Throw(value) => {
                self.expr(value, state);
                state.live = false;
            }
            StmtKind::Block(block) => self.block(block, state),
            StmtKind::Declare(declarations) => self.declarations(declarations, state),
            StmtKind::Eval(value) => {
                self.expr(value, state);
                if let Some(runtime) = self.runtime
                    && matches!(&value.kind, ExprKind::Call { target: CallTarget::Project { function, .. }, .. }
                        if runtime.nonreturning.contains(function))
                {
                    state.live = false;
                }
            }
            StmtKind::Empty => {}
            StmtKind::Return(value) => {
                let presence = value.as_ref().map(|value| self.expr(value, state));
                // A return the walk reaches only through dead code is no return of the function,
                // even where a nested statement starts a fresh live state.
                if state.live && self.unreachable == 0 {
                    self.returned_presence = self
                        .returned_presence
                        .union(presence.unwrap_or(Presence::UNDEFINED));
                    let classes = value.as_ref().and_then(|value| self.variants(value, state));
                    self.returned = Some(match (self.returned.take(), classes) {
                        (None, classes) => classes,
                        (Some(Some(mut so_far)), Some(classes)) => {
                            so_far.extend(classes);
                            Some(so_far)
                        }
                        _ => None,
                    });
                }
                state.live = false;
            }
            StmtKind::Break => {
                self.breaks = join_paths(self.breaks.take(), Some(state.clone()));
                state.live = false;
            }
            StmtKind::Continue => state.live = false,
            StmtKind::If { test, yes, no } => {
                let (mut a, mut b) = self.condition(test, state.clone());
                self.stmt(yes, &mut a);
                if let Some(no) = no {
                    self.stmt(no, &mut b);
                }
                *state = State::join(a, b);
            }
            // These are incoming invariants, not a loop fixed point. Facts
            // established by one iteration cannot certify another; only the
            // tests and breaks that leave the loop certify its exit.
            StmtKind::While { test, body } => {
                let invariant = self.invariant(statement, state);
                // The test runs before every iteration, so what it proves holds at the body entry
                // even for bindings the body reassigns; the invariant already dropped their facts.
                let (mut entered, test_false) = self.condition(test, invariant.clone());
                let breaks = self.breakable(|walk| walk.stmt(body, &mut entered));
                *state = Self::loop_exit(invariant, test_false, breaks);
            }
            StmtKind::DoWhile { body, test } => {
                let invariant = self.invariant(statement, state);
                *state = invariant.clone();
                let breaks = self.breakable(|walk| walk.stmt(body, state));
                let (_, test_false) = self.condition(test, invariant.clone());
                *state = Self::loop_exit(invariant, test_false, breaks);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                let invariant = self.invariant(statement, state);
                *state = invariant.clone();
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(ds) => self.declarations(ds, state),
                        ForInit::Expression(value) => {
                            self.expr(value, state);
                        }
                    }
                }
                // The initializer runs once, so what it proved about a binding the loop never
                // writes again holds on every iteration; the write index counts the declaration
                // itself as outside the loop for this reason.
                let invariant = self.invariant(statement, state);
                *state = invariant.clone();
                let mut entered = invariant.clone();
                // Without a test, only a break leaves the loop.
                let mut test_false = invariant.clone();
                test_false.live = false;
                if let Some(test) = test {
                    (entered, test_false) = self.condition(test, entered);
                }
                *state = entered.clone();
                let breaks = self.breakable(|walk| walk.stmt(body, state));
                // The update follows the test of the same iteration, so what the test proved
                // survives to it for the locals the body leaves alone. Heap facts do not: the body
                // may write the field or call something that does.
                *state = self.invariant(body, &entered);
                if let Some(update) = update {
                    self.expr(update, state);
                }
                *state = Self::loop_exit(invariant, test_false, breaks);
                if let Some(ForInit::Declarations(declarations)) = init {
                    for declaration in declarations {
                        state.retire(declaration.binding.id);
                    }
                }
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                let invariant = self.invariant(statement, state);
                self.expr(iterable, state);
                *state = invariant.clone();
                self.declare(binding);
                self.breakable(|walk| walk.stmt(body, state));
                *state = invariant;
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                let invariant = self.invariant(statement, state);
                *state = invariant.clone();
                self.expr(discriminant, state);
                let tag = Self::tag_dispatch(discriminant, cases);
                let classes = tag
                    .as_ref()
                    .and_then(|tag| self.tag_classes(tag, &invariant));
                let mut cases = Cases {
                    exhaustive: self.exhaustive.contains(&statement.id),
                    walk: self,
                    discriminant,
                    cases,
                    tag,
                    classes,
                    held: match discriminant.kind {
                        ExprKind::Local(binding) => Some(binding),
                        _ => None,
                    },
                };
                // A break in a case leaves the switch, not an enclosing loop.
                let exit = switch_exit(&mut cases, Some(invariant.clone()), |switch| {
                    &mut switch.walk.breaks
                });
                // An unreachable exit keeps the invariant, as a loop's.
                *state = exit.filter(|exit| exit.live).unwrap_or(invariant);
            }
        }
    }
    /// The classes each arm of a chain of tests of one variable leaves it, from what `state`
    /// says it holds; `None` when the arms have to be entered test by test.
    fn tag_classes(&self, tag: &TagDispatch<'_>, state: &State) -> Option<ArmClasses> {
        let binding = tag.tested_binding()?;
        let ExprKind::ViewIs { value, .. } = &tag.tests.first()?.0.kind else {
            return None;
        };
        let value = Self::through_upcasts(value);
        if !self.class_test_applies(value, state) {
            return None;
        }
        let held = self.variants(value, state)?;
        let mut first_test = HashMap::default();
        for (arm, (test, _)) in tag.tests.iter().enumerate() {
            if let ExprKind::ViewIs { headers, .. } = &test.kind {
                for header in headers {
                    first_test.entry(*header).or_insert(arm);
                }
            }
        }
        let mut arms = vec![Vec::new(); tag.tests.len() + 1];
        for header in held {
            arms[first_test.get(&header).copied().unwrap_or(tag.tests.len())].push(header);
        }
        Some(ArmClasses {
            binding,
            present: self.is_present(value, state),
            arms,
        })
    }
    /// Narrows `state` to what holds where one of the arms `remaining` of a tag does.
    fn enter_arms(
        &self,
        tag: &TagDispatch<'_>,
        classes: Option<&ArmClasses>,
        remaining: Vec<usize>,
        state: &mut State,
    ) {
        // Why the classes are read by arm rather than by replaying the tests before it: a case
        // of a switch over n arms would apply up to n tests to a set of n classes.
        if let Some(classes) = classes {
            if remaining.is_empty() {
                return;
            }
            let mut held = HashSet::default();
            let mut live = false;
            // Whether some test held on every way in, which only a present value passes.
            let mut tested = true;
            // With no way in, the body is still walked, under what the last way tried held.
            let last_tested = remaining.last().is_some_and(|arm| *arm < tag.tests.len());
            for arm in remaining {
                let absent_arm = arm == tag.tests.len() && !classes.present;
                if !classes.arms[arm].is_empty() || absent_arm {
                    live = true;
                    tested &= arm < tag.tests.len();
                    held.extend(&classes.arms[arm]);
                }
            }
            state.live &= live;
            for alias in state.equivalents(classes.binding) {
                state.variants.insert(alias, held.clone());
            }
            let present = if live { tested } else { last_tested };
            if present {
                state.refine(classes.binding, Presence::PRESENT);
            }
        } else if let Some(paths) = tag.paths(remaining) {
            let entry = state.clone();
            let mut joined: Option<State> = None;
            for path in paths {
                let mut taken = entry.clone();
                for (test, truth) in path {
                    self.guard(test, truth, &mut taken);
                }
                joined = Some(match joined {
                    Some(other) => State::join(other, taken),
                    None => taken,
                });
            }
            if let Some(joined) = joined {
                *state = joined;
            }
        }
    }
    /// The value an expression is a view of: an upcast is the same object seen as another union.
    fn through_upcasts(mut value: &Expr) -> &Expr {
        while let ExprKind::ViewUpcast { value: inner, .. } = &value.kind {
            value = inner;
        }
        value
    }
    /// A switch over a tag read, which lowers to a class test choosing between two literals,
    /// with only literal labels: the class tested at each label, when it is determined.
    fn tag_dispatch<'e>(
        discriminant: &'e Expr,
        cases: &'e [SwitchCase],
    ) -> Option<TagDispatch<'e>> {
        let mut tests = Vec::new();
        let mut chain = discriminant;
        let last = loop {
            match &chain.kind {
                // A Boolean tag is the class test itself.
                ExprKind::ViewIs { .. } if tests.is_empty() => {
                    tests.push((chain, Literal::Boolean(true)));
                    break Literal::Boolean(false);
                }
                ExprKind::Conditional { test, yes, no }
                    if matches!(test.kind, ExprKind::ViewIs { .. }) =>
                {
                    let ExprKind::Literal(literal) = &yes.kind else {
                        return None;
                    };
                    tests.push((&**test, literal.clone()));
                    match &no.kind {
                        ExprKind::Literal(literal) => break literal.clone(),
                        ExprKind::Conditional { .. } => chain = no,
                        _ => return None,
                    }
                }
                _ => return None,
            }
        };
        // Why a chain of tests reads only variables: a test that runs code can change what an
        // earlier test said about the value, and the guards are applied after the whole
        // discriminant has run. A generated tag read of more than two arms is such a chain.
        if tests.len() > 1
            && !tests.iter().all(|(test, _)| {
                matches!(
                    &test.kind,
                    ExprKind::ViewIs { value, .. }
                        if matches!(
                            Self::through_upcasts(value).kind,
                            ExprKind::Local(_) | ExprKind::Module(_)
                        )
                )
            })
        {
            return None;
        }
        let mut labels = Vec::new();
        for case in cases {
            labels.push(match &case.test {
                None => None,
                Some(label) => Some(Self::label_literal(label)?),
            });
        }
        Some(TagDispatch {
            tests,
            last,
            labels,
        })
    }
    /// A label that is a literal, with a negated number read as the number it is.
    fn label_literal(label: &Expr) -> Option<Literal> {
        match &label.kind {
            ExprKind::Literal(literal) => Some(literal.clone()),
            ExprKind::Unary {
                operator: UnaryOperator::UnaryNegation,
                argument,
            } => match &argument.kind {
                ExprKind::Literal(Literal::Number(value)) => Some(Literal::Number(-value)),
                _ => None,
            },
            _ => None,
        }
    }
    fn place(&mut self, place: &Place, state: &mut State) {
        match place {
            Place::Field {
                receiver: Some(receiver),
                ..
            } => {
                self.expr(receiver, state);
            }
            Place::Index { array, index } => {
                self.expr(array, state);
                self.expr(index, state);
            }
            _ => {}
        }
    }
    fn expr(&mut self, expression: &Expr, state: &mut State) -> Presence {
        let presence = self.visit(expression, state);
        // Why writes in every walk: a store such as a Toggle's `isOn` runs an event of this
        // behaviour before it returns.
        if self.raises_events(expression) {
            state.forget_fields_written_unnamed(self.field_writes);
            self.forget_globals_written_by(None, state);
        }
        self.hand_on(expression, presence);
        self.record_value(expression, presence);
        presence
    }
    /// Whether evaluating `expression` itself can run an event of this behaviour.
    fn raises_events(&self, expression: &Expr) -> bool {
        match effects::action(expression) {
            // A call is answered where the walk visits it.
            effects::Action::Enter(..) | effects::Action::Host(_) => return false,
            // Why reads only for handlers: a property getter is not known to raise one, and
            // ending facts there would refuse reads after `Time.time`.
            effects::Action::NativeRead(_) if !self.external_reads => return false,
            effects::Action::Nothing
            | effects::Action::Write(_)
            | effects::Action::Construct(_)
            | effects::Action::NativeRead(_)
            | effects::Action::Wait
            | effects::Action::Register
            | effects::Action::ReplaceCaught(_) => {}
        }
        let mut leaf = effects::Effects::default();
        self.field_writes.leaf(&mut leaf, expression);
        leaf.unnamed
    }
    fn record_value(&mut self, expression: &Expr, presence: Presence) {
        self.analysis
            .values
            .entry(expression.id)
            .and_modify(|old| *old = old.union(presence))
            .or_insert(presence);
    }
    fn index_presence(
        &mut self,
        expression: &Expr,
        array: &Expr,
        index: &Expr,
        state: &mut State,
    ) -> Presence {
        self.expr(array, state);
        self.expr(index, state);
        // Array annotations do not establish density or an in-bounds index; only a
        // test of this element does.
        let guarded = self
            .guarded_place(expression)
            .and_then(|place| state.fields.get(&place).copied());
        let tracked = if guarded.is_some() {
            guarded
        } else if let Some(place) = self.tested_place(expression) {
            state.fields.get(&place).copied()
        } else {
            self.immutable_index_place(expression)
                .map(|(binding, place)| {
                    // Keep the missing fact on this visit too: a guarded visit does not
                    // establish presence at the same read on any other path.
                    if state.facts.get(&binding) == Some(&Presence::PRESENT) {
                        state.fields.get(&place).copied().unwrap_or(Presence::ALL)
                    } else {
                        Presence::ALL
                    }
                })
        };
        if let Some(presence) = tracked {
            self.analysis
                .reads
                .entry(expression.id)
                .and_modify(|old| *old = old.union(presence))
                .or_insert(presence);
        }
        let presence = tracked.unwrap_or(Presence::ALL);
        if self
            .non_null_indices
            .is_some_and(|indices| indices.contains(&expression.id))
            && presence != Presence::NULL
        {
            presence.without(Presence::NULL)
        } else {
            presence
        }
    }
    fn visit(&mut self, expression: &Expr, state: &mut State) -> Presence {
        match &expression.kind {
            ExprKind::Await(argument)
            | ExprKind::PromiseThen {
                promise: argument, ..
            } => {
                self.expr(argument, state);
                state.clear();
                Presence::ALL
            }
            ExprKind::ViewUpcast {
                value,
                view,
                narrowing,
            } => {
                let presence = self.expr(value, state);
                if *narrowing {
                    // An unreachable state certifies, as for a downcast below.
                    let certified = self.dead(state)
                        || self.variants(value, state).is_some_and(|held| {
                            !held.is_empty()
                                && self.views.get(view).is_some_and(|target| {
                                    let members = self.view_headers(target);
                                    held.iter().all(|header| members.contains(header))
                                })
                        });
                    self.analysis
                        .projections
                        .entry(expression.id)
                        .and_modify(|old| *old &= certified)
                        .or_insert(certified);
                }
                presence
            }
            ExprKind::ViewDowncast { value, shape } => {
                let presence = self.expr(value, state);
                // Why an unreachable state certifies: no path runs the projection, and a read that
                // the lowering of a field common to both arms makes on the arm a test excluded is
                // such a path.
                let certified = self.dead(state)
                    || self.variants(value, state).is_some_and(|variants| {
                        let layout = self.layout_headers(*shape);
                        !variants.is_empty()
                            && variants.iter().all(|header| layout.contains(header))
                    });
                self.analysis
                    .projections
                    .entry(expression.id)
                    .and_modify(|old| *old &= certified)
                    .or_insert(certified);
                presence
            }
            ExprKind::ViewIs { value, .. } => {
                self.expr(value, state);
                Presence::PRESENT
            }
            // A narrowing hands the value on as it is, its absence included.
            ExprKind::MixedNarrow { value, .. }
            | ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(_) | HostCall::OpaqueFunction(_)),
                receiver: Some(value),
                ..
            } => self.expr(value, state),
            ExprKind::NumberText { value, .. } => {
                self.expr(value, state);
                Presence::PRESENT
            }
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                let sources = state.copy_sources.get(binding).cloned();
                self.analysis
                    .copy_sources
                    .entry(expression.id)
                    .and_modify(|old| match (old.as_mut(), sources.as_ref()) {
                        (Some(left), Some(right)) => left.extend(right),
                        _ => *old = None,
                    })
                    .or_insert(sources);
                let presence = state.facts.get(binding).copied().unwrap_or(Presence::ALL);
                let stored_undefined = self.types.get(binding).is_some_and(|ty| ty.undefined);
                self.analysis
                    .by_flow
                    .entry(expression.id)
                    .and_modify(|old| *old &= stored_undefined)
                    .or_insert(stored_undefined);
                self.analysis
                    .reads
                    .entry(expression.id)
                    .and_modify(|old| *old = old.union(presence))
                    .or_insert(presence);
                presence
            }
            ExprKind::Literal(Literal::Undefined) => Presence::UNDEFINED,
            ExprKind::Literal(Literal::Null) => Presence::NULL,
            ExprKind::Literal(_) | ExprKind::This | ExprKind::CaughtIsError(_) => Presence::PRESENT,
            ExprKind::Caught(_) => Presence::ALL,
            ExprKind::SetCaughtScalar { value, .. } => {
                self.expr(value, state);
                Presence::PRESENT
            }
            ExprKind::Unary { operator, argument } => {
                self.expr(argument, state);
                if *operator == UnaryOperator::Void {
                    Presence::UNDEFINED
                } else {
                    Presence::PRESENT
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left, state);
                self.expr(right, state);
                Presence::PRESENT
            }
            ExprKind::Logical {
                operator: LogicalOperator::And | LogicalOperator::Or,
                ..
            } => {
                let (yes, no) = self.condition(expression, state.clone());
                *state = State::join(yes, no);
                Presence::ALL
            }
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => {
                let left_presence = self.expr(left, state);
                let mut present = state.clone();
                let mut absent = state.clone();
                if let ExprKind::Local(binding) | ExprKind::Module(binding) = left.kind {
                    present.refine(binding, Presence::PRESENT);
                    absent.refine(binding, Presence::ABSENT);
                }
                let right_presence = self.expr(right, &mut absent);
                *state = State::join(present, absent);
                // The right operand runs only when the left may be absent.
                let presence = if left_presence.allows(Presence::ABSENT) {
                    left_presence
                        .without(Presence::ABSENT)
                        .union(right_presence)
                } else {
                    left_presence
                };
                if self.coalesced_place(expression).is_some() {
                    self.analysis
                        .reads
                        .entry(expression.id)
                        .and_modify(|old| *old = old.union(presence))
                        .or_insert(presence);
                }
                presence
            }
            ExprKind::Conditional { test, yes, no } => {
                let (mut a, mut b) = self.condition(test, state.clone());
                let yes_presence = self.expr(yes, &mut a);
                let no_presence = self.expr(no, &mut b);
                *state = State::join(a, b);
                yes_presence.union(no_presence)
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                if *operator != AssignmentOperator::Assign {
                    self.record_target(expression, target, state);
                }
                self.visit_assign(*operator, target, value, state)
            }
            ExprKind::Update { target, .. } => {
                self.record_target(expression, target, state);
                self.place(target, state);
                match target {
                    Place::Local(binding) | Place::Module(binding) => {
                        state.forget_fields_through(*binding);
                    }
                    _ => state.forget_fields(),
                }
                if let Place::Local(binding) | Place::Module(binding) = target {
                    // `++` and `--` store a number or a bigint.
                    state.assign(*binding, Presence::PRESENT);
                }
                Presence::PRESENT
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.visit_call(expression, target, receiver.as_deref(), arguments, state),
            ExprKind::New { target, arguments } => {
                if let actions::Action::Enter(function, _) =
                    actions::action_with(expression, &self.objects.constructors)
                    && let Some(parameters) = self.parameters.get(&function)
                {
                    let presences: Vec<_> =
                        arguments.iter().map(|arg| self.expr(arg, state)).collect();
                    if !self.dead(state) {
                        self.record_arguments(parameters, &presences);
                    }
                } else {
                    for argument in arguments {
                        self.expr(argument, state);
                    }
                }
                match target {
                    NewTarget::Constructor { function, .. } => {
                        state.forget_fields_constructed(*function, self.field_writes);
                        if self
                            .field_writes
                            .get(*function)
                            .is_none_or(effects::Effects::writes_arrays)
                        {
                            state.forget_element_facts();
                        }
                    }
                    // A lowering's own empty array: it runs nothing and is no place a fact names.
                    NewTarget::JoinTexts => {}
                    _ => state.forget_fields(),
                }
                match target {
                    NewTarget::Constructor { function, .. } => {
                        self.forget_globals_written_by(Some(*function), state);
                    }
                    NewTarget::Ready(_) => self.forget_globals_written_by(None, state),
                    _ => {}
                }
                Presence::PRESENT
            }
            ExprKind::Get { receiver, .. } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver, state);
                }
                let tracked = self
                    .field_place(expression)
                    .and_then(|place| state.fields.get(&place).copied());
                let presence = tracked.unwrap_or(Presence::ALL);
                self.analysis
                    .reads
                    .entry(expression.id)
                    .and_modify(|old| *old = old.union(presence))
                    .or_insert(presence);
                if self.trust_declared_fields {
                    let declared = self.declared_presence(expression);
                    // A guard can exclude only one absence; the field's storage
                    // type excludes the other. Preserve contradictory facts for
                    // the validation of unreachable arms.
                    let refined = presence.intersect(declared);
                    if refined == Presence::NONE {
                        presence
                    } else {
                        refined
                    }
                } else {
                    presence
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.index_presence(expression, array, index, state)
            }
            ExprKind::Record { fields, .. } => {
                for field in fields {
                    self.expr(field.value(), state);
                }
                Presence::PRESENT
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                            self.expr(value, state);
                        }
                        ArrayItem::Guarded {
                            test, when, value, ..
                        } => self.guarded_item(test, *when, value, state),
                    }
                }
                Presence::PRESENT
            }
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.expr(value, state);
                }
                Presence::PRESENT
            }
        }
    }
    fn guarded_item(&mut self, test: &Expr, when: bool, value: &Expr, state: &mut State) {
        let (yes, no) = self.condition(test, state.clone());
        let (mut run, skip) = if when { (yes, no) } else { (no, yes) };
        self.expr(value, &mut run);
        *state = State::join(run, skip);
    }
    fn record_arguments(&mut self, parameters: &[BindingId], presences: &[Presence]) {
        for (index, binding) in parameters.iter().enumerate() {
            if presences.get(index) != Some(&Presence::PRESENT) {
                self.absent_params.insert(*binding);
            }
        }
    }
    fn visit_call(
        &mut self,
        expression: &Expr,
        target: &CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
        state: &mut State,
    ) -> Presence {
        if let Some(receiver) = receiver {
            self.expr(receiver, state);
        }
        let observation = self.observe_entries.filter(|entries| {
            entries
                .nodes
                .get(&expression.id)
                .is_some_and(|node| std::ptr::eq(*node, expression))
        });
        let mut captured = Vec::new();
        let mut presences = Vec::with_capacity(arguments.len());
        for (index, argument) in arguments.iter().enumerate() {
            let presence = self.expr(argument, state);
            presences.push(presence);
            if observation.is_some_and(|entry| !entry.object_parameters.is_empty()) {
                let source = Self::handle_source(argument);
                captured.push(match source.kind {
                    ExprKind::Local(binding) if presence == Presence::PRESENT => {
                        state.equivalents(binding)
                    }
                    _ => HashSet::default(),
                });
            }
            // Record the value before evaluating the later arguments, which may
            // rebind its source. Only a present handle can bypass dispatch.
            if index == 0
                && let CallTarget::Project { function, .. } = target
                && let Some(view) = self.view_methods.get(function)
            {
                let source = Self::handle_source(argument);
                let present_local = match source.kind {
                    ExprKind::Local(binding) => {
                        presence == Presence::PRESENT
                            || (!state.facts.contains_key(&binding)
                                && self.types.get(&binding).is_some_and(|ty| !ty.nullable()))
                    }
                    _ => false,
                };
                let shape = if present_local && !self.dead(state) {
                    self.variants(argument, state).and_then(|held| {
                        if held.is_empty() {
                            return None;
                        }
                        let mut matches = self.views[view]
                            .implementations
                            .keys()
                            .copied()
                            .filter(|shape| held.is_subset(&self.layout_headers(*shape)));
                        let first = matches.next()?;
                        matches.next().is_none().then_some(first)
                    })
                } else {
                    None
                };
                self.analysis
                    .view_receivers
                    .entry(expression.id)
                    .and_modify(|previous| {
                        if *previous != shape {
                            *previous = None;
                        }
                    })
                    .or_insert(shape);
            }
        }
        if let CallTarget::Project { function, .. } = target
            && !self.dead(state)
            && let Some(parameters) = self.parameters.get(function)
        {
            if let Some(observation) = observation {
                if !observation.scalar_parameters.is_empty() {
                    let present: HashSet<_> = parameters
                        .iter()
                        .zip(&presences)
                        .filter(|(binding, presence)| {
                            **presence == Presence::PRESENT
                                && observation.scalar_parameters.contains(binding)
                        })
                        .map(|(&binding, _)| binding)
                        .collect();
                    self.analysis
                        .entry_present
                        .entry(expression.id)
                        .and_modify(|older| older.retain(|binding| present.contains(binding)))
                        .or_insert(present);
                }
                if !observation.object_parameters.is_empty() {
                    // At this point the later argument effects already changed the field state,
                    // but the callee has not run. A local that was rebound cannot name the
                    // captured handle: any other alias must have been equal when it was captured.
                    let mut fields = HashSet::default();
                    self.field_writes
                        .argument_suffix_writes(arguments, None, |index, writes| {
                            let Some(&parameter) = parameters.get(index) else {
                                return;
                            };
                            let Some(&shape) = observation.object_parameters.get(&parameter) else {
                                return;
                            };
                            let aliases = &captured[index];
                            if aliases.is_empty() {
                                return;
                            }
                            for (place, &presence) in &state.fields {
                                if presence == Presence::PRESENT
                                    && let Some(FieldRoot::Binding(root)) = place.root
                                    && !self.globals.contains(&root)
                                    && aliases.contains(&root)
                                    && writes.preserves_local(root)
                                    && let [slot @ Slot::Object(owner, _)] = place.fields.as_slice()
                                    && *owner == shape
                                {
                                    fields.insert((parameter, *slot));
                                }
                            }
                        });
                    self.analysis
                        .dispatch_fields
                        .entry(expression.id)
                        .and_modify(|older| older.retain(|field| fields.contains(field)))
                        .or_insert(fields);
                }
            }
            self.record_arguments(parameters, &presences);
        }
        // A numeric converter reads its argument only, and the frontend uses one to give
        // a shared-layout Single property its zero, so it must not drop a guard.
        let builder = matches!(target, CallTarget::Project { function, .. } if self.builders.contains(function));
        if builder {
            return Presence::PRESENT;
        }
        match target {
            CallTarget::Host(_) => {
                let mut leaf = effects::Effects::default();
                self.field_writes.leaf(&mut leaf, expression);
                if leaf.writes_arrays() {
                    state.forget_element_facts();
                }
            }
            CallTarget::Project { function, .. } => {
                if self
                    .field_writes
                    .get(*function)
                    .is_none_or(effects::Effects::writes_arrays)
                {
                    state.forget_element_facts();
                }
            }
        }
        match target {
            CallTarget::Host(HostCall::UdonConvert(_)) => {}
            CallTarget::Host(host) if runs_no_project_code(host) => {
                state.forget_fields_written_by(None, self.field_writes, |_, _, _, _| false);
            }
            // Why every module variable: a host call such as SendCustomEvent runs an
            // event of this behaviour, which may assign any of them.
            CallTarget::Host(_) => {
                state.forget_fields();
                self.forget_globals_written_by(None, state);
            }
            CallTarget::Project { function, .. } => {
                // The caller's operands have already run. The Escape sets of the
                // actual callee receivers cover the values captured before later operands,
                // including aliases and all possible earlier bindings.
                state.forget_fields_written_by(
                    Some(*function),
                    self.field_writes,
                    |root, shape, field, presence| {
                        // A different object can keep the outer presence fact only.
                        // The first pass proves each replacement without this invariant.
                        if presence.allows(Presence::PRESENT)
                            && !self.globals.contains(&root)
                            && matches!(
                                self.field_types
                                    .get(&Slot::Object(shape, field))
                                    .and_then(|ty| ty.payload),
                                Some(PayloadKind::Object(_))
                            )
                            && let Some(stores) =
                                self.field_writes.replacement_values(*function, field)
                        {
                            if let Some(values) = self.write_values {
                                if stores
                                    .iter()
                                    .all(|id| values.get(id) == Some(&Presence::PRESENT))
                                {
                                    return true;
                                }
                            } else {
                                self.analysis.revisit_invariants = true;
                            }
                        }
                        let (Some((owners, _)), Some(writes)) =
                            (self.object_owners, self.ordinary_writes)
                        else {
                            return false;
                        };
                        !self.globals.contains(&root)
                            && writes.receivers(expression, field).is_some_and(
                                |(writer, receivers)| {
                                    receivers.iter().all(|receiver| {
                                        matches!(
                                            Self::handle_source(receiver).kind,
                                            ExprKind::Local(_)
                                        ) && owners
                                            .private_disjoint_from_binding(root, writer, receiver)
                                    })
                                },
                            )
                    },
                );
            }
        }
        if let CallTarget::Project { function, .. } = target {
            self.forget_globals_written_by(Some(*function), state);
        }
        match target {
            CallTarget::Project { function, .. } => self
                .declared_returns
                .get(function)
                .copied()
                .unwrap_or(Presence::ALL),
            // These operations always return a present value on normal completion.
            CallTarget::Host(
                HostCall::UdonConvert(_)
                | HostCall::PromiseExecutorCell { .. }
                | HostCall::PromiseExecutorResult
                | HostCall::PromiseResolve(_)
                | HostCall::PromiseReject
                | HostCall::PromiseStart,
            ) => Presence::PRESENT,
            CallTarget::Host(host)
                if receiver.is_none()
                    && crate::fault_contracts::math_extremum_has_number_result(
                        *host,
                        arguments.len(),
                    ) =>
            {
                Presence::PRESENT
            }
            _ => Presence::ALL,
        }
    }
    fn record_target(&mut self, expression: &Expr, target: &Place, state: &State) {
        let presence = match target {
            Place::Local(binding) | Place::Module(binding) => state.facts.get(binding).copied(),
            Place::Field { target, receiver } => self
                .field_place(&Expr {
                    id: expression.id,
                    origin: expression.origin,
                    kind: ExprKind::Get {
                        target: *target,
                        receiver: receiver.clone(),
                    },
                })
                .and_then(|place| state.fields.get(&place).copied()),
            Place::Index { array, index }
                if effects::reads_only(array) && effects::reads_only(index) =>
            {
                self.guarded_index_place(array, index)
                    .and_then(|place| state.fields.get(&place).copied())
            }
            Place::Index { .. } => None,
        }
        .unwrap_or(Presence::ALL);
        self.analysis
            .targets
            .entry(expression.id)
            .and_modify(|old| *old = old.union(presence))
            .or_insert(presence);
    }
    fn visit_assign(
        &mut self,
        operator: AssignmentOperator,
        target: &Place,
        value: &Expr,
        state: &mut State,
    ) -> Presence {
        let index_target = Self::index_target(target);
        let target_reads_only = match target {
            Place::Index { array, index } => {
                effects::reads_only(array) && effects::reads_only(index)
            }
            _ => true,
        };
        self.place(target, state);
        let owners = self.object_owners.map(|(owners, _)| owners);
        let presence = if operator.to_logical_operator().is_some() {
            // The skipped RHS must not establish initialization of another
            // local. Place effects precede the skip/taken split.
            let mut taken = state.clone();
            let taken_presence = self.expr(value, &mut taken);
            let previous = match target {
                Place::Local(binding) | Place::Module(binding) => {
                    state.facts.get(binding).copied().unwrap_or(Presence::ALL)
                }
                _ => Presence::ALL,
            };
            *state = State::join(state.clone(), taken);
            // `??=` and `||=` keep the old value only when it is present (a value
            // that is truthy is present), and otherwise store the right side.
            if operator == AssignmentOperator::LogicalAnd {
                Presence::ALL
            } else {
                previous.without(Presence::ABSENT).union(taken_presence)
            }
        } else {
            let value_presence = self.expr(value, state);
            if operator == AssignmentOperator::Assign {
                value_presence
            } else {
                // An arithmetic or bitwise operator always yields a value.
                Presence::PRESENT
            }
        };
        match target {
            Place::Local(binding) | Place::Module(binding) => {
                state.forget_fields_through(*binding);
            }
            Place::Field {
                target: field_target @ (FieldTarget::Object { .. } | FieldTarget::Behavior(_)),
                ..
            } if let Some(slot) = Slot::of(*field_target) => {
                state.forget_fields_named(slot, |root| {
                    !self.globals.contains(&root)
                        && owners.is_some_and(|owners| {
                            crate::object_writes::direct_write_misses(
                                owners, root, operator, target, value,
                            )
                        })
                });
            }
            Place::Index { .. } => {
                let plain = operator == AssignmentOperator::Assign && effects::reads_only(value);
                let distinct = |stored: BindingId, other: BindingId| {
                    owners.is_some_and(|owners| owners.private_disjoint_bindings(stored, other))
                };
                match index_target {
                    IndexTarget::Exact { array, index } => {
                        let arrays = state.array_equivalents(array);
                        let snapshot = if plain && presence == Presence::PRESENT {
                            self.field_facts_of_value(value, state)
                        } else {
                            Vec::new()
                        };
                        state.forget_element_slot(Some(index), |other| distinct(array, other));
                        if !target_reads_only || !effects::reads_only(value) {
                            state.forget_element_facts();
                        }
                        if plain && presence == Presence::PRESENT {
                            for array in arrays {
                                for (fields, fact) in &snapshot {
                                    let place = FieldPlace {
                                        root: Some(FieldRoot::Element { array, index }),
                                        fields: fields.clone(),
                                    };
                                    // Why not one about an element: the stored object can hold
                                    // the very array this store changed.
                                    if fields.is_empty() || place.holds_element() {
                                        continue;
                                    }
                                    state.refine_field(place, *fact);
                                }
                            }
                        }
                    }
                    IndexTarget::Array(array) => {
                        state.forget_element_slot(None, |other| distinct(array, other));
                        if !target_reads_only || !effects::reads_only(value) {
                            state.forget_element_facts();
                        }
                    }
                    IndexTarget::Unknown => state.forget_element_facts(),
                }
            }
            _ => state.forget_fields(),
        }
        if let Place::Field {
            target: target @ (FieldTarget::Object { .. } | FieldTarget::Behavior(_)),
            receiver,
        } = target
            && let Some(slot) = Slot::of(*target)
            // `??=` and `||=` leave the field present as `=` of a present value does.
            && matches!(
                operator,
                AssignmentOperator::Assign
                    | AssignmentOperator::LogicalNullish
                    | AssignmentOperator::LogicalOr
            )
            && let Some(root) = Self::stable_root(receiver.as_deref(), value)
        {
            let place = FieldPlace {
                root: root.map(FieldRoot::Binding),
                fields: vec![slot],
            };
            // Only `=` says which class is stored: the others may keep the old value.
            if operator == AssignmentOperator::Assign
                && let Some(held) = self.variants(value, state)
            {
                state.field_variants.insert(place.clone(), held);
            }
            state.refine_field(place, presence);
        }
        if let Place::Local(binding) | Place::Module(binding) = target {
            state.assign(*binding, presence);
            if let Some(binding) = target.direct_local()
                && self.label_flags.contains(&binding)
                && operator == AssignmentOperator::Assign
                && crate::hir::completion_flow::normal_boolean_literal(value) == Some(true)
            {
                state.pending_flags.insert(
                    binding,
                    FlowFacts::capture(state, &self.globals, &self.label_flags),
                );
            }
            if operator == AssignmentOperator::Assign {
                self.capture(*binding, value, state);
            }
        }
        presence
    }
    // Return the states at the exits, rather than replaying a compound guard
    // after its RHS has changed a binding or called a mutating method.
    fn condition(&mut self, test: &Expr, state: State) -> (State, State) {
        let exits = self.split(test, state);
        // Why here as well: `split` takes apart a test it does not walk as a value, and a value
        // that hands an operand on reads what that operand recorded.
        if self.stores.is_some() && !self.analysis.handed.contains_key(&test.id) {
            self.hand_on(test, Presence::ALL);
        }
        exits
    }
    fn split(&mut self, test: &Expr, mut state: State) -> (State, State) {
        match &test.kind {
            ExprKind::Conditional { test, yes, no } => {
                let (taken, skipped) = self.condition(test, state);
                let (yy, yn) = self.condition(yes, taken);
                let (ny, nn) = self.condition(no, skipped);
                (State::join(yy, ny), State::join(yn, nn))
            }
            ExprKind::Literal(literal) if literal_truthy(literal).is_some() => {
                let mut impossible = state.clone();
                impossible.live = false;
                if literal_truthy(literal) == Some(true) {
                    (state, impossible)
                } else {
                    (impossible, state)
                }
            }
            ExprKind::Unary {
                operator: UnaryOperator::Void,
                argument,
            } => {
                self.expr(argument, &mut state);
                let mut impossible = state.clone();
                impossible.live = false;
                (impossible, state)
            }
            ExprKind::Logical {
                operator: LogicalOperator::And,
                left,
                right,
            } => {
                let (taken, skipped) = self.condition(left, state);
                let (yes, no) = self.condition(right, taken);
                (yes, State::join(skipped, no))
            }
            ExprKind::Logical {
                operator: LogicalOperator::Or,
                left,
                right,
            } => {
                let (skipped, taken) = self.condition(left, state);
                let (yes, no) = self.condition(right, taken);
                (State::join(skipped, yes), no)
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => {
                let (yes, no) = self.condition(argument, state);
                (no, yes)
            }
            ExprKind::Binary {
                operator:
                    operator @ (BinaryOperator::Equality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictInequality),
                left,
                right,
            } if let Some((value, literal)) = Self::boolean_comparison(left, right, &state) => {
                let (yes, no) = self.condition(value, state);
                let equal = matches!(
                    operator,
                    BinaryOperator::Equality | BinaryOperator::StrictEquality
                );
                if equal == literal {
                    (yes, no)
                } else {
                    (no, yes)
                }
            }
            ExprKind::Binary {
                operator:
                    operator @ (BinaryOperator::StrictEquality | BinaryOperator::StrictInequality),
                left,
                right,
            } if let Some((guard, no)) = Self::nullish_guarded_comparison(left, right) => {
                // Why the comparison is split by the guard: the value is `undefined` or `null`
                // where the guard holds, which is strictly unequal to a literal that is neither,
                // so the operands are equal only where the guard failed and `no` ran.
                let (guard_held, mut guard_failed) = self.condition(guard, state);
                self.expr(no, &mut guard_failed);
                let equal = guard_failed.clone();
                let unequal = State::join(guard_held, guard_failed);
                if matches!(operator, BinaryOperator::StrictEquality) {
                    (equal, unequal)
                } else {
                    (unequal, equal)
                }
            }
            ExprKind::Binary {
                operator:
                    operator @ (BinaryOperator::Equality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictInequality),
                left,
                right,
            } if let Some((choice, literal)) = Self::choice_compared_with_absence(left, right) => {
                let absent = match operator {
                    BinaryOperator::Equality | BinaryOperator::Inequality => Presence::ABSENT,
                    _ => literal,
                };
                let (equal, unequal, _) = self.absence(choice, absent, state);
                self.record_value(test, Presence::PRESENT);
                if matches!(
                    operator,
                    BinaryOperator::Equality | BinaryOperator::StrictEquality
                ) {
                    (equal, unequal)
                } else {
                    (unequal, equal)
                }
            }
            _ => {
                let presence = self.expr(test, &mut state);
                let mut yes = state.clone();
                self.guard(test, true, &mut yes);
                self.guard(test, false, &mut state);
                // The read of an arm whose field is `undefined` or `null` alone is never true.
                if matches!(test.kind, ExprKind::Get { .. }) && !presence.allows(Presence::PRESENT)
                {
                    yes.live = false;
                }
                (yes, state)
            }
        }
    }
    /// The states where `value` is one of the absences `absent` and where it is not, and what
    /// `value` may be. Why each branch of a choice on its own: a property that the arms of a union
    /// share is read by asking which arm the object is, so where the read of one arm cannot give
    /// the outcome, the outcome says that the object is another arm.
    fn absence(
        &mut self,
        value: &Expr,
        absent: Presence,
        mut state: State,
    ) -> (State, State, Presence) {
        if let ExprKind::Conditional { test, yes, no } = &value.kind {
            let (taken, skipped) = self.condition(test, state);
            let (taken_absent, taken_other, taken) = self.absence(yes, absent, taken);
            let (skipped_absent, skipped_other, skipped) = self.absence(no, absent, skipped);
            let presence = taken.union(skipped);
            self.hand_on(value, presence);
            self.record_value(value, presence);
            return (
                State::join(taken_absent, skipped_absent),
                State::join(taken_other, skipped_other),
                presence,
            );
        }
        let presence = self.expr(value, &mut state);
        let mut other = state.clone();
        state.live &= presence.allows(absent);
        other.live &= presence.without(absent) != Presence::NONE;
        (state, other, presence)
    }
    /// A choice between two values compared with `null` or `undefined`, in either order.
    fn choice_compared_with_absence<'e>(
        left: &'e Expr,
        right: &'e Expr,
    ) -> Option<(&'e Expr, Presence)> {
        let (choice, literal) = match (&left.kind, &right.kind) {
            (ExprKind::Conditional { .. }, ExprKind::Literal(literal)) => (left, literal),
            (ExprKind::Literal(literal), ExprKind::Conditional { .. }) => (right, literal),
            _ => return None,
        };
        match literal {
            Literal::Null => Some((choice, Presence::NULL)),
            Literal::Undefined => Some((choice, Presence::UNDEFINED)),
            _ => None,
        }
    }
    /// What a comparison with `null` or `undefined` leaves the other side, where the two are
    /// `equal` or not. `None` for another literal.
    fn absent_filter(operator: BinaryOperator, literal: &Literal, equal: bool) -> Option<Presence> {
        let strict = match literal {
            Literal::Null => Presence::NULL,
            Literal::Undefined => Presence::UNDEFINED,
            _ => return None,
        };
        let absent = if matches!(
            operator,
            BinaryOperator::Equality | BinaryOperator::Inequality
        ) {
            Presence::ABSENT
        } else {
            strict
        };
        Some(if equal {
            absent
        } else {
            Presence::ALL.without(absent)
        })
    }
    /// The variable of `typeof x` compared with a text, and what `typeof_compared` says of it.
    fn typeof_filter(left: &Expr, right: &Expr, equal: bool) -> Option<(BindingId, Presence)> {
        let (argument, filter) = Self::typeof_compared(left, right, equal)?;
        Some((Self::holding_binding(argument)?, filter))
    }
    /// The operand of `typeof x` compared with a text, in either order, and what the outcome
    /// `equal` leaves of its absence.
    fn typeof_compared<'e>(
        left: &'e Expr,
        right: &'e Expr,
        equal: bool,
    ) -> Option<(&'e Expr, Presence)> {
        let (operand, text) = match (&left.kind, &right.kind) {
            (ExprKind::Unary { .. }, ExprKind::Literal(Literal::String(text))) => (left, text),
            (ExprKind::Literal(Literal::String(text)), ExprKind::Unary { .. }) => (right, text),
            _ => return None,
        };
        let ExprKind::Unary {
            operator: UnaryOperator::Typeof,
            argument,
        } = &operand.kind
        else {
            return None;
        };
        let filter = match (text.as_str(), equal) {
            ("undefined", true) => Presence::UNDEFINED,
            ("undefined", false) => Presence::PRESENT.union(Presence::NULL),
            // `null` is an "object", so both outcomes of `null` stay.
            ("object", true) => Presence::PRESENT.union(Presence::NULL),
            (_, true) => Presence::PRESENT,
            (_, false) => return None,
        };
        Some((argument, filter))
    }
    /// `guard ? undefined : value === literal` (how `a?.b === literal` is lowered), in either
    /// operand order: the test and the read taken where it failed.
    fn nullish_guarded_comparison<'e>(
        left: &'e Expr,
        right: &'e Expr,
    ) -> Option<(&'e Expr, &'e Expr)> {
        let literal = |expr: &Expr| {
            matches!(
                &expr.kind,
                ExprKind::Literal(
                    Literal::Number(_)
                        | Literal::Boolean(_)
                        | Literal::String(_)
                        | Literal::LoneSurrogateString(_)
                        | Literal::Int32(_)
                )
            )
        };
        let conditional = if literal(right) {
            left
        } else if literal(left) {
            right
        } else {
            return None;
        };
        match &conditional.kind {
            ExprKind::Conditional { test, yes, no }
                if matches!(
                    &yes.kind,
                    ExprKind::Literal(Literal::Null | Literal::Undefined)
                ) =>
            {
                Some((test, no))
            }
            _ => None,
        }
    }
    /// A comparison of a boolean-valued test with a boolean literal, as the test and the literal.
    /// Why only these operands: `x === false` is false for any `x` other than `false`, so for a
    /// value that may be another falsy value it does not prove that `x` is truthy.
    fn boolean_comparison<'e>(
        left: &'e Expr,
        right: &'e Expr,
        state: &State,
    ) -> Option<(&'e Expr, bool)> {
        let boolean = |value: &Expr| is_boolean(value, state);
        match (&left.kind, &right.kind) {
            (_, ExprKind::Literal(Literal::Boolean(literal))) if boolean(left) => {
                Some((left, *literal))
            }
            (ExprKind::Literal(Literal::Boolean(literal)), _) if boolean(right) => {
                Some((right, *literal))
            }
            _ => None,
        }
    }
    /// The root of the place a store through `receiver` writes, when the evaluation of `value`
    /// cannot rebind it: the current receiver, or a local that `value` does not assign. Why not
    /// any receiver expression: it could capture a different object from the one a later read
    /// would resolve after the right-hand side.
    fn stable_root(receiver: Option<&Expr>, value: &Expr) -> Option<Option<BindingId>> {
        let Some(receiver) = receiver else {
            return Some(None);
        };
        let ExprKind::Local(root) = receiver.kind else {
            return None;
        };
        struct Assigns {
            binding: BindingId,
            found: bool,
        }
        impl typeudon_hir::visit::Visit for Assigns {
            fn expr(&mut self, expr: &Expr) {
                if let ExprKind::Assign {
                    target: Place::Local(binding),
                    ..
                }
                | ExprKind::Update {
                    target: Place::Local(binding),
                    ..
                } = &expr.kind
                    && *binding == self.binding
                {
                    self.found = true;
                }
                typeudon_hir::visit::walk_expr(self, expr);
            }
        }
        let mut assigns = Assigns {
            binding: root,
            found: false,
        };
        typeudon_hir::visit::Visit::expr(&mut assigns, value);
        (!assigns.found).then_some(Some(root))
    }
    /// What a field read can hold when no test or store has narrowed it: the absences its declared
    /// type admits. Why not `ALL`: a local assigned from the read would otherwise be taken to hold
    /// an absence the field's type excludes, so a later read of it is refused where a stored
    /// literal is accepted. Why only the presence the read passes on, and not the read itself:
    /// the backend types the read by its own refinement, which constructor readiness decides, and
    /// the declared type says nothing about a field the constructor has not stored yet.
    fn declared_presence(&self, expression: &Expr) -> Presence {
        if self.constructing {
            return Presence::ALL;
        }
        let ExprKind::Get { target, .. } = &expression.kind else {
            return Presence::ALL;
        };
        let Some(ty) = Slot::of(*target).and_then(|slot| self.field_types.get(&slot)) else {
            return Presence::ALL;
        };
        Presence::declared(*ty)
    }
    fn exact_index(index: &Expr) -> Option<u32> {
        match &index.kind {
            ExprKind::Literal(Literal::Number(value))
                if value.is_finite()
                    && *value >= 0.0
                    && value.fract() == 0.0
                    && *value <= u32::MAX as f64 =>
            {
                Some(*value as u32)
            }
            ExprKind::Literal(Literal::Int32(value)) if *value >= 0 => Some(*value as u32),
            ExprKind::Literal(Literal::UInt32(value)) => Some(*value),
            ExprKind::Literal(Literal::Int64(value))
                if *value >= 0 && *value <= u32::MAX as i64 =>
            {
                Some(*value as u32)
            }
            ExprKind::Literal(Literal::UInt64(value)) if *value <= u32::MAX as u64 => {
                Some(*value as u32)
            }
            _ => None,
        }
    }
    fn index_root(array: &Expr, index: &Expr) -> Option<FieldRoot> {
        let array = match array.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => binding,
            _ => return None,
        };
        Some(FieldRoot::Element {
            array,
            index: Self::exact_index(index)?,
        })
    }
    fn index_target(target: &Place) -> IndexTarget {
        let Place::Index { array, index } = target else {
            return IndexTarget::Unknown;
        };
        let array = match array.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => binding,
            _ => return IndexTarget::Unknown,
        };
        match Self::exact_index(index) {
            Some(index) => IndexTarget::Exact { array, index },
            None => IndexTarget::Array(array),
        }
    }
    /// Field facts of the value `value` holds now: a record literal's field values, the facts of
    /// a local's object, or the stored record a known array slot returns. Every fact keeps the
    /// field identity of the layout it belongs to, never a source name.
    fn field_facts_of_value(&self, value: &Expr, state: &State) -> Vec<(Vec<Slot>, Presence)> {
        let mut value = value;
        while let ExprKind::ViewUpcast { value: inner, .. }
        | ExprKind::ViewDowncast { value: inner, .. } = &value.kind
        {
            value = inner;
        }
        let mut facts = Vec::new();
        match &value.kind {
            ExprKind::Record { shape, fields } => {
                let mut present: HashMap<FieldId, Presence> = HashMap::default();
                for item in fields {
                    match item {
                        RecordItem::Field(field, inner) => {
                            let presence = self
                                .analysis
                                .values
                                .get(&inner.id)
                                .copied()
                                .unwrap_or(Presence::ALL);
                            present.insert(*field, presence);
                        }
                        RecordItem::Presence(..) => {}
                        // A spread can overwrite any field it maps, and its source's facts are
                        // not copied here: drop those fields rather than guess.
                        RecordItem::Spread { fields, .. } => {
                            for (_, target) in fields {
                                present.remove(target);
                            }
                        }
                    }
                }
                for (field, presence) in present {
                    if presence != Presence::ALL {
                        facts.push((vec![Slot::Object(*shape, field)], presence));
                    }
                }
            }
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                if self.is_present(value, state) {
                    let root = Some(FieldRoot::Binding(*binding));
                    for (place, &presence) in &state.fields {
                        if place.root == root && !place.fields.is_empty() {
                            facts.push((place.fields.clone(), presence));
                        }
                    }
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                if let Some(FieldRoot::Element {
                    array: source,
                    index,
                }) = Self::index_root(array, index)
                {
                    for array in state.array_equivalents(source) {
                        for (place, &presence) in &state.fields {
                            if place.root == Some(FieldRoot::Element { array, index })
                                && !place.fields.is_empty()
                            {
                                facts.push((place.fields.clone(), presence));
                            }
                        }
                    }
                }
            }
            ExprKind::Get { .. } => {
                if let Some(prefix) = self.field_place(value)
                    && self.is_present(value, state)
                {
                    for (place, &presence) in &state.fields {
                        if place.root == prefix.root
                            && place.fields.len() > prefix.fields.len()
                            && place.fields.starts_with(&prefix.fields)
                        {
                            facts.push((place.fields[prefix.fields.len()..].to_vec(), presence));
                        }
                    }
                }
            }
            _ => {}
        }
        facts
    }
    /// The place a read of a field or of an element at a literal index names.
    fn tested_place(&self, expression: &Expr) -> Option<FieldPlace> {
        match &expression.kind {
            ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
                self.tested_place(value)
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                self.index_place(array, Slot::Element(Self::exact_index(index)?))
            }
            _ => self.field_place(expression),
        }
    }
    fn index_place(&self, array: &Expr, slot: Slot) -> Option<FieldPlace> {
        let mut place = match array.kind {
            ExprKind::Local(root) | ExprKind::Module(root) => FieldPlace {
                root: Some(FieldRoot::Binding(root)),
                fields: vec![],
            },
            _ => self.tested_place(array)?,
        };
        place.fields.push(slot);
        Some(place)
    }

    fn guarded_index_place(&self, array: &Expr, index: &Expr) -> Option<FieldPlace> {
        let slot = match index.kind {
            ExprKind::Local(binding) => Slot::ElementOf(binding),
            _ => Slot::Element(Self::exact_index(index)?),
        };
        self.index_place(array, slot)
    }

    /// `tested_place`, and the element at the index a local holds. Why apart: a class test
    /// names that element through `immutable_index_place`.
    fn guarded_place(&self, expression: &Expr) -> Option<FieldPlace> {
        if let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expression.kind {
            return self.guarded_index_place(array, index);
        }
        self.tested_place(expression)
    }
    /// The class test and the subsequent projection must name the same slot. Reuse the
    /// immutable-integer proof only after this path has established the local's presence;
    /// a declaration that has not executed is not a fact about the read.
    fn class_tested_place(&self, expression: &Expr, state: &State) -> Option<FieldPlace> {
        self.tested_place(expression).or_else(|| {
            let (binding, place) = self.immutable_index_place(expression)?;
            (state.facts.get(&binding) == Some(&Presence::PRESENT)).then_some(place)
        })
    }
    fn immutable_index_place(&self, expression: &Expr) -> Option<(BindingId, FieldPlace)> {
        let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) =
            &Self::handle_source(expression).kind
        else {
            return None;
        };
        let ExprKind::Local(array) = array.kind else {
            return None;
        };
        let ExprKind::Local(binding) = index.kind else {
            return None;
        };
        let witness = self.immutable_integers?;
        let slot = u32::try_from(*witness.integers.get(&binding)?).ok()?;
        // Do not borrow a proof from a different function or deferred handler. Also
        // reject a binding with any other indexed write, even if marked immutable.
        let [declaration] = witness.flow.mentions(binding).writes.as_slice() else {
            return None;
        };
        if declaration.kind != flow::WriteKind::Initialiser
            || witness.flow.expr_unit(index.id) != Some(declaration.unit)
        {
            return None;
        }
        Some((
            binding,
            FieldPlace {
                root: Some(FieldRoot::Binding(array)),
                fields: vec![Slot::Element(slot)],
            },
        ))
    }
    fn field_place(&self, expression: &Expr) -> Option<FieldPlace> {
        let ExprKind::Get { target, receiver } = &expression.kind else {
            return None;
        };
        let slot = Slot::of(*target)?;
        self.field_types.get(&slot)?;
        let mut place = match receiver {
            None => FieldPlace {
                root: None,
                fields: vec![],
            },
            Some(receiver) => {
                // A projection keeps the handle, so the field is the same place through it.
                let mut receiver = &**receiver;
                while let ExprKind::ViewUpcast { value, .. }
                | ExprKind::ViewDowncast { value, .. } = &receiver.kind
                {
                    receiver = value;
                }
                match &receiver.kind {
                    ExprKind::Local(root) | ExprKind::Module(root) => FieldPlace {
                        root: Some(FieldRoot::Binding(*root)),
                        fields: vec![],
                    },
                    ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => FieldPlace {
                        root: Some(Self::index_root(array.as_ref(), index.as_ref())?),
                        fields: vec![],
                    },
                    // The parent read through a shared layout is `parent ?? null`, the same place.
                    _ => self
                        .field_place(receiver)
                        .or_else(|| self.coalesced_place(receiver))?,
                }
            }
        };
        place.fields.push(slot);
        Some(place)
    }
    /// The place read as `place ?? null`, the form a nullable object or array property is read in
    /// through a shared layout. Why only a comparison with `null` sees through it: the coalesce
    /// turns the layout's `undefined` into `null`, so `=== undefined` of the whole says nothing
    /// about the place, while `!== null` of the whole holds exactly when the place is present.
    fn coalesced_place(&self, expression: &Expr) -> Option<FieldPlace> {
        let ExprKind::Logical {
            operator: LogicalOperator::Coalesce,
            left,
            right,
        } = &expression.kind
        else {
            return None;
        };
        matches!(right.kind, ExprKind::Literal(Literal::Null))
            .then(|| self.field_place(left))
            .flatten()
    }
    fn field_guard(&self, test: &Expr, truth: bool, state: &mut State) {
        if let Some(place) = self
            .guarded_place(test)
            .or_else(|| self.coalesced_place(test))
        {
            if truth {
                state.refine_field(place, Presence::PRESENT);
            } else if self
                .field_types
                .get(place.fields.last().unwrap())
                .is_some_and(|ty| {
                    matches!(
                        ty.payload,
                        Some(
                            PayloadKind::Object(_)
                                | PayloadKind::View(_)
                                | PayloadKind::Array(_)
                                | PayloadKind::Map(_)
                                | PayloadKind::Builtin(_)
                        )
                    )
                })
            {
                state.refine_field(place, Presence::ABSENT);
            }
            return;
        }
        let ExprKind::Binary {
            operator,
            left,
            right,
        } = &test.kind
        else {
            return;
        };
        let equal = match operator {
            BinaryOperator::Equality | BinaryOperator::StrictEquality => truth,
            BinaryOperator::Inequality | BinaryOperator::StrictInequality => !truth,
            _ => return,
        };
        if let Some((argument, filter)) = Self::typeof_compared(left, right, equal)
            && let Some(place) = self.guarded_place(argument)
        {
            state.refine_field(place, filter);
            return;
        }
        let (place, literal) = if let (Some(place), ExprKind::Literal(literal)) =
            (self.guarded_place(left), &right.kind)
        {
            (place, literal)
        } else if let (ExprKind::Literal(literal), Some(place)) =
            (&left.kind, self.guarded_place(right))
        {
            (place, literal)
        } else if let (Some(place), ExprKind::Literal(literal)) =
            (self.coalesced_place(left), &right.kind)
        {
            (place, literal)
        } else if let (ExprKind::Literal(literal), Some(place)) =
            (&left.kind, self.coalesced_place(right))
        {
            (place, literal)
        } else {
            return;
        };
        // The coalesce makes `undefined` a `null` of the whole, so a test of the whole against
        // `null` tests both absences of the place, strict or not.
        let coalesced =
            self.coalesced_place(left).is_some() || self.coalesced_place(right).is_some();
        let absent = match literal {
            Literal::Null => Presence::NULL,
            // The wrapper is never undefined, so a test of it against undefined says nothing of
            // the place.
            Literal::Undefined if coalesced => return,
            Literal::Undefined => Presence::UNDEFINED,
            _ => {
                // Same as for a local: only the equal arm tells that the place is present, and a
                // wrapper equal to such a literal is the place equal to it.
                if equal && !literal_equals_nothing(literal) {
                    state.refine_field(place, Presence::PRESENT);
                }
                return;
            }
        };
        let absent = if coalesced
            || matches!(
                operator,
                BinaryOperator::Equality | BinaryOperator::Inequality
            ) {
            Presence::ABSENT
        } else {
            absent
        };
        state.refine_field(
            place,
            if equal {
                absent
            } else {
                Presence::ALL.without(absent)
            },
        );
    }
    // Ordinary assignment captures identity, not the current contents. Restrict
    // this relation to local view/object handles; globals are invalidated by calls.
    /// A primitive operand cannot call project code to convert itself for a comparison.
    fn comparison_operand(&self, operand: &Expr, reads: &mut Vec<BindingId>) -> bool {
        match &operand.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Local(binding) if !self.globals.contains(binding) => {
                if !self
                    .types
                    .get(binding)
                    .is_some_and(|ty| matches!(ty.payload, Some(PayloadKind::Scalar(_))))
                {
                    return false;
                }
                reads.push(*binding);
                true
            }
            // A checked storage read, not a getter, dynamic receiver or native property.
            // The boolean records the result of this particular read. Only facts about
            // the local operands, not the current field value, are borrowed from it.
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                receiver: None,
            } => self
                .field_types
                .get(&Slot::Behavior(*field))
                .is_some_and(|ty| matches!(ty.payload, Some(PayloadKind::Scalar(_)))),
            _ => false,
        }
    }

    /// The locals a test reads, when it is built only from locals, literals, negation, `&&`, `||`
    /// equality and primitive relational comparisons, without a write or call.
    fn test_reads(&self, test: &Expr, reads: &mut Vec<BindingId>) -> bool {
        match &test.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Local(binding) if !self.globals.contains(binding) => {
                reads.push(*binding);
                true
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => self.test_reads(argument, reads),
            ExprKind::Logical { left, right, .. } => {
                self.test_reads(left, reads) && self.test_reads(right, reads)
            }
            ExprKind::Binary {
                operator:
                    BinaryOperator::Equality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictInequality,
                left,
                right,
            } => self.test_reads(left, reads) && self.test_reads(right, reads),
            ExprKind::Binary {
                operator:
                    BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan,
                left,
                right,
            } => self.comparison_operand(left, reads) && self.comparison_operand(right, reads),
            _ => false,
        }
    }
    fn capture(&mut self, binding: BindingId, value: &Expr, state: &mut State) {
        // Why the facts are taken from the test when the constant is declared and not replayed
        // where it is tested: the test is walked once by the rules of a written condition, which
        // join the paths of `&&` and `||`, however many constants build on one another.
        let mut reads = Vec::new();
        if let ExprKind::Local(source) = value.kind
            && source != binding
            && !self.globals.contains(&binding)
            && let Some(held) = state.tests.get(&source)
            && !held.reads.contains(&binding)
        {
            let mut copy = held.clone();
            copy.reads.push(source);
            state.tests.insert(binding, copy);
        }
        if !self.globals.contains(&binding)
            && !matches!(value.kind, ExprKind::Local(_) | ExprKind::Literal(_))
            && self.test_reads(value, &mut reads)
            && !reads.contains(&binding)
        {
            // The locals a constant read here was built from are read through it.
            let through: Vec<_> = reads
                .iter()
                .filter_map(|read| state.tests.get(read))
                .flat_map(|alias| alias.reads.iter().copied())
                .collect();
            reads.extend(through);
            reads.sort_unstable();
            reads.dedup();
            let (yes, no) = self.condition(value, state.clone());
            let facts = |held: &State| -> Vec<(BindingId, Presence)> {
                reads
                    .iter()
                    .filter_map(|read| Some((*read, *held.facts.get(read)?)))
                    .collect()
            };
            state.tests.insert(
                binding,
                TestAlias {
                    boolean: is_boolean(value, state),
                    yes: facts(&yes),
                    no: facts(&no),
                    reads,
                    tag: None,
                },
            );
        }
        if !self.globals.contains(&binding)
            && let Some(tag) = self.held_tag(value, state)
            && !tag.subjects.contains(&binding)
        {
            state.tests.insert(
                binding,
                TestAlias {
                    boolean: tag
                        .literals
                        .iter()
                        .all(|literal| matches!(literal, Literal::Boolean(_))),
                    yes: Vec::new(),
                    no: Vec::new(),
                    reads: tag.subjects.clone(),
                    tag: Some(tag),
                },
            );
        }
        // This records the source's fixed storage contract, not a live alias to
        // its current value. Reassigning that source cannot weaken its storage.
        let copy_source = match value.under_view_casts().kind {
            ExprKind::Local(source) => Some(source),
            // The module initializer and any early read still have to pass their
            // ordinary readiness checks. A copied immutable module value uses
            // the same fixed storage contract, not a new flow-presence fact.
            ExprKind::Module(source) if self.immutable_globals.contains(&source) => Some(source),
            _ => None,
        };
        if !self.globals.contains(&binding)
            && let Some(source) = copy_source
            && source != binding
        {
            state
                .copy_sources
                .insert(binding, HashSet::from_iter([source]));
        }
        let object = self.types.get(&binding).is_some_and(|ty| {
            matches!(
                ty.payload,
                Some(PayloadKind::View(_) | PayloadKind::Object(_))
            )
        });
        if !object {
            if self
                .types
                .get(&binding)
                .is_some_and(|ty| matches!(ty.payload, Some(PayloadKind::Array(_))))
                && let Some(source) = Self::local_handle(value)
                && source != binding
            {
                state
                    .array_aliases
                    .insert((binding.min(source), binding.max(source)));
                let copied: Vec<_> = state
                    .fields
                    .iter()
                    .filter_map(|(place, &presence)| match place.root {
                        Some(FieldRoot::Element { array, index }) if array == source => {
                            Some((index, place.fields.clone(), presence))
                        }
                        _ => None,
                    })
                    .collect();
                for (index, fields, presence) in copied {
                    state.refine_field(
                        FieldPlace {
                            root: Some(FieldRoot::Element {
                                array: binding,
                                index,
                            }),
                            fields,
                        },
                        presence,
                    );
                }
            }
            return;
        }
        if let Some(variants) = self.variants(value, state) {
            state.variants.insert(binding, variants);
        }
        if let Some(source) = Self::local_handle(value)
            && source != binding
        {
            state
                .aliases
                .insert((binding.min(source), binding.max(source)));
        }
        let facts = self.field_facts_of_value(value, state);
        for (fields, presence) in facts {
            if fields.is_empty() {
                continue;
            }
            state.refine_field(
                FieldPlace {
                    root: Some(FieldRoot::Binding(binding)),
                    fields,
                },
                presence,
            );
        }
    }
    /// `value` as the tag read of one local variable.
    fn held_tag(&self, value: &Expr, state: &State) -> Option<HeldTag> {
        let dispatch = Self::tag_dispatch(value, &[])?;
        let subject = dispatch.tested_binding()?;
        if self.globals.contains(&subject) {
            return None;
        }
        let mut tests = Vec::new();
        for (test, _) in &dispatch.tests {
            let ExprKind::ViewIs { headers, .. } = &test.kind else {
                return None;
            };
            tests.push(headers.iter().copied().collect());
        }
        let literals = dispatch
            .tests
            .iter()
            .map(|(_, literal)| literal.clone())
            .chain([dispatch.last.clone()])
            .collect();
        let mut subjects: Vec<BindingId> = state
            .equivalents(subject)
            .into_iter()
            .filter(|alias| !self.globals.contains(alias))
            .collect();
        subjects.sort_unstable();
        Some(HeldTag {
            subjects,
            tested: subject,
            tests,
            literals,
        })
    }
    /// Narrows the variable whose tag `holder` keeps to the classes for which the tag is one of
    /// `labels` where `equal`, and none of them otherwise.
    fn narrow_held_tag(
        &self,
        holder: BindingId,
        labels: &[&Literal],
        equal: bool,
        state: &mut State,
    ) {
        // Why only while the program is analysed: the checks of the emitted program trust a class
        // test of a present value only, which the held tag does not say.
        if self.runtime.is_some() {
            return;
        }
        let Some(tag) = state.tests.get(&holder).and_then(|alias| alias.tag.clone()) else {
            return;
        };
        let table = TagArms::of(tag.literals.iter());
        let mut arms = HashSet::default();
        for label in labels {
            let Some(hit) = table.hit(label) else {
                return;
            };
            arms.extend(hit.iter().copied());
        }
        // Why the last arm: an absent object is in no class, so a test that answers for it
        // gives the value where no test holds, and no class being left does not make this dead.
        let absent_taken = arms.contains(&tag.tests.len()) == equal;
        let mut aliases = HashSet::default();
        for subject in &tag.subjects {
            aliases.extend(state.equivalents(*subject));
        }
        // Why no other variable's declared type: one typed by a false `!` says present for an
        // object that is absent.
        let present = self.declared_present(tag.tested)
            || aliases
                .iter()
                .any(|alias| state.facts.get(alias) == Some(&Presence::PRESENT));
        for alias in aliases {
            let Some(mut variants) = self.binding_variants(alias, state) else {
                continue;
            };
            variants.retain(|header| arms.contains(&tag.arm_of(*header)) == equal);
            state.live &= !variants.is_empty() || (absent_taken && !present);
            state.variants.insert(alias, variants);
        }
    }
    fn local_handle(mut value: &Expr) -> Option<BindingId> {
        while let ExprKind::ViewUpcast { value: inner, .. }
        | ExprKind::ViewDowncast { value: inner, .. } = &value.kind
        {
            value = inner;
        }
        match value.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => Some(binding),
            _ => None,
        }
    }
    // A local's declared class is the class of its handle because the frontend refuses a
    // constructor that returns a value; `new C()` cannot yield another object.
    // Shape headers never mutate. Local handles keep their certificate across
    // calls, while assignments and global effects invalidate it. This uses only
    // the owned view catalog and executed tests, never checker narrowing.
    fn view_headers(&self, view: &View) -> HashSet<HeaderId> {
        view.implementations
            .keys()
            .flat_map(|shape| self.layout_headers(*shape))
            .collect()
    }
    fn layout_headers(&self, shape: ShapeId) -> HashSet<HeaderId> {
        self.objects.layout_headers(shape).into_iter().collect()
    }
    fn declared_headers(&self, shape: ShapeId) -> Option<HashSet<HeaderId>> {
        let headers = self.objects.declared_headers(shape)?;
        Some(headers.into_iter().collect())
    }
    fn variants(&self, expression: &Expr, state: &State) -> Option<HashSet<HeaderId>> {
        let binding = match &expression.kind {
            ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
                return self.variants(value, state);
            }
            ExprKind::Record { shape, .. } => {
                return Some(self.layout_headers(*shape));
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => return self.summaries.get(function).cloned(),
            // A class that declares no constructor runs no code that could hand back another
            // object, so what `new` builds is of that class. One with a constructor is not here.
            ExprKind::New {
                target: NewTarget::Ready(shape),
                ..
            } => return Some(self.layout_headers(*shape)),
            ExprKind::Local(binding) => *binding,
            // What `x = e` answers is what `x` holds after it.
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Local(binding),
                ..
            } => *binding,
            ExprKind::Module(binding)
            | ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Module(binding),
                ..
            } if self.runtime.is_none() => *binding,
            ExprKind::Index(_) if self.runtime.is_none() => {
                return state
                    .field_variants
                    .get(&self.class_tested_place(expression, state)?)
                    .cloned();
            }
            ExprKind::Get { .. } if self.runtime.is_none() => {
                let place = self.field_place(expression)?;
                if let Some(held) = state.field_variants.get(&place) {
                    return Some(held.clone());
                }
                // No test or store since the last barrier: the declared type bounds the classes.
                return match self.field_types.get(place.fields.last()?)?.payload {
                    Some(PayloadKind::Object(shape)) => self.declared_headers(shape),
                    Some(PayloadKind::View(view)) => {
                        Some(self.view_headers(self.views.get(&view)?))
                    }
                    _ => None,
                };
            }
            _ => return None,
        };
        self.binding_variants(binding, state)
    }
    /// The classes a variable may hold, from what `state` says or from its type.
    fn binding_variants(&self, binding: BindingId, state: &State) -> Option<HashSet<HeaderId>> {
        if let Some(variants) = state.variants.get(&binding) {
            return Some(variants.clone());
        }
        if self
            .runtime
            .is_some_and(|runtime| !runtime.carrier_params.contains(&binding))
        {
            return None;
        }
        let view = match self.types.get(&binding)?.payload {
            Some(PayloadKind::Object(shape)) => return self.declared_headers(shape),
            Some(PayloadKind::View(view)) => view,
            _ => return None,
        };
        Some(self.view_headers(self.views.get(&view)?))
    }
    // Equal handles are one object, so each side may hold only the classes both
    // sides may hold. Inequality says nothing about classes and is not refined.
    fn same_handle(&self, left: &Expr, right: &Expr, state: &mut State) -> bool {
        let (Some(a), Some(b)) = (self.variants(left, state), self.variants(right, state)) else {
            return false;
        };
        let common: HashSet<HeaderId> = a.intersection(&b).copied().collect();
        let sides = [Self::handle_source(left), Self::handle_source(right)];
        // Null equals only null, so a side equal to a present one is present as well.
        let present = sides.map(|side| self.is_present(side, state));
        for (index, side) in sides.into_iter().enumerate() {
            // Why a module binding beside a call keeps its facts: the call may have replaced the
            // variable after its old value was compared, so the facts would describe the wrong value.
            let rebound = matches!(side.kind, ExprKind::Module(_))
                && matches!(sides[1 - index].kind, ExprKind::Call { .. });
            if rebound {
                continue;
            }
            if let ExprKind::Local(binding) | ExprKind::Module(binding) = side.kind {
                for alias in state.equivalents(binding) {
                    state.variants.insert(alias, common.clone());
                }
                if present[1 - index] {
                    state.refine(binding, Presence::PRESENT);
                }
            }
        }
        true
    }
    fn handle_source(mut expression: &Expr) -> &Expr {
        while let ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } =
            &expression.kind
        {
            expression = value;
        }
        expression
    }
    fn binding_present(&self, binding: BindingId, state: &State) -> bool {
        state.facts.get(&binding) == Some(&Presence::PRESENT) || self.declared_present(binding)
    }
    fn declared_present(&self, binding: BindingId) -> bool {
        self.observe_entries.is_none()
            && self.runtime.map_or_else(
                || self.types.get(&binding).is_some_and(|ty| !ty.nullable()),
                |runtime| runtime.carrier_params.contains(&binding),
            )
    }
    fn is_present(&self, expression: &Expr, state: &State) -> bool {
        match &expression.kind {
            ExprKind::Record { .. } => true,
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.binding_present(*binding, state)
            }
            ExprKind::Get { .. } if self.runtime.is_none() => {
                self.field_place(expression).is_some_and(|place| {
                    state.fields.get(&place) == Some(&Presence::PRESENT)
                        || (self.observe_entries.is_none()
                            && place
                                .fields
                                .last()
                                .and_then(|slot| self.field_types.get(slot))
                                .is_some_and(|ty| !ty.nullable()))
                })
            }
            _ => false,
        }
    }
    /// Whether what a class test of `value` says still holds after it: always while the program
    /// is analysed, and for the checks of the emitted program only for a present value of classes
    /// that are never stored as values.
    fn class_test_applies(&self, value: &Expr, state: &State) -> bool {
        if self.runtime.is_none() {
            return true;
        }
        let ExprKind::Local(binding) = value.kind else {
            return false;
        };
        let Some(ty) = self.types.get(&binding) else {
            return false;
        };
        if !self.is_present(value, state) {
            return false;
        }
        match ty.payload {
            Some(PayloadKind::Object(shape)) => !self.objects.valued.contains_key(&shape),
            Some(PayloadKind::View(view)) => self.views.get(&view).is_some_and(|view| {
                view.implementations
                    .keys()
                    .all(|shape| !self.objects.valued.contains_key(shape))
            }),
            _ => false,
        }
    }
    /// The variable that holds the value of `expr` once it has run: the one it reads, or the one
    /// it assigns, under any assignment operator.
    fn holding_binding(expr: &Expr) -> Option<BindingId> {
        // A narrowing hands on the value of the variable it reads.
        if let Some(value) = expr.narrowed_value() {
            return Self::holding_binding(value);
        }
        match &expr.kind {
            ExprKind::Local(binding)
            | ExprKind::Module(binding)
            | ExprKind::Assign {
                target: Place::Local(binding) | Place::Module(binding),
                ..
            } => Some(*binding),
            _ => None,
        }
    }
    /// Applies a presence fact learnt from a branch, and under the runtime reachability walk
    /// marks a branch whose proven fact contradicts the filter dead. The ordinary walk keeps a
    /// contradictory filter so the emitter can still type the unreachable read it validates.
    fn guard_fact(&self, binding: BindingId, filter: Presence, assume: bool, state: &mut State) {
        if self.runtime.is_some()
            && state.equivalents(binding).into_iter().any(|alias| {
                state
                    .facts
                    .get(&alias)
                    .is_some_and(|&before| before.intersect(filter) == Presence::NONE)
            })
        {
            state.live = false;
        }
        if assume {
            state.assume(binding, filter);
        } else {
            state.refine(binding, filter);
        }
    }
    fn guard(&self, test: &Expr, truth: bool, state: &mut State) {
        self.field_guard(test, truth, state);
        if let Some(binding) = test.direct_local()
            && self.label_flags.contains(&binding)
        {
            if truth {
                if let Some(facts) = state.pending_flags.get(&binding).cloned() {
                    facts.apply(state);
                }
            } else {
                state.pending_flags.remove(&binding);
            }
        }
        // A narrowing hands its value on as it is, so both are truthy together.
        if let Some(value) = test.narrowed_value() {
            return self.guard(value, truth, state);
        }
        match &test.kind {
            // `Utilities.IsValid(x)` answers false for `null`, so where it holds `x` is what a
            // test of `x` itself would leave.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
                receiver: None,
                arguments,
            } if truth && is_valid_member(member) => {
                if let [argument] = arguments.as_slice()
                    && (Self::holding_binding(argument).is_some()
                        || matches!(argument.kind, ExprKind::Get { .. }))
                {
                    self.guard(argument, true, state);
                }
            }
            ExprKind::ViewIs { value, headers, .. } => {
                // Why through the upcasts: a view is the same object seen as another union, and
                // a test of the arms one view lists is a test of the binding it was made of.
                let value = Self::through_upcasts(value);
                if !self.class_test_applies(value, state) {
                    return;
                }
                let binding = match Self::holding_binding(value) {
                    Some(binding) => binding,
                    None => {
                        // A field or element path keeps the tested classes until a store
                        // or call. Why a true test alone bounds an element: nothing else
                        // says which classes it held before the test.
                        let held = self.variants(value, state).or_else(|| {
                            (truth && matches!(value.kind, ExprKind::Index(_)))
                                .then(|| headers.iter().copied().collect())
                        });
                        if let (Some(place), Some(mut variants)) =
                            (self.class_tested_place(value, state), held)
                        {
                            variants.retain(|candidate| headers.contains(candidate) == truth);
                            // Why a failed test stays live without a class: the view may be
                            // absent, which is in no class.
                            state.live &=
                                !variants.is_empty() || (!truth && !self.is_present(value, state));
                            state.field_variants.insert(place.clone(), variants);
                            // Why only a true test: an absent view is in no class, so a test that
                            // failed does not say the view is present.
                            if truth {
                                state.refine_field(place, Presence::PRESENT);
                            }
                        }
                        return;
                    }
                };
                if let Some(mut variants) = self.variants(value, state) {
                    variants.retain(|candidate| headers.contains(candidate) == truth);
                    state.live &=
                        !variants.is_empty() || (!truth && !self.is_present(value, state));
                    for alias in state.equivalents(binding) {
                        state.variants.insert(alias, variants.clone());
                    }
                    if truth {
                        state.refine(binding, Presence::PRESENT);
                    }
                }
            }
            ExprKind::Local(_) | ExprKind::Module(_) | ExprKind::Assign { .. }
                if let Some(binding) = &Self::holding_binding(test) =>
            {
                if let Some(alias) = state.tests.get(binding).cloned() {
                    for (read, presence) in if truth { &alias.yes } else { &alias.no } {
                        self.guard_fact(*read, *presence, false, state);
                    }
                }
                self.narrow_held_tag(*binding, &[&Literal::Boolean(true)], truth, state);
                if truth {
                    self.guard_fact(*binding, Presence::PRESENT, false, state);
                } else if self.types.get(binding).is_some_and(|ty| {
                    matches!(
                        ty.payload,
                        Some(
                            PayloadKind::Object(_)
                                | PayloadKind::View(_)
                                | PayloadKind::Array(_)
                                | PayloadKind::Map(_)
                                | PayloadKind::Builtin(_)
                        )
                    )
                }) {
                    self.guard_fact(*binding, Presence::ABSENT, false, state);
                }
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => self.guard(argument, !truth, state),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let Some(equal) = equality(*operator, truth) else {
                    return;
                };
                self.compared(*operator, left, right, equal, state);
            }
            _ => {}
        }
    }
    /// What `left` and `right` being `equal` or not, as `operator` compares them, says of a
    /// variable that one of them reads.
    fn compared(
        &self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        equal: bool,
        state: &mut State,
    ) {
        if equal && self.same_handle(left, right, state) {
            return;
        }
        if let Some((binding, filter)) = Self::typeof_filter(left, right, equal) {
            self.guard_fact(binding, filter, false, state);
            return;
        }
        let Some((value, literal)) = literal_operand(left, right) else {
            return;
        };
        let Some(binding) = Self::holding_binding(value) else {
            return;
        };
        self.narrow_held_tag(binding, &[literal], equal, state);
        if let Some(filter) = Self::absent_filter(operator, literal, equal) {
            self.guard_fact(binding, filter, true, state);
        // Why only the equal arm: a value equal to a literal that is neither null nor
        // undefined is present, loosely or strictly, while a value unequal to it may be
        // anything. A literal that equals nothing has no arm to prove from.
        } else if equal && !literal_equals_nothing(literal) {
            self.guard_fact(binding, Presence::PRESENT, false, state);
        }
    }
}

/// Whether the two sides of the comparison `operator` are equal where it is `truth`, for the four
/// equality operators.
fn equality(operator: BinaryOperator, truth: bool) -> Option<bool> {
    match operator {
        BinaryOperator::Equality | BinaryOperator::StrictEquality => Some(truth),
        BinaryOperator::Inequality | BinaryOperator::StrictInequality => Some(!truth),
        _ => None,
    }
}

/// The side compared with a literal, and the literal.
fn literal_operand<'e>(left: &'e Expr, right: &'e Expr) -> Option<(&'e Expr, &'e Literal)> {
    match (&left.kind, &right.kind) {
        (_, ExprKind::Literal(literal)) => Some((left, literal)),
        (ExprKind::Literal(literal), _) => Some((right, literal)),
        _ => None,
    }
}

/// Whether a variable can be `undefined` in one branch of a test of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LeftUndefined {
    Never,
    Always,
    Maybe,
}

/// The variable that the comparison tests against `null`, `undefined` or a `typeof` name, and
/// what that says of it where the comparison holds and where it fails.
pub(crate) fn undefined_test(
    left: &Expr,
    operator: BinaryOperator,
    right: &Expr,
) -> Option<(BindingId, [LeftUndefined; 2])> {
    let branch = |truth: bool| {
        let equal = equality(operator, truth)?;
        if let Some(found) = Walk::typeof_filter(left, right, equal) {
            return Some(found);
        }
        let (value, literal) = literal_operand(left, right)?;
        let filter = Walk::absent_filter(operator, literal, equal)?;
        Some((Walk::holding_binding(value)?, filter))
    };
    let branches = [branch(true), branch(false)];
    let binding = branches.iter().flatten().next()?.0;
    let left_undefined = branches.map(|found| match found {
        Some((_, filter)) if !filter.allows(Presence::UNDEFINED) => LeftUndefined::Never,
        Some((_, filter)) if filter == Presence::UNDEFINED => LeftUndefined::Always,
        Some(_) | None => LeftUndefined::Maybe,
    });
    Some((binding, left_undefined))
}

/// Whether a test's value is a boolean and not an operand of `&&` or `||` that is not.
fn is_boolean(value: &Expr, state: &State) -> bool {
    match &value.kind {
        // A constant that holds a test is a boolean, whose truth is the test's.
        ExprKind::Local(binding) => state.tests.get(binding).is_some_and(|held| held.boolean),
        ExprKind::Literal(Literal::Boolean(_))
        | ExprKind::ViewIs { .. }
        | ExprKind::Unary {
            operator: UnaryOperator::LogicalNot,
            ..
        }
        | ExprKind::Binary {
            operator:
                BinaryOperator::Equality
                | BinaryOperator::StrictEquality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictInequality
                | BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan,
            ..
        } => true,
        ExprKind::Logical {
            operator: LogicalOperator::And | LogicalOperator::Or,
            left,
            right,
        } => is_boolean(left, state) && is_boolean(right, state),
        _ => false,
    }
}
