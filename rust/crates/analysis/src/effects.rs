//! Context-free may-write footprints, solved per function over the call graph. They include dead
//! code and defaults and are independent of range hypotheses and selected call sites.
use crate::hir::flow::CallKind;
use crate::hir::flow::{self, Equations};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{
    Length, Reach, computes_only, host_effect, member_runs_no_project_code,
    member_store_runs_no_project_code, reads_state_only,
};
use crate::integer_ranges::lengths;
use crate::private_arrays::keeps_receiver_private;
use std::collections::BTreeMap;
use std::sync::Arc;
pub use typeudon_externs::host_effects::fresh;
use typeudon_hir::MapIteration;
pub use typeudon_hir::actions::{Action, action, assigned_local, declared_by, declared_values};
use typeudon_hir::actions::{Dispatch, action_with, view_dispatch};
use typeudon_hir::write::Operand;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir_passes::lower_map_loops::MapChanges;

/// A fresh array can still be a copy of held storage. Require a single
/// numeric input so the allocation reads no collection of its own. At an
/// immediate length read no holder can intervene, but the input can run code.
fn fresh_from_number(array: &Expr) -> bool {
    use crate::fault_contracts::{Operand, construction};
    let Some((target, [_])) = array.direct_construction() else {
        return false;
    };
    fresh(target)
        && construction(target).is_some_and(|(rows, _)| {
            matches!(rows, [row] if row.accepts_arity(1) && matches!(row.operands, [Operand::Number]))
        })
}

/// A place that holds an array, named by the path that reaches it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Reference {
    Local(BindingId),
    Module(BindingId),
    This,
    Behavior(FieldId),
    Field(Box<Reference>, ShapeId, FieldId),
    /// The row `array[index]` of an array of arrays, named by a local index.
    Row(Box<Reference>, BindingId),
    /// The length of the allocation a required array parameter held at function entry, named by
    /// its original parameter index. An immutable analysis term: rebinding the parameter local
    /// or resizing its later array leaves this snapshot of the entry length unchanged.
    Entry(usize),
}

/// A host call that computes a value from its arguments and the current array contents: it
/// writes no variable, field, array or length, and runs no project code.
pub fn pure(call: &HostCall) -> bool {
    host_effect(call).pure()
}
/// A host call that runs no project code and writes no scalar, field or array length: element
/// stores, copies, log lines and the stores and removals of a map or list entry leave the relations between lengths and
/// variables intact.
pub fn inert(call: &HostCall) -> bool {
    let effect = host_effect(call);
    effect.pure()
        || (effect.length == Length::Same
            && effect.reach == Reach::Contained
            && !effect.runs_project_code)
}
/// Whether a host call may leave something that already exists holding another value: an array,
/// the entries of a Map or a Set, or state outside the program.
pub fn mutates(call: &HostCall) -> bool {
    // Why not `map_iteration` other than these: `Unknown` also stands for a row of a computation,
    // which never sees a Map.
    let effect = host_effect(call);
    effect.length != Length::Same
        || effect.writes_elements
        || matches!(
            effect.map_iteration,
            MapIteration::Sets | MapIteration::Removes
        )
        || matches!(effect.reach, Reach::Engine | Reach::Program)
        || effect.runs_project_code
}
/// Whether a call of `host` can run code of the program. Why a list of the ones that cannot and
/// not of the ones that can: a call the list does not know of is treated as running anything.
pub fn runs_no_project_code(host: &HostCall) -> bool {
    !host_effect(host).runs_project_code
}
/// Whether `call` changes the length of the `UdonList` it is called on.
pub fn resizes_list(call: &HostCall) -> bool {
    let effect = host_effect(call);
    effect.native_container && effect.length != Length::Same
}

/// Whether the engine may run an event of the program from inside a call of `member`.
pub fn may_raise_event(member: NativeMember) -> bool {
    !member_runs_no_project_code(member)
}

/// Whether evaluating `expr` or one of its operands assigns a variable, field or element.
pub(crate) fn writes(expr: &Expr) -> bool {
    struct Writes(bool);
    impl Visit for Writes {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= matches!(action(expr), Action::Write(_));
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Writes(false);
    found.expr(expr);
    found.0
}

/// Looks for an assignment of one local anywhere below what it visits.
struct Assigns(BindingId, bool);
impl Visit for Assigns {
    fn expr(&mut self, expr: &Expr) {
        self.1 |= assigned_local(expr) == Some(self.0);
        visit::walk_expr(self, expr);
    }
}

/// Whether evaluating `expr` or one of its operands assigns `binding`.
pub(crate) fn assigns_within(binding: BindingId, expr: &Expr) -> bool {
    let mut found = Assigns(binding, false);
    found.expr(expr);
    found.1
}

/// Whether running `stmt` assigns `binding`; a declaration of it is no assignment.
pub(crate) fn assigned_by(binding: BindingId, stmt: &Stmt) -> bool {
    let mut found = Assigns(binding, false);
    found.stmt(stmt);
    found.1
}

/// Whether a host call writes nothing and runs no project code: a `pure` one, or a member of the
/// engine the extern catalog records as computed from its operands, which may still fault on a
/// null receiver.
pub(crate) fn computes(call: &HostCall) -> bool {
    pure(call) || matches!(call, HostCall::Native(member) if computes_only(*member))
}

/// `reads_only` for the node itself, its operands apart.
pub(crate) fn node_reads_only(expr: &Expr) -> bool {
    match action(expr) {
        Action::Host(call) => computes(call),
        Action::NativeRead(member) => computes_only(member),
        Action::Nothing => true,
        Action::Write(_)
        | Action::Enter(..)
        | Action::Construct(_)
        | Action::ReplaceCaught(_)
        | Action::Wait
        | Action::Register => false,
    }
}

/// Whether evaluating `expr` and its operands only reads: it writes no variable, field or array,
/// constructs nothing, suspends nothing, registers no handler and runs no project code. This is
/// the one answer to "is this expression pure": a pass that moves, repeats or drops an evaluation
/// asks it. Why `computes` and not `inert` for a host call: a call that emits output or stores
/// elements is no read. Why not `ReplaceCaught`: a caught binding can be the cell of a value an
/// operand already holds.
pub fn reads_only(expr: &Expr) -> bool {
    struct Reads(bool);
    impl Visit for Reads {
        fn expr(&mut self, expr: &Expr) {
            let read = node_reads_only(expr);
            self.0 &= read;
            if read {
                visit::walk_expr(self, expr);
            }
        }
    }
    let mut reads = Reads(true);
    reads.expr(expr);
    reads.0
}
/// What storage the answer of a piece of code may rest on. A local of the running function is
/// not listed: a member of a class of the module reads none of another function.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Reads {
    /// A field read outside the current object's own storage. This includes
    /// fields read by callees until their receiver is proved.
    pub(crate) other_fields: bool,
    pub fields: HashSet<FieldId>,
    pub modules: HashSet<BindingId>,
    /// An element or the length of some array.
    pub elements: bool,
    /// The entries of some Map, Set or list.
    pub entries: bool,
    /// It may rest on anything: the engine, the clock, or code that cannot be named.
    pub unknown: bool,
}

impl Reads {
    fn union(&mut self, other: &Self) {
        self.other_fields |= other.other_fields;
        self.fields.extend(other.fields.iter().copied());
        self.modules.extend(other.modules.iter().copied());
        self.elements |= other.elements;
        self.entries |= other.entries;
        self.unknown |= other.unknown;
    }
    fn contents(&mut self) {
        self.elements = true;
        self.entries = true;
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(_) => {}
            Place::Module(id) => {
                self.modules.insert(*id);
            }
            Place::Field { target, .. } => self.member(*target),
            Place::Index { .. } => self.elements = true,
        }
    }
    fn member(&mut self, target: FieldTarget) {
        match target {
            FieldTarget::Behavior(field)
            | FieldTarget::Object { field, .. }
            | FieldTarget::ObjectPresence { field, .. } => {
                self.other_fields = true;
                self.fields.insert(field);
            }
            FieldTarget::ArrayLength => self.elements = true,
            FieldTarget::MapSize(_) => self.entries = true,
            // A string never changes.
            FieldTarget::StringLength => {}
            FieldTarget::Native(member) => self.unknown |= !computes_only(member),
            FieldTarget::Builtin(_) => self.unknown = true,
        }
    }
    /// Adds what `expr` itself reads, apart from its operands and the functions it enters.
    fn leaf(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Module(id) => {
                self.modules.insert(*id);
            }
            // The implicit receiver is the current object. No receiver
            // identity follows from a matching field identifier alone.
            ExprKind::Get {
                target: FieldTarget::Object { field, .. },
                receiver: None,
            } => {
                self.fields.insert(*field);
            }
            ExprKind::Get { target, .. } => self.member(*target),
            ExprKind::Index(_) => self.elements = true,
            ExprKind::Update { target, .. } => self.place(target),
            ExprKind::Assign {
                operator, target, ..
            } => {
                if *operator != AssignmentOperator::Assign {
                    self.place(target);
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(call),
                ..
            } => {
                let effect = host_effect(call);
                if effect.reach != Reach::Contained || effect.runs_project_code || effect.varies {
                    self.unknown = true;
                } else if !effect.scalar_summary {
                    self.contents();
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => {}
            ExprKind::New { target, .. } => match target {
                NewTarget::Constructor { .. } => {}
                _ => self.contents(),
            },
            ExprKind::Record { fields, .. } => {
                for item in fields {
                    match item {
                        RecordItem::Spread { fields, .. } => {
                            self.other_fields = true;
                            self.fields.extend(fields.iter().flat_map(|&(a, b)| [a, b]));
                        }
                        RecordItem::Field(..) | RecordItem::Presence(..) => {}
                    }
                }
            }
            ExprKind::Array { items, .. } => {
                if items
                    .iter()
                    .any(|item| matches!(item, ArrayItem::Spread(_)))
                {
                    self.contents();
                }
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. } => self.unknown = true,
            ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Template { .. } => {}
        }
    }
}

pub(crate) mod arrays;
pub use self::kinds::{Kinds, Slot};
mod kinds;
pub(crate) use kinds::actual_locals::ActualValues;
mod repeated_answers;
pub use self::turns::CutStable;
pub use repeated_answers::CacheValue;
pub(crate) use repeated_answers::{CacheProof, cache_receipt};
mod turns;

/// How one node changes the array it names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ChangeKind {
    /// `a[i] = v`: one element, which past the end also raises the length.
    Store,
    /// The elements, in place: the length stays.
    Elements,
    /// The length, and with it which elements there are.
    Length,
}

/// The array one node changes by the operand that names it, and how.
#[derive(Clone, Copy)]
pub(crate) struct NamedChange<'e> {
    pub(crate) array: &'e Expr,
    pub(crate) kind: ChangeKind,
}

/// Which arrays evaluating one node changes, its operands apart.
#[derive(Clone, Copy)]
pub(crate) struct ArrayChange<'e> {
    pub(crate) named: Option<NamedChange<'e>>,
    /// It may change arrays no operand names: it enters a function, lets other code run, or
    /// writes one that cannot be told.
    pub(crate) others: bool,
}

/// The operand whose elements or length `expr` changes by itself.
pub(crate) fn named_change(expr: &Expr) -> Option<NamedChange<'_>> {
    match action(expr) {
        Action::Write(Place::Index { array, .. }) => Some(NamedChange {
            array,
            kind: ChangeKind::Store,
        }),
        Action::Write(Place::Field {
            target: FieldTarget::ArrayLength,
            receiver,
        }) => receiver.as_deref().map(|array| NamedChange {
            array,
            kind: ChangeKind::Length,
        }),
        Action::Host(call) => {
            let effect = host_effect(call);
            let kind = if effect.length != Length::Same {
                ChangeKind::Length
            } else if effect.writes_elements {
                ChangeKind::Elements
            } else {
                return None;
            };
            let (receiver, arguments) = lengths::call_operands(expr);
            let array = effect.written_operand(receiver, arguments)?;
            Some(NamedChange { array, kind })
        }
        // Why not the other places: they write what names an array, not the array.
        Action::Write(Place::Field { .. } | Place::Local(_) | Place::Module(_))
        | Action::Nothing
        | Action::Enter(..)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_) => None,
    }
}

/// Which arrays `expr` changes by itself: the one it names, and whether `Effects::leaf` leaves
/// others possible. A function it enters may change any.
pub(crate) fn array_change(expr: &Expr) -> ArrayChange<'_> {
    let named = named_change(expr);
    let others = match action(expr) {
        Action::Enter(..) => true,
        Action::Nothing
        | Action::Write(Place::Index { .. } | Place::Local(_) | Place::Module(_)) => false,
        Action::Write(Place::Field { .. })
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_) => {
            let mut effects = Effects::default();
            effects.leaf(expr, &Fixed::default());
            effects.unknown || effects.unnamed || (named.is_none() && effects.writes_arrays())
        }
    };
    ArrayChange { named, others }
}

/// The mutation a call can make through an operand: a direct write can replace a struct value,
/// while a copied struct can only expose its referents. Both leave the other effects unchanged.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OperandWrite {
    Direct,
    Referents,
}
impl OperandWrite {
    /// A copied flat struct cannot offer any shared storage, while a copied handle may do so.
    pub(crate) fn changes_struct(self, storage: StructStorage) -> bool {
        self == Self::Direct || storage == StructStorage::Referents
    }
}

/// The storage operands a host call may change, keeping the existing named/unknown reach proof.
pub(crate) fn host_written_operands<'a>(
    expr: &'a Expr,
    host: &'a HostCall,
) -> impl Iterator<Item = (&'a Expr, OperandWrite)> {
    let (receiver, arguments) = lengths::call_operands(expr);
    let change = array_change(expr);
    let all = change.named.is_some() && change.others;
    let row = crate::host_effects::host_row(host);
    change
        .named
        .filter(|_| !all)
        .map(|named| (named.array, OperandWrite::Direct))
        .into_iter()
        .chain(
            receiver
                .filter(|_| all)
                .map(|receiver| (receiver, OperandWrite::Direct)),
        )
        .chain(arguments.iter().enumerate().filter(move |_| all).map(
            move |(position, argument)| {
                let write = if row.copies_struct_argument(position) {
                    OperandWrite::Referents
                } else {
                    OperandWrite::Direct
                };
                (argument, write)
            },
        ))
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct Effects {
    /// What the answer may rest on, solved with the writes over the same call graph.
    pub reads: Reads,
    pub objects: HashSet<(ShapeId, FieldId)>,
    /// The fields of `objects` that something other than a step up (`++`, `+= 0` or more) writes.
    pub lowered: HashSet<(ShapeId, FieldId)>,
    pub behaviors: HashSet<FieldId>,
    pub modules: HashSet<BindingId>,
    pub arrays: bool,
    /// The elements with a length that may be replaced: rows of an array of arrays, strings,
    /// typed arrays or lists. No length fact about such an element survives.
    pub rows: Rows,
    /// Which arrays an element store can reach and what it puts there.
    pub elements: ElementStores,
    /// Which arrays may change their length, which an element store into a typed array cannot.
    pub resizes: Resizes,
    /// Whether an array may lose elements through a write of its `length`. An element store only
    /// grows an array, so it leaves a fact that an index is below the length true.
    pub shrinks: bool,
    pub unknown: bool,
    /// It reads or writes a behaviour field, uses the behaviour as `this`, or calls one of its
    /// methods.
    pub needs_instance: bool,
    /// The object and behaviour fields that are assigned, whatever shape holds them. A presence
    /// test of a field holds only until something assigns it, which a call of the function
    /// that is summarised may. Why not read from `objects`: the field facts are keyed by field.
    /// A constructor's writes to the object it builds are in `own` instead.
    pub fields: HashSet<FieldId>,
    /// The kinds of the values the writes of `fields`, `own` and `modules` put there.
    pub stored: HashMap<Slot, Kinds>,
    /// The fields only a constructor assigns, on the object it builds. A construction by `new`
    /// makes that object, so no earlier fact about any object's field can name it: only a call
    /// that reaches the constructor otherwise sees these. Why not folded into `fields`: a fact
    /// about `this.field` of the caller's own class would look overwritten by `new C()`.
    pub own: HashSet<FieldId>,
    /// The `objects` and `lowered` entries of the fields in `own` that the constructor itself
    /// stores, kept apart from what its callees write: a callee may write the same field of an
    /// object that exists already, which a construction does change. Entered through a call they
    /// are `objects` and `lowered` again.
    pub own_objects: HashSet<(ShapeId, FieldId)>,
    pub own_lowered: HashSet<(ShapeId, FieldId)>,
    /// The function runs code this summary cannot name: a suspension, a call through the host
    /// that may run project code, a access of an external object. Why not `unknown`: that one
    /// also covers a host call that only reaches its operands, which runs no code and so
    /// changes no field, and a field fact would end at every log line.
    pub unnamed: bool,
    /// A missing edge or suspension cannot be bounded by the stores of
    /// one synchronous invocation, even when joined into another caller.
    pub incomplete_replacements: bool,
    /// Host code changed something a getter may rest on that no other member records, such as
    /// the entries of a `Map` or `Set` (`mutates`).
    pub host_mutates: bool,
    /// A host operation emits an observation (for example a log), independently of writes.
    pub emits: bool,
    /// What it may do to a live Map or Set iterator. Its `suspends` stays false: see `suspends`.
    pub maps: MapChanges,
    /// The function's own body awaits or registers a promise handler, so a fault there leaves
    /// the program running. Why not joined from callees: a callee's rejection cuts short a
    /// caller only where the caller itself awaits it.
    pub suspends: bool,
}
impl Effects {
    /// Adds what a call of a function that has no footprint may change.
    fn unrecorded(&mut self) {
        self.incomplete_replacements = true;
        self.unknown = true;
        self.unnamed = true;
        self.needs_instance = true;
        self.maps.opaque = true;
    }
    /// Adds what a call or construction of a function with the footprint `other` may change.
    pub fn absorb(&mut self, other: &Self, edge: CallKind) {
        self.reads.other_fields |= !other.reads.fields.is_empty();
        self.join_shared(other);
        self.maps.callee_removes |= other.maps.removes;
        self.fields.extend(other.fields.iter().copied());
        if edge == CallKind::Call {
            self.fields.extend(other.own.iter().copied());
            self.objects.extend(other.own_objects.iter().copied());
            self.lowered.extend(other.own_lowered.iter().copied());
        }
    }
    /// Adds everything `other` may change, whichever way it is entered.
    pub fn union(&mut self, other: &Self) {
        self.join_shared(other);
        self.fields.extend(other.fields.iter().copied());
        self.own.extend(other.own.iter().copied());
        self.objects.extend(other.own_objects.iter().copied());
        self.lowered.extend(other.own_lowered.iter().copied());
    }
    fn join_shared(&mut self, other: &Self) {
        // Why not `wrote`: a constructor's `own` fields have kinds recorded too, and entering it
        // by `new` must not count them as fields written. The sets are joined apart.
        for (&slot, &kinds) in &other.stored {
            self.stored.entry(slot).or_default().add(kinds);
        }
        self.objects.extend(other.objects.iter().copied());
        self.lowered.extend(other.lowered.iter().copied());
        self.behaviors.extend(other.behaviors.iter().copied());
        self.modules.extend(other.modules.iter().copied());
        self.arrays |= other.arrays;
        self.rows.union(&other.rows);
        self.elements.union(&other.elements);
        self.resizes.union(&other.resizes);
        self.shrinks |= other.shrinks;
        self.unknown |= other.unknown;
        self.needs_instance |= other.needs_instance;
        self.unnamed |= other.unnamed;
        self.incomplete_replacements |= other.incomplete_replacements || other.suspends;
        self.host_mutates |= other.host_mutates;
        self.emits |= other.emits;
        self.maps.union(other.maps);
        self.reads.union(&other.reads);
    }
    /// Records that a value of one of `kinds` may have been put in `slot`.
    pub(crate) fn wrote(&mut self, slot: Slot, kinds: Kinds) {
        match slot {
            Slot::Module(id) => {
                self.modules.insert(id);
            }
            Slot::Field(id) => {
                self.fields.insert(id);
            }
        }
        self.stored.entry(slot).or_default().add(kinds);
    }
    /// Adds what a write through `place` may change; a local is not shared state.
    pub fn store(&mut self, place: &Place, fixed: &Fixed) {
        self.store_as(place, Kinds::ANY, fixed);
    }
    /// `store` of a value of one of `kinds`.
    fn store_as(&mut self, place: &Place, kinds: Kinds, fixed: &Fixed) {
        match place {
            Place::Local(_) => {}
            Place::Module(id) => self.wrote(Slot::Module(*id), kinds),
            // The key-presence write of a checked delete counts as a write of its field. Why
            // not unknown: it changes nothing else, and ending every fact would refuse reads of
            // objects the delete cannot reach.
            Place::Field {
                target:
                    FieldTarget::Object { shape, field }
                    | FieldTarget::ObjectPresence {
                        shape,
                        field,
                        effect: PropertyPresenceEffect::CheckedRecordDelete,
                    },
                ..
            } => {
                self.objects.insert((*shape, *field));
                self.lowered.insert((*shape, *field));
                self.wrote(Slot::Field(*field), kinds);
            }
            Place::Field {
                target: FieldTarget::Behavior(field),
                ..
            } => {
                self.behaviors.insert(*field);
                self.wrote(Slot::Field(*field), kinds);
                self.needs_instance = true;
            }
            Place::Index { array, index } => {
                self.arrays = true;
                self.rows.store(array, &fixed.declared);
                self.elements.store(array, index, kinds, &fixed.declared);
                if !fixed.holds(array) {
                    self.resizes.record(Some(array), &fixed.declared);
                }
            }
            Place::Field {
                target: FieldTarget::ArrayLength,
                receiver,
            } => {
                self.arrays = true;
                self.resizes.record(receiver.as_deref(), &fixed.declared);
                self.shrinks = true;
            }
            // It changes the engine's own state, which only a getter may rest on.
            Place::Field {
                target: FieldTarget::Native(NativeMember::External(member)),
                ..
            } if member_store_runs_no_project_code(member) => self.host_mutates = true,
            Place::Field {
                target: FieldTarget::Native(NativeMember::External(_)),
                ..
            } => {
                // A store to an external object can raise an event of this behaviour.
                self.unknown = true;
                self.unnamed = true;
            }
            // A cell of an Error, which no fact is kept about: a read of it is read again.
            Place::Field {
                target: FieldTarget::Builtin(BuiltinMember::ErrorField(..)),
                ..
            } => {}
            Place::Field {
                target:
                    FieldTarget::Builtin(_)
                    | FieldTarget::MapSize(_)
                    | FieldTarget::ObjectPresence { .. }
                    | FieldTarget::Native(_)
                    | FieldTarget::StringLength,
                ..
            } => self.unknown = true,
        }
    }
    /// Adds what the assignment or update `expr` may change. A step up of an object field is
    /// kept apart from other writes: a relation that only a larger value of the field keeps
    /// holds through it (`grows`).
    pub fn store_by(&mut self, expr: &Expr, place: &Place, fixed: &Fixed) {
        let change = expr.write().and_then(|write| write.combined());
        let steps_up = match change {
            Some((BinaryOperator::Addition, Operand::One)) => true,
            Some((BinaryOperator::Addition, Operand::Value(step))) => match &step.kind {
                ExprKind::Literal(Literal::Number(step)) => *step >= 0.0,
                ExprKind::Literal(Literal::Int32(step)) => *step >= 0,
                _ => false,
            },
            _ => false,
        };
        let kinds = fixed.declared.kinds.stored(expr);
        match place {
            Place::Field {
                target: FieldTarget::Object { shape, field },
                ..
            } if steps_up => {
                self.objects.insert((*shape, *field));
                self.wrote(Slot::Field(*field), kinds);
            }
            _ => self.store_as(place, kinds, fixed),
        }
    }
    /// Adds what evaluating `expr` itself (not its operands) may change, apart from joining the
    /// footprint of a project function it calls or constructs, which the caller does through
    /// its own index. This is the one rule for a host call, a construction and a suspension, so
    /// the function footprint, a region's writes and the range solve cannot disagree.
    pub fn leaf(&mut self, expr: &Expr, fixed: &Fixed) {
        self.reads.leaf(expr);
        self.needs_instance |= matches!(
            expr.kind,
            ExprKind::This
                | ExprKind::Get {
                    target: FieldTarget::Behavior(_),
                    ..
                }
        );
        match action(expr) {
            Action::Write(
                place @ Place::Field {
                    target: FieldTarget::Native(_),
                    ..
                },
            ) => {
                self.maps.opaque = true;
                self.store_by(expr, place, fixed);
            }
            Action::Write(place) => self.store_by(expr, place, fixed),
            // The caller joins the footprint.
            Action::Enter(..) => {}
            Action::Host(call) => {
                self.host(call, named_change(expr).map(|change| change.array), fixed)
            }
            Action::Construct(target @ NewTarget::Native(_)) => {
                self.maps.opaque = true;
                self.unknown |= !fresh(target);
            }
            // Why not `fresh` for a Map: it is asked where the object's layout matters too.
            Action::Construct(NewTarget::Map(_)) => {}
            Action::Construct(target) => self.unknown |= !fresh(target),
            Action::Wait | Action::Register => {
                // A promise handler runs later, elsewhere.
                self.maps.opaque |= !typeudon_hir::actions::waits(expr);
                self.suspends = true;
                self.unnamed = true;
                self.unknown = true;
            }
            // Why a native member read writes nothing: the engine runs no project code for it and
            // holds no array or field of the program (`array_mutation` reads it the same way).
            // No Map walk follows one, whatever the member.
            Action::NativeRead(member @ NativeMember::External(_)) => {
                self.maps.opaque = true;
                self.unnamed |= !reads_state_only(member);
                // An event the engine raises from inside the read may write anything.
                self.unknown |= may_raise_event(member);
            }
            Action::NativeRead(_) => self.maps.opaque = true,
            Action::Nothing | Action::ReplaceCaught(_) => {}
        }
    }
    fn host(&mut self, call: &HostCall, array: Option<&Expr>, fixed: &Fixed) {
        self.host_mutates |= mutates(call);
        match host_effect(call).map_iteration {
            MapIteration::Unchanged => {}
            MapIteration::Sets => self.maps.sets = true,
            MapIteration::Removes => self.maps.removes = true,
            MapIteration::Unknown => self.maps.opaque = true,
        }
        self.unnamed |= !runs_no_project_code(call);
        let effect = host_effect(call);
        self.emits |= effect.emits;
        // The array whose elements alone it writes, where the call names one.
        let written = array.filter(|_| effect.writes_receiver_only);
        if effect.reach == Reach::Query && !effect.runs_project_code {
            // It reads the engine and writes nothing the program holds.
        } else if inert(call) {
            self.arrays |= effect.writes_elements;
            // Why rows: `reverse` or `fill` puts another array at an index without a store.
            self.rows.any |= effect.writes_elements;
            if effect.writes_elements {
                self.elements.mutate(written, &fixed.declared);
            }
        } else if effect.reach == Reach::Contained && !effect.runs_project_code {
            // Why not `unknown`: a call that only reaches its operands and runs no project code
            // writes no local, field or module value; it resizes (and perhaps shortens) the array
            // `named_change` gives.
            self.arrays |= effect.writes_elements;
            self.rows.any = true;
            if effect.length == Length::Appends {
                self.elements.append(written, &fixed.declared);
            } else if effect.writes_elements || effect.length != Length::Same {
                self.elements.mutate(written, &fixed.declared);
            }
            self.resizes.record(array, &fixed.declared);
            self.shrinks |= matches!(
                effect.length,
                Length::RemovesOne | Length::Shrinks | Length::Changes
            );
        } else {
            self.unknown = true;
        }
    }
    /// Whether the value `reference` reads can only have grown since, never shrunk: an object
    /// field written by steps up alone, reached by a path nothing wrote.
    pub fn grows(&self, reference: &Reference) -> bool {
        use Reference as R;
        !self.unknown
            && match reference {
                R::Field(root, shape, field) => {
                    self.objects.contains(&(*shape, *field))
                        && !self.lowered.contains(&(*shape, *field))
                        && !self.touches(root)
                }
                _ => false,
            }
    }
    /// Whether it may have written anything that exists beyond one activation.
    pub fn writes_storage(&self) -> bool {
        self.writes_storage_with(None)
    }

    /// The same storage effect census, excluding only a caller's authenticated
    /// own-behaviour field set. The generic field inventory is excluded only
    /// when its corresponding behaviour write is also actually present.
    pub fn writes_storage_except_behaviour(&self, established: &HashSet<FieldId>) -> bool {
        self.writes_storage_with(Some(established))
    }

    // Why every member is named: a new effect does not compile until it is placed here.
    fn writes_storage_with(&self, established: Option<&HashSet<FieldId>>) -> bool {
        let Self {
            objects,
            behaviors,
            modules,
            arrays,
            rows,
            resizes,
            shrinks,
            unknown,
            unnamed,
            fields,
            host_mutates,
            // What the program reads or shows, and not a write.
            reads: _,
            needs_instance: _,
            emits: _,
            // How a write recorded above was made: `lowered` and `stored` with their field or
            // binding, `elements` with `arrays` or `resizes`. A Map's entries change with
            // `host_mutates`; the rest of `maps` says what is not known to spare an iterator.
            lowered: _,
            stored: _,
            elements: _,
            maps: _,
            // Only of the object under construction, their `stored` kinds too. A call that enters
            // the constructor otherwise has them in `fields` and `objects` (`absorb`).
            own: _,
            own_objects: _,
            own_lowered: _,
            // A suspension also sets `unknown` and `unnamed`.
            suspends: _,
            incomplete_replacements: _,
        } = self;
        *unknown
            || *unnamed
            || *arrays
            || resizes.any()
            || *shrinks
            || *host_mutates
            || !rows.is_empty()
            || established.map_or_else(
                || !fields.is_empty() || !behaviors.is_empty(),
                |established| {
                    !behaviors.is_subset(established)
                        || fields
                            .iter()
                            .any(|field| !established.contains(field) || !behaviors.contains(field))
                },
            )
            || !modules.is_empty()
            || !objects.is_empty()
    }
    /// Whether it works on nothing the program holds but its own locals, so that it does the same
    /// from every caller: it reads and writes no module binding, field, element or entry, and runs
    /// to its end without a suspension. `reads.unknown` is not asked, because it is also set by
    /// the clock and the engine, which are no storage of the program. It is all that tells of a
    /// view method served by a function in a field, so the caller has to know every callee.
    /// Why not `needs_instance`: a method called on `this` needs the behaviour even where it reads
    /// nothing of it.
    pub fn keeps_to_its_frame(&self) -> bool {
        let Reads {
            other_fields,
            fields,
            modules,
            elements,
            entries,
            unknown: _,
        } = &self.reads;
        let reads =
            *other_fields || !fields.is_empty() || !modules.is_empty() || *elements || *entries;
        !reads
            && !self.writes_storage()
            && !self.suspends
            && !self.incomplete_replacements
            && self.own.is_empty()
            && self.own_objects.is_empty()
    }
    /// Whether it may write an element of some array or change the length of one.
    pub fn writes_arrays(&self) -> bool {
        self.unknown
            || self.unnamed
            || self.arrays
            || !self.rows.is_empty()
            || self.resizes.any()
            || self.shrinks
    }
    /// Whether this footprint may write an element of, or resize, the array `array` names.
    fn writes_array(&self, array: &Expr, declared: &Declared) -> bool {
        if self.unknown || self.unnamed {
            return true;
        }
        let reference = array
            .direct_field_get()
            .and_then(|(target, _)| match target {
                FieldTarget::Behavior(field) => Some(Reference::Behavior(field)),
                FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Object { .. }
                | FieldTarget::ObjectPresence { .. }
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => None,
            })
            .or_else(|| crate::private_arrays::reference(array));
        match &reference {
            Some(reference) => {
                self.resizes.may(reference)
                    || self.elements.writes(reference, declared)
                    || self.rows.replaced(reference)
            }
            None => {
                self.arrays
                    || self.resizes.any()
                    || self.elements.writes_some()
                    || !self.rows.is_empty()
            }
        }
    }
    pub fn touches(&self, reference: &Reference) -> bool {
        use Reference as R;
        self.unknown
            || match reference {
                R::Local(_) | R::This => false,
                R::Module(id) => self.modules.contains(id),
                R::Behavior(field) => self.behaviors.contains(field),
                R::Field(root, shape, field) => {
                    self.objects.contains(&(*shape, *field)) || self.touches(root)
                }
                R::Row(root, _) => self.rows.replaced(root) || self.touches(root),
                R::Entry(_) => false,
            }
    }
}
/// Whether a write to one place may change what the other names, for two places that are not
/// spelled the same: two receivers may hold one object, so a field is compared by its identity.
pub fn may_alias_places(left: &Place, right: &Place) -> bool {
    let field = |place: &Place| match place {
        Place::Field {
            target: FieldTarget::Behavior(field) | FieldTarget::Object { field, .. },
            ..
        } => Some(*field),
        Place::Local(_) | Place::Module(_) | Place::Field { .. } | Place::Index { .. } => None,
    };
    match (left, right) {
        (Place::Local(a), Place::Local(b)) | (Place::Module(a), Place::Module(b)) => a == b,
        (Place::Local(_) | Place::Module(_), _) | (_, Place::Local(_) | Place::Module(_)) => false,
        _ => match (field(left), field(right)) {
            (Some(left), Some(right)) => left == right,
            _ => true,
        },
    }
}

/// May-writes of a region in its current activation, including shared state
/// written by reachable project calls. A callee's own locals are not the
/// caller's locals, so local writes are kept separate from function footprints.
#[derive(Default)]
pub struct ScopedWrites {
    locals: HashSet<BindingId>,
    shared: Effects,
}
impl ScopedWrites {
    /// Whether a read-only expression is unchanged by these writes.
    pub fn preserves(&self, expression: &Expr) -> bool {
        if self.shared.unknown {
            return false;
        }
        match &expression.kind {
            ExprKind::Literal(_) | ExprKind::This => true,
            ExprKind::Local(id) => self.preserves_local(*id),
            ExprKind::Module(id) => !self.shared.modules.contains(id),
            ExprKind::Binary {
                operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
                left,
                right,
            } => self.preserves(left) && self.preserves(right),
            ExprKind::Get { target, receiver } => {
                let stable = match target {
                    FieldTarget::Behavior(field) => !self.shared.behaviors.contains(field),
                    FieldTarget::Object { shape, field } => {
                        !self.shared.objects.contains(&(*shape, *field))
                    }
                    FieldTarget::ArrayLength => !self.shared.resizes.any(),
                    FieldTarget::Builtin(_)
                    | FieldTarget::MapSize(_)
                    | FieldTarget::ObjectPresence { .. }
                    | FieldTarget::Native(_)
                    | FieldTarget::StringLength => false,
                };
                stable && receiver.as_deref().is_none_or(|r| self.preserves(r))
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => false,
        }
    }
    /// Whether a local keeps its value: this region never assigns it. An unknown
    /// effect may run project code, so it preserves nothing.
    pub fn preserves_local(&self, id: BindingId) -> bool {
        !self.shared.unknown && !self.locals.contains(&id)
    }
}

struct ScopedWriteCollector<'a> {
    analysis: &'a Analysis,
    writes: ScopedWrites,
}
impl Visit for ScopedWriteCollector<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        self.writes.locals.extend(declared_by(stmt));
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        self.action(expr);
        visit::walk_expr(self, expr);
    }
}

impl<'a> ScopedWriteCollector<'a> {
    fn new(analysis: &'a Analysis) -> Self {
        Self {
            analysis,
            writes: ScopedWrites::default(),
        }
    }

    fn action(&mut self, expr: &Expr) {
        match action_with(expr, &self.analysis.constructors) {
            Action::Enter(function, edge) => self.call(function, edge),
            Action::Write(Place::Local(id)) => {
                self.writes.locals.insert(*id);
            }
            Action::Write(Place::Module(_) | Place::Field { .. } | Place::Index { .. })
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_)
            | Action::Nothing => self.writes.shared.leaf(expr, &self.analysis.fixed),
        }
    }

    fn call(&mut self, function: FunctionId, edge: CallKind) {
        self.analysis.enter(&mut self.writes.shared, function, edge);
    }
}

/// The places that hold a typed array, whose length is fixed at construction.
#[derive(Default)]
pub struct Fixed {
    /// Locals and parameters declared as typed arrays.
    bindings: HashSet<BindingId>,
    /// Object fields declared as typed arrays.
    fields: HashSet<(ShapeId, FieldId)>,
    declared: Arc<Declared>,
}

/// What is declared about the arrays of the program, which every footprint with a store shares.
#[derive(Default, PartialEq, Eq)]
pub struct Declared {
    /// The element kind of every local, parameter and field declared as an array.
    elements: HashMap<BindingId, ArrayElementKind>,
    field_elements: HashMap<(ShapeId, FieldId), ArrayElementKind>,
    /// The local arrays no other name reaches (`private_arrays`).
    private: HashSet<BindingId>,
    /// The behaviour fields whose array no other name reaches (`unaliased_fields`).
    private_fields: HashSet<FieldId>,
    /// Object-field allocations whose identity has no second name.
    private_object_fields: HashSet<FieldId>,
    /// The kinds each parameter, field, module variable and result is declared to hold.
    kinds: kinds::DeclaredKinds,
}
impl Declared {
    /// What the elements of the array `reference` names measure.
    fn measured_in(&self, reference: &Reference) -> Measured {
        self.element_in(reference)
            .map_or(Measured::ANY, Measured::of)
    }
    fn element_in(&self, reference: &Reference) -> Option<ArrayElementKind> {
        match reference {
            Reference::Local(id) | Reference::Module(id) => self.elements.get(id).copied(),
            Reference::Field(_, shape, field) => {
                self.field_elements.get(&(*shape, *field)).copied()
            }
            Reference::Row(root, _) => match self.element_in(root)? {
                ArrayElementKind::Array(nested) => Some(nested.element()),
                _ => None,
            },
            _ => None,
        }
    }
    /// The element kind of the array the operand names: a level of a declared array.
    fn element_of(&self, array: &Expr) -> Option<ArrayElementKind> {
        match &array.kind {
            ExprKind::Local(id) | ExprKind::Module(id) => self.elements.get(id).copied(),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => self.field_elements.get(&(*shape, *field)).copied(),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                match self.element_of(array)? {
                    ArrayElementKind::Array(nested) => Some(nested.element()),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// Which arrays may change their length. A private array is named, so resizing it leaves the
/// length of every other array; resizing any other may change each of them.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Resizes {
    /// An array that another name may also reach.
    shared: bool,
    /// The private arrays resized by their own name.
    own: HashSet<BindingId>,
    /// The private fields resized through `this`.
    own_fields: HashSet<FieldId>,
    /// The private object fields resized, through whichever object.
    own_object_fields: HashSet<FieldId>,
}
impl Resizes {
    /// Any array.
    fn anything() -> Self {
        Self {
            shared: true,
            ..Self::default()
        }
    }
    pub fn any(&self) -> bool {
        self.shared
            || !self.own.is_empty()
            || !self.own_fields.is_empty()
            || !self.own_object_fields.is_empty()
    }
    /// Whether the length of the array `reference` names may change.
    pub fn may(&self, reference: &Reference) -> bool {
        use Reference as R;
        self.shared
            || match reference {
                R::Local(id) => self.own.contains(id),
                R::Behavior(field) => self.own_fields.contains(field),
                // A private array has no other path to it.
                R::Module(_) | R::This | R::Entry(_) => false,
                // Why whichever object: the footprint does not say which one the code reached.
                R::Field(root, _, field) => {
                    self.own_object_fields.contains(field) || self.may(root)
                }
                R::Row(root, _) => self.may(root),
            }
    }
    /// Why `None` is any array: a resize with no operand to name may reach each of them.
    fn record(&mut self, array: Option<&Expr>, declared: &Declared) {
        match array.and_then(Reference::array) {
            Some(Reference::Local(id)) if declared.private.contains(&id) => {
                self.own.insert(id);
            }
            Some(Reference::Behavior(field)) if declared.private_fields.contains(&field) => {
                self.own_fields.insert(field);
            }
            Some(Reference::Field(_, _, field))
                if declared.private_object_fields.contains(&field) =>
            {
                self.own_object_fields.insert(field);
            }
            _ => self.shared = true,
        }
    }
    fn union(&mut self, other: &Self) {
        self.shared |= other.shared;
        self.own.extend(other.own.iter().copied());
        self.own_fields.extend(other.own_fields.iter().copied());
        self.own_object_fields
            .extend(other.own_object_fields.iter().copied());
    }
}

/// What a `length` read of an element measures, one bit a kind. A store replaces only elements
/// of the array it writes, whose kind the array's declaration states.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Measured(u8);

impl Measured {
    const NONE: Self = Self(0);
    const TEXT: Self = Self(1);
    const ARRAY: Self = Self(2);
    const TYPED: Self = Self(4);
    const LIST: Self = Self(8);
    /// An element whose kind is not known.
    const ANY: Self = Self(15);

    /// Why every kind is listed: a new one is decided here before a length fact can outlive a
    /// store of it.
    fn of(kind: ArrayElementKind) -> Self {
        use ArrayElementKind as E;
        match kind {
            E::Scalar(scalar)
            | E::NullHoles(scalar)
            | E::SparseNullableScalar(scalar)
            | E::NullableScalar(scalar) => {
                if scalar == ScalarKind::String {
                    Self::TEXT
                } else {
                    Self::NONE
                }
            }
            E::Mixed(_) | E::NullableMixed(_) => Self::TEXT,
            E::Array(_) => Self::ARRAY,
            E::TypedArray(_) => Self::TYPED,
            E::List(_) | E::NullableList(_) | E::UndefinedList(_) | E::NullableUndefinedList(_) => {
                Self::LIST
            }
            E::NullOnly
            | E::Int32Number
            | E::Int64BigInt
            | E::Object(_)
            | E::View(_)
            | E::NullableObject(_)
            | E::UndefinedObject(_)
            | E::NullableUndefinedObject(_)
            | E::NullableView(_)
            | E::External(_)
            | E::NullableExternal(_)
            | E::Vector(_)
            | E::Promise => Self::NONE,
        }
    }
}

/// The arrays that may be one with another are declared with elements of one family: an array of
/// primitives is not accepted as an array of other primitives, but `null` and `undefined` may be
/// added by the wider name.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Family {
    Primitive(ScalarKind),
    Union(MixedKinds),
}

/// The family of the elements of an array of `kind`, or `None` where it does not tell.
fn element_family(kind: ArrayElementKind) -> Option<Family> {
    use ArrayElementKind as E;
    match kind {
        E::Scalar(scalar)
        | E::NullHoles(scalar)
        | E::SparseNullableScalar(scalar)
        | E::NullableScalar(scalar) => Some(Family::Primitive(scalar)),
        E::Int32Number => Some(Family::Primitive(ScalarKind::Number)),
        E::Int64BigInt => Some(Family::Primitive(ScalarKind::BigInt)),
        E::Mixed(kinds) | E::NullableMixed(kinds) => Some(Family::Union(kinds)),
        E::NullOnly
        | E::Array(_)
        | E::TypedArray(_)
        | E::List(_)
        | E::NullableList(_)
        | E::UndefinedList(_)
        | E::NullableUndefinedList(_)
        | E::Object(_)
        | E::View(_)
        | E::NullableObject(_)
        | E::UndefinedObject(_)
        | E::NullableUndefinedObject(_)
        | E::NullableView(_)
        | E::External(_)
        | E::NullableExternal(_)
        | E::Vector(_)
        | E::Promise => None,
    }
}

/// The index a constant names, and `None` for any other. Why apart from the bits: `-0` and `0`
/// name one element.
pub fn literal_index(index: &Expr) -> Option<u64> {
    let index = typeudon_hir::constant::evaluate(index, &mut |_| None)?.number()?;
    Some((index + 0.0).to_bits())
}

/// The kinds stored, by the literal index each went to. A store to one literal index replaces
/// no element at another, whichever arrays the two name.
#[derive(Clone, Default, PartialEq, Eq)]
struct Put {
    /// Through an index nothing tells.
    anywhere: Kinds,
    at: BTreeMap<u64, Kinds>,
    /// A call that adds elements at the end, which replaces none that is there.
    appended: bool,
    /// Whether any store reached this array, even one whose value kinds prove nothing (an
    /// impossible kind set).
    written: bool,
}
impl Put {
    fn add(&mut self, index: Option<u64>, kinds: Kinds) {
        self.written = true;
        match index {
            Some(index) => self.at.entry(index).or_default().add(kinds),
            None => self.anywhere.add(kinds),
        }
    }
    fn writes_any(&self) -> bool {
        self.written || self.appended
    }
    fn union(&mut self, other: &Self) {
        self.anywhere.add(other.anywhere);
        self.appended |= other.appended;
        self.written |= other.written;
        for (&index, &kinds) in &other.at {
            self.at.entry(index).or_default().add(kinds);
        }
    }
    /// Whether what may have been stored at `index`, or anywhere for `None`, is within `keeps`.
    fn within(&self, index: Option<u64>, keeps: Kinds) -> bool {
        self.anywhere.within(keeps)
            && match index {
                Some(index) => self.at.get(&index).is_none_or(|kinds| kinds.within(keeps)),
                None => self.at.values().all(|kinds| kinds.within(keeps)),
            }
    }
}

/// The element stores of a piece of code, by the array each can reach and the kinds it puts
/// there. Why apart from `Rows`: that one only keeps the elements that have a length.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct ElementStores {
    /// A host call that moves, replaces or removes elements of an array it does not name here.
    pub any: bool,
    /// A call that appends to an array it does not name here.
    appended: bool,
    /// The stores through an operand that another name may also reach, by what the elements of
    /// the array written are declared to be; `None` where that does not tell.
    shared: HashMap<Option<Family>, Put>,
    /// The stores into each private array by its own name.
    own: HashMap<BindingId, Put>,
    /// The stores into each private field through `this`.
    own_fields: HashMap<FieldId, Put>,
    /// Set with the first `shared` store, to tell the private arrays it cannot reach.
    declared: Option<Arc<Declared>>,
}
impl ElementStores {
    fn store(&mut self, array: &Expr, index: &Expr, kinds: Kinds, declared: &Arc<Declared>) {
        self.put(array, declared).add(literal_index(index), kinds);
    }
    /// A call that moves, replaces or removes elements of `array`, or of one it does not name.
    fn mutate(&mut self, array: Option<&Expr>, declared: &Arc<Declared>) {
        match array {
            Some(array) => self.put(array, declared).add(None, Kinds::ANY),
            None => self.any = true,
        }
    }
    /// A call that appends to `array`, or to one it does not name.
    fn append(&mut self, array: Option<&Expr>, declared: &Arc<Declared>) {
        match array {
            Some(array) => self.put(array, declared).appended = true,
            None => self.appended = true,
        }
    }
    /// The record of the writes into the array the operand `array` names.
    fn put(&mut self, array: &Expr, declared: &Arc<Declared>) -> &mut Put {
        match array.kind {
            ExprKind::Local(id) if declared.private.contains(&id) => {
                self.own.entry(id).or_default()
            }
            // Why any receiver: see `Rows::store`.
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                ..
            } if declared.private_fields.contains(&field) => {
                self.own_fields.entry(field).or_default()
            }
            _ => {
                let element = declared.element_of(array).and_then(element_family);
                self.declared = Some(Arc::clone(declared));
                self.shared.entry(element).or_default()
            }
        }
    }
    fn union(&mut self, other: &Self) {
        self.any |= other.any;
        self.appended |= other.appended;
        for (&element, put) in &other.shared {
            self.shared.entry(element).or_default().union(put);
        }
        for (&id, put) in &other.own {
            self.own.entry(id).or_default().union(put);
        }
        for (&field, put) in &other.own_fields {
            self.own_fields.entry(field).or_default().union(put);
        }
        if self.declared.is_none() {
            self.declared.clone_from(&other.declared);
        }
    }
    /// Whether the element at `index` of the array `array` names may now be of another kind than
    /// `keeps`.
    /// A private array is reached by its own name alone, any other by every store through a
    /// name of another. `None` is an array no name tells, which each store may reach. An append
    /// matters to every element but one a store put there (`present`). Why not the narrowed
    /// type: the checker types an element that is not there without `undefined`.
    pub fn may_replace(
        &self,
        array: Option<&Reference>,
        index: Option<u64>,
        keeps: Kinds,
        present: bool,
    ) -> bool {
        let stored = |put: Option<&Put>| {
            put.is_some_and(|put| put.appended && !present || !put.within(index, keeps))
        };
        let declared = self.declared.as_deref();
        self.any
            || self.appended && !present
            || match array {
                None => {
                    self.shared.values().any(|put| stored(Some(put)))
                        || self.own.values().any(|put| stored(Some(put)))
                        || self.own_fields.values().any(|put| stored(Some(put)))
                }
                Some(Reference::Local(id))
                    if self.own.contains_key(id)
                        || declared.is_some_and(|declared| declared.private.contains(id)) =>
                {
                    stored(self.own.get(id))
                }
                Some(Reference::Behavior(field))
                    if self.own_fields.contains_key(field)
                        || declared
                            .is_some_and(|declared| declared.private_fields.contains(field)) =>
                {
                    stored(self.own_fields.get(field))
                }
                // Why by the declaration: an array of one element type is not accepted as an
                // array of another, so a store into one reaches no array of the other.
                Some(reference) => {
                    let element = declared
                        .and_then(|declared| declared.element_in(reference))
                        .and_then(element_family);
                    self.shared.iter().any(|(&written, put)| {
                        (written.is_none() || element.is_none() || written == element)
                            && stored(Some(put))
                    })
                }
            }
    }
    /// Whether this footprint stores an element or appends to the array `reference` names.
    fn writes(&self, reference: &Reference, declared: &Declared) -> bool {
        let shared_writes = |element: Option<Family>| {
            self.any
                || self.shared.iter().any(|(&written, put)| {
                    put.writes_any()
                        && (written.is_none() || element.is_none() || written == element)
                })
        };
        match reference {
            Reference::Local(id) if self.own.contains_key(id) || declared.private.contains(id) => {
                self.any || self.own.get(id).is_some_and(Put::writes_any)
            }
            Reference::Behavior(field)
                if self.own_fields.contains_key(field)
                    || declared.private_fields.contains(field) =>
            {
                self.any || self.own_fields.get(field).is_some_and(Put::writes_any)
            }
            reference => shared_writes(declared.element_in(reference).and_then(element_family)),
        }
    }
    fn writes_some(&self) -> bool {
        self.any
            || self.shared.values().any(Put::writes_any)
            || self.own.values().any(Put::writes_any)
            || self.own_fields.values().any(Put::writes_any)
            || self.appended
    }
}

/// The elements with a length that a piece of code may replace.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Rows {
    /// Any element: a host call that moves elements, or a write nothing is known about.
    pub any: bool,
    /// The kinds stored through an operand that another name may also reach.
    shared: Measured,
    /// The private arrays stored into by their own name.
    own: HashSet<BindingId>,
    /// The private fields stored into through `this`.
    own_fields: HashSet<FieldId>,
    /// Set with the first store, to decide which arrays a `shared` store can reach.
    declared: Option<Arc<Declared>>,
}
impl Rows {
    fn store(&mut self, array: &Expr, declared: &Arc<Declared>) {
        let kind = declared
            .element_of(array)
            .map_or(Measured::ANY, Measured::of);
        if kind == Measured::NONE {
            return;
        }
        match array.kind {
            ExprKind::Local(id) if declared.private.contains(&id) => {
                self.own.insert(id);
            }
            // Why any receiver: a field with a use through another object is not private.
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                ..
            } if declared.private_fields.contains(&field) => {
                self.own_fields.insert(field);
            }
            _ => {
                self.shared.0 |= kind.0;
                self.declared = Some(Arc::clone(declared));
            }
        }
    }
    fn union(&mut self, other: &Self) {
        self.any |= other.any;
        self.shared.0 |= other.shared.0;
        self.own.extend(other.own.iter().copied());
        self.own_fields.extend(other.own_fields.iter().copied());
        if self.declared.is_none() {
            self.declared.clone_from(&other.declared);
        }
    }
    pub fn is_empty(&self) -> bool {
        !self.any
            && self.shared == Measured::NONE
            && self.own.is_empty()
            && self.own_fields.is_empty()
    }
    /// Whether an element of the array `root` names may have been replaced. A private array is
    /// reached by its own name alone; any other array by a store of an element of its kind.
    fn replaced(&self, root: &Reference) -> bool {
        if self.any {
            return true;
        }
        let declared = self.declared.as_deref();
        if let Reference::Local(id) = root
            && (self.own.contains(id)
                || declared.is_some_and(|declared| declared.private.contains(id)))
        {
            return self.own.contains(id);
        }
        if let Reference::Behavior(field) = root
            && (self.own_fields.contains(field)
                || declared.is_some_and(|declared| declared.private_fields.contains(field)))
        {
            return self.own_fields.contains(field);
        }
        declared.is_some_and(|declared| self.shared.0 & declared.measured_in(root).0 != 0)
    }
}
impl Fixed {
    pub(crate) fn is_fixed_field(&self, shape: ShapeId, field: FieldId) -> bool {
        self.fields.contains(&(shape, field))
    }
    fn holds(&self, array: &Expr) -> bool {
        match &array.kind {
            ExprKind::Local(id) => self.bindings.contains(id),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => self.fields.contains(&(*shape, *field)),
            _ => false,
        }
    }
}
#[derive(Default)]
pub struct Analysis {
    fixed: Fixed,
    /// The constructor of each class, which a `new` of a ready object runs.
    constructors: HashMap<ShapeId, FunctionId>,
    effects: HashMap<FunctionId, Arc<Effects>>,
    repeated_answers: HashSet<FunctionId>,
    order: Vec<FunctionId>,
    recursive: HashSet<FunctionId>,
    /// Fields that something other than a constructor, on the object it builds, assigns, or that
    /// the network can change. Code that runs unnamed assigns no other field: a constructor
    /// writes the object it is building, not one that exists.
    assigned_elsewhere: HashSet<FieldId>,
    replacements: HashMap<FieldId, Option<Vec<ExprId>>>,
    /// The module variables that some function assigns.
    assigned_modules: HashSet<BindingId>,
}

/// The indexed receivers of a closed ordinary leaf's writes. Missing or incomplete evidence
/// is not an empty footprint and cannot preserve a fact the may-write summary would end.
pub(crate) struct OrdinaryLeafWrites<'i, 'p> {
    index: &'i flow::Index<'p>,
    receivers: HashMap<(FunctionId, FieldId), Option<Vec<&'p Expr>>>,
}

impl<'p> OrdinaryLeafWrites<'_, 'p> {
    pub(crate) fn receivers(
        &self,
        call: &Expr,
        field: FieldId,
    ) -> Option<(FunctionId, &[&'p Expr])> {
        let called = self.index.ordinary_project_call(call.id)?;
        if !std::ptr::eq(called, call) {
            return None;
        }
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &called.kind
        else {
            return None;
        };
        let receivers = self.receivers.get(&(*function, field))?.as_deref()?;
        (!receivers.is_empty()).then_some((*function, receivers))
    }
}

/// What each function writes by itself and whom it calls; the footprint of a function is its own
/// writes united with the footprints of its callees.
struct Footprints<'a, 'b> {
    own: HashMap<FunctionId, Effects>,
    index: &'a flow::Index<'b>,
    /// For a member a view dispatches through: the functions it enters.
    dispatch: HashMap<FunctionId, Vec<FunctionId>>,
    /// Every function's own writes united, with every flag set: a footprint is a union of
    /// own writes over reachable callees, so this bounds them all.
    weakest: Arc<Effects>,
}
impl Equations for Footprints<'_, '_> {
    type Key = FunctionId;
    type Value = Effects;
    /// Writes nothing: the footprint only grows.
    fn start(&self, _: FunctionId) -> Effects {
        Effects::default()
    }
    fn weakest(&self, _: FunctionId) -> Arc<Effects> {
        Arc::clone(&self.weakest)
    }
    fn compute(
        &self,
        function: FunctionId,
        get: &mut dyn FnMut(FunctionId) -> Arc<Effects>,
    ) -> Effects {
        let mut effects = self.own.get(&function).cloned().unwrap_or_default();
        for site in self.index.calls(function) {
            effects.absorb(&get(site.callee), site.kind);
        }
        for callee in self.dispatch.get(&function).into_iter().flatten() {
            effects.absorb(&get(*callee), CallKind::Call);
        }
        effects
    }
}

/// The peer can write storage published by an earlier call in either direction.
pub(crate) fn has_foreign_writes(program: &Program) -> bool {
    program
        .behaviour_call_abis
        .values()
        .any(|abi| !abi.foreign_element_writes.is_empty())
        || program
            .behaviour_export_abi
            .as_ref()
            .is_some_and(|abi| !abi.foreign_inputs.is_empty())
}

impl Analysis {
    pub(crate) fn fixed_length(&self, value: &Expr) -> bool {
        self.fixed.holds(value)
    }
    /// Whether the field holds a typed array, whose length never changes.
    pub fn fixed_field(&self, shape: ShapeId, field: FieldId) -> bool {
        self.fixed.fields.contains(&(shape, field))
    }
    /// What a write through `place` may change.
    pub fn written_by(&self, place: &Place) -> Effects {
        let mut effects = Effects::default();
        effects.store(place, &self.fixed);
        effects
    }
    /// The kinds the value of `expr` may be of.
    pub(crate) fn kinds(&self, expr: &Expr) -> Kinds {
        self.fixed.declared.kinds.value(expr)
    }
    /// The values a read narrowed to `admits` may give.
    pub(crate) fn claimed_kinds(&self, admits: &[crate::hir::Admitted]) -> Kinds {
        self.fixed.declared.kinds.claimed(admits)
    }
    pub(crate) fn actual_values<'a, 'i, 'p>(
        &'a self,
        values: &'a flow::LocalValues<'i, 'p>,
    ) -> ActualValues<'a, 'i, 'p> {
        ActualValues::new(&self.fixed.declared.kinds, values)
    }

    /// The kinds the assignment or update `expr` puts in the place it writes.
    pub(crate) fn stored_kinds(&self, expr: &Expr) -> Kinds {
        self.fixed.declared.kinds.stored(expr)
    }
    /// Adds to `effects` what entering `function` by `edge` may change.
    pub(crate) fn enter(&self, effects: &mut Effects, function: FunctionId, edge: CallKind) {
        match self.get(function) {
            Some(entered) => effects.absorb(entered, edge),
            None => effects.unrecorded(),
        }
    }
    /// Adds to `effects` what evaluating `expr` itself may change; see `Effects::leaf`.
    pub fn leaf(&self, effects: &mut Effects, expr: &Expr) {
        effects.leaf(expr, &self.fixed);
    }
    /// `action_with` over the constructors of the program.
    pub(crate) fn action<'e>(&self, expr: &'e Expr) -> Action<'e> {
        action_with(expr, &self.constructors)
    }
    /// What evaluating `expr` itself may change, apart from its operands: `Effects::leaf`, and
    /// for a call or a construction what entering the function it runs changes.
    pub(crate) fn node(&self, expr: &Expr) -> Effects {
        let mut effects = Effects::default();
        match self.action(expr) {
            Action::Enter(function, edge) => self.enter(&mut effects, function, edge),
            // A Ready object that no constructor builds only lays out its constants.
            Action::Nothing if matches!(expr.kind, ExprKind::New { .. }) => {}
            Action::Nothing
            | Action::Write(_)
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => self.leaf(&mut effects, expr),
        }
        effects
    }
    /// Collect a region's writes, including assignment target evaluation
    /// and transitive call effects.
    pub fn scoped_writes(&self, statements: &[Stmt]) -> ScopedWrites {
        let mut collector = ScopedWriteCollector::new(self);
        for statement in statements {
            collector.stmt(statement);
        }
        collector.writes
    }

    /// The writes that can occur between the evaluation of the two element reads `first` and
    /// `second`, after the operands of the first were read and before the second is read. `None`
    /// when the order, a unique source identity, the function unit or one control-flow path
    /// between them cannot be established.
    fn writes_between_reads(
        &self,
        index: &flow::Index<'_>,
        function: FunctionId,
        first: ExprId,
        second: ExprId,
    ) -> Option<ScopedWrites> {
        let mut collector = ScopedWriteCollector::new(self);
        for expr in index.actions_between(function, first, second)? {
            collector.action(expr);
        }
        Some(collector.writes)
    }

    /// Whether anything between the element reads `first` and `second` may write an element of,
    /// resize, or replace the array `array` names, or run code whose reach is unknown. When order,
    /// identity or one control-flow path cannot be established, the answer is `true`.
    pub fn array_written_between(
        &self,
        index: &flow::Index<'_>,
        function: FunctionId,
        array: &Expr,
        first: ExprId,
        second: ExprId,
    ) -> bool {
        let Some(writes) = self.writes_between_reads(index, function, first, second) else {
            return true;
        };
        if !writes.preserves(array) {
            return true;
        }
        writes.shared.writes_array(array, &self.fixed.declared)
    }

    /// Whether evaluating `expression` in both places still gives the same value, with the same
    /// operands, between the element reads `first` and `second`. The same region writes as
    /// `array_written_between`.
    pub fn expression_preserved_between(
        &self,
        index: &flow::Index<'_>,
        function: FunctionId,
        first: ExprId,
        second: ExprId,
        expression: &Expr,
    ) -> bool {
        let Some(writes) = self.writes_between_reads(index, function, first, second) else {
            return false;
        };
        !writes.shared.unnamed && writes.preserves(expression)
    }

    /// Which argument expressions still name the same value after this project call. A
    /// parameter receives the value of its argument before any subsequent operand, so an
    /// earlier argument or the receiver is not part of that value's stability window.
    pub(crate) fn preserved_call_arguments(
        &self,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Vec<bool> {
        let mut preserved = vec![false; arguments.len()];
        self.argument_suffix_writes(arguments, Some(function), |index, writes| {
            preserved[index] = writes.preserves(&arguments[index]);
        });
        preserved
    }

    /// Each argument's later-operand writes, with the callee's writes only when the proof
    /// is about its return rather than its entry. Earlier operands already ran when a
    /// particular argument value was captured.
    pub(crate) fn argument_suffix_writes(
        &self,
        arguments: &[Expr],
        through_call: Option<FunctionId>,
        mut answer: impl FnMut(usize, &ScopedWrites),
    ) {
        let mut after = ScopedWriteCollector::new(self);
        if let Some(function) = through_call {
            after.call(function, CallKind::Call);
        }
        for (index, argument) in arguments.iter().enumerate().rev() {
            answer(index, &after.writes);
            if index != 0 {
                after.expr(argument);
            }
        }
    }

    /// The footprint of a function: its own writes and those of everything it calls. A function
    /// that is not in the program has none recorded.
    pub fn get(&self, function: FunctionId) -> Option<&Effects> {
        self.effects.get(&function).map(|effects| &**effects)
    }
    /// Complete receiver sets for a walk that cannot borrow the index while it
    /// mutates the program. Every entrance must be checked, so the sets can be
    /// shared across all calls of a leaf without copying them per call site.
    pub(crate) fn closed_leaf_receivers<'p>(
        &self,
        index: &flow::Index<'p>,
    ) -> impl Iterator<Item = ((FunctionId, FieldId), Vec<&'p Expr>)> {
        let entries = crate::call_graph::ordinary_body_entries(index);
        self.ordinary_leaf_writes(index, entries.into_keys())
            .receivers
            .into_iter()
            .filter_map(|(key, receivers)| {
                // The field index omits presence writes. Require complete
                // replacement evidence before relying on its receiver list.
                self.replacement_values(key.0, key.1)?;
                Some((key, receivers.filter(|sites| !sites.is_empty())?))
            })
    }

    /// Reuse the indexed writes only for bodies with authenticated ordinary entries and no
    /// transitive or unnamed effects. The may-write footprint still controls invalidation.
    pub(crate) fn ordinary_leaf_writes<'i, 'p>(
        &self,
        index: &'i flow::Index<'p>,
        ordinary: impl Iterator<Item = FunctionId>,
    ) -> OrdinaryLeafWrites<'i, 'p> {
        let eligible: HashSet<_> = ordinary
            .filter(|&function| {
                index.calls(function).is_empty()
                    && self.get(function).is_some_and(|effect| {
                        !effect.unknown && !effect.unnamed && !effect.fields.is_empty()
                    })
            })
            .collect();
        let mut receivers: HashMap<_, Option<Vec<_>>> = HashMap::default();
        if !eligible.is_empty() {
            for (key, sites) in index.fields() {
                let (field, object) = match key {
                    flow::FieldKey::Object(_, field) => (field, true),
                    flow::FieldKey::Behavior(field) => (field, false),
                    flow::FieldKey::Module(_) => continue,
                };
                for write in &sites.writes {
                    let flow::UnitKind::Function(function) = index.unit(write.unit).kind else {
                        continue;
                    };
                    if !eligible.contains(&function) {
                        continue;
                    }
                    // Match every instance of this FieldId across shapes. A write with no
                    // qualified receiver prevents this field from proving disjointness.
                    let result = receivers
                        .entry((function, field))
                        .or_insert_with(|| Some(Vec::new()));
                    if let Some(found) = result {
                        if object
                            && write.receiver == flow::Receiver::Other
                            && write.value.is_some_and(reads_only)
                            && let Some(receiver) = write.receiver_expr
                        {
                            found.push(receiver);
                        } else {
                            *result = None;
                        }
                    }
                }
            }
        }
        OrdinaryLeafWrites { index, receivers }
    }

    /// What a run of `statement` may change, itself and through what it calls.
    pub fn statement_writes(&self, statement: &Stmt) -> Effects {
        self.scoped_writes(std::slice::from_ref(statement)).shared
    }
    /// Whether a call of `function` may assign `field`.
    pub fn may_write(&self, function: FunctionId, field: FieldId) -> bool {
        self.get(function)
            .is_none_or(|effects| self.may_assign(effects, field) || effects.own.contains(&field))
    }
    /// Whether entering `function` may read or write `field` of any object. A function with no
    /// summary is assumed to.
    pub fn may_touch(&self, function: FunctionId, field: FieldId) -> bool {
        self.may_write(function, field)
            || self.get(function).is_none_or(|effects| {
                effects.reads.unknown || effects.reads.fields.contains(&field)
            })
    }
    /// What running `statement` may do to a live Map or Set iterator, through what it calls.
    pub fn map_changes(&self, statement: &Stmt) -> MapChanges {
        let writes = self.statement_writes(statement);
        MapChanges {
            suspends: writes.suspends,
            ..writes.maps
        }
    }
    /// What evaluating `expr` may write and what its answer may rest on, through what it calls.
    pub fn evaluation(&self, expr: &Expr) -> Effects {
        let mut collector = ScopedWriteCollector::new(self);
        collector.expr(expr);
        collector.writes.shared
    }
    /// Whether the writes `writes` may change an answer that rests on `reads`. This is the one
    /// answer to "can this write change what that call gives".
    pub fn may_change(&self, writes: &Effects, reads: &Reads) -> bool {
        self.may_change_except(writes, reads, |_| false)
    }

    /// All non-field effects still apply when the caller can exclude writes
    /// to a specific field on the object that supplied an answer.
    pub(crate) fn may_change_except(
        &self,
        writes: &Effects,
        reads: &Reads,
        misses: impl Fn(FieldId) -> bool,
    ) -> bool {
        if reads.unknown {
            return writes.writes_storage();
        }
        writes.unknown
            || reads
                .fields
                .iter()
                .any(|&field| self.may_assign(writes, field) && !misses(field))
            || reads.modules.iter().any(|binding| {
                writes.modules.contains(binding)
                    || writes.unnamed && self.module_is_assigned(*binding)
            })
            || reads.elements
                && (writes.unnamed
                    || writes.arrays
                    || writes.resizes.any()
                    || writes.shrinks
                    || !writes.rows.is_empty())
            || reads.entries && (writes.unnamed || writes.host_mutates)
    }
    /// Whether consecutive calls of `function` answer alike until an intervening write.
    /// The ordinary footprint suffices if it changes none of its read storage; the
    /// relational proof additionally recognizes stores that leave the next answer equal.
    /// Neither result licenses skipping a call or removing its effects.
    pub fn answers_alike(&self, function: FunctionId) -> bool {
        self.repeated_answers.contains(&function)
            || self.get(function).is_some_and(|effects| {
                !effects.reads.unknown && !self.may_change(effects, &effects.reads)
            })
    }
    /// Whether `new` of the class built by the constructor `function` may assign `field` of an
    /// object that exists before it.
    pub fn may_write_by_new(&self, function: FunctionId, field: FieldId) -> bool {
        self.get(function)
            .is_none_or(|effects| self.may_assign(effects, field))
    }
    /// Whether code with the footprint `effects` may assign `field`.
    pub fn may_assign(&self, effects: &Effects, field: FieldId) -> bool {
        effects.fields.contains(&field)
            || (effects.unnamed && self.assigned_elsewhere.contains(&field))
    }
    /// Whether a call of `function` may assign the module-level variable `binding`. A function
    /// that runs code the summary cannot name is assumed to.
    pub fn may_write_module(&self, function: FunctionId, binding: BindingId) -> bool {
        self.get(function)
            .is_none_or(|effects| effects.unnamed || effects.modules.contains(&binding))
    }
    /// Whether any function assigns the module variable `binding`. One that none assigns, such
    /// as a `const`, holds its value whatever code runs.
    pub fn module_is_assigned(&self, binding: BindingId) -> bool {
        self.assigned_modules.contains(&binding)
    }
    /// Whether code that is not named (an event of the behaviour, a host call that may raise one)
    /// may assign `field`.
    pub fn unnamed_may_write(&self, field: FieldId) -> bool {
        self.assigned_elsewhere.contains(&field)
    }
    /// Every store must have an evaluated RHS. A delete, view writer or
    /// update cannot borrow the result of an ordinary assignment.
    pub(crate) fn replacement_values(
        &self,
        function: FunctionId,
        field: FieldId,
    ) -> Option<&[ExprId]> {
        // As in may_assign, an unnamed callback can reach every program
        // writer. Host effects on other storage do not enumerate object
        // writes. Never use a missing or budget-exhausted footprint.
        let effects = self.get(function)?;
        if effects.suspends || effects.incomplete_replacements {
            return None;
        }
        self.replacements.get(&field)?.as_deref()
    }
    /// Callees before callers.
    pub fn order(&self) -> impl Iterator<Item = FunctionId> + '_ {
        self.order.iter().copied()
    }
    pub fn recursive(&self, function: FunctionId) -> bool {
        self.recursive.contains(&function)
    }
    /// The footprints of `program` without a shared index or a budget, for an analysis that
    /// runs before the backend builds them.
    pub fn of(program: &Program) -> Self {
        Self::new(program, &flow::Index::build(program))
    }
    pub fn new(program: &Program, index: &flow::Index<'_>) -> Self {
        Self::new_with_budget(
            program,
            index,
            typeudon_hir::budget::CompilationBudget::unlimited(),
        )
    }

    pub fn new_with_budget(
        program: &Program,
        index: &flow::Index<'_>,
        budget: &typeudon_hir::budget::CompilationBudget,
    ) -> Self {
        let unreached = crate::private_arrays::Names::of(program).fresh_locals(program);
        Self::new_with_unreached(program, index, budget, &unreached)
    }

    fn register_dispatch(
        program: &Program,
        own: &mut HashMap<FunctionId, Effects>,
        elsewhere: &mut HashSet<FieldId>,
        replacements: &mut HashMap<FieldId, Option<Vec<ExprId>>>,
    ) -> HashMap<FunctionId, Vec<FunctionId>> {
        let mut dispatch: HashMap<FunctionId, Vec<FunctionId>> = HashMap::default();
        for (member, (targets, fields)) in dispatch_targets(program) {
            elsewhere.extend(fields.iter().copied());
            let effects = own.entry(member).or_default();
            for field in fields {
                replacements.insert(field, None);
                effects.wrote(Slot::Field(field), Kinds::ANY);
            }
            dispatch.insert(member, targets);
        }
        // Why apart from the dispatch targets: a property that a field serves enters no
        // function, so its read is in no body.
        for view in program.objects.views.values() {
            for (id, member) in &view.members {
                let implemented = view
                    .implementations
                    .values()
                    .filter_map(|members| members.get(id));
                for target in implemented {
                    match (member, target) {
                        (ViewMember::Field { get, .. }, ViewTarget::Field(field)) => {
                            let reads = &mut own.entry(*get).or_default().reads;
                            reads.other_fields = true;
                            reads.fields.insert(*field);
                        }
                        (ViewMember::Method { function, .. }, ViewTarget::FieldCall(_)) => {
                            own.entry(*function).or_default().reads.unknown = true;
                        }
                        // A getter or a method is a dispatch target, whose reads join below.
                        (
                            ViewMember::Field { .. },
                            ViewTarget::Method(_)
                            | ViewTarget::Getter(_)
                            | ViewTarget::Setter(_)
                            | ViewTarget::Accessors { .. }
                            | ViewTarget::FieldCall(_)
                            | ViewTarget::Absent,
                        )
                        | (
                            ViewMember::Method { .. },
                            ViewTarget::Field(_)
                            | ViewTarget::Method(_)
                            | ViewTarget::Getter(_)
                            | ViewTarget::Setter(_)
                            | ViewTarget::Accessors { .. }
                            | ViewTarget::Absent,
                        ) => {}
                    }
                }
            }
        }
        dispatch
    }

    /// Reuses private-array reachability from this same HIR generation. The footprint result
    /// does not retain the inventory.
    pub(crate) fn new_with_unreached(
        program: &Program,
        index: &flow::Index<'_>,
        budget: &typeudon_hir::budget::CompilationBudget,
        unreached: &HashSet<BindingId>,
    ) -> Self {
        struct Inventory<'a> {
            replacements: &'a mut HashMap<FieldId, Option<Vec<ExprId>>>,
            fixed: &'a Fixed,
            effects: Effects,
            unreached: &'a HashSet<BindingId>,
            /// Whether `this` is an object of a class, not the behaviour.
            object_this: bool,
            /// The fields it assigns through `this`, or an implicit receiver.
            this_fields: HashSet<FieldId>,
            /// The fields it assigns through an object other than the one whose method runs.
            /// Why they are never constructor-only: a constructor that does so changes an
            /// object that exists.
            foreign: HashSet<FieldId>,
            /// The fields of the behaviour it reads or assigns, which the network can also
            /// change.
            behavior: HashSet<FieldId>,
        }
        impl Visit for Inventory<'_> {
            fn stmt(&mut self, stmt: &Stmt) {
                if let StmtKind::ForOf { .. } = stmt.kind {
                    self.effects.reads.contents();
                }
                visit::walk_stmt(self, stmt);
            }
            fn expr(&mut self, expr: &Expr) {
                match &expr.kind {
                    ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => {
                        match target {
                            Place::Field {
                                target: FieldTarget::Object { field, .. },
                                receiver,
                            } => {
                                let stores = self
                                    .replacements
                                    .entry(*field)
                                    .or_insert_with(|| Some(Vec::new()));
                                if let Some(value) = expr.write().and_then(|write| write.stored) {
                                    if let Some(values) = stores {
                                        values.push(value.id);
                                    }
                                } else {
                                    *stores = None;
                                }
                                match receiver {
                                    Some(receiver) if !matches!(receiver.kind, ExprKind::This) => {
                                        self.foreign.insert(*field);
                                    }
                                    _ => {
                                        self.this_fields.insert(*field);
                                    }
                                }
                            }
                            Place::Field {
                                target: FieldTarget::ObjectPresence { field, .. },
                                ..
                            } => {
                                self.replacements.insert(*field, None);
                            }
                            Place::Field {
                                target: FieldTarget::Behavior(field),
                                ..
                            } => {
                                self.behavior.insert(*field);
                            }
                            _ => {}
                        }
                    }
                    ExprKind::Get {
                        target: FieldTarget::Behavior(field),
                        ..
                    } => {
                        self.behavior.insert(*field);
                    }
                    _ => {}
                }
                match &expr.kind {
                    ExprKind::This if self.object_this => {}
                    // Why nothing for a ready object: one with a constructor joins its footprint
                    // through the index, and one without only lays out constants.
                    ExprKind::New {
                        target: NewTarget::Ready(_),
                        ..
                    } => {}
                    ExprKind::Get {
                        target: FieldTarget::ArrayLength,
                        receiver: Some(array),
                    } if fresh_from_number(array) => {
                        visit::walk_expr(self, array);
                        return;
                    }
                    // Why no footprint for a host call on an array no other name or call reaches:
                    // the array is gone when the function returns, so no caller can see the
                    // length it changed. The arguments still count: the walk visits them below.
                    ExprKind::Call {
                        target: CallTarget::Host(call),
                        receiver: Some(receiver),
                        ..
                    } if matches!(receiver.kind, ExprKind::Local(id) if self.unreached.contains(&id))
                        && keeps_receiver_private(call)
                        && !host_effect(call).runs_project_code =>
                    {
                        self.effects.reads.leaf(expr);
                    }
                    // The footprint of a project callee joins through the index.
                    _ => self.effects.leaf(expr, self.fixed),
                }
                visit::walk_expr(self, expr);
            }
        }
        let fixed = fixed_length_bindings(program, Some(index));
        let foreign_writes = has_foreign_writes(program);
        let shared_fields: HashSet<_> = program.shared_record_fields().collect();
        let foreign_resizes =
            program.arrays_may_shrink && crate::array_mutation::foreign_resizes(program);
        let mut own = HashMap::default();
        let mut replacements = HashMap::default();
        let mut elsewhere: HashSet<FieldId> = HashSet::default();
        for (id, function) in &program.functions {
            let mut inventory = Inventory {
                replacements: &mut replacements,
                fixed: &fixed,
                effects: Effects {
                    needs_instance: function.kind == CallableKind::InstanceMethod
                        || (function.kind == CallableKind::Constructor
                            && function.object_shape.is_none()),
                    ..Effects::default()
                },
                unreached,
                object_this: matches!(
                    function.kind,
                    CallableKind::ObjectMethod | CallableKind::Constructor
                ),
                this_fields: HashSet::default(),
                foreign: HashSet::default(),
                behavior: HashSet::default(),
            };
            if let Some(fields) = &function.object_fields {
                for field in fields {
                    if let Some(shape) = function.object_shape {
                        inventory.effects.objects.insert((shape, field.identity));
                    } else {
                        inventory.effects.unknown = true;
                    }
                    if let Some(value) = &field.initializer {
                        inventory.expr(value);
                    }
                }
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    inventory.expr(value);
                }
            }
            for statement in &function.body.statements {
                inventory.stmt(statement);
            }
            // The transport itself only stores a handle. Its peer may
            // replace elements, including through an alias held earlier.
            if foreign_writes && program.behaviour_call_abis.contains_key(id) {
                inventory.effects.arrays = true;
                inventory
                    .effects
                    .objects
                    .extend(shared_fields.iter().copied());
                if foreign_resizes {
                    inventory.effects.shrinks = true;
                    inventory.effects.resizes.shared = true;
                    inventory.effects.rows.any = true;
                }
                // An unrelated private allocation cannot be reached through
                // any of these handles, even on a later zero-argument call.
                let stores = &mut inventory.effects.elements;
                stores.declared = Some(Arc::clone(&fixed.declared));
                stores.shared.entry(None).or_default().add(None, Kinds::ANY);
            }
            elsewhere.extend(inventory.behavior.iter().copied());
            elsewhere.extend(inventory.foreign.iter().copied());
            let mut effects = inventory.effects;
            if function.kind == CallableKind::Constructor {
                let own_fields: HashSet<FieldId> = inventory
                    .this_fields
                    .difference(&inventory.foreign)
                    .copied()
                    .collect();
                effects.fields.retain(|field| !own_fields.contains(field));
                // Why before the callees join: only the stores of the constructor body itself
                // are known to reach the object it builds.
                effects.own_objects = effects
                    .objects
                    .extract_if(|(_, field)| own_fields.contains(field))
                    .collect();
                effects.own_lowered = effects
                    .lowered
                    .extract_if(|(_, field)| own_fields.contains(field))
                    .collect();
                effects.own = own_fields;
            } else {
                elsewhere.extend(effects.fields.iter().copied());
            }
            own.insert(*id, effects);
        }
        let dispatch =
            Self::register_dispatch(program, &mut own, &mut elsewhere, &mut replacements);
        let order: Vec<_> = index.callee_first().collect();
        let listed: HashSet<FunctionId> = order.iter().copied().collect();
        let mut keys = order.clone();
        keys.extend(dispatch.keys().filter(|member| !listed.contains(member)));
        let mut weakest = Effects {
            arrays: true,
            elements: ElementStores {
                any: true,
                ..ElementStores::default()
            },
            resizes: Resizes::anything(),
            shrinks: true,
            unknown: true,
            ..Effects::default()
        };
        for effects in own.values() {
            weakest.union(effects);
        }
        weakest.unnamed = true;
        weakest.emits = true;
        weakest.needs_instance = true;
        weakest.maps.callee_removes = weakest.maps.removes;
        weakest.suspends = true;
        weakest.reads.unknown = true;
        let assigned_modules = weakest.modules.clone();
        let dispatched: HashSet<_> = dispatch.keys().copied().collect();
        let footprints = Footprints {
            own,
            index,
            dispatch,
            weakest: Arc::new(weakest),
        };
        // Footprints are finite and only grow, so the solve ends; past the budget's work
        // limit a function keeps the weakest footprint instead.
        let solution = flow::solve_within(&footprints, &keys, budget);
        let effects = keys
            .iter()
            .map(|id| {
                let footprint = solution.get_shared(*id).cloned();
                (*id, footprint.expect("every function was solved"))
            })
            .collect();
        let recursive = order
            .iter()
            .copied()
            .filter(|id| index.recursive(*id))
            .collect();
        let mut analysis = Self {
            fixed,
            constructors: program.objects.constructors.clone(),
            effects,
            repeated_answers: HashSet::default(),
            order,
            recursive,
            assigned_elsewhere: elsewhere,
            replacements,
            assigned_modules,
        };
        let mut meter = budget.meter(typeudon_hir::budget::Resource::Work);
        for id in analysis.order.iter().copied() {
            let Some(effect) = analysis.effects.get(&id) else {
                continue;
            };
            // The inexpensive may-write proof is unchanged. Use the relational
            // authority only for a closed call whose answer it could not prove.
            if !dispatched.contains(&id)
                && !analysis.recursive(id)
                && !effect.unknown
                && !effect.unnamed
                && !effect.suspends
                && (effect.reads.unknown || analysis.may_change(effect, &effect.reads))
                && program.functions.get(&id).is_some_and(|function| {
                    repeated_answers::proves(function, &analysis.fixed, &mut meter)
                })
            {
                analysis.repeated_answers.insert(id);
            }
        }
        analysis
    }
}

/// The bindings declared as typed arrays. A typed array keeps the length it was constructed with,
/// so a store to one of its elements leaves every length relation alone.
pub(crate) fn fixed_length_bindings(program: &Program, index: Option<&flow::Index<'_>>) -> Fixed {
    #[derive(Default)]
    struct Declarations {
        typed: HashSet<BindingId>,
        elements: HashMap<BindingId, ArrayElementKind>,
    }
    impl Declarations {
        fn add(&mut self, id: BindingId, payload: Option<PayloadKind>) {
            match payload {
                Some(PayloadKind::TypedArray(_)) => {
                    self.typed.insert(id);
                }
                Some(PayloadKind::Array(element)) => {
                    self.elements.insert(id, element);
                }
                _ => {}
            }
        }
    }
    impl Visit for Declarations {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } = &stmt.kind
            {
                for declaration in declarations {
                    self.add(declaration.binding.id, declaration.binding.declared.payload);
                }
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut declared = Declarations::default();
    visit::program(&mut declared, program);
    for function in program.functions.values() {
        for parameter in &function.parameters {
            declared.add(parameter.binding, parameter.ty.payload);
        }
    }
    let typed_array = |ty: ValueType| matches!(ty.payload, Some(PayloadKind::TypedArray(_)));
    let array_element = |ty: ValueType| match ty.payload {
        Some(PayloadKind::Array(element)) => Some(element),
        _ => None,
    };
    let field_types = || {
        program.objects.shapes.iter().flat_map(|(shape, fields)| {
            fields.iter().filter_map(move |field| match field {
                ReadyField::Scalar(field) => Some((*shape, field.identity, field.ty)),
                ReadyField::ConstructedValue { identity, ty, .. } => Some((*shape, *identity, *ty)),
                _ => None,
            })
        })
    };
    let fields = field_types()
        .filter(|(.., ty)| typed_array(*ty))
        .map(|(shape, field, _)| (shape, field))
        .collect();
    let field_elements = field_types()
        .filter_map(|(shape, field, ty)| Some(((shape, field), array_element(ty)?)))
        .collect();
    let names = crate::private_arrays::Names::of(program);
    Fixed {
        bindings: declared.typed,
        fields,
        declared: Arc::new(Declared {
            elements: declared.elements,
            field_elements,
            private: {
                let mut private = names.fresh_locals(program);
                private.extend(names.parameters(program));
                private
            },
            private_fields: crate::array_layout::unaliased_fields(program),
            private_object_fields: names.fields().collect(),
            kinds: kinds::DeclaredKinds::of(program, index),
        }),
    }
}

/// `actions::view_dispatch` of every view, by helper.
pub(crate) fn dispatch_targets(program: &Program) -> HashMap<FunctionId, Dispatch> {
    let mut targets: HashMap<FunctionId, Dispatch> = HashMap::default();
    for view in program.objects.views.values() {
        for (entry, (functions, fields)) in view_dispatch(view) {
            let slot = targets.entry(entry).or_default();
            slot.0.extend(functions);
            slot.1.extend(fields);
        }
    }
    targets
}
