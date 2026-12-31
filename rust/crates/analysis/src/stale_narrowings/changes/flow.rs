//! A walk of each function in the order it runs, that tells which places may have changed since
//! they were last narrowed.
//!
//! Why over the statements and not a graph: a loop, `catch` or `finally` is entered from more
//! than one point, and taking everything the whole construct may change at its entry covers all
//! of them in one pass. A path that is wrongly left out halts the program, and one wrongly
//! taken in only refuses it.
use super::destroyed::{Nullish, Unity, getter, nullish};
use super::method_presence::{Methods, may_be_truthy};
use super::{Calls, Collect, Stops, Written};
use crate::completion_flow::{AbruptStates, SwitchWalk, switch_exit};
use crate::effects::{
    Action, Analysis, Kinds, Reads as Storage, Reference, Slot, action, literal_index,
};
use crate::hir::{
    TestedPlace,
    visit::{Visit, walk_expr, walk_stmt},
    visit_mut::{self, VisitMut},
    *,
};
use crate::host_effects::is_valid_member;
use crate::object_writes::ObjectWrites;
use crate::stale_narrowings::{Facts, always_text, is_element};
use std::rc::Rc;
use typeudon_hir::actions::runs_no_code;
use typeudon_hir::completion_flow::{NORMAL, sequence};
use typeudon_hir::constant::literal_equality;
use typeudon_hir::{HashMap, HashSet, ScalarKind};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Root {
    Local(BindingId),
    Module(BindingId),
    This,
}

/// A variable, or a chain of fields from one or from `this`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Path {
    pub(super) root: Root,
    pub(super) fields: Vec<FieldId>,
}

impl Path {
    /// Whether this is `base` or a field reached through it.
    fn starts_with(&self, base: &Self) -> bool {
        self.root == base.root && self.fields.starts_with(&base.fields)
    }
}

pub(super) fn path(expr: &Expr) -> Option<Path> {
    let root = |root| {
        Some(Path {
            root,
            fields: Vec::new(),
        })
    };
    match &expr.kind {
        // Projecting the immutable payload still reads the same writable
        // lexical slot. A later replacement invalidates both views together.
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ReasonPacketValue(_)),
            receiver: Some(packet),
            ..
        } => path(packet),
        ExprKind::Local(binding) => root(Root::Local(*binding)),
        ExprKind::Module(binding) => root(Root::Module(*binding)),
        ExprKind::This => root(Root::This),
        ExprKind::Get {
            target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
            receiver,
        } => {
            let mut path = match receiver {
                Some(receiver) => path(receiver)?,
                None => root(Root::This)?,
            };
            path.fields.push(*field);
            Some(path)
        }
        _ => None,
    }
}

pub(super) fn place_path(place: &Place) -> Option<Path> {
    let root = |root| {
        Some(Path {
            root,
            fields: Vec::new(),
        })
    };
    match place {
        Place::Local(binding) => root(Root::Local(*binding)),
        Place::Module(binding) => root(Root::Module(*binding)),
        Place::Field {
            target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
            receiver,
        } => {
            let mut path = match receiver {
                Some(receiver) => path(receiver)?,
                None => root(Root::This)?,
            };
            path.fields.push(*field);
            Some(path)
        }
        _ => None,
    }
}

/// An element of an array that a place holds, by the indices to it. Why not by the reference
/// of the checker alone: it names `xs[0]` and `xs[1]` alike.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Element {
    array: Path,
    indices: Vec<Subscript>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Subscript {
    Number(u64),
    Local(BindingId),
    Module(BindingId),
}

fn element(expr: &Expr) -> Option<Element> {
    let ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) = &expr.kind else {
        return None;
    };
    element_at(array, index)
}

fn element_at(array: &Expr, index: &Expr) -> Option<Element> {
    let index = match &index.kind {
        ExprKind::Literal(Literal::Number(index)) => Subscript::Number(index.to_bits()),
        ExprKind::Local(binding) => Subscript::Local(*binding),
        ExprKind::Module(binding) => Subscript::Module(*binding),
        _ => return None,
    };
    let mut found = element(array).or_else(|| {
        Some(Element {
            array: path(array)?,
            indices: Vec::new(),
        })
    })?;
    found.indices.push(index);
    Some(found)
}

/// Only an index read with the same element key can consult a store's narrowing.
/// Keeping a separate history of all subsequent effects for every write-only
/// element would make a straight-line initialization quadratic in space.
#[derive(Default)]
struct ElementReads(HashSet<Element>);

impl Visit for ElementReads {
    fn expr(&mut self, expr: &Expr) {
        self.0.extend(element(expr));
        walk_expr(self, expr);
    }
}

impl Element {
    /// Whether an assignment of `written` may make another element of this name.
    fn renamed_by(&self, written: &Path) -> bool {
        match written.fields.last() {
            Some(field) => self.array.fields.contains(field),
            None => {
                self.array.root == written.root
                    || self.indices.iter().any(|&index| match written.root {
                        Root::Local(binding) => index == Subscript::Local(binding),
                        Root::Module(binding) => index == Subscript::Module(binding),
                        Root::This => false,
                    })
            }
        }
    }
}

fn typeof_argument(expr: &Expr) -> Option<&Expr> {
    match &expr.kind {
        ExprKind::Unary {
            operator: UnaryOperator::Typeof,
            argument,
        } => Some(argument),
        _ => None,
    }
}

fn literal_of(expr: &Expr) -> Option<&Literal> {
    match &expr.kind {
        ExprKind::Literal(literal) => Some(literal),
        _ => None,
    }
}

/// What `Utilities.IsValid(x)` tests.
fn validity_argument(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::Call {
        target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
        receiver: None,
        arguments,
    } = &expr.kind
        && is_valid_member(member)
        && let [argument] = arguments.as_slice()
    {
        return Some(argument);
    }
    None
}

/// The kinds the narrowing `expr` says its value is of.
fn narrowed_kinds(expr: &Expr) -> Kinds {
    match &expr.kind {
        ExprKind::MixedNarrow { to, .. } => kept_by(*to),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::OpaqueNarrow(kind)),
            ..
        } => Kinds::scalar(*kind),
        _ => Kinds::NONE,
    }
}

/// The kinds a write may put at a place narrowed to `ty`.
fn kept_by(ty: ValueType) -> Kinds {
    let kinds = Kinds::of_type(ty);
    // Why not a type that says nothing of the kind: no write can be shown to keep it.
    if kinds == Kinds::ANY {
        Kinds::NONE
    } else {
        kinds
    }
}

/// The read a narrowing is taken of, or `expr` itself.
fn unnarrowed(expr: &Expr) -> &Expr {
    expr.narrowed_value().unwrap_or(expr)
}

fn compares(operator: BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::Equality
            | BinaryOperator::Inequality
            | BinaryOperator::StrictEquality
            | BinaryOperator::StrictInequality
    )
}

/// What the checker says of the reads of a program.
#[derive(Clone, Copy)]
pub(super) struct Reading<'a> {
    pub(super) raises: Option<&'a crate::exception_flow::Analysis>,
    pub(super) object_writes: &'a ObjectWrites,
    pub(super) tested: &'a HashMap<ExprId, ValueType>,
    pub(super) references: &'a HashMap<ExprId, u64>,
    pub(super) call_stores: &'a HashSet<ExprId>,
    pub(super) captured: &'a HashSet<ExprId>,
    pub(super) creations: &'a HashMap<ExprId, u32>,
    pub(super) captures: &'a HashMap<BindingId, CaptureEntry>,
    pub(super) invocations: &'a HashSet<BindingId>,
    pub(super) source_parameters: &'a HashSet<BindingId>,
    pub(super) written_calls: &'a HashSet<ExprId>,
    pub(super) literal_reads: &'a HashSet<ExprId>,
    pub(super) evaluated: &'a HashSet<ExprId>,
    pub(super) fresh_record_members: &'a HashSet<ExprId>,
    /// See `LiteralReads::claimed`.
    pub(super) claimed: &'a HashMap<ExprId, ClaimedType>,
    /// See `LiteralReads::narrowed_presence`.
    pub(super) narrowed_presence: &'a HashMap<ExprId, ValueType>,
    /// See `LiteralReads::predicate_values`.
    pub(super) predicate_values: &'a HashSet<ExprId>,
    pub(super) tests: &'a HashMap<ExprId, TestedPlace>,
    pub(super) narrowed_tests: &'a HashSet<ExprId>,
    pub(super) whole_kind_tests: &'a HashMap<ExprId, Vec<ScalarKind>>,
    pub(super) unnarrowed: &'a HashSet<ExprId>,
    pub(super) stops: &'a Stops,
    pub(super) resumed: &'a HashSet<FunctionId>,
}

/// The references that the variables of `function` are read by.
fn variable_reads(
    function: &Function,
    references: &HashMap<ExprId, u64>,
) -> HashMap<Path, HashSet<u64>> {
    struct Found<'a>(&'a HashMap<ExprId, u64>, HashMap<Path, HashSet<u64>>);
    impl Visit for Found<'_> {
        fn expr(&mut self, expr: &Expr) {
            if let Some(&reference) = self.0.get(&expr.id)
                && let Some(path) = path(expr).filter(|path| path.fields.is_empty())
            {
                self.1.entry(path).or_default().insert(reference);
            }
            walk_expr(self, expr);
        }
    }
    let mut found = Found(references, HashMap::default());
    visit::function(&mut found, function);
    found.1
}

/// The places the reads of `captured` in `function` are of.
fn captured_paths(function: &mut Function, captured: &HashSet<ExprId>) -> HashSet<Path> {
    struct Found<'a>(&'a HashSet<ExprId>, HashSet<Path>);
    impl VisitMut for Found<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            if self.0.contains(&expr.id) {
                self.1.extend(path(expr));
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    let mut found = Found(captured, HashSet::default());
    for value in function.parameter_defaults_mut() {
        found.expr(value);
    }
    for statement in &mut function.body.statements {
        found.stmt(statement);
    }
    found.1
}

/// The field `place` is, of whatever object.
fn field_of(place: &Place) -> Option<FieldId> {
    match place {
        Place::Field {
            target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
            ..
        } => Some(*field),
        _ => None,
    }
}

/// The variables and fields a stretch of code assigns.
#[derive(Default)]
struct Stores(Vec<Path>, Vec<FieldId>);

impl Stores {
    /// Takes the stored places out of those a test or a fill made fresh.
    fn forget(&self, state: &mut Reach) {
        if let Some(state) = state {
            state.rechecked.retain(|path| !self.0.contains(path));
            for written in &self.0 {
                state.forget(written);
            }
            for &field in &self.1 {
                state.forget_field(field);
            }
        }
    }
}

/// Whether `expr` calls a function of the project where the source writes no call, and so may
/// read a member. Why not by the callee or its arguments: a member behind an interface, an
/// abstract class or an override, and a getter moved out of its class, are read through a free
/// function that takes the object.
fn unwritten_call(expr: &Expr, written_calls: &HashSet<ExprId>) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Call { target: CallTarget::Project { .. }, .. }
            if !written_calls.contains(&expr.id)
    )
}

/// Finds a call that may read a member (`unwritten_call`), or a variable given the answer of
/// one.
struct Answered<'a> {
    tainted: &'a HashSet<Path>,
    written_calls: &'a HashSet<ExprId>,
    /// Whether such a call may answer otherwise than it did.
    changed: &'a dyn Fn(&Expr) -> bool,
    found: bool,
}

impl Visit for Answered<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.found |= unwritten_call(expr, self.written_calls) && (self.changed)(expr);
        if let ExprKind::Local(_) | ExprKind::Module(_) = &expr.kind {
            self.found |= path(expr).is_some_and(|path| self.tainted.contains(&path));
        }
        walk_expr(self, expr);
    }
}

/// Finds a read of a place that is stale.
struct HoldsStale<'a, 'w> {
    walk: &'a Walk<'w>,
    state: &'a State,
    found: bool,
}

impl Visit for HoldsStale<'_, '_> {
    fn expr(&mut self, expr: &Expr) {
        // A read that relies on a narrowing and was found outdated.
        self.found |= self.walk.judged_stale(expr);
        if let Some(value) = expr.narrowed_value() {
            self.found |= if let ExprKind::Index(_) = value.kind {
                self.walk.replaced.contains(&value.id)
            } else {
                self.walk.judged_stale(value) || self.walk.may_be_stale(self.state, value)
            };
        }
        self.found |= path(expr).is_some_and(|path| self.state.tainted.contains(&path));
        walk_expr(self, expr);
    }
}

/// What each variable or field is given, by an assignment or a declaration.
#[derive(Default)]
struct Givens(Vec<(Path, Expr)>);

impl Visit for Givens {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Assign { target, value, .. } = &expr.kind
            && let Some(path) = place_path(target)
        {
            self.0.push((path, (**value).clone()));
        }
        walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations) = &stmt.kind {
            self.0.extend(declarations.iter().map(|declaration| {
                let path = Path {
                    root: Root::Local(declaration.binding.id),
                    fields: Vec::new(),
                };
                (path, declaration.initializer.clone())
            }));
        }
        walk_stmt(self, stmt);
    }
}

impl VisitMut for Stores {
    fn expr(&mut self, expr: &mut Expr) {
        if let Some(target) = expr.written_place() {
            match place_path(target) {
                Some(path) => self.0.push(path),
                None => self.1.extend(field_of(target)),
            }
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// A value that a test found to be neither `null` nor `undefined`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Present {
    Path(Path),
    /// A getter, by the object it is read from, where that is a path.
    Getter(Path, Vec<FunctionId>),
    /// An optional method of the object at a path, by the helper that tests for it.
    Method(Path, FunctionId),
}

/// What a test that finds `read` there is kept under.
pub(super) fn presence(read: &Expr) -> Option<Present> {
    if let Some(path) = path(read) {
        return Some(Present::Path(path));
    }
    let (object, functions) = getter(read)?;
    let object = object.unwrap_or(Path {
        root: Root::This,
        fields: Vec::new(),
    });
    Some(Present::Getter(object, functions))
}

pub(super) const NULLISH: [Nullish; 2] = [Nullish::Null, Nullish::Undefined];

/// The selected getter evaluation, or an actual successful source store
/// into the same physical field that a subsequent transparent getter reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AnswerOwner {
    Getter(BindingId, FunctionId),
    StoredField {
        root: BindingId,
        field: FieldId,
        writer: FunctionId,
    },
    StoredView {
        root: BindingId,
        getter: FunctionId,
        writer: FunctionId,
    },
}

impl AnswerOwner {
    fn receiver(self) -> (BindingId, FunctionId) {
        match self {
            Self::Getter(root, function)
            | Self::StoredField {
                root,
                writer: function,
                ..
            }
            | Self::StoredView {
                root,
                writer: function,
                ..
            } => (root, function),
        }
    }
}

/// An observed answer and, when known, the actual receiver of all its
/// field dependencies. Keep this identity through a join only by agreement.
#[derive(Clone, PartialEq)]
struct Answer {
    reads: Storage,
    receiver: Option<AnswerOwner>,
    /// A complete primitive or exact nullish domain, not an arbitrary literal claim.
    /// A single retained physical field can preserve its whole kind across another store.
    complete_kind: Option<(Option<FieldId>, Kinds)>,
    /// A replacement changed the answer, but retained its complete kind.
    kind_only: bool,
    /// The test saw every non-absent arm, but its checked type already
    /// excluded an absence. It cannot yet justify a narrowed read.
    pending: Option<Present>,
}

/// What holds where control is.
#[derive(Clone, Default)]
pub(super) struct State {
    /// What has run that may have changed something, since the function was entered.
    changed: Calls,
    /// The places narrowed again since the last of those changes that reaches them, with the
    /// reference of the checker a test narrowed; an assignment narrows them all.
    narrowed: HashMap<Path, Option<u64>>,
    /// The elements narrowed, each with the reference of the checker the test or store was of,
    /// what has run since, and whether a store put it there. An element with no entry is judged
    /// by `changed`.
    elements: HashMap<Element, (u64, Calls, bool)>,
    /// The elements narrowed to the type of a value that may have changed.
    tainted_elements: HashSet<Element>,
    /// The places narrowed to the type of another that may have changed.
    tainted: HashSet<Path>,
    /// The same of a field whose object no path names, so that no test can clear it.
    tainted_fields: HashSet<FieldId>,
    /// The places given a value that may not be of the type the checker has for them since,
    /// as a copy of an outdated read. Why apart from `tainted`: the value is read as the union
    /// it is declared as, and only what a comparison would take from it is wrong.
    outdated: HashSet<Path>,
    /// The variables given an object read from a place that may have changed: a field of one is
    /// not the field the checker narrowed. The variable an optional chain is lowered through is
    /// one, which the checker narrows as the chain it stands for.
    moved: HashSet<Root>,
    /// The variables and fields given an object read from a place stored by some name since it
    /// was tested, and the variables given any where the checker does not follow it. Why apart
    /// from `moved`: an element or the tag of a union read through one is not what was tested,
    /// while a field of one that no test narrowed stays readable, as an optional chain reads it.
    recopied: HashSet<Path>,
    /// Tests by checked reference since the last write of their dependencies.
    renewed: HashMap<u64, Rc<Answer>>,
    /// The values tested against `null` or `undefined` since the last thing that may have
    /// changed them. These also complete tests missing an absence.
    pub(super) present: HashSet<(Present, Nullish)>,
    /// Whether the function may have been suspended since it was entered.
    pub(super) waited: bool,
    /// The places tested or filled again since the last suspension.
    pub(super) rechecked: HashSet<Path>,
    /// The getters tested since the last suspension, each with the object it was read from.
    pub(super) tested_getters: HashSet<super::destroyed::Getter>,
    /// The places that need a test although the function has not been suspended: a variable the
    /// function captured or stored into where the checker does not follow it, and what was
    /// copied from one. None of them is in `rechecked`.
    pub(super) unverified: HashSet<Path>,
    /// Whether the function itself gave an element a value that may be absent, which no other
    /// record of an element tells.
    cleared_elements: bool,
    /// The same of a field.
    cleared_fields: bool,
    /// What a `boolean` local says when tested: `(test, outcome, found)` is that `test` with that
    /// outcome finds `found` there, as the value it was last given did. Kept only of locals that
    /// their function alone assigns, until either is written or the function is suspended.
    pub(super) kept_tests: HashSet<(BindingId, bool, BindingId)>,
}

impl State {
    /// Whether an element may hold another value than it did when the function was entered.
    pub(super) fn elements_written(&self) -> bool {
        self.cleared_elements
            || self.changed.moved_elements()
            || self.changed.hidden.arrays
            || self.changed.hidden.resizes.any()
            || self.changed.hidden.unnamed
    }

    /// Whether `path` is, or is read through, a place in `recopied`.
    fn reaches_recopied(&self, path: &Path) -> bool {
        self.recopied.iter().any(|base| path.starts_with(base))
    }

    /// Whether anything has run or been cleared that may have changed a value no path names.
    pub(super) fn anything_changed(&self) -> bool {
        self.waited || self.changed.any() || self.cleared_elements || self.cleared_fields
    }

    /// Forgets what was found of any place reached through `field`.
    fn forget_field(&mut self, field: FieldId) {
        self.present.retain(|(present, _)| match present {
            Present::Path(path) | Present::Getter(path, _) | Present::Method(path, _) => {
                !path.fields.contains(&field)
            }
        });
        self.rechecked.retain(|path| !path.fields.contains(&field));
        self.tested_getters.retain(|(object, _)| {
            object
                .as_ref()
                .is_none_or(|object| !object.fields.contains(&field))
        });
    }

    /// Forgets the tests that say something of `binding`, or that it holds, as it is written.
    pub(super) fn forget_tests(&mut self, binding: BindingId) {
        self.kept_tests
            .retain(|&(test, _, found)| test != binding && found != binding);
    }

    /// Forgets what an assignment of `written` may have changed of the places found before. What
    /// a getter reads is taken from the writes of the code that stores (`forget_answers`); here
    /// only another object in the place it is read from matters.
    fn forget(&mut self, written: &Path) {
        self.elements
            .retain(|element, _| !element.renamed_by(written));
        if let (Root::Local(binding), true) = (written.root, written.fields.is_empty()) {
            self.forget_tests(binding);
        }
        // Why by the field written: every name of its object reaches it through that field.
        let Some(&field) = written.fields.last() else {
            self.present.retain(|(present, _)| match present {
                Present::Path(path) | Present::Getter(path, _) | Present::Method(path, _) => {
                    path.root != written.root
                }
            });
            self.tested_getters.retain(|(object, _)| {
                object
                    .as_ref()
                    .is_none_or(|object| object.root != written.root)
            });
            return;
        };
        self.present.retain(|(present, _)| match present {
            Present::Path(path) | Present::Getter(path, _) | Present::Method(path, _) => {
                !path.fields.contains(&field)
            }
        });
        self.tested_getters.retain(|(object, _)| {
            object
                .as_ref()
                .is_none_or(|object| !object.fields.contains(&field))
        });
    }
}

/// A reference that no store is written as.
const UNREAD: u64 = 0;

/// What a test narrows.
#[derive(Clone)]
enum Narrowing {
    /// A place and the reference of the checker that was narrowed, or `None` for all of them.
    Place(Path, Option<u64>),
    /// An element and the reference of the checker that was narrowed.
    Element(Element, u64),
    /// A complete kind observation of a stable getter on this control edge.
    Answer(u64, Rc<Answer>),
}

/// The state at a point, or `None` where control does not reach.
type Reach = Option<State>;

pub(super) struct Walk<'a> {
    writes: &'a Analysis,
    pub(super) facts: &'a Facts,
    built_late: &'a HashSet<FieldId>,
    object_writes: &'a ObjectWrites,
    /// The fields some function stores a value into that may be no object.
    nulled: HashSet<FieldId>,
    pub(super) reading: Reading<'a>,
    element_reads: ElementReads,
    pub(super) state: Reach,
    pub(super) unity: Unity<'a>,
    /// The values `refine` found neither `null` nor `undefined`. Why from the program as it
    /// came: `refine` reads declared types and its own tests, never the checker's narrowing.
    pub(super) present: HashSet<ExprId>,
    /// The jumps so far that leave the innermost loop or `switch`, and that go on with the
    /// innermost loop.
    exits: AbruptStates<State>,
    pub(super) stale: HashSet<ExprId>,
    /// Reads consumed as the whole value by a test of absence.
    pub(super) whole_tests: HashSet<ExprId>,
    pub(super) methods: Methods,
    /// The narrowed element reads whose array may be another one than the checker narrowed, whatever
    /// the program writes: a getter chooses it, by anything it reads.
    pub(super) replaced: HashSet<ExprId>,
    /// The module variables whose initialiser gave them a stale value: the checker narrows them
    /// in the functions by it too.
    given_modules: HashSet<Path>,
    /// Everything that became tainted, whether or not it still is: a throw may come from
    /// between any two statements.
    marked: Marked,
    /// What the turns of each loop were found to taint, by its body. Why kept: a loop around it
    /// walks it again, and finding it once more at every depth takes exponential time.
    loop_taint: HashMap<usize, Marked>,
    /// In a function that is called on again, the references its variables are read by.
    resumed_reads: HashMap<Path, HashSet<u64>>,
    /// The function being walked.
    walked: Option<FunctionId>,
    /// The places of `Reading::creations` that were reached, with whether what was handed
    /// over may have changed since a narrowing of it at any of the visits.
    created: HashMap<u32, bool>,
}

/// Places and fields that became tainted.
#[derive(Clone, Default)]
struct Marked {
    places: HashSet<Path>,
    /// Those of `State::recopied`.
    recopied: HashSet<Path>,
    /// Those of `State::outdated`.
    outdated: HashSet<Path>,
    fields: HashSet<FieldId>,
    elements: HashSet<Element>,
}

impl Marked {
    fn extend(&mut self, other: &Self) {
        self.places.extend(other.places.iter().cloned());
        self.recopied.extend(other.recopied.iter().cloned());
        self.outdated.extend(other.outdated.iter().cloned());
        self.fields.extend(other.fields.iter().copied());
        self.elements.extend(other.elements.iter().cloned());
    }

    /// Those of fields, which hold what they were given after the function returns.
    fn outliving(&self) -> Self {
        let of_fields = |places: &HashSet<Path>| {
            let places = places.iter().filter(|path| !path.fields.is_empty());
            places.cloned().collect()
        };
        Self {
            places: of_fields(&self.places),
            recopied: of_fields(&self.recopied),
            outdated: of_fields(&self.outdated),
            fields: self.fields.clone(),
            elements: HashSet::default(),
        }
    }

    /// Adds `other` and answers whether it held more.
    fn takes(&mut self, other: &Self) -> bool {
        let more = !other.places.is_subset(&self.places)
            || !other.recopied.is_subset(&self.recopied)
            || !other.outdated.is_subset(&self.outdated)
            || !other.fields.is_subset(&self.fields);
        self.extend(other);
        more
    }

    fn taint(&self, state: &mut Reach) {
        if let Some(state) = state {
            state.tainted.extend(self.places.iter().cloned());
            state.recopied.extend(self.recopied.iter().cloned());
            state.tainted_fields.extend(self.fields.iter().copied());
            state.tainted_elements.extend(self.elements.iter().cloned());
        }
    }
}

struct Cases<'w, 'a, 'c> {
    walk: &'w mut Walk<'a>,
    discriminant: &'c Expr,
    cases: &'c mut [SwitchCase],
    /// Each case of a union of literals, `default` too, narrows it again. Why not beside a case
    /// that `taint` distrusts: the checker narrows by that case's type as well.
    trusted: bool,
    /// What the tests changed up to each case and in all. The cases are compared with the value
    /// read before any test ran, so these changes come after what a comparison says of the place.
    since: Vec<Option<Calls>>,
    tests: Calls,
}

impl SwitchWalk for Cases<'_, '_, '_> {
    type State = State;

    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }

    fn test(&mut self, case: usize, state: Reach) -> Reach {
        let test = self.cases[case].test.as_mut()?;
        let walk = &mut *self.walk;
        walk.state = state;
        walk.expr(test);
        self.trusted &= walk
            .state
            .as_ref()
            .is_none_or(|state| walk.current(state, test, true));
        // Why before the copy: `default` is narrowed by every case too.
        walk.taint(self.discriminant, test);
        // Why here too: the next test is entered with what this one changed.
        let changed = walk.summary().case_test(test);
        walk.apply(&changed);
        self.tests.join(&changed);
        self.since[case] = Some(self.tests.clone());
        walk.state.take()
    }

    fn select(&mut self, matched: &mut [Reach], missed: &mut Reach) {
        let (walk, discriminant) = (&mut *self.walk, self.discriminant);
        let subject = typeof_argument(discriminant);
        let null_cases: Vec<Nullish> = self
            .cases
            .iter()
            .filter_map(|case| case.test.as_ref().and_then(nullish))
            .collect();
        let literal = (self.trusted
            && walk.tests_literals(discriminant)
            && walk.leaves_nothing_else(discriminant, &null_cases))
        .then(|| {
            walk.reading.references.get(&discriminant.id)?;
            walk.narrowing(discriminant)
        })
        .flatten();
        if let Some(narrowing) = literal.clone() {
            Walk::narrow(missed, narrowing);
        }
        let trusted = self.trusted;
        let resume = |walk: &mut Walk, state: &mut Reach, since: &Calls| {
            *state = walk.run_from(state.take(), |walk| {
                if trusted && literal.is_none() {
                    walk.partial_test(discriminant);
                }
                walk.apply(since);
            });
        };
        for ((case, state), since) in self.cases.iter().zip(matched).zip(&self.since) {
            let (Some(test), Some(since)) = (&case.test, since) else {
                continue;
            };
            let name = literal_of(test);
            // A case performs the same strict comparison as a branch.
            // The default edge has failed each one, in source order.
            if trusted && name.is_some() {
                walk.found_present(
                    BinaryOperator::StrictEquality,
                    discriminant,
                    test,
                    state,
                    missed,
                );
            }
            if let (Some(subject), Some(name)) = (&subject, name)
                && let Some(narrowing) = walk.of_type(subject, name)
            {
                Walk::narrow(state, narrowing);
            }
            if let Some(narrowing) = literal.clone() {
                Walk::narrow(state, narrowing);
            }
            resume(walk, state, since);
        }
        resume(walk, missed, &self.tests);
    }

    fn body(&mut self, case: usize, state: Reach) -> Reach {
        let body = &mut self.cases[case].body;
        self.walk.run_from(state, |walk| {
            for statement in body {
                walk.stmt(statement);
            }
        })
    }

    fn join(&self, left: Reach, right: Reach) -> Reach {
        self.walk.join(left, right)
    }
}

impl<'a> Walk<'a> {
    pub(super) fn new(
        writes: &'a Analysis,
        facts: &'a Facts,
        built_late: &'a HashSet<FieldId>,
        reading: Reading<'a>,
        unity: Unity<'a>,
        present: HashSet<ExprId>,
        methods: Methods,
    ) -> Self {
        Self {
            writes,
            facts,
            built_late,
            object_writes: reading.object_writes,
            nulled: HashSet::default(),
            reading,
            element_reads: ElementReads::default(),
            state: None,
            unity,
            present,
            exits: AbruptStates::default(),
            stale: HashSet::default(),
            whole_tests: HashSet::default(),
            methods,
            replaced: HashSet::default(),
            given_modules: HashSet::default(),
            marked: Marked::default(),
            loop_taint: HashMap::default(),
            resumed_reads: HashMap::default(),
            walked: None,
            created: HashMap::default(),
        }
    }

    /// The initialisers of the module variables, which run in order before any function.
    pub(super) fn module(&mut self, declarations: &mut [Declaration]) {
        self.element_reads = ElementReads::default();
        for declaration in declarations.iter() {
            self.element_reads.expr(&declaration.initializer);
        }
        self.state = Some(State::default());
        self.declarations(declarations, Root::Module);
        if let Some(state) = &self.state {
            self.given_modules = state.tainted.clone();
        }
    }

    fn declarations(&mut self, declarations: &mut [Declaration], root: fn(BindingId) -> Root) {
        for declaration in declarations {
            self.expr(&mut declaration.initializer);
            let path = Path {
                root: root(declaration.binding.id),
                fields: Vec::new(),
            };
            // Why: a declaration in a loop puts another value in the variable.
            if let Some(state) = &mut self.state {
                state.forget(&path);
            }
            let stale = self.copies_object(&path, &declaration.initializer);
            self.holds(path.root, stale);
            self.declared_from(declaration.binding.id, &declaration.initializer);
            Self::narrow(&mut self.state, Narrowing::Place(path.clone(), None));
            self.given_answer(&path, &declaration.initializer);
            self.copied_type(&path, &declaration.initializer);
            self.given_test(declaration.binding.id, &mut declaration.initializer);
        }
    }

    /// Keeps what a test of `binding` says, now that it is given `value`.
    fn given_test(&mut self, binding: BindingId, value: &mut Expr) {
        let Some(state) = &mut self.state else {
            return;
        };
        state.forget_tests(binding);
        let boolean = self
            .declared_type(binding)
            .and_then(|declared| declared.payload)
            == Some(PayloadKind::Scalar(ScalarKind::Boolean));
        let mut calls = self.summary();
        calls.expr(value);
        // Why only a value that changes nothing: it is walked a second time for its outcomes,
        // and what it changed would count against its own reads.
        if !boolean || calls.calls.any() || self.facts.assigned_elsewhere.contains(&binding) {
            return;
        }
        let held = self.state.clone();
        let (yes, no) = self.branch(value);
        self.state = held;
        let mut kept = Vec::new();
        for (outcome, reached) in [(true, &yes), (false, &no)] {
            for place in reached.iter().flat_map(|reached| &reached.rechecked) {
                if let (Root::Local(found), true) = (place.root, place.fields.is_empty())
                    && found != binding
                    && !self.facts.assigned_elsewhere.contains(&found)
                {
                    kept.push((binding, outcome, found));
                }
            }
        }
        if let Some(state) = &mut self.state {
            state.kept_tests.extend(kept);
        }
    }

    /// Takes into the state of each outcome what a test of `read` was kept to say.
    fn recall(read: &Expr, truthy: &mut Reach, falsy: &mut Reach) {
        let ExprKind::Local(test) = read.kind else {
            return;
        };
        for (outcome, reached) in [(true, truthy), (false, falsy)] {
            let Some(state) = reached else {
                continue;
            };
            for &(kept, when, found) in &state.kept_tests {
                if kept == test && when == outcome {
                    let place = Path {
                        root: Root::Local(found),
                        fields: Vec::new(),
                    };
                    state.unverified.remove(&place);
                    state.rechecked.insert(place);
                }
            }
        }
    }

    /// Walks `function`. Why one that is called on again more than once: a field that holds a
    /// variable from one call to the next is given a stale value in one and read in another.
    pub(super) fn function(&mut self, function: &mut Function, late: bool) {
        let mut kept = Marked::default();
        if !self.reading.resumed.contains(&function.id) {
            self.entered(function, late, &kept);
            return;
        }
        self.resumed_reads = variable_reads(function, self.reading.references);
        let outer = std::mem::take(&mut self.marked);
        loop {
            self.entered(function, late, &kept);
            let found = std::mem::take(&mut self.marked);
            if !kept.takes(&found.outliving()) {
                break;
            }
        }
        self.marked = outer;
        self.resumed_reads = HashMap::default();
    }

    fn entered(&mut self, function: &mut Function, late: bool, kept: &Marked) {
        let mut entry = State {
            tainted: self.given_modules.clone(),
            ..State::default()
        };
        if self.reading.resumed.contains(&function.id) {
            entry.changed = Calls::others_ran();
            // Its caller may have waited between two calls.
            entry.waited = true;
        }
        entry.unverified = self.unity.captured_places(function);
        // Why stale until tested or assigned here: what narrowed them ran in another function,
        // and what that one stored is not followed into this one.
        entry
            .tainted
            .extend(captured_paths(function, self.reading.captured));
        // A captured variable that was handed over unchanged where the function was made holds
        // what a narrowing around that place saw.
        for parameter in &function.parameters {
            let verified = match self.reading.captures.get(&parameter.binding) {
                Some(CaptureEntry::Snapshot(created)) => self.created.get(created) == Some(&false),
                Some(CaptureEntry::Invocation) => {
                    self.reading.invocations.contains(&parameter.binding)
                }
                _ => continue,
            };
            let path = Path {
                root: Root::Local(parameter.binding),
                fields: Vec::new(),
            };
            if verified {
                entry.tainted.remove(&path);
            } else {
                entry.tainted.insert(path);
            }
        }
        self.element_reads = ElementReads::default();
        visit::function(&mut self.element_reads, function);
        self.walked = Some(function.id);
        if late {
            Self::entered_late(&mut entry, function);
        }
        self.state = Some(entry);
        kept.taint(&mut self.state);
        if let Some(state) = &mut self.state {
            state.outdated.extend(kept.outdated.iter().cloned());
        }
        self.unity.enter(function);
        for field in function.object_fields.iter_mut().flatten() {
            if let Some(value) = &mut field.initializer {
                self.expr(value);
            }
        }
        // Why joined with the state before: a default runs only where its argument is absent.
        for value in function.parameter_defaults_mut() {
            let skipped = self.state.clone();
            self.expr(value);
            let run = self.state.take();
            self.state = self.join(skipped, run);
        }
        for statement in &mut function.body.statements {
            self.stmt(statement);
        }
    }

    /// Judges `read`, which hands a captured variable over, as a read narrowed by a reference
    /// that no store is written as.
    fn judge_creation(&mut self, created: u32, read: &Expr) {
        let Some(state) = &self.state else {
            return;
        };
        // Why only a primitive: a narrowing of an object may rest on a field (a tag) that is
        // written after the function is made. Why only a variable of this function, and not one
        // it captured without being followed: what happened to it before is known here.
        let own = matches!(read.kind, ExprKind::Local(binding)
            if self.facts.declared_in.get(&binding) == Some(&self.walked)
                && (self.facts.body_locals.contains(&binding)
                    || self.reading.source_parameters.contains(&binding)
                    || matches!(self.reading.captures.get(&binding), Some(CaptureEntry::Snapshot(_)))
                    || self.reading.invocations.contains(&binding))
                && self.declared_type(binding).is_some_and(ValueType::is_primitive));
        let changed =
            !own || self.stale_place(state, read, Some(UNREAD), Kinds::NONE) != Some(false);
        *self.created.entry(created).or_default() |= changed;
    }

    /// Whether something the checker does not see may store into `path`. Why not a variable
    /// only its own function assigns: the checker follows each of its stores, and the
    /// compiler's own temporaries are such variables, which no test of the source names.
    pub(super) fn changes_unseen(&self, path: &Path) -> bool {
        !path.fields.is_empty()
            || match path.root {
                Root::Local(binding) => self.facts.assigned_elsewhere.contains(&binding),
                Root::Module(binding) => self.facts.assigned_modules.contains(&binding),
                Root::This => false,
            }
    }

    /// Whether `changed` may have written the place at `path`.
    fn touches(&self, changed: &Calls, path: &Path) -> bool {
        self.ends(changed, path, Kinds::NONE)
    }

    /// Whether `changed` may have put at `path` what a narrowing to `keeps` does not say of
    /// it. Why only the place itself: an object put before it holds its own values.
    fn ends(&self, changed: &Calls, path: &Path, keeps: Kinds) -> bool {
        let root = match path.root {
            Root::Local(binding) => {
                changed.runs_code && self.facts.assigned_elsewhere.contains(&binding)
            }
            Root::Module(binding) => {
                self.facts.assigned_modules.contains(&binding)
                    && (changed.hidden.unnamed || changed.hidden.modules.contains(&binding))
                    && !(path.fields.is_empty()
                        && Self::keeps(changed, Slot::Module(binding), keeps))
            }
            Root::This => false,
        };
        // Why the last field apart: it is the object itself, which only a store of no object
        // takes away. A store into one before it reaches another object's field.
        let Some((&last, before)) = path.fields.split_last() else {
            return root;
        };
        root || before
            .iter()
            .any(|&field| self.writes_field(changed, field))
            || self.writes_field(changed, last)
                && !self.calls_miss(changed, path, last)
                && !Self::keeps(changed, Slot::Field(last), keeps)
                && (!self.holds_unity_field(last) || self.nulled.contains(&last))
    }

    fn calls_miss(&self, changed: &Calls, path: &Path, field: FieldId) -> bool {
        let (Root::Local(root), [_]) = (path.root, path.fields.as_slice()) else {
            return false;
        };
        if changed.suspends || changed.unnamed() {
            return false;
        }
        let mut found = false;
        for &(written, function, call) in &changed.writers {
            if written == field {
                if !self.object_writes.call_misses(root, function, call, field) {
                    return false;
                }
                found = true;
            }
        }
        found
    }

    /// Whether every write of `slot` in `changed` put a value of `keeps` there. Code that runs
    /// unnamed may put anything.
    fn keeps(changed: &Calls, slot: Slot, keeps: Kinds) -> bool {
        !changed.hidden.unnamed
            && !changed.suspends
            && changed
                .hidden
                .stored
                .get(&slot)
                .is_some_and(|stored| stored.within(keeps))
    }

    fn writes_field(&self, changed: &Calls, field: FieldId) -> bool {
        // Why not by `assigned_elsewhere` for a Unity object: it counts a read, for the network,
        // which carries no Unity object; unnamed code that stores one is the program's own.
        let assigned = if self.holds_unity_field(field) {
            changed.hidden.fields.contains(&field)
                || changed.hidden.unnamed && self.nulled.contains(&field)
        } else {
            self.writes.may_assign(&changed.hidden, field)
        };
        assigned || changed.suspends && self.built_late.contains(&field)
    }

    /// Records the fields that the code of `function` may leave without an object.
    pub(super) fn note_nulled(&mut self, function: &mut Function) {
        let mut found = Nulled {
            walk: self,
            builds: function.kind == CallableKind::Constructor,
            fields: Vec::new(),
        };
        for statement in &mut function.body.statements {
            found.stmt(statement);
        }
        let fields = found.fields;
        self.nulled.extend(fields);
    }

    fn may_be_stale(&self, state: &State, read: &Expr) -> bool {
        self.may_end(state, read, Kinds::NONE)
    }

    /// `may_be_stale` of a read narrowed to `keeps`.
    fn may_end(&self, state: &State, read: &Expr, keeps: Kinds) -> bool {
        let reference = self.reading.references.get(&read.id).copied();
        self.stale_as(state, read, reference, keeps)
    }

    /// Whether `changed` stores what `path` is read from by another reference than `reference`.
    /// A plain object-field store through a private local allocation disjoint from the path's
    /// sole local root cannot overwrite that root's field.
    fn overwrote(
        &self,
        changed: &Calls,
        path: &Path,
        reference: Option<u64>,
        keeps: Kinds,
    ) -> bool {
        let disjoint = match (path.root, path.fields.as_slice()) {
            (Root::Local(root), [_]) => Some(root),
            _ => None,
        };
        let root = match path.root {
            Root::Local(binding) => Some(Written::Local(binding)),
            Root::Module(binding) => Some(Written::Module(binding)),
            Root::This => None,
        };
        let mut places = root
            .into_iter()
            .chain(path.fields.iter().map(|&field| Written::Field(field)))
            .peekable();
        while let Some(written) = places.next() {
            let keeps = if places.peek().is_none() {
                keeps
            } else {
                Kinds::NONE
            };
            if changed.overwrote_with(written, reference, keeps, |receiver| {
                disjoint.zip(receiver).is_some_and(|(root, receiver)| {
                    self.object_writes.direct_store_disjoint(root, receiver)
                })
            }) {
                return true;
            }
        }
        false
    }

    /// `may_be_stale` of a read the checker narrows as `reference`. Why the stores count only
    /// for such a read: nothing else relies on what the checker says of the place.
    fn stale_as(&self, state: &State, read: &Expr, reference: Option<u64>, keeps: Kinds) -> bool {
        // Why: nothing is known of what else is read, so it counts as changed.
        self.stale_place(state, read, reference, keeps)
            .unwrap_or(true)
    }

    /// `stale_as` where `read` reads storage, and `None` where it is something else.
    fn stale_place(
        &self,
        state: &State,
        read: &Expr,
        reference: Option<u64>,
        keeps: Kinds,
    ) -> Option<bool> {
        Some(if let Some(path) = path(read) {
            if state.tainted.contains(&path) {
                return Some(true);
            }
            let narrowed = state
                .narrowed
                .get(&path)
                .is_some_and(|narrowed| narrowed.is_none() || *narrowed == reference);
            let moved = !path.fields.is_empty() && state.moved.contains(&path.root);
            let overwritten =
                reference.is_some() && self.overwrote(&state.changed, &path, reference, keeps);
            !narrowed && (moved || overwritten || self.ends(&state.changed, &path, keeps))
        } else {
            match &read.kind {
                // The same object, seen as one of its shapes.
                ExprKind::ViewDowncast { value, .. } | ExprKind::ViewUpcast { value, .. } => {
                    self.stale_as(state, value, reference, keeps)
                }
                ExprKind::Get {
                    target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                    receiver,
                } => {
                    self.writes_field(&state.changed, *field)
                        && !Self::keeps(&state.changed, Slot::Field(*field), keeps)
                    || reference.is_some()
                        && state.changed.overwrote(Written::Field(*field), reference, keeps)
                    || state.tainted_fields.contains(field)
                    // Why the receiver too: another object in its place holds another value.
                    || receiver
                        .as_deref()
                        .is_some_and(|receiver| {
                            self.stale_as(state, receiver, reference, Kinds::NONE)
                        })
                }
                ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                    let element = element(read);
                    let (changed, stored) = element
                        .as_ref()
                        .and_then(|element| state.elements.get(element))
                        .filter(|(by, _, _)| Some(*by) == reference)
                        .map_or((&state.changed, false), |(_, since, stored)| {
                            (since, *stored)
                        });
                    element.is_some_and(|element| state.tainted_elements.contains(&element))
                        || changed.hidden.unnamed
                        || changed.replaced_element(array, literal_index(index), keeps, stored)
                        // Why the variable too: an optional chain reads the element
                        // through one that holds the array itself.
                        || path(array).is_some_and(|path| {
                            state.moved.contains(&path.root) || state.reaches_recopied(&path)
                        })
                        || self.stale_as(state, array, reference, Kinds::NONE)
                }
                ExprKind::Get {
                    target: FieldTarget::StringLength,
                    receiver: Some(receiver),
                } => self.may_be_stale(state, receiver),
                // Why what was written and not only the elements: a method that grows the
                // collection stores to no element.
                ExprKind::Get {
                    target: FieldTarget::ArrayLength,
                    receiver: Some(receiver),
                } => {
                    self.may_resize(&state.changed, read, receiver)
                        || self.may_be_stale(state, receiver)
                }
                ExprKind::Get {
                    target: FieldTarget::MapSize(_),
                    receiver: Some(receiver),
                } => {
                    let reads = self.writes.evaluation(read).reads;
                    state.changed.may_change(self.writes, &reads)
                        || self.may_be_stale(state, receiver)
                }
                ExprKind::Call { .. } if self.getter_read(read).is_some() => {
                    !self.answers_as_tested(state, read, keeps)
                }
                _ => return None,
            }
        })
    }

    /// Whether `changed` may have changed the length of `array`, which `length` reads, or put
    /// another array where it is read from.
    fn may_resize(&self, changed: &Calls, length: &Expr, array: &Expr) -> bool {
        let mut reads = self.writes.evaluation(length).reads;
        // Why not a row: it may be another array by now.
        if let Some(reference) = Reference::array(array)
            && !changed.unnamed()
        {
            // A store to an element resizes only where `resizes` says so.
            reads.elements = false;
            if changed.hidden.resizes.may(&reference) || changed.direct.resizes.may(&reference) {
                return true;
            }
        }
        changed.may_change(self.writes, &reads)
    }

    /// Whether `read` answers as it did at the last test of it: what that rests on has not been
    /// written since, and a getter does not change its own answer by being read.
    fn answers_as_tested(&self, state: &State, read: &Expr, keeps: Kinds) -> bool {
        !self.changes_own_answer(read)
            && self
                .reading
                .references
                .get(&read.id)
                .and_then(|reference| state.renewed.get(reference))
                .is_some_and(|answer| {
                    answer.pending.is_none()
                        && (!answer.kind_only
                            || answer
                                .complete_kind
                                .is_some_and(|(_, kinds)| kinds.within(keeps)))
                        && answer.receiver.is_none_or(|owner| match owner {
                            AnswerOwner::Getter(root, function) => {
                                self.answer_receiver(read) == Some((root, function))
                            }
                            AnswerOwner::StoredField { root, field, .. } => {
                                self.answer_receiver(read)
                                    .is_some_and(|(actual, _)| actual == root)
                                    && self.object_writes.transparent_read(read) == Some(field)
                            }
                            AnswerOwner::StoredView { root, getter, .. } => {
                                self.object_writes.view_read(read, getter) == Some(root)
                            }
                        })
                })
    }

    /// Whether `read` is a call whose next answer may differ although nothing else runs. Why
    /// any call and not `getter_read`: a getter behind an abstract class is read through a
    /// function that takes the object.
    fn changes_own_answer(&self, read: &Expr) -> bool {
        matches!(
            &read.kind,
            ExprKind::Call { target: CallTarget::Project { function, .. }, .. }
                if !self.writes.answers_alike(*function)
        )
    }

    /// The getter `read` calls and the reference of the checker it is, where the check recorded
    /// the read: it records none of a written call.
    fn getter_read(&self, read: &Expr) -> Option<(FunctionId, u64)> {
        let ExprKind::Call {
            target: CallTarget::Project { function, kind, .. },
            arguments,
            ..
        } = &read.kind
        else {
            return None;
        };
        let reference = *self.reading.references.get(&read.id)?;
        // Why only with nothing given: a call that takes the object names it only as an argument,
        // so its answer is not followed from one read to the next.
        (arguments.is_empty() && *kind != CallableKind::FreeFunction)
            .then_some((*function, reference))
    }

    /// `may_be_stale` for a read that relies on literals. Why apart: such a read may be a
    /// getter, which gives another value only after something is written.
    fn relied_value_may_be_stale(&self, state: &State, read: &Expr) -> bool {
        // This certificate covers the receiver evaluated here, including
        // all replacements, independently of a previous test of its path.
        if self.reading.evaluated.contains(&read.id) {
            return false;
        }
        if self.reading.fresh_record_members.contains(&read.id) {
            return self.fresh_record_receiver_may_be_stale(state, read);
        }
        let keeps = match self.reading.narrowed_presence.get(&read.id) {
            Some(&ty) => kept_by(ty),
            None => self
                .reading
                .claimed
                .get(&read.id)
                .filter(|claimed| claimed.origin == (read.origin.start, read.origin.end))
                .map_or(Kinds::NONE, |claimed| {
                    self.writes.claimed_kinds(&claimed.admits)
                }),
        };
        match read.kind {
            ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewUpcast { .. } => {
                // A read that relies only on an absence ruled out stays true after a write of
                // what it was narrowed to, as a `MixedNarrow` does.
                // One narrowed to literals stays true after a write of one of them.
                self.may_end(state, read, keeps)
            }
            _ => {
                // Why before the last test: that says what the object tested holds, and the
                // variable may hold another by now.
                if Self::reads_copy(state, read) {
                    return true;
                }
                !self.answers_as_tested(state, read, keeps) && self.may_answer_anew(state, read)
            }
        }
    }

    /// Whether `read`, evaluated now, may give another value than before what has run since.
    fn may_answer_anew(&self, state: &State, read: &Expr) -> bool {
        if self.changes_own_answer(read) || !state.tainted.is_empty() {
            return true;
        }
        let reads = self.writes.evaluation(read).reads;
        // Why `runs_code` too: nothing says what an unknown answer rests on.
        reads.unknown && state.changed.runs_code || state.changed.may_change(self.writes, &reads)
    }

    /// Whether a member read with a fresh-record receipt still has a current receiver; the
    /// receipt proves only the constructed field value, not a later rebinding of its holder.
    fn fresh_record_receiver_may_be_stale(&self, state: &State, read: &Expr) -> bool {
        match &read.kind {
            ExprKind::Get {
                target: FieldTarget::Object { .. },
                receiver: Some(receiver),
            } => self.fresh_receiver_may_be_stale(state, receiver),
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
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => true,
        }
    }

    fn fresh_receiver_may_be_stale(&self, state: &State, receiver: &Expr) -> bool {
        if self.judged_stale(receiver) {
            return true;
        }
        if path(receiver).is_some() {
            let reference = self.reading.references.get(&receiver.id).copied();
            return self.stale_place(state, receiver, reference, Kinds::NONE) != Some(false);
        }
        match &receiver.kind {
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. } => self.fresh_receiver_may_be_stale(state, value),
            ExprKind::Conditional { yes, no, .. } => {
                self.fresh_receiver_may_be_stale(state, yes)
                    || self.fresh_receiver_may_be_stale(state, no)
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.fresh_receiver_may_be_stale(state, value),
            ExprKind::Record { .. } => false,
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => false,
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => true,
        }
    }

    /// Marks `read` stale where it relies on a narrowing that may no longer hold.
    fn judge_relying(&mut self, read: &Expr) {
        if self.reading.literal_reads.contains(&read.id)
            && let Some(state) = &self.state
            && self.relied_value_may_be_stale(state, read)
        {
            self.stale.insert(read.id);
        }
    }

    fn answer_receiver(&self, read: &Expr) -> Option<(BindingId, FunctionId)> {
        let (function, _) = self.getter_read(read)?;
        let (Some(object), called) = getter(read)? else {
            return None;
        };
        let Root::Local(root) = object.root else {
            return None;
        };
        let effect = self.writes.get(function)?;
        (called == [function]
            && object.fields.is_empty()
            && !effect.reads.other_fields
            && !effect.reads.fields.is_empty()
            && !effect.reads.unknown
            && !effect.suspends
            && !effect.writes_storage())
        .then_some((root, function))
    }

    fn answer_changed(
        &self,
        changed: &Calls,
        answer: &Answer,
        retained_kind: Option<(FieldId, Kinds)>,
    ) -> bool {
        let reads = &answer.reads;
        // A direct field and the own fields of a getter use the same
        // actual-object proof. For a longer path retain every dependency.
        let receiver = match &answer.pending {
            Some(Present::Path(path)) => match (path.root, path.fields.as_slice(), self.walked) {
                (Root::Local(root), [field], Some(function))
                    if reads.fields.len() == 1 && reads.fields.contains(field) =>
                {
                    Some((root, function))
                }
                _ => {
                    return changed.suspends
                        || changed.unnamed()
                        || self.touches(changed, path)
                        || self.overwrote(changed, path, None, Kinds::NONE)
                        || changed.may_change(self.writes, reads);
                }
            },
            _ => answer.receiver.map(AnswerOwner::receiver),
        };
        let Some((root, function)) = receiver else {
            return reads.unknown && changed.runs_code || changed.may_change(self.writes, reads);
        };
        let object = Path {
            root: Root::Local(root),
            fields: Vec::new(),
        };
        if changed.suspends
            || changed.unnamed()
            || self.touches(changed, &object)
            || changed
                .stores
                .iter()
                .any(|store| store.written == Written::Local(root))
        {
            return true;
        }
        self.writes
            .may_change_except(&changed.hidden, reads, |field| {
                let path = Path {
                    root: object.root,
                    fields: vec![field],
                };
                self.calls_miss(changed, &path, field)
                    || retained_kind.is_some_and(|(read, kinds)| {
                        field == read && Self::keeps(changed, Slot::Field(field), kinds)
                    })
            })
            || self
                .writes
                .may_change_except(&changed.direct, reads, |field| {
                    // The store inventory omits presence writes, so require complete replacements.
                    self.writes.replacement_values(function, field).is_some()
                        && changed
                            .stores
                            .iter()
                            .any(|store| store.written == Written::Field(field))
                        && !self.overwrote(
                            changed,
                            &Path {
                                root: object.root,
                                fields: vec![field],
                            },
                            None,
                            Kinds::NONE,
                        )
                })
    }

    /// Forgets what was found of the answers that `changed` may have changed.
    fn forget_answers(&self, state: &mut State, changed: &Calls) {
        let functions = |functions: &[FunctionId]| {
            functions.iter().any(|&function| {
                self.writes
                    .get(function)
                    .is_none_or(|effects| changed.may_change(self.writes, &effects.reads))
            })
        };
        state.renewed.retain(|_, answer| {
            if !self.answer_changed(changed, answer, None) {
                return true;
            }
            if let Some((Some(field), kinds)) = answer.complete_kind
                && !self.answer_changed(changed, answer, Some((field, kinds)))
            {
                Rc::make_mut(answer).kind_only = true;
                return true;
            }
            false
        });
        state.present.retain(|(present, _)| match present {
            Present::Path(_) | Present::Method(..) => true,
            Present::Getter(_, called) => !functions(called),
        });
        state
            .tested_getters
            .retain(|(_, called)| !functions(called));
    }

    fn apply(&mut self, changed: &Calls) {
        let Some(mut state) = self.state.take() else {
            return;
        };
        self.forget_answers(&mut state, changed);
        state.narrowed.retain(|path, &mut by| {
            !self.touches(changed, path) && !self.overwrote(changed, path, by, Kinds::NONE)
        });
        state.rechecked.retain(|path| !self.touches(changed, path));
        state.present.retain(|(present, _)| match present {
            Present::Path(path) | Present::Getter(path, _) | Present::Method(path, _) => {
                !self.touches(changed, path)
            }
        });
        state.tested_getters.retain(|(object, _)| {
            object
                .as_ref()
                .is_none_or(|object| !self.touches(changed, object))
        });
        self.record(&mut state, changed);
        for (_, since, _) in state.elements.values_mut() {
            since.join(changed);
        }
        if changed.suspends {
            state.wait();
        }
        self.state = Some(state);
    }

    /// Adds `changed` to what has run before `state`. A variable stored into where the checker
    /// does not follow it may hold another object than the one tested, or none. Why no field: a
    /// store into one counts whoever makes it.
    fn record(&self, state: &mut State, changed: &Calls) {
        for store in changed.stores.iter().filter(|store| store.unfollowed) {
            let (binding, root) = match store.written {
                Written::Local(binding) => (binding, Root::Local(binding)),
                Written::Module(binding) => (binding, Root::Module(binding)),
                Written::Field(_) => continue,
            };
            let place = Path {
                root,
                fields: Vec::new(),
            };
            if self.declared_type(binding).is_none_or(ValueType::nullable) {
                state.rechecked.remove(&place);
                state.unverified.insert(place.clone());
            }
            state.recopied.insert(place);
        }
        state.changed.join(changed);
    }

    /// What a test of `read` narrows again when it leaves the value one of `kinds`. Why only
    /// when the checker's type before the test holds them all: it takes the test's kinds out
    /// of that type, so an earlier narrowing that lacks one comes back where the paths that
    /// leave the test join.
    fn tested_reference(&self, read: &Expr, kinds: &[ScalarKind]) -> Option<u64> {
        let before = self.reading.tested.get(&read.id)?.payload?;
        let holds = |kind| match before {
            PayloadKind::Mixed(before) => before.contains(kind),
            PayloadKind::Scalar(before) => before == kind,
            _ => false,
        };
        let reference = *self.reading.references.get(&read.id)?;
        kinds.iter().all(|&kind| holds(kind)).then_some(reference)
    }

    fn testable(&self, read: &Expr, kinds: &[ScalarKind]) -> Option<Narrowing> {
        self.tested_reference(read, kinds)?;
        self.narrowing(read)
    }

    /// Whether a getter in `value`, or the variable of a chain that was given what one
    /// answered, may now answer another kind or object than at the test. Why any part of the
    /// value: what its answer reaches is not followed.
    fn chosen_again(&self, state: &State, value: &Expr) -> bool {
        if !state.changed.wrote() {
            return false;
        }
        let changed = |call: &Expr| {
            let reads = self.writes.evaluation(call).reads;
            state.changed.may_change(self.writes, &reads)
        };
        let mut answered = Answered {
            written_calls: self.reading.written_calls,
            tainted: &state.tainted,
            changed: &changed,
            found: false,
        };
        answered.expr(value);
        answered.found
    }

    /// Whether `read`, under its narrowing, was stale where it was evaluated. Why asked of a
    /// value besides `state`: that is the state after all of it, where a later operand may
    /// have written the place again and so narrowed it for reads that follow only.
    fn judged_stale(&self, read: &Expr) -> bool {
        self.stale.contains(&read.id)
    }

    /// Whether `value` may hand a place a narrowing that no longer holds of what it gives:
    /// what a getter may since answer, or a stale read anywhere in it. Why anywhere, and not
    /// by the form of `value`: which of its parts it hands on is not followed.
    fn given_stale(&self, state: &State, value: &Expr) -> bool {
        if self.chosen_again(state, value) || self.keeps_stale(state, value) {
            return true;
        }
        let mut holds = HoldsStale {
            walk: self,
            state,
            found: false,
        };
        holds.expr(value);
        holds.found
    }

    /// Whether `value` hands a variable on to the next call of the function, which may be stale
    /// for some read of it. Why not judged as a read: the generated code hands it on, so it has
    /// no reference, while the checker takes the reads of the next call by theirs.
    fn keeps_stale(&self, state: &State, value: &Expr) -> bool {
        let value = unnarrowed(value);
        !self.reading.references.contains_key(&value.id)
            && path(value).is_some_and(|path| {
                self.resumed_reads.get(&path).is_some_and(|references| {
                    references
                        .iter()
                        .any(|&reference| self.stale_as(state, value, Some(reference), Kinds::NONE))
                })
            })
    }

    /// Records that the variable or field at `path` is narrowed to what `value` was narrowed
    /// to, where that may no longer hold (`given_stale`).
    fn given_answer(&mut self, path: &Path, value: &Expr) {
        if self
            .state
            .as_ref()
            .is_some_and(|state| self.given_stale(state, value))
        {
            self.mark(path.clone());
        }
    }

    fn mark(&mut self, path: Path) {
        if let Some(state) = &mut self.state {
            self.marked.places.insert(path.clone());
            state.tainted.insert(path);
        }
    }

    /// `given_answer` for a store to the field of an object no path names.
    fn given_field(&mut self, target: &Place, value: &Expr) {
        if let Some(field) = field_of(target)
            && self
                .state
                .as_ref()
                .is_some_and(|state| self.given_stale(state, value))
            && let Some(state) = &mut self.state
        {
            self.marked.fields.insert(field);
            state.tainted_fields.insert(field);
        }
    }

    /// An actual comparison that sees the whole literal domain can be
    /// followed by a test of the missing absence on the same value.
    fn partial_test(&mut self, read: &Expr) {
        if !self.tests_literals(read) || self.leaves_nothing_else(read, &[]) {
            return;
        }
        let Some(&reference) = self.reading.references.get(&read.id) else {
            return;
        };
        let Some(place) = presence(read) else { return };
        if let Present::Getter(..) = place {
            // A later partial test cannot weaken a still-current getter test.
            if self.answer_receiver(read).is_none()
                || self
                    .state
                    .as_ref()
                    .is_some_and(|state| self.answers_as_tested(state, read, Kinds::NONE))
            {
                return;
            }
        }
        self.whole_tests.insert(read.id);
        self.renew(reference, read, Some(place));
    }

    fn observed_answer(&self, read: &Expr, pending: Option<Present>) -> Rc<Answer> {
        Rc::new(Answer {
            reads: self.writes.evaluation(read).reads,
            receiver: self
                .answer_receiver(read)
                .map(|(root, function)| AnswerOwner::Getter(root, function)),
            complete_kind: None,
            kind_only: false,
            pending,
        })
    }

    /// Check the exact source-store reference and definite own-field transfer
    /// after walking the operands, before running the body. The receiver is
    /// evaluated before its inputs, so another object assigned while
    /// evaluating them cannot inherit it. The submitted value must itself
    /// be current, not a stale narrowed copy that will be widened later.
    fn source_store_answer(&self, expr: &mut Expr) -> Option<(u64, Rc<Answer>)> {
        if !self.reading.call_stores.contains(&expr.id) {
            return None;
        }
        let reference = *self.reading.references.get(&expr.id)?;
        let call = typeudon_hir::actions::project_invocation(expr)?;
        let function = call.function;
        let effects = self.writes.get(function)?;
        let state = self.state.as_ref()?;
        let mut reads = Storage::default();
        let (root, receiver, kinds, retained) =
            if let Some((root, argument, getter, fields)) = self.object_writes.view_store(expr) {
                let kinds = self.writes.kinds(argument);
                if !(kinds.is_single_primitive() || kinds.is_single_nullish())
                    || self.given_stale(state, argument)
                {
                    return None;
                }
                // Dispatch can also depend on storage other than the
                // selected member itself. Preserve every actual read dependency.
                reads = self.writes.get(getter)?.reads.clone();
                reads.fields.extend(fields.iter().copied());
                (
                    root,
                    AnswerOwner::StoredView {
                        root,
                        getter,
                        writer: function,
                    },
                    kinds,
                    None,
                )
            } else {
                let mut writes = effects.fields.iter().filter_map(|&field| {
                    let (root, argument) = self.object_writes.definite_store(expr, field)?;
                    let kinds = self.writes.kinds(argument);
                    (kinds.is_single_primitive() && !self.given_stale(state, argument))
                        .then_some((root, field, kinds))
                });
                let (root, field, kinds) = writes.next()?;
                if writes.next().is_some() {
                    return None;
                }
                reads.fields.insert(field);
                (
                    root,
                    AnswerOwner::StoredField {
                        root,
                        field,
                        writer: function,
                    },
                    kinds,
                    Some(field),
                )
            };
        let path = Path {
            root: Root::Local(root),
            fields: Vec::new(),
        };
        let (changes, stores) = self.changes_of(expr);
        if self.replaces(&changes, &stores, &path) {
            return None;
        }
        Some((
            reference,
            Rc::new(Answer {
                reads,
                receiver: Some(receiver),
                complete_kind: Some((retained, kinds)),
                kind_only: true,
                pending: None,
            }),
        ))
    }

    /// Records that `read`, which the checker knows as `reference`, was just tested.
    fn renew(&mut self, reference: u64, read: &Expr, pending: Option<Present>) {
        if self.state.is_some() {
            let answer = self.observed_answer(read, pending);
            if let Some(state) = &mut self.state {
                state.renewed.insert(reference, answer);
            }
        }
    }

    /// Takes in what `expr` stores, once its operands and its own effects are taken.
    fn stored(&mut self, expr: &mut Expr) {
        let written = expr.written_place().and_then(place_path);
        // A store to an element, which no path names.
        if written.is_none()
            && let Some(state) = &mut self.state
        {
            match expr.written_place() {
                // Why every name: the object, which no path names, may be any of theirs.
                Some(Place::Field {
                    target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                    ..
                }) => state.forget_field(*field),
                Some(Place::Field {
                    target:
                        FieldTarget::Builtin(_)
                        | FieldTarget::Native(_)
                        | FieldTarget::ArrayLength
                        | FieldTarget::StringLength
                        | FieldTarget::MapSize(_)
                        | FieldTarget::ObjectPresence { .. },
                    ..
                })
                | Some(Place::Local(_) | Place::Module(_) | Place::Index { .. })
                | None => {}
            }
            self.stored_element(expr);
        }
        if let (Some(path), Some(state)) = (&written, &mut self.state) {
            state.forget(path);
        }
        if let ExprKind::Assign { target, value, .. } = &expr.kind
            && self.may_store_absent(value)
            && let Some(state) = &mut self.state
        {
            match target {
                Place::Index { .. } => state.cleared_elements = true,
                Place::Field { .. } => state.cleared_fields = true,
                Place::Local(_) | Place::Module(_) => {}
            }
        }
        // Why not after the receiver is replaced: the store went to the old object.
        if let Some(path) = written
            && !expr
                .assignment()
                .is_some_and(|(_, value)| self.replaces_receiver(&mut value.clone(), &path))
            && self.stores_a_value(expr)
            && let Some(state) = &mut self.state
        {
            for nullish in NULLISH {
                state.present.insert((Present::Path(path.clone()), nullish));
            }
        }
    }

    /// The checker narrows an element by a plain store to it, as by a test, and to a type that
    /// may not hold of it where the value's does not.
    fn stored_element(&mut self, expr: &Expr) {
        let ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target: Place::Index { array, index, .. },
            value,
        } = &expr.kind
        else {
            return;
        };
        let (Some(element), Some(&reference), Some(state)) = (
            element_at(array, index),
            self.reading.references.get(&expr.id),
            &self.state,
        ) else {
            return;
        };
        // The store itself already reached state.changed, including its effects
        // on reads through aliases and through nonliteral indices.
        if !self.element_reads.0.contains(&element) {
            return;
        }
        // Why a replaced array too: the checker narrows an element of the array the name stands
        // for now, which the store did not reach.
        let outdated = !self.current(state, value, true)
            || self.given_stale(state, value)
            || self.replaces_array(&mut (**value).clone(), array, &element);
        if outdated {
            self.marked.elements.insert(element.clone());
        }
        if let Some(state) = &mut self.state {
            if outdated {
                state.tainted_elements.insert(element.clone());
            } else {
                state.tainted_elements.remove(&element);
            }
            state
                .elements
                .insert(element, (reference, Calls::default(), true));
        }
    }

    /// Whether the place the assignment or update `expr` writes then holds a value.
    fn stores_a_value(&self, expr: &Expr) -> bool {
        let Some((operator, value)) = expr.assignment() else {
            // An update leaves a number.
            return true;
        };
        // Why the value alone for the logical ones too: the place keeps its own only when
        // that is one, except after `&&=`.
        match operator {
            AssignmentOperator::Assign
            | AssignmentOperator::LogicalOr
            | AssignmentOperator::LogicalNullish => self.present.contains(&value.id),
            AssignmentOperator::LogicalAnd => false,
            AssignmentOperator::Addition
            | AssignmentOperator::Subtraction
            | AssignmentOperator::Multiplication
            | AssignmentOperator::Division
            | AssignmentOperator::Remainder
            | AssignmentOperator::Exponential
            | AssignmentOperator::BitwiseAnd
            | AssignmentOperator::BitwiseOR
            | AssignmentOperator::BitwiseXor
            | AssignmentOperator::ShiftLeft
            | AssignmentOperator::ShiftRight
            | AssignmentOperator::ShiftRightZeroFill => true,
        }
    }

    pub(super) fn declared_type(&self, binding: BindingId) -> Option<ValueType> {
        self.facts.bindings.get(&binding).copied()
    }

    fn narrow(state: &mut Reach, narrowing: Narrowing) {
        let Some(state) = state else {
            return;
        };
        match narrowing {
            Narrowing::Place(path, reference) => {
                state.tainted.remove(&path);
                state.outdated.remove(&path);
                state.narrowed.insert(path, reference);
            }
            Narrowing::Element(element, reference) => {
                state.tainted_elements.remove(&element);
                state
                    .elements
                    .insert(element, (reference, Calls::default(), false));
            }
            Narrowing::Answer(reference, answer) => {
                state.renewed.insert(reference, answer);
            }
        }
    }

    /// What a test that holds of `read` narrows: its place, or the element reads the checker
    /// takes to be the same as this one.
    fn narrowing(&self, read: &Expr) -> Option<Narrowing> {
        let reference = self.reading.references.get(&read.id).copied();
        match &read.kind {
            ExprKind::Index(_) => Some(Narrowing::Element(element(read)?, reference?)),
            _ => Some(Narrowing::Place(path(read)?, reference)),
        }
    }

    /// `left === right` narrows either side to the type the checker has for the other, wherever
    /// the comparison is written: its result may be tested later. A side whose type may no
    /// longer hold makes the other one stale.
    fn taint(&mut self, left: &Expr, right: &Expr) {
        let Some(state) = &self.state else {
            return;
        };
        let mut stale = Vec::new();
        let mut elements = Vec::new();
        for (side, other) in [(left, right), (right, left)] {
            let other_read = unnarrowed(other);
            // Why not `current` for an element: it takes no element to be current, and one
            // compared with an unchanged element narrows nothing outdated.
            let current = if is_element(other_read) {
                !self.judged_stale(other_read) && !self.may_be_stale(state, other_read)
            } else {
                self.current(state, other, true)
            };
            if current {
                continue;
            }
            let narrowed = match &side.kind {
                ExprKind::Assign { target, .. } => place_path(target),
                _ => path(side),
            };
            let read = unnarrowed(side);
            if let Some(path) = narrowed {
                stale.push((path, other.id));
            } else if let Some(element) = element(read) {
                elements.push((element, other.id));
            }
        }
        for (element, compared) in elements {
            if self.reading.predicate_values.contains(&compared) {
                self.stale.insert(compared);
            }
            self.marked.elements.insert(element.clone());
            if let Some(state) = &mut self.state {
                state.tainted_elements.insert(element);
            }
        }
        for (path, compared) in stale {
            // Why the compared value too: the narrowing a predicate makes by it leaves the
            // function, where no read of the narrowed place shows it.
            if self.reading.predicate_values.contains(&compared) {
                self.stale.insert(compared);
            }
            self.mark(path);
        }
    }

    /// Whether the checker's type for what `value` yields still holds of it: a narrowing
    /// nothing may have changed since, or a value that was such when it was stored. Forms not
    /// listed here count as outdated.
    /// Without `reads`, a value read from a place counts as outdated, whatever `state` says.
    fn current(&self, state: &State, value: &Expr, reads: bool) -> bool {
        let value = unnarrowed(value);
        if self.judged_stale(value) {
            return false;
        }
        // Why by what was recorded and not by the form: the tag of a union object is lowered
        // as a choice between literals, which the changes since its test do not show in.
        if self.reading.narrowed_tests.contains(&value.id)
            && self.relied_value_may_be_stale(state, value)
        {
            return false;
        }
        match &value.kind {
            ExprKind::Literal(_) => true,
            // Why even where nothing was written: a getter can answer another kind than the test
            // saw, and `Answered` counts every call that may be one.
            ExprKind::Call { .. } | ExprKind::New { .. } => {
                let mut answered = Answered {
                    written_calls: self.reading.written_calls,
                    tainted: &state.tainted,
                    changed: &|_| true,
                    found: false,
                };
                answered.expr(value);
                !answered.found
            }
            // Why only while unchanged: a test narrows a length too.
            ExprKind::Get {
                target:
                    FieldTarget::StringLength | FieldTarget::ArrayLength | FieldTarget::MapSize(_),
                ..
            } => {
                self.reading.unnarrowed.contains(&value.id)
                    || reads && !self.may_be_stale(state, value)
            }
            // Why no field: the type of one that nothing narrowed is that of the receiver's
            // narrowed shape.
            ExprKind::Local(_) | ExprKind::Module(_)
                if self.reading.unnarrowed.contains(&value.id) =>
            {
                // Why not the place alone: a copy of an outdated read, or what a getter of
                // another kind gave it, is declared at the narrowed type itself.
                path(value).is_none_or(|path| {
                    !state.outdated.contains(&path) && !state.tainted.contains(&path)
                })
            }
            ExprKind::Local(_) | ExprKind::Module(_) | ExprKind::Get { .. } => {
                reads
                    && path(value).is_some_and(|path| !state.outdated.contains(&path))
                    && !self.may_be_stale(state, value)
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.current(state, yes, reads) && self.current(state, no, reads)
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.current(state, value, reads),
            _ => self.typed_by_kind(value) || nullish(value).is_some() || always_text(value),
        }
    }

    /// Whether the checker types `value` by its kind alone, or as the literal it is, and that
    /// is the one kind it may be of. Why only literals and operators: the type of another form
    /// may be a narrowing, and `!` of an operand narrowed to truthy is typed `false`. Why the
    /// operands run nothing: a call there could put another array in the place.
    fn typed_by_kind(&self, value: &Expr) -> bool {
        let quiet = |operand: &Expr| runs_no_code(operand, &|_| false);
        let typed = match &value.kind {
            ExprKind::Literal(_) => true,
            ExprKind::Unary {
                operator: UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot,
                argument,
            } => quiet(argument),
            ExprKind::Binary { left, right, .. } => quiet(left) && quiet(right),
            _ => false,
        };
        typed && self.writes.kinds(value).is_single_primitive()
    }

    /// Records whether the variable or field at `path`, just given `value`, has a type that may
    /// not hold of it.
    fn copied_type(&mut self, path: &Path, value: &Expr) {
        if let Some(state) = &self.state
            && !self.current(state, value, true)
            && let Some(state) = &mut self.state
        {
            state.outdated.insert(path.clone());
        }
    }

    /// `copied_type` for code that may have run in part, or run already in an earlier turn.
    /// Why a read counts as outdated here: what it holds when it is copied is only known once
    /// the walk gets there, which may be after the place is compared.
    fn copied_types(&mut self, givens: &Givens) {
        let Some(mut state) = self.state.take() else {
            return;
        };
        for (path, value) in &givens.0 {
            if !self.current(&state, value, false) {
                state.outdated.insert(path.clone());
            }
        }
        self.state = Some(state);
    }

    /// `copied_types` of `statements` in `state`, which a throw or a jump reaches.
    fn interrupted_copies(&mut self, statements: &mut [Stmt], state: &mut Reach) {
        let mut givens = Givens::default();
        for statement in statements {
            givens.stmt(statement);
        }
        std::mem::swap(&mut self.state, state);
        self.copied_types(&givens);
        std::mem::swap(&mut self.state, state);
    }

    fn join(&self, left: Reach, right: Reach) -> Reach {
        let (left, right) = match (left, right) {
            (Some(left), Some(right)) => (left, right),
            (state, None) | (None, state) => return state,
        };
        // A place stays narrowed where the other side narrowed it alike or left it alone.
        let mut narrowed = HashMap::default();
        for (side, other) in [(&left, &right), (&right, &left)] {
            for (path, &reference) in &side.narrowed {
                let reference = match other.narrowed.get(path) {
                    Some(&theirs) if theirs == reference || theirs.is_none() => reference,
                    Some(&theirs) if reference.is_none() => theirs,
                    None if !self.touches(&other.changed, path)
                        && !self.overwrote(&other.changed, path, reference, Kinds::NONE) =>
                    {
                        reference
                    }
                    _ => continue,
                };
                narrowed.insert(path.clone(), reference);
            }
        }
        let mut elements = HashMap::default();
        for (element, (reference, since, stored)) in &left.elements {
            if let Some((theirs, other, also)) = right.elements.get(element)
                && theirs == reference
            {
                let mut since = since.clone();
                since.join(other);
                elements.insert(element.clone(), (*reference, since, *stored && *also));
            }
        }
        let tainted_elements = left
            .tainted_elements
            .union(&right.tainted_elements)
            .cloned()
            .collect();
        let mut changed = left.changed.clone();
        changed.join(&right.changed);
        let tainted = left.tainted.union(&right.tainted).cloned().collect();
        let tainted_fields = left
            .tainted_fields
            .union(&right.tainted_fields)
            .copied()
            .collect();
        let outdated = left.outdated.union(&right.outdated).cloned().collect();
        let moved = left.moved.union(&right.moved).copied().collect();
        let recopied = left.recopied.union(&right.recopied).cloned().collect();
        let mut renewed = left.renewed.clone();
        renewed.retain(|reference, answer| {
            let Some(other) = right.renewed.get(reference) else {
                return false;
            };
            if other == answer {
                return true;
            }
            // One path may replace a transparent field and the other leave
            // its observed value intact. Only the common complete kind joins.
            if answer.complete_kind.is_some()
                && answer.complete_kind == other.complete_kind
                && answer.reads == other.reads
                && answer.receiver == other.receiver
                && answer.pending == other.pending
            {
                Rc::make_mut(answer).kind_only |= other.kind_only;
                return true;
            }
            false
        });
        let present = left.present.intersection(&right.present).cloned().collect();
        let unverified: HashSet<_> = left.unverified.union(&right.unverified).cloned().collect();
        let mut rechecked = State::rechecked_in_both(&left, &right);
        rechecked.retain(|place| !unverified.contains(place));
        let kept_tests = left
            .kept_tests
            .intersection(&right.kept_tests)
            .copied()
            .collect();
        let tested_getters = State::tested_in_both(&left, &right);
        Some(State {
            renewed,
            present,
            waited: left.waited || right.waited,
            rechecked,
            tested_getters,
            unverified,
            kept_tests,
            cleared_elements: left.cleared_elements || right.cleared_elements,
            cleared_fields: left.cleared_fields || right.cleared_fields,
            changed,
            narrowed,
            elements,
            tainted_elements,
            tainted,
            tainted_fields,
            outdated,
            moved,
            recopied,
        })
    }

    /// The state after `walk` from a copy of `from`.
    fn run_from(&mut self, from: Reach, walk: impl FnOnce(&mut Self)) -> Reach {
        self.state = from;
        walk(self);
        self.state.take()
    }

    fn summary(&self) -> Collect<'a> {
        Collect::new(self.writes, self.reading.stops, self.reading.references)
            .with_object_writes(self.object_writes)
            .with_raises(self.reading.raises)
    }

    /// The expressions whose truth branches, with the state on each outcome.
    fn branch(&mut self, expr: &mut Expr) -> (Reach, Reach) {
        match &mut expr.kind {
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => {
                let (yes, no) = self.branch(argument);
                (no, yes)
            }
            ExprKind::Logical {
                operator: operator @ (LogicalOperator::And | LogicalOperator::Or),
                left,
                right,
            } => {
                let and = *operator == LogicalOperator::And;
                let (yes, no) = self.branch(left);
                let (next, short) = if and { (yes, no) } else { (no, yes) };
                self.state = next;
                let (yes, no) = self.branch(right);
                if and {
                    (yes, self.join(short, no))
                } else {
                    (self.join(short, yes), no)
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let operator = *operator;
                self.expr(left);
                self.expr(right);
                let (when_equal, when_unequal) = self.test(operator, left, right);
                let mut state = self.state.take();
                if compares(operator) {
                    // Why both outcomes: the checker narrows by the unequal one too.
                    self.state = state;
                    self.taint(left, right);
                    state = self.state.take();
                }
                let (mut equal, mut unequal) = (state.clone(), state);
                if let Some(narrowing) = when_equal {
                    Self::narrow(&mut equal, narrowing);
                }
                if let Some(narrowing) = when_unequal {
                    Self::narrow(&mut unequal, narrowing);
                }
                if compares(operator) {
                    self.null_test(operator, left, right, &mut unequal);
                    self.found_present(operator, left, right, &mut equal, &mut unequal);
                }
                match operator {
                    BinaryOperator::Inequality | BinaryOperator::StrictInequality => {
                        (unequal, equal)
                    }
                    _ => (equal, unequal),
                }
            }
            _ => {
                self.expr(expr);
                let mut falsy = self.state.take();
                let mut truthy = falsy.clone();
                // It answers false for no object and for a destroyed one.
                let tested = validity_argument(expr).unwrap_or(expr);
                self.truth_test(tested, &mut truthy);
                self.note_present(tested, &NULLISH, &mut truthy);
                self.note_method(expr, &may_be_truthy, &mut truthy);
                Self::recall(expr, &mut truthy, &mut falsy);
                (truthy, falsy)
            }
        }
    }

    /// Records the method that `read` having a value `admits` accepts shows to be there.
    fn note_method(&self, read: &Expr, admits: &dyn Fn(&Literal) -> bool, state: &mut Reach) {
        if let (Some(state), Some(present)) = (state.as_mut(), self.methods.found(read, admits)) {
            state.present.insert((present, Nullish::Undefined));
        }
    }

    /// Records that `read` was tested and found not to be any of `excluded`.
    fn note_present(&self, read: &Expr, excluded: &[Nullish], state: &mut Reach) {
        if let (Some(state), Some(present)) = (state.as_mut(), presence(unnarrowed(read))) {
            for &nullish in excluded {
                state.present.insert((present.clone(), nullish));
            }
        }
        let read = unnarrowed(read);
        if let Some(narrowing) = self.found_narrowing(read, excluded) {
            Self::narrow(state, narrowing);
        } else {
            self.complete_test(read, excluded, state);
        }
    }

    /// On this edge all absences must actually have been ruled out. If the
    /// checker already lacked literals, require a still-current test of the
    /// complete non-absent domain at this same reference and storage.
    fn complete_test(&self, read: &Expr, excluded: &[Nullish], state: &mut Reach) {
        let Some(&reference) = self.reading.references.get(&read.id) else {
            return;
        };
        let Some(place) = presence(read) else { return };
        let Some(here) = state.as_mut() else { return };
        if excluded.is_empty() || !self.known_present(here, read) {
            return;
        }
        let Some(answer) = here.renewed.get_mut(&reference) else {
            return;
        };
        if answer.pending.as_ref() != Some(&place) {
            return;
        }
        match place {
            Present::Path(path) if !here.tainted.contains(&path) => {
                Self::narrow(state, Narrowing::Place(path, Some(reference)));
            }
            Present::Getter(..)
                if here.tainted.is_empty()
                    && answer.receiver
                        == self
                            .answer_receiver(read)
                            .map(|(root, function)| AnswerOwner::Getter(root, function)) =>
            {
                Rc::make_mut(answer).pending = None;
            }
            _ => {}
        }
    }

    /// The place narrowed again where a test finds `read` to be none of `excluded`: its type
    /// before lacked nothing but what is absent, and whatever it then no longer admits the test
    /// has ruled out, so the checker's type of it holds now.
    fn found_narrowing(&self, read: &Expr, excluded: &[Nullish]) -> Option<Narrowing> {
        let told = !excluded.is_empty() && self.leaves_nothing_else(read, excluded);
        told.then(|| self.narrowing(read))?
    }

    /// Whether a test of `read` that rules out `excluded` shows that it holds what the checker
    /// says of it (`LiteralReads::tests`).
    fn leaves_nothing_else(&self, read: &Expr, excluded: &[Nullish]) -> bool {
        // Why both for an element: which of them it admits is not known here (`admits`).
        let admitted: Vec<_> = if is_element(read) {
            NULLISH.to_vec()
        } else {
            self.admits(read).collect()
        };
        self.tested_read(read).is_some_and(|left| {
            admitted.iter().all(|nullish| {
                excluded.contains(nullish)
                    || match nullish {
                        Nullish::Null => left.null,
                        Nullish::Undefined => left.undefined,
                    }
            })
        })
    }

    /// A checked domain of an explicit read, never the implicit target of
    /// a store: only that store's completion walk consumes its domain.
    fn tested_read(&self, read: &Expr) -> Option<&TestedPlace> {
        read.written_place()
            .is_none()
            .then(|| self.reading.tests.get(&read.id))?
    }

    /// Whether `read` is a test of a place of literals.
    fn tests_literals(&self, read: &Expr) -> bool {
        self.tested_read(read).is_some_and(|test| test.literals)
    }

    /// `note_present` for the side of a comparison with `null` or `undefined` that differs.
    fn found_present(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
        equal: &mut Reach,
        unequal: &mut Reach,
    ) {
        if !compares(operator) {
            return;
        }
        let loose = matches!(
            operator,
            BinaryOperator::Equality | BinaryOperator::Inequality
        );
        for (read, literal) in [(left, right), (right, left)] {
            if let Some(literal) = literal_of(literal) {
                let may_equal =
                    |value: &Literal| literal_equality(value, literal, loose) != Some(false);
                let may_differ =
                    |value: &Literal| literal_equality(value, literal, loose) != Some(true);
                self.note_method(read, &may_equal, equal);
                self.note_method(read, &may_differ, unequal);
            }
        }
        // A literal equal to the place shows it holds one.
        for (read, literal) in [(left, right), (right, left)] {
            if literal_of(literal).is_some() && nullish(literal).is_none() {
                self.note_present(read, &NULLISH, equal);
            }
        }
        for (typeof_of, name) in [(left, right), (right, left)] {
            if let Some(argument) = typeof_argument(typeof_of)
                && let Some(Literal::String(name)) = literal_of(name)
            {
                // Why by name: `typeof null` is `"object"`.
                let (same, differs): (&[Nullish], &[Nullish]) = if name == "undefined" {
                    (&[], &[Nullish::Undefined])
                } else if name == "object" {
                    (&[Nullish::Undefined], &[Nullish::Null])
                } else {
                    (&NULLISH, &[])
                };
                self.note_present(argument, same, equal);
                self.note_present(argument, differs, unequal);
            }
        }
        let (read, found) = match (nullish(left), nullish(right)) {
            (None, Some(found)) => (left, found),
            (Some(found), None) => (right, found),
            _ => return,
        };
        let strict = operator == BinaryOperator::StrictEquality
            || operator == BinaryOperator::StrictInequality;
        // Lowering can introduce a null guard for a read whose only
        // dependency was presence. The guard consumes the value even if
        // absent. Its later uses still need the successful edge.
        if self
            .reading
            .narrowed_presence
            .get(&read.id)
            .is_some_and(|ty| !Kinds::of_type(*ty).is_single_nullish())
            && self.tested_read(read).is_some()
            && self.reading.references.contains_key(&read.id)
            && path(read).is_some()
        {
            self.whole_tests.insert(read.id);
        }
        let one = [found];
        self.note_present(read, if strict { &one } else { &NULLISH }, unequal);
    }

    /// The missing values `read` is declared to admit.
    pub(super) fn admits(&self, read: &Expr) -> impl Iterator<Item = Nullish> {
        let declared = match action(read) {
            Action::Enter(function, _) => self.facts.nullable_returns.get(&function).copied(),
            Action::Write(_)
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait | Action::Register
            | Action::ReplaceCaught(_)
            // Why not an element: no test of one is followed here.
            | Action::Nothing => self
                .facts
                .declared(read)
                .filter(|_| !is_element(unnarrowed(read))),
        };
        NULLISH.into_iter().filter(move |&nullish| {
            declared.is_some_and(|declared| match nullish {
                Nullish::Null => declared.null,
                Nullish::Undefined => declared.undefined,
            })
        })
    }

    /// The place `left operator right` narrows again when the two are equal, and when they are
    /// not.
    fn test(
        &mut self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> (Option<Narrowing>, Option<Narrowing>) {
        let neither = (None, None);
        let strict = match operator {
            BinaryOperator::StrictEquality | BinaryOperator::StrictInequality => true,
            BinaryOperator::Equality | BinaryOperator::Inequality => false,
            _ => return neither,
        };
        let (operand, literal) = match (&left.kind, &right.kind) {
            (_, ExprKind::Literal(literal)) => (left, literal),
            (ExprKind::Literal(literal), _) => (right, literal),
            _ => return neither,
        };
        self.partial_test(operand);
        match &operand.kind {
            ExprKind::Unary {
                operator: UnaryOperator::Typeof,
                argument,
            } => (
                self.of_type(argument, literal),
                self.not_of_type(argument, literal),
            ),
            // Why strict only: `==` converts, so `"5" == 5` holds.
            // Why loose too for a union of literals: the checker narrows it the same.
            _ if strict || self.tests_literals(operand) => {
                let kind = match literal {
                    Literal::Number(_) | Literal::Int32(_) => ScalarKind::Number,
                    Literal::String(_) => ScalarKind::String,
                    Literal::Boolean(_) => ScalarKind::Boolean,
                    Literal::BigInt(_) => ScalarKind::BigInt,
                    _ => return neither,
                };
                // Why the unequal side of a union of literals: the checker narrows it too,
                // and it holds where the type before the test lacked nothing.
                let unequal =
                    self.tests_literals(operand) && self.leaves_nothing_else(operand, &[]);
                let narrowing = self.testable(operand, &[kind]);
                (narrowing.clone(), narrowing.filter(|_| unequal))
            }
            _ => neither,
        }
    }

    /// `testable` for a test of the kind alone. Why not where the checker's type already lacks
    /// literals: the test says nothing of which literal the value is, unless the kinds it
    /// leaves are declared without any.
    fn kind_testable(&self, read: &Expr, kinds: &[ScalarKind]) -> Option<Narrowing> {
        let narrowed = self.reading.narrowed_tests.contains(&read.id);
        let whole = self
            .reading
            .whole_kind_tests
            .get(&read.id)
            .is_some_and(|whole| kinds.iter().all(|kind| whole.contains(kind)));
        if narrowed && !whole {
            return None;
        }
        let reference = self.tested_reference(read, kinds)?;
        self.narrowing(read).or_else(|| {
            // An already narrowed test can renew a complete tested kind,
            // but only on the edge that actually establishes it. A getter
            // is not a place: its answer depends on the exact stable reader
            // and receiver, and ordinary subsequent effects invalidate it.
            (whole
                && self.getter_read(read).is_some()
                && !self.changes_own_answer(read)
                && self.answer_receiver(read).is_some())
            .then(|| {
                let mut answer = self.observed_answer(read, None);
                if let Some(field) = self.object_writes.transparent_read(read) {
                    let kinds = kinds
                        .iter()
                        .fold(Kinds::NONE, |all, &kind| all.or(Kinds::scalar(kind)));
                    Rc::make_mut(&mut answer).complete_kind = Some((Some(field), kinds));
                }
                Narrowing::Answer(reference, answer)
            })
        })
    }

    /// The original kind domain of a tested place or the checked getter read
    /// that stands for it. A call without the actual source read receipt
    /// contributes no place and no repeatable answer.
    fn tested_kind_domain(&self, read: &Expr) -> Option<ValueType> {
        self.facts.declared(read).or_else(|| {
            let (function, _) = self.getter_read(read)?;
            self.facts.union_returns.get(&function).copied()
        })
    }

    /// The place `typeof argument === name` narrows again.
    fn of_type(&self, argument: &Expr, name: &Literal) -> Option<Narrowing> {
        let Literal::String(name) = name else {
            return None;
        };
        let declared = match self.tested_kind_domain(argument)?.payload? {
            PayloadKind::Mixed(declared) => declared,
            // Why of any reference: an `unknown` is narrowed by nothing but a test made after
            // the writes it sees, and a later write takes this one away.
            PayloadKind::Unknown | PayloadKind::OpaqueNonThenable => {
                return Some(Narrowing::Place(path(argument)?, None));
            }
            _ => return None,
        };
        let kind = declared.kinds().find(|kind| kind.typeof_text() == name)?;
        self.kind_testable(argument, &[kind])
    }

    /// The place `typeof argument !== name` narrows again. Why not where the value may be
    /// absent: the other side of the test then holds that too.
    fn not_of_type(&self, argument: &Expr, name: &Literal) -> Option<Narrowing> {
        let Literal::String(name) = name else {
            return None;
        };
        let declared = self.tested_kind_domain(argument)?;
        let Some(PayloadKind::Mixed(kinds)) = declared.payload else {
            return None;
        };
        let left: Vec<_> = kinds
            .kinds()
            .filter(|kind| kind.typeof_text() != name)
            .collect();
        (!declared.nullable()).then(|| self.kind_testable(argument, &left))?
    }

    fn assignment(&mut self, expr: &mut Expr) {
        let stores_a_value = self.stores_a_value(expr);
        let ExprKind::Assign {
            operator,
            target,
            value,
        } = &mut expr.kind
        else {
            return;
        };
        let operator = *operator;
        let expr_id = expr.id;
        self.place(target);
        self.held_across(target, value);
        if operator.to_logical_operator().is_some() {
            let skipped = self.state.clone();
            let path = place_path(target);
            let whole = stores_a_value
                && self
                    .reading
                    .tests
                    .get(&expr_id)
                    .is_some_and(|domain| domain.literals)
                && path
                    .as_ref()
                    .is_some_and(|path| !self.replaces_receiver(value, path));
            self.expr(value);
            if let Some(path) = &path {
                self.copies_object(path, value);
            }
            let stored = self.state.take();
            let renews = whole
                && stored.as_ref().is_none_or(|state| {
                    self.current(state, value, true) && !self.given_stale(state, value)
                });
            self.state = self.join(skipped, stored);
            if let Some(path) = path {
                // In either branch the value is present. The skipped branch
                // cannot retain a stale literal exclusion: the checked incoming
                // read covered the whole non-absent domain. The stored branch
                // must still account for the actual RHS narrowing.
                if renews && let Some(&by) = self.reading.references.get(&expr_id) {
                    Self::narrow(&mut self.state, Narrowing::Place(path.clone(), Some(by)));
                }
                self.given_answer(&path, value);
                self.copied_type(&path, value);
            } else {
                self.given_field(target, value);
            }
            return;
        }
        let path = place_path(target);
        let moved = path
            .as_ref()
            .is_some_and(|path| self.replaces_receiver(value, path));
        self.expr(value);
        if operator == AssignmentOperator::Assign {
            if let Some(path) = &path {
                self.given(path, value);
            }
            let discarded = self.unity.statement == Some(expr.id);
            self.copied(path.clone(), value, discarded);
        }
        let Some(path) = path else {
            self.given_field(target, value);
            return;
        };
        // Why asked before `narrow`: the value may read the place it is stored in.
        let outdated = self
            .state
            .as_ref()
            .is_some_and(|state| !self.current(state, value, true));
        let stale = self
            .state
            .as_ref()
            .is_some_and(|state| self.given_stale(state, value));
        if moved {
            // Why stale: the checker narrows the path, and the store went to the old object.
            self.mark(path);
        } else {
            if operator == AssignmentOperator::Assign {
                let by = self.reading.references.get(&expr_id).copied();
                Self::narrow(&mut self.state, Narrowing::Place(path.clone(), by));
            }
            if stale {
                self.mark(path.clone());
            }
            if outdated && let Some(state) = &mut self.state {
                self.marked.outdated.insert(path.clone());
                state.outdated.insert(path);
            }
        }
    }

    /// Records whether the variable or field `path` is given an object that may not be the one
    /// the checker takes its source to hold.
    fn given(&mut self, path: &Path, value: &Expr) {
        let Some(state) = &self.state else {
            return;
        };
        // Why any value, not only a read: of what nothing is known the checker narrows no
        // field, so counting it as moved refuses nothing.
        let stale = self.may_be_stale(state, unnarrowed(value));
        if path.fields.is_empty() {
            self.holds(path.root, stale);
        }
        self.copies_object(path, value);
    }

    /// Records whether the variable `root` now holds such an object.
    fn holds(&mut self, root: Root, stale: bool) {
        if let Some(state) = &mut self.state {
            if stale {
                state.narrowed.retain(|path, _| path.root != root);
                state.moved.insert(root);
            } else {
                state.moved.remove(&root);
            }
        }
    }

    /// Records whether `path` is given what a place that may be stale holds, and answers it.
    fn copies_object(&mut self, path: &Path, value: &Expr) -> bool {
        let Some(state) = &self.state else {
            return false;
        };
        let stale = self.reads_stale_place(state, value);
        if let Some(state) = &mut self.state {
            if stale {
                self.marked.recopied.insert(path.clone());
                state.recopied.insert(path.clone());
            } else {
                state.recopied.retain(|copied| !copied.starts_with(path));
            }
        }
        stale
    }

    /// Whether `value` reads anything through a variable that may hold another object than the
    /// checker takes it to. Why asked besides what has run since: a place read through such a
    /// variable (the tag of a union, chosen by the arm its object is of) is not the one that
    /// was written.
    fn reads_copy(state: &State, value: &Expr) -> bool {
        struct Copies<'a>(&'a State, bool);
        impl Visit for Copies<'_> {
            fn expr(&mut self, expr: &Expr) {
                self.1 |= path(expr).is_some_and(|path| self.0.reaches_recopied(&path));
                walk_expr(self, expr);
            }
        }
        let mut copies = Copies(state, false);
        copies.expr(value);
        copies.1
    }

    /// Whether `value`, which a place is given, reads a place that may be stale.
    /// Why the places it reads and not the whole of it: the compiler declares a variable for
    /// what a pattern takes apart, and only a place read there carries a narrowing made
    /// before; an object made or returned there is what the checker takes it for.
    fn reads_stale_place(&self, state: &State, value: &Expr) -> bool {
        struct Reads<'w, 'a> {
            walk: &'w Walk<'a>,
            state: &'w State,
            stale: bool,
        }
        impl Visit for Reads<'_, '_> {
            fn expr(&mut self, expr: &Expr) {
                // Why a view is not judged itself: it reads no place beyond its value's, which
                // has the reference of the read.
                if matches!(
                    expr.kind,
                    ExprKind::ViewDowncast { .. } | ExprKind::ViewUpcast { .. }
                ) {
                    walk_expr(self, expr);
                    return;
                }
                let reference = self.walk.reading.references.get(&expr.id).copied();
                // Why a reference where the check recorded none: a store anywhere on the way
                // to the place is one the checker does not follow into the new variable. Why
                // not for a variable of one kind: a read of it that relies on a narrowing has a
                // reference, and one that took over a narrowing is in `tainted` or `moved`.
                let reference =
                    reference.or((!self.walk.is_plain_variable(expr)).then_some(UNREAD));
                self.stale |= self
                    .walk
                    .stale_place(self.state, expr, reference, Kinds::NONE)
                    == Some(true)
                    || path(expr).is_some_and(|path| self.state.moved.contains(&path.root))
                    || unwritten_call(expr, self.walk.reading.written_calls)
                        && self.walk.may_answer_anew(self.state, expr);
                walk_expr(self, expr);
            }
        }
        let mut reads = Reads {
            walk: self,
            state,
            // Why a copy of a copy too: it holds the object that one holds.
            stale: Self::reads_copy(state, value),
        };
        reads.expr(value);
        reads.stale
    }

    /// Whether `value` reads a variable declared as a primitive of one kind that is always there.
    fn is_plain_variable(&self, value: &Expr) -> bool {
        path(value).is_some_and(|path| path.fields.is_empty())
            && self.facts.declared(value).is_some_and(|ty| {
                matches!(ty.payload, Some(PayloadKind::Scalar(_))) && !ty.nullable()
            })
    }

    /// Whether evaluating `value` may put another object where `path`, evaluated before it,
    /// reads its object from.
    fn replaces_receiver(&self, value: &mut Expr, path: &Path) -> bool {
        let Some((_, fields)) = path.fields.split_last() else {
            return false;
        };
        let receiver = Path {
            root: path.root,
            fields: fields.to_vec(),
        };
        let (calls, stores) = self.changes_of(value);
        self.replaces(&calls, &stores, &receiver)
    }

    /// Whether evaluating `value` may put another array where `array`, evaluated before it,
    /// is read from. Why not the indices: the checker narrows no element by a variable that is
    /// assigned.
    fn replaces_array(&self, value: &mut Expr, mut array: &Expr, element: &Element) -> bool {
        let (calls, stores) = self.changes_of(value);
        while let ExprKind::Index(typeudon_hir::IndexRead {
            array: outer,
            index,
            ..
        }) = &array.kind
        {
            if calls.replaced_element(outer, literal_index(index), Kinds::NONE, true) {
                return true;
            }
            array = outer;
        }
        self.replaces(&calls, &stores, &element.array)
    }

    fn changes_of(&self, value: &mut Expr) -> (Calls, Stores) {
        let mut calls = self.summary();
        calls.expr(value);
        let mut stores = Stores::default();
        stores.expr(value);
        (calls.calls, stores)
    }

    fn replaces(&self, calls: &Calls, stores: &Stores, path: &Path) -> bool {
        self.touches(calls, path)
            || stores.1.iter().any(|field| path.fields.contains(field))
            || stores
                .0
                .iter()
                .any(|stored| stored.root == path.root && path.fields.starts_with(&stored.fields))
    }

    fn switch(&mut self, discriminant: &mut Expr, cases: &mut [SwitchCase]) {
        self.expr(discriminant);
        let entry = self.state.take();
        let mut cases = Cases {
            since: vec![None; cases.len()],
            walk: self,
            discriminant,
            cases,
            trusted: true,
            tests: Calls::default(),
        };
        let end = switch_exit(&mut cases, entry, |switch| &mut switch.walk.exits.breaks);
        self.state = end;
    }

    /// A loop whose entry has already taken in everything it may change. Why walked again
    /// while it taints more: a value that turns stale in one turn is read earlier in the next.
    /// Returns the state of the turn that would follow the last.
    fn repeat(
        &mut self,
        mut test: Option<&mut Expr>,
        mut update: Option<&mut Expr>,
        body: &mut Stmt,
        tests_first: bool,
    ) -> Reach {
        let key = std::ptr::from_ref::<Stmt>(body) as usize;
        if let Some(found) = self.loop_taint.get(&key) {
            found.taint(&mut self.state);
        }
        loop {
            let entry = self.state.clone();
            let back = self.turn(
                test.as_deref_mut(),
                update.as_deref_mut(),
                body,
                tests_first,
            );
            let (Some(mut entry), Some(back)) = (entry, &back) else {
                return back;
            };
            if back.tainted.is_subset(&entry.tainted)
                && back.recopied.is_subset(&entry.recopied)
                && back.tainted_fields.is_subset(&entry.tainted_fields)
                && back.tainted_elements.is_subset(&entry.tainted_elements)
            {
                return Some(back.clone());
            }
            let found = self.loop_taint.entry(key).or_default();
            found
                .places
                .extend(back.tainted.difference(&entry.tainted).cloned());
            found
                .recopied
                .extend(back.recopied.difference(&entry.recopied).cloned());
            found
                .fields
                .extend(back.tainted_fields.difference(&entry.tainted_fields));
            self.marked.elements.extend(
                back.tainted_elements
                    .difference(&entry.tainted_elements)
                    .cloned(),
            );
            entry.tainted.extend(back.tainted.iter().cloned());
            entry.recopied.extend(back.recopied.iter().cloned());
            entry.tainted_fields.extend(&back.tainted_fields);
            entry
                .tainted_elements
                .extend(back.tainted_elements.iter().cloned());
            self.state = Some(entry);
        }
    }

    /// One turn of a loop, which leaves the state at its exit and returns that of the turn
    /// that follows.
    fn turn(
        &mut self,
        test: Option<&mut Expr>,
        update: Option<&mut Expr>,
        body: &mut Stmt,
        tests_first: bool,
    ) -> Reach {
        let outer_breaks = self.exits.breaks.take();
        let outer_continues = self.exits.continues.take();
        let mut test = test;
        let mut exit = None;
        if tests_first && let Some(test) = test.as_deref_mut() {
            let (yes, no) = self.branch(test);
            self.state = yes;
            exit = no;
        }
        self.stmt(body);
        let continues = std::mem::replace(&mut self.exits.continues, outer_continues);
        let end = self.state.take();
        self.state = self.join(end, continues);
        if let Some(update) = update {
            self.expr(update);
        }
        let mut back = self.state.clone();
        if !tests_first && let Some(test) = test {
            (back, exit) = self.branch(test);
        }
        let breaks = std::mem::replace(&mut self.exits.breaks, outer_breaks);
        self.state = self.join(exit, breaks);
        back
    }

    fn try_statement(
        &mut self,
        body: &mut Block,
        catch: Option<&mut Block>,
        finalizer: Option<&mut Block>,
    ) {
        let entry = self.state.take();
        let mut exits = std::mem::take(&mut self.exits);
        let summary = self.summary();
        // A cleanup can replace a throw by a return or jump. If the body has no normal exit and
        // its language exceptions cannot escape, there is no interrupted state for the catch.
        // Keep the conservative ordinary catch model for a body that may still fall through.
        let caught_changes = (catch.is_some()
            && (sequence(&body.statements) & NORMAL != 0 || summary.may_raise(body)))
        .then(|| summary.exceptional_from(body));
        let mut thrown = if finalizer.is_some() {
            summary.abrupt_from(body)
        } else {
            Calls::default()
        };
        let outer = std::mem::take(&mut self.marked);
        let mut end = self.run_from(entry.clone(), |walk| walk.block(body));
        // Why nothing stays narrowed: the throw may come from between any two statements.
        let interrupted = |walk: &Self, changed: &Calls| {
            let mut state = entry.clone()?;
            state.narrowed.clear();
            state.elements.clear();
            state.renewed.clear();
            state.present.clear();
            walk.forget_answers(&mut state, changed);
            walk.record(&mut state, changed);
            if changed.suspends {
                state.wait();
            }
            Some(state)
        };
        // Why: the throw may come after any of the stores.
        let mut stores = Stores::default();
        for statement in &mut body.statements {
            stores.stmt(statement);
        }
        let mut caught = caught_changes
            .as_ref()
            .and_then(|changed| interrupted(self, changed));
        stores.forget(&mut caught);
        self.marked.taint(&mut caught);
        self.clearing(&mut body.statements, &mut caught);
        self.interrupted_copies(&mut body.statements, &mut caught);
        let mut catch_stores: &mut [Stmt] = &mut [];
        if let Some(catch) = catch {
            if finalizer.is_some() {
                thrown.join(&self.summary().abrupt_from(catch));
            }
            let handled = self.run_from(caught, |walk| walk.block(catch));
            end = self.join(end, handled);
            catch_stores = &mut catch.statements;
        }
        if let Some(finalizer) = finalizer {
            for statement in catch_stores.iter_mut() {
                stores.stmt(statement);
            }
            let mut abrupt = interrupted(self, &thrown);
            stores.forget(&mut abrupt);
            self.marked.taint(&mut abrupt);
            self.clearing(&mut body.statements, &mut abrupt);
            self.clearing(catch_stores, &mut abrupt);
            self.interrupted_copies(&mut body.statements, &mut abrupt);
            self.interrupted_copies(catch_stores, &mut abrupt);
            self.run_from(abrupt, |walk| walk.block(finalizer));
            end = self.run_from(end, |walk| walk.block(finalizer));
            // A `break` or `continue` inside runs the finalizer on its way out.
            let cleanup = self.summary().unfollowed_block(finalizer);
            let mut cleanup_stores = Stores::default();
            for statement in &mut finalizer.statements {
                cleanup_stores.stmt(statement);
            }
            let left = std::mem::take(&mut self.exits);
            self.exits = left.through_finalizer(|mut state| {
                let mut reached = Some(state);
                cleanup_stores.forget(&mut reached);
                self.interrupted_copies(&mut finalizer.statements, &mut reached);
                state = reached.unwrap_or_default();
                self.forget_answers(&mut state, &cleanup);
                state.tainted.extend(self.marked.places.iter().cloned());
                state.recopied.extend(self.marked.recopied.iter().cloned());
                state
                    .tainted_fields
                    .extend(self.marked.fields.iter().copied());
                state
                    .tainted_elements
                    .extend(self.marked.elements.iter().cloned());
                self.record(&mut state, &cleanup);
                state.narrowed.clear();
                state.elements.clear();
                state.renewed.clear();
                state.present.clear();
                if cleanup.suspends {
                    state.wait();
                }
                Some(state)
            });
        }
        let left = std::mem::take(&mut self.exits);
        exits.merge_with(left, |outer, left| self.join(outer, left));
        self.exits = exits;
        self.marked.extend(&outer);
        self.state = end;
    }

    /// Takes into `state` the element stores of `statements` whose value may be absent, which
    /// may run before any of them.
    fn clearing(&self, statements: &mut [Stmt], state: &mut Reach) {
        let mut found = Clearing {
            walk: self,
            elements: false,
            fields: false,
        };
        for statement in statements {
            found.stmt(statement);
        }
        if let Some(state) = state {
            state.cleared_elements |= found.elements;
            state.cleared_fields |= found.fields;
        }
    }

    fn block(&mut self, block: &mut Block) {
        for statement in &mut block.statements {
            self.stmt(statement);
        }
    }

    /// Takes into the state everything a loop may change, from whichever turn.
    fn enter_loop(
        &mut self,
        mut test: Option<&mut Expr>,
        mut update: Option<&mut Expr>,
        body: &mut Stmt,
    ) {
        let mut turns = self.summary();
        for expr in test.as_deref_mut().into_iter().chain(update.as_deref_mut()) {
            turns.expr(expr);
        }
        turns.stmt(body);
        self.apply(&turns.calls);
        // Why: a later turn reads what an earlier one stored.
        let mut stores = Stores::default();
        stores.stmt(body);
        stores.forget(&mut self.state);
        let mut givens = Givens::default();
        givens.stmt(body);
        for expr in test.as_deref().into_iter().chain(update.as_deref()) {
            givens.expr(expr);
        }
        let mut state = self.state.take();
        self.clearing(std::slice::from_mut(body), &mut state);
        self.state = state;
        for expr in test.into_iter().chain(update) {
            stores.expr(expr);
        }
        if let Some(state) = &mut self.state {
            for written in &stores.0 {
                state.forget(written);
            }
            for &field in &stores.1 {
                state.forget_field(field);
            }
        }
        self.given_later(&givens);
        self.copied_types(&givens);
    }

    /// `given_answer` for what a loop gives, ahead of the walk: a later turn reads it earlier
    /// in the body. Repeated, as one variable may be given from another.
    fn given_later(&mut self, givens: &Givens) {
        loop {
            let mut grew = false;
            for (path, value) in &givens.0 {
                if let Some(state) = &self.state
                    && !state.tainted.contains(path)
                    && self.chosen_again(state, value)
                {
                    self.mark(path.clone());
                    grew = true;
                }
            }
            if !grew {
                return;
            }
        }
    }
}

struct Nulled<'a, 'w> {
    walk: &'a Walk<'w>,
    /// Whether the function is a constructor, which fills the object it builds.
    builds: bool,
    fields: Vec<FieldId>,
}

impl VisitMut for Nulled<'_, '_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Assign {
            target:
                Place::Field {
                    target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                    receiver,
                },
            value,
            ..
        } = &expr.kind
            && !(self.builds
                && receiver
                    .as_deref()
                    .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This)))
            && self.walk.may_store_absent(value)
        {
            self.fields.push(*field);
        }
        visit_mut::walk_expr(self, expr);
    }
}

struct Clearing<'a, 'w> {
    walk: &'a Walk<'w>,
    elements: bool,
    fields: bool,
}

impl VisitMut for Clearing<'_, '_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Assign { target, value, .. } = &expr.kind
            && self.walk.may_store_absent(value)
        {
            self.elements |= matches!(target, Place::Index { .. });
            self.fields |= matches!(target, Place::Field { .. });
        }
        visit_mut::walk_expr(self, expr);
    }
}

impl VisitMut for Walk<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let Some(&created) = self.reading.creations.get(&expr.id) {
            self.judge_creation(created, expr);
        }
        match &mut expr.kind {
            // Why not `branch` of the whole: the right operand is the value here, not a test.
            ExprKind::Logical {
                operator: operator @ (LogicalOperator::And | LogicalOperator::Or),
                left,
                right,
            } => {
                let and = *operator == LogicalOperator::And;
                let (yes, no) = self.branch(left);
                let (next, short) = if and { (yes, no) } else { (no, yes) };
                self.state = next;
                self.expr(right);
                let taken = self.state.take();
                self.state = self.join(short, taken);
                self.judge_relying(expr);
                return;
            }
            ExprKind::Logical { left, right, .. } => {
                self.expr(left);
                self.unity.tested(left);
                let skipped = self.state.clone();
                self.expr(right);
                let taken = self.state.take();
                self.state = self.join(skipped, taken);
                self.judge_relying(expr);
                return;
            }
            ExprKind::Conditional { test, yes, no } => {
                let (holds, fails) = self.branch(test);
                let yes = self.run_from(holds, |walk| walk.expr(yes));
                let no = self.run_from(fails, |walk| walk.expr(no));
                self.state = self.join(yes, no);
                self.judge_relying(expr);
                return;
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => self.expr(value),
                        ArrayItem::Guarded {
                            test, when, value, ..
                        } => {
                            let (holds, fails) = self.branch(test);
                            let (run, skip) = if *when {
                                (holds, fails)
                            } else {
                                (fails, holds)
                            };
                            let taken = self.run_from(run, |walk| walk.expr(value));
                            self.state = self.join(skip, taken);
                        }
                    }
                }
            }
            ExprKind::Assign { .. } => self.assignment(expr),
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.expr(promise);
                let now = self.state.clone();
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    // Why anything may have changed: the handler runs after other code.
                    let mut later = now.clone();
                    if let Some(later) = &mut later {
                        later.changed.runs_code = true;
                        later.changed.hidden.unnamed = true;
                        later.narrowed.clear();
                        later.elements.clear();
                        later.renewed.clear();
                        later.present.clear();
                        later.wait();
                    }
                    self.run_from(later, |walk| match &mut handler.body {
                        PromiseHandlerBody::Expression(value) => walk.expr(value),
                        PromiseHandlerBody::Block(block) => walk.block(block),
                    });
                }
                self.state = now;
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if compares(*operator) => {
                self.expr(left);
                self.expr(right);
                self.unity.tested(left);
                self.unity.tested(right);
                self.taint(left, right);
            }
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot | UnaryOperator::Typeof,
                argument,
            } => {
                self.expr(argument);
                self.unity.tested(argument);
            }
            ExprKind::Call { .. } => {
                let present = self.state.as_ref().map(|state| &state.present);
                self.methods.call(expr, present);
                self.operands(expr);
            }
            ExprKind::New { .. } => self.operands(expr),
            _ => visit_mut::walk_expr(self, expr),
        }
        let stored_answer = self.source_store_answer(expr);
        self.read(expr);
        self.judge_relying(expr);
        if let Some(value) = expr.narrowed_value()
            && let Some(state) = &self.state
        {
            // Why elements apart: an outdated one is read as its union, which needs no refusal
            // here. It is outdated only where something may have written it.
            if let ExprKind::Index(typeudon_hir::IndexRead { array, .. }) = &value.kind {
                if self.chosen_again(state, array)
                    || self.may_end(state, value, narrowed_kinds(expr))
                {
                    self.replaced.insert(value.id);
                }
            } else if self.may_end(state, value, narrowed_kinds(expr)) {
                self.stale.insert(value.id);
            }
        }
        let mut node = self.summary();
        node.node(expr);
        let test = self.tests_literals(expr);
        // Why kept: the call that reads a getter is no change to what a test said of it.
        let getter = self.getter_read(expr);
        // Why only from the declared type: the test then says what the value holds whichever
        // way it goes, as of a literal test below. Why the narrowed tests apart: the types
        // compared here name no literals.
        let tested_getter = getter.and_then(|(function, reference)| {
            (!self.reading.narrowed_tests.contains(&expr.id)
                && self.reading.tested.get(&expr.id) == self.facts.union_returns.get(&function))
            .then_some(reference)
        });
        let kept = (test || getter.is_some() || self.reading.literal_reads.contains(&expr.id))
            .then(|| self.state.as_ref().map(|state| state.renewed.clone()))
            .flatten()
            .filter(|_| !node.calls.wrote());
        self.apply(&node.calls);
        if let (Some(kept), Some(state)) = (kept, &mut self.state) {
            state.renewed = kept;
        }
        if let Some(reference) = tested_getter {
            self.renew(reference, expr, None);
        }
        // Only a completed successful source store can establish its kind;
        // existing call effects must invalidate older answers first.
        if let Some((reference, answer)) = stored_answer
            && let Some(state) = &mut self.state
        {
            state.renewed.insert(reference, answer);
        }
        // A test from the entire declared domain holds on either outcome.
        if test
            && self.leaves_nothing_else(expr, &[])
            && let Some(&reference) = self.reading.references.get(&expr.id)
        {
            self.renew(reference, expr, None);
        }
        self.stored(expr);
        if let Some(Place::Local(binding)) = expr.written_place() {
            let binding = *binding;
            match &mut expr.kind {
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    value,
                    ..
                } => self.given_test(binding, value),
                _ => {
                    if let Some(state) = &mut self.state {
                        state.forget_tests(binding);
                    }
                }
            }
        }
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Declare(declarations) => self.declarations(declarations, Root::Local),
            StmtKind::Block(block) => self.block(block),
            StmtKind::If { test, yes, no } => {
                let (holds, fails) = self.branch(test);
                let yes = self.run_from(holds, |walk| walk.stmt(yes));
                let no = self.run_from(fails, |walk| {
                    if let Some(no) = no {
                        walk.stmt(no);
                    }
                });
                self.state = self.join(yes, no);
            }
            StmtKind::While { test, body } => {
                self.enter_loop(Some(test), None, body);
                self.repeat(Some(test), None, body, true);
            }
            StmtKind::DoWhile { body, test } => {
                self.enter_loop(Some(test), None, body);
                self.repeat(Some(test), None, body, false);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        self.declarations(declarations, Root::Local)
                    }
                    Some(ForInit::Expression(value)) => self.expr(value),
                    None => {}
                }
                self.enter_loop(test.as_mut(), update.as_mut(), body);
                self.repeat(test.as_mut(), update.as_mut(), body, true);
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.expr(iterable);
                self.element_bound(binding.id);
                self.enter_loop(None, None, body);
                let empty = self.state.clone();
                let back = self.repeat(None, None, body, true);
                let broken = self.state.take();
                let done = self.join(empty, back);
                self.state = self.join(done, broken);
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => self.switch(discriminant, cases),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => self.try_statement(body, catch.as_mut(), finalizer.as_mut()),
            StmtKind::Break => {
                let (before, state) = (self.exits.breaks.take(), self.state.take());
                self.exits.breaks = self.join(before, state);
            }
            StmtKind::Continue => {
                let (before, state) = (self.exits.continues.take(), self.state.take());
                self.exits.continues = self.join(before, state);
            }
            StmtKind::Return(_) | StmtKind::Throw(_) => {
                visit_mut::walk_stmt(self, stmt);
                if let StmtKind::Return(Some(value)) = &stmt.kind {
                    self.returned(value);
                }
                self.state = None;
            }
            StmtKind::Eval(value) => {
                self.unity.statement = Some(value.id);
                visit_mut::walk_stmt(self, stmt);
            }
            StmtKind::Empty => visit_mut::walk_stmt(self, stmt),
        }
    }
}
