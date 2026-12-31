//! What one node of the program writes or runs. The passes and analyses ask this instead of
//! keeping lists of their own.
use crate::constant::literal_strict_equality;
use crate::flow::CallKind;
use crate::visit::{self, Visit};
use crate::visit_mut::{self, VisitMut};
use crate::*;

/// What evaluating one node does by itself, apart from evaluating its operands. Why every
/// `ExprKind` is named below and none is left to `_`: a new construct must not be taken to write
/// nothing before someone has decided that it does.
pub enum Action<'e> {
    /// Reads, computes or lays out a literal: writes nothing and runs no code.
    Nothing,
    /// An assignment or update.
    Write(&'e Place),
    /// A call of a function of the program, or a construction by one of its constructors.
    Enter(FunctionId, CallKind),
    Host(&'e HostCall),
    /// A construction that no constructor of the program runs.
    Construct(&'e NewTarget),
    /// The engine reads a member.
    NativeRead(NativeMember),
    /// An `await`: the job may wait here while other code runs.
    Wait,
    /// A `then`: it registers a handler, and the job goes on.
    Register,
    /// A replacement of a caught value, which no `BindingId` names.
    ReplaceCaught(CatchId),
}

pub fn action(expr: &Expr) -> Action<'_> {
    match &expr.kind {
        ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => Action::Write(target),
        ExprKind::Call { target, .. } => match target {
            CallTarget::Project { function, .. } => Action::Enter(*function, CallKind::Call),
            CallTarget::Host(call) => Action::Host(call),
        },
        ExprKind::New { target, .. } => match target {
            NewTarget::Constructor { function, .. } => Action::Enter(*function, CallKind::New),
            NewTarget::TypedArray(..)
            | NewTarget::TypedArrayLiteral(..)
            | NewTarget::NativeArray(..)
            | NewTarget::JoinTexts
            | NewTarget::List(..)
            | NewTarget::ListOf(..)
            | NewTarget::ListFromNative(..)
            | NewTarget::ArrayFromNative(..)
            | NewTarget::ArrayFromNativeNulls
            | NewTarget::NativeArrayOfNulls
            | NewTarget::NativeArrayOfElements(..)
            | NewTarget::NativeArrayOfPositions(..)
            | NewTarget::NativeArrayOfPresence
            | NewTarget::Array(..)
            | NewTarget::Native(..)
            | NewTarget::ArrayFromNativeElements(..)
            | NewTarget::BoxedArrayOfElements
            | NewTarget::ArrayFromBoxedElements(..)
            | NewTarget::JaggedPositions
            | NewTarget::JaggedPresence
            | NewTarget::ArrayFromJagged(..)
            | NewTarget::Builtin(..)
            | NewTarget::Map(..)
            | NewTarget::Ready(..) => Action::Construct(target),
        },
        ExprKind::Get {
            target: FieldTarget::Native(member),
            ..
        } => Action::NativeRead(*member),
        ExprKind::Await(_) => Action::Wait,
        ExprKind::PromiseThen { .. } => Action::Register,
        ExprKind::SetCaughtScalar { binding, .. } => Action::ReplaceCaught(*binding),
        ExprKind::Get { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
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
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => Action::Nothing,
    }
}

/// The actual selected project invocation's target and operands. The source
/// entrance proof, when needed, is separate from this lowered call.
#[derive(Clone, Copy)]
pub struct ProjectInvocation<'e> {
    pub expression: &'e Expr,
    pub function: FunctionId,
    pub kind: CallableKind,
    pub shape: Option<ShapeId>,
    pub receiver: Option<&'e Expr>,
    pub arguments: &'e [Expr],
}

/// Actual lowered invocation and its evaluated operand nodes, shared by
/// consumers of project and checked host operations.
#[derive(Clone, Copy)]
pub struct CallInvocation<'e> {
    pub expression: &'e Expr,
    pub target: &'e CallTarget,
    pub receiver: Option<&'e Expr>,
    pub arguments: &'e [Expr],
}

pub fn call_invocation(expr: &Expr) -> Option<CallInvocation<'_>> {
    match &expr.kind {
        ExprKind::Call {
            target,
            receiver,
            arguments,
        } => Some(CallInvocation {
            expression: expr,
            target,
            receiver: receiver.as_deref(),
            arguments,
        }),
        ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::New { .. }
        | ExprKind::Get { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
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
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => None,
    }
}

pub fn project_invocation(expr: &Expr) -> Option<ProjectInvocation<'_>> {
    let call = call_invocation(expr)?;
    match call.target {
        CallTarget::Project {
            function,
            kind,
            shape,
        } => Some(ProjectInvocation {
            expression: call.expression,
            function: *function,
            kind: *kind,
            shape: *shape,
            receiver: call.receiver,
            arguments: call.arguments,
        }),
        CallTarget::Host(_) => None,
    }
}

/// The direct project body a call enters (not a constructor).
pub fn explicit_project_call(expr: &Expr) -> Option<FunctionId> {
    project_invocation(expr).map(|call| call.function)
}

/// `action`, knowing which Ready objects a constructor of the program builds. One without a
/// constructor is laid out with a literal in every slot, so building it runs no code. This is the
/// one answer to "what does this `new` run".
pub fn action_with<'e>(expr: &'e Expr, constructors: &HashMap<ShapeId, FunctionId>) -> Action<'e> {
    match action(expr) {
        Action::Construct(NewTarget::Ready(shape)) => {
            constructors.get(shape).map_or(Action::Nothing, |function| {
                Action::Enter(*function, CallKind::New)
            })
        }
        other @ (Action::Nothing
        | Action::Write(_)
        | Action::Enter(..)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_)) => other,
    }
}

/// Whether the job itself may wait at this node. A `then` does not: it only registers.
pub fn waits(expr: &Expr) -> bool {
    match action(expr) {
        Action::Wait => true,
        Action::Nothing
        | Action::Write(_)
        | Action::Enter(..)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Register
        | Action::ReplaceCaught(_) => false,
    }
}

/// Whether this node waits or registers a handler, so that other code runs between it and what
/// uses its result.
pub fn suspends(expr: &Expr) -> bool {
    match action(expr) {
        Action::Wait | Action::Register => true,
        Action::Nothing
        | Action::Write(_)
        | Action::Enter(..)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::ReplaceCaught(_) => false,
    }
}

/// Whether this node suspends or starts a Promise, which is a job of its own.
pub fn starts_job(expr: &Expr) -> bool {
    match action(expr) {
        Action::Wait | Action::Register | Action::Host(HostCall::PromiseStart) => true,
        Action::Nothing
        | Action::Write(_)
        | Action::Enter(..)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::ReplaceCaught(_) => false,
    }
}

struct Waits(bool);
impl Visit for Waits {
    fn expr(&mut self, expr: &Expr) {
        self.0 |= waits(expr);
        visit::walk_expr(self, expr);
    }
}

/// Whether the job may wait at `expr` or at one of its operands, apart from in what they call.
pub fn expr_waits(expr: &Expr) -> bool {
    let mut found = Waits(false);
    found.expr(expr);
    found.0
}

/// A path to stored data, as an expression reads it or a place stores it.
enum Path<'e> {
    Local(BindingId),
    Module(BindingId),
    This,
    Field(FieldTarget, Option<&'e Expr>),
    Element(&'e Expr, &'e Expr),
}

/// The path `expr` reads, through any view of the value, or `None` where it is not one.
fn read_path(expr: &Expr) -> Option<Path<'_>> {
    match &expr.kind {
        ExprKind::Local(binding) => Some(Path::Local(*binding)),
        ExprKind::Module(binding) => Some(Path::Module(*binding)),
        ExprKind::This => Some(Path::This),
        ExprKind::Get {
            target:
                target @ (FieldTarget::Builtin(_)
                | FieldTarget::Behavior(_)
                | FieldTarget::Object { .. }
                | FieldTarget::ArrayLength),
            receiver,
        } => Some(Path::Field(*target, receiver.as_deref())),
        ExprKind::Index(crate::IndexRead { array, index, .. }) => Some(Path::Element(array, index)),
        ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::MixedNarrow { value, .. } => read_path(value),
        ExprKind::Get {
            target:
                FieldTarget::MapSize(_)
                | FieldTarget::ObjectPresence { .. }
                | FieldTarget::Native(_)
                | FieldTarget::StringLength,
            ..
        }
        | ExprKind::Literal(_)
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::ViewIs { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => None,
    }
}

fn same_path(left: Path<'_>, right: Path<'_>) -> bool {
    match (left, right) {
        (Path::Local(left), Path::Local(right)) => left == right,
        (Path::Module(left), Path::Module(right)) => left == right,
        (Path::This, Path::This) => true,
        (Path::Field(left, left_receiver), Path::Field(right, right_receiver)) => {
            left == right
                && match (left_receiver, right_receiver) {
                    (None, None) => true,
                    (Some(left), Some(right)) => same_storage(left, right),
                    _ => false,
                }
        }
        (Path::Element(left, left_key), Path::Element(right, right_key)) => {
            same_storage(left, right) && same_key(left_key, right_key)
        }
        _ => false,
    }
}

/// Whether two keys of an element select the same one: equal literals, or one place.
fn same_key(left: &Expr, right: &Expr) -> bool {
    match (&left.kind, &right.kind) {
        (ExprKind::Literal(left), ExprKind::Literal(right)) => {
            literal_strict_equality(left, right) == Some(true)
        }
        _ => same_storage(left, right),
    }
}

/// Whether two expressions name one place, so that they read the same value while nothing changes
/// in between, and evaluating either runs nothing: the same local or module binding, `this`, or
/// the same field, array length or element of such a place. `false` where it cannot tell.
pub fn same_storage(left: &Expr, right: &Expr) -> bool {
    read_path(left)
        .zip(read_path(right))
        .is_some_and(|(left, right)| same_path(left, right))
}

/// `same_storage` of the place a write stores to and an expression that reads it.
pub fn reads_place(place: &Place, read: &Expr) -> bool {
    let place = match place {
        Place::Local(binding) => Path::Local(*binding),
        Place::Module(binding) => Path::Module(*binding),
        Place::Field { target, receiver } => Path::Field(*target, receiver.as_deref()),
        Place::Index { array, index } => Path::Element(array, index),
    };
    read_path(read).is_some_and(|read| same_path(place, read))
}

/// Whether evaluating `expr` writes nothing and runs no code: every node of it is one `action`
/// says does neither. A construction by a constructor of the program is the exception where
/// `inert_constructor` says that the constructor runs none. Why apart from `reads_storage`: this
/// also admits operators and literals of arrays and objects, whose value is new each time.
pub fn runs_no_code(expr: &Expr, inert_constructor: &dyn Fn(FunctionId) -> bool) -> bool {
    runs_no_code_with(expr, &|_, action| match action {
        Action::Enter(function, CallKind::New) => inert_constructor(function),
        Action::NativeRead(_)
        | Action::Enter(_, CallKind::Call)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::Nothing
        | Action::Write(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_) => false,
    })
}

/// The catalog and the lowered program live above HIR. Only they can discharge
/// an invocation. The walk still checks every operand, including computed keys.
type Inert<'a> = dyn Fn(&Expr, Action<'_>) -> bool + 'a;
struct Scan<'a>(bool, &'a Inert<'a>);
impl Visit for Scan<'_> {
    fn expr(&mut self, expr: &Expr) {
        self.0 &= match action(expr) {
            Action::Nothing => true,
            invocation @ (Action::NativeRead(_)
            | Action::Enter(..)
            | Action::Host(_)
            | Action::Construct(_)) => (self.1)(expr, invocation),
            Action::Write(_) | Action::Wait | Action::Register | Action::ReplaceCaught(_) => false,
        };
        if self.0 {
            visit::walk_expr(self, expr);
        }
    }
}

pub fn runs_no_code_with(expr: &Expr, inert: &Inert<'_>) -> bool {
    let mut scan = Scan(true, inert);
    scan.expr(expr);
    scan.0
}

/// The same action check over a callee, including its parameter defaults.
/// Completion and implicit effects of statements require separate evidence.
pub fn function_runs_no_code_with(function: &Function, inert: &Inert<'_>) -> bool {
    let mut scan = Scan(true, inert);
    visit::function(&mut scan, function);
    scan.0
}

/// Whether `expr` is a path to stored data: a literal, a name, `this`, or a field or element of
/// one. Evaluating it runs no code and writes nothing, and gives the same value until something
/// else writes. This is the one answer to "can this path be read again, or between other reads",
/// asked of the lowered form because an accessor is a call only there.
pub fn reads_storage(expr: &Expr) -> bool {
    reads_path(expr, None)
}

/// `reads_storage`, where a property of an interface that only fields serve is stored data too.
pub fn reads_storage_through(expr: &Expr, views: &PathViews<'_>) -> bool {
    reads_path(expr, Some(views))
}

fn reads_path(expr: &Expr, views: Option<&PathViews<'_>>) -> bool {
    let reads_storage = |expr: &Expr| reads_path(expr, views);
    match &expr.kind {
        ExprKind::Literal(_) | ExprKind::Local(_) | ExprKind::Module(_) | ExprKind::This => true,
        ExprKind::Get { target, receiver } => {
            stored_field(*target) && receiver.as_deref().is_none_or(reads_storage)
        }
        // A property of an interface is read through a helper of its view.
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            receiver: None,
            arguments,
        } => {
            views.is_some_and(|views| reaches_fields(views, *function, HelperHalf::Get))
                && arguments.iter().all(reads_storage)
        }
        ExprKind::Index(crate::IndexRead { array, index, .. }) => {
            reads_storage(array) && reads_storage(index)
        }
        // A receiver seen as a narrower or wider type, or tested for its class.
        ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::ViewIs { value, .. } => reads_storage(value),
        ExprKind::Conditional { test, yes, no } => {
            reads_storage(test) && reads_storage(yes) && reads_storage(no)
        }
        ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. } => false,
    }
}

/// `expr` again under new expression identities, with each `(old, new)` pair for the facts keyed
/// by identity. `None` unless it `reads_storage`: only such a path may be evaluated a second time.
pub fn copy_storage(
    expr: &Expr,
    next_id: &mut dyn FnMut() -> Option<ExprId>,
) -> Option<(Expr, Vec<(ExprId, ExprId)>)> {
    struct Renumber<'a> {
        next_id: &'a mut dyn FnMut() -> Option<ExprId>,
        renamed: Vec<(ExprId, ExprId)>,
        complete: bool,
    }
    impl VisitMut for Renumber<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            match (self.next_id)() {
                Some(id) => self.renamed.push((std::mem::replace(&mut expr.id, id), id)),
                None => self.complete = false,
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    if !reads_storage(expr) {
        return None;
    }
    let mut copy = expr.clone();
    let mut renumber = Renumber {
        next_id,
        renamed: Vec::new(),
        complete: true,
    };
    renumber.expr(&mut copy);
    renumber.complete.then_some((copy, renumber.renamed))
}

/// Whether storing to `place` runs no code and changes only that place: the paths of its receiver
/// pass `reads_storage`.
pub fn writes_storage(place: &Place) -> bool {
    writes_path(place, None)
}

/// `writes_storage`, with `reads_storage_through` for the paths of the receiver.
pub fn writes_storage_through(place: &Place, views: &PathViews<'_>) -> bool {
    writes_path(place, Some(views))
}

fn writes_path(place: &Place, views: Option<&PathViews<'_>>) -> bool {
    let reads_storage = |expr: &Expr| reads_path(expr, views);
    match place {
        Place::Local(_) | Place::Module(_) => true,
        Place::Field { target, receiver } => {
            stored_field(*target) && receiver.as_deref().is_none_or(reads_storage)
        }
        Place::Index { array, index } => reads_storage(array) && reads_storage(index),
    }
}

/// Whether storing through the setter helper `function` of a view, on `receiver`, runs no code
/// and changes only a field: `writes_storage` for a property of an interface.
pub fn helper_writes_storage(function: FunctionId, receiver: &Expr, views: &PathViews<'_>) -> bool {
    reaches_fields(views, function, HelperHalf::Set) && reads_storage_through(receiver, views)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HelperHalf {
    Get,
    Set,
}

/// The views a path may be judged through: those whose classes are listed by the time it is.
pub struct PathViews<'a> {
    pub views: &'a HashMap<ViewId, View>,
    /// Whether the classes of a view are only listed after lowering, as those of a base class are.
    pub listed_late: &'a dyn Fn(&ViewId) -> bool,
}

/// What a helper of a view runs and writes: the functions it dispatches to and the fields a write
/// through it assigns.
pub type Dispatch = (Vec<FunctionId>, Vec<FieldId>);

/// For each helper of `view`, its `Dispatch`.
pub fn view_dispatch(view: &View) -> HashMap<FunctionId, Dispatch> {
    let mut targets: HashMap<FunctionId, Dispatch> = HashMap::default();
    for (id, member) in &view.members {
        let implemented = view
            .implementations
            .values()
            .filter_map(|members| members.get(id));
        // A property's read entry runs only the getter, its write entry the setter or the
        // field: one summary for both would make a read look like a write.
        let mut add = |entry: FunctionId, functions: Vec<FunctionId>, fields: Vec<FieldId>| {
            let slot = targets.entry(entry).or_default();
            slot.0.extend(functions);
            slot.1.extend(fields);
        };
        match member {
            ViewMember::Method {
                function, present, ..
            } => {
                if let Some(present) = present {
                    add(*present, Vec::new(), Vec::new());
                }
                let functions = implemented
                    .filter_map(|target| match target {
                        ViewTarget::Method(function) => Some(*function),
                        ViewTarget::Field(_)
                        | ViewTarget::Getter(_)
                        | ViewTarget::Setter(_)
                        | ViewTarget::Accessors { .. }
                        | ViewTarget::FieldCall(_)
                        | ViewTarget::Absent => None,
                    })
                    .collect();
                add(*function, functions, Vec::new());
            }
            ViewMember::Field { get, set, .. } => {
                let mut reads = Vec::new();
                let mut writes = Vec::new();
                let mut write_fields = Vec::new();
                for target in implemented {
                    match target {
                        ViewTarget::Field(field) => write_fields.push(*field),
                        ViewTarget::Method(function) => {
                            reads.push(*function);
                            writes.push(*function);
                        }
                        ViewTarget::Absent | ViewTarget::FieldCall(_) => {}
                        ViewTarget::Getter(function) => reads.push(*function),
                        ViewTarget::Setter(function) => writes.push(*function),
                        ViewTarget::Accessors { getter, setter } => {
                            reads.push(*getter);
                            writes.push(*setter);
                        }
                    }
                }
                add(*get, reads, Vec::new());
                if let Some(set) = set {
                    add(*set, writes, write_fields);
                }
            }
        }
    }
    targets
}

/// Whether `function` is that half of a property of a view and dispatches to no project code.
/// Why false for a view with no class listed: nothing says what serves it.
fn reaches_fields(views: &PathViews<'_>, function: FunctionId, half: HelperHalf) -> bool {
    views.views.iter().any(|(id, view)| {
        !(views.listed_late)(id)
            && !view.implementations.is_empty()
            && view.members.values().any(|member| match (member, half) {
                (ViewMember::Field { get, .. }, HelperHalf::Get) => *get == function,
                (ViewMember::Field { set, .. }, HelperHalf::Set) => *set == Some(function),
                (ViewMember::Method { .. }, HelperHalf::Get | HelperHalf::Set) => false,
            })
            && view_dispatch(view)
                .get(&function)
                .is_some_and(|(functions, _)| functions.is_empty())
    })
}

/// A member that is plain data. Why not `Native`: the engine may run events of the program while it
/// is set. Why not `ArrayLength`: storing it resizes the array.
fn stored_field(target: FieldTarget) -> bool {
    match target {
        FieldTarget::Builtin(_) | FieldTarget::Behavior(_) | FieldTarget::Object { .. } => true,
        FieldTarget::MapSize(_)
        | FieldTarget::ObjectPresence { .. }
        | FieldTarget::Native(_)
        | FieldTarget::ArrayLength
        | FieldTarget::StringLength => false,
    }
}

/// The binding an actual direct local or module read names. This does not establish the
/// binding's value or whether its declaration has run; consumers need their own proof of those.
pub fn direct_binding_read(expression: &Expr) -> Option<BindingId> {
    match expression.kind {
        ExprKind::Local(binding) | ExprKind::Module(binding) => Some(binding),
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
        | ExprKind::Template { .. } => None,
    }
}

/// The local that evaluating `expr` itself assigns, apart from what its operands assign.
pub fn assigned_local(expr: &Expr) -> Option<BindingId> {
    match action(expr) {
        Action::Write(Place::Local(id)) => Some(*id),
        Action::Write(Place::Module(_) | Place::Field { .. } | Place::Index { .. })
        | Action::Nothing
        | Action::Enter(..)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_) => None,
    }
}

// One actual replacement decision, for both proof and the mutating consumer.
macro_rules! local_replacement {
    ($name:ident $(, $mutable:tt)?) => {
        /// The RHS of an unconditional replacement of this exact local. A compound or logical
        /// assignment is not a replacement of its incoming value, even when it writes that binding.
        pub fn $name(expr: & $($mutable)? Expr, binding: BindingId) -> Option<& $($mutable)? Expr> {
    match & $($mutable)? expr.kind {
        ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            target,
            value,
        } if target.direct_local() == Some(binding) => Some(value),
        ExprKind::Await(_)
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
        | ExprKind::Template { .. }
        | ExprKind::PromiseThen { .. } => None,
    }
        }
    };
}
local_replacement!(plain_local_replacement);
local_replacement!(plain_local_replacement_mut, mut);

/// The locals that the assignments and updates in the code this visits write. A declaration is
/// no write here (`declared_by`).
#[derive(Default)]
pub struct AssignedLocals(pub HashSet<BindingId>);

impl Visit for AssignedLocals {
    fn expr(&mut self, expr: &Expr) {
        self.0.extend(assigned_local(expr));
        visit::walk_expr(self, expr);
    }
}

/// The bindings a statement itself gives a new value, apart from its expressions and the
/// statements inside it.
pub fn declared_by(stmt: &Stmt) -> impl Iterator<Item = BindingId> + '_ {
    declared_values(stmt).map(|(binding, _)| binding)
}

/// `declared_by` with the expression each declarator stores; a `for...of` element has none.
pub fn declared_values(stmt: &Stmt) -> impl Iterator<Item = (BindingId, Option<&Expr>)> + '_ {
    let (declarations, element): (&[Declaration], Option<BindingId>) = match &stmt.kind {
        StmtKind::Declare(declarations)
        | StmtKind::For {
            init: Some(ForInit::Declarations(declarations)),
            ..
        } => (declarations, None),
        StmtKind::ForOf { binding, .. } => (&[], Some(binding.id)),
        // Why nothing for `catch`: a caught value has a `CatchId`, not a binding.
        StmtKind::Try { .. }
        | StmtKind::For { .. }
        | StmtKind::Block(_)
        | StmtKind::Eval(_)
        | StmtKind::Empty
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Return(_)
        | StmtKind::Throw(_) => (&[], None),
    };
    declarations
        .iter()
        .map(|declaration| (declaration.binding.id, Some(&declaration.initializer)))
        .chain(element.map(|binding| (binding, None)))
}

/// Defines the member of a receiver that a node reads and that a place writes. Why a macro: a
/// pass that rewrites the member and an analysis that only looks at it must agree on the list.
macro_rules! member_accesses {
    ($read:ident, $written:ident $(, $mutability:tt)?) => {
        /// The member `kind` reads through a receiver, apart from what its operands read. An
        /// assignment and an update name theirs in their place.
        pub fn $read(kind: &$($mutability)? ExprKind) -> Option<(&$($mutability)? FieldTarget, &$($mutability)? Expr)> {
            match kind {
                ExprKind::Get {
                    target,
                    receiver: Some(receiver),
                } => Some((target, receiver)),
                ExprKind::Get { receiver: None, .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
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
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => None,
            }
        }

        /// The member `place` writes through a receiver.
        pub fn $written(place: &$($mutability)? Place) -> Option<(&$($mutability)? FieldTarget, &$($mutability)? Expr)> {
            match place {
                Place::Field {
                    target,
                    receiver: Some(receiver),
                } => Some((target, receiver)),
                Place::Field { receiver: None, .. }
                | Place::Local(_)
                | Place::Module(_)
                | Place::Index { .. } => None,
            }
        }
    };
}
member_accesses!(read_member, written_member);
member_accesses!(read_member_mut, written_member_mut, mut);
