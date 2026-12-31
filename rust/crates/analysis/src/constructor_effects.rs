//! Receiver-independent expressions cannot alter the enclosing Ready transition.
use crate::constructor_flow::assigned_before_reading;
use crate::effects::fresh;
use crate::{array_extents, array_mutation, exception_flow, integer_ranges, proof};
use anyhow::Result;

use crate::hir::{
    visit::{self, Visit},
    *,
};

/// A value evaluated during construction cannot add a key through a call if
/// it never exposes the receiver, its whole evaluation is quiet and its calls
/// complete without raising. This does not authorize repeating the value.
pub fn constructor_values(
    program: &Program,
    budget: &budget::CompilationBudget,
) -> impl Fn(&Expr) -> bool + use<> {
    use crate::effects::{Action, Analysis};
    use crate::host_effects::{host_effect, repeatable_member};
    use typeudon_hir::actions::{function_runs_no_code_with, runs_no_code_with};

    let index = flow::Index::build(program);
    let effects = Analysis::new_with_budget(program, &index, budget);
    // Only a nonliteral allocation needs the solve. The shared call summaries
    // join the actual arguments, including entrances outside the observation.
    let ranges = std::cell::LazyCell::new(|| constructor_ranges(program, budget));
    let raising = exception_flow::analyze_with_allocation_lengths(program, &|id| ranges.get(id));
    let inert = |effects: &Analysis,
                 known: &HashSet<FunctionId>,
                 expr: &Expr,
                 action: Action<'_>| match action {
        Action::Enter(id, flow::CallKind::Call) => known.contains(&id),
        Action::Host(host) => {
            let row = host_effect(host);
            row.pure() && row.closed_graph_local && !row.varies
        }
        Action::NativeRead(member) => repeatable_member(member),
        // A Ready allocation can enter a project constructor. Its writes
        // alone do not describe the calls, defaults or output of that body.
        Action::Construct(target) => {
            matches!(effects.action(expr), Action::Construct(_))
                && crate::fault_contracts::construction(target).is_some()
                && !effects.node(expr).writes_storage()
        }
        Action::Enter(_, flow::CallKind::New)
        | Action::Write(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_)
        | Action::Nothing => false,
    };
    let mut known = HashSet::default();
    for id in index.callee_first() {
        let function = &program.functions[&id];
        if !index.recursive(id)
            && !function.is_async
            && !function.never
            && !raising.escapes(id)
            && effects
                .get(id)
                .is_some_and(|summary| summary.keeps_to_its_frame())
            && function_runs_no_code_with(function, &|expr, action| {
                inert(&effects, &known, expr, action)
            })
        {
            known.insert(id);
        }
    }
    move |value| {
        typeudon_hir::actions::runs_no_code(value, &|_| false)
            || (receiver_independent(value)
                && !raising.expression(value)
                && !effects.evaluation(value).writes_storage()
                && runs_no_code_with(value, &|expr, action| inert(&effects, &known, expr, action)))
    }
}

pub fn receiver_independent(expression: &Expr) -> bool {
    struct ReceiverUse(bool);
    impl Visit for ReceiverUse {
        fn expr(&mut self, expression: &Expr) {
            self.0 |= matches!(
                &expression.kind,
                ExprKind::This
                    | ExprKind::Get {
                        target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                        receiver: None,
                    }
                    | ExprKind::Call {
                        target: CallTarget::Project {
                            kind: CallableKind::InstanceMethod | CallableKind::ObjectMethod,
                            ..
                        },
                        receiver: None,
                        ..
                    }
            );
            visit::walk_expr(self, expression);
        }
        fn place(&mut self, place: &Place) {
            self.0 |= matches!(
                place,
                Place::Field {
                    target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                    receiver: None,
                }
            );
            visit::walk_place(self, place);
        }
    }
    // An initializing receiver cannot escape into a local/argument/global alias.
    // Direct reads, writes and publication calls remain excluded, including dead
    // branches: capture_expression does not implement receiver-state branch joins.
    let mut uses = ReceiverUse(false);
    uses.expr(expression);
    !uses.0
}

/// Whether evaluating `expression` can neither read a field of the object under construction nor
/// hand the object out: it does not name the receiver and runs no code of the program, which
/// could reach an object that was handed out before.
pub fn leaves_object_alone(functions: &HashMap<FunctionId, Function>, expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::New { target, arguments } if fresh(target) => arguments
            .iter()
            .all(|argument| leaves_object_alone(functions, argument)),
        _ => receiver_independent(expression) && runs_no_code(functions, expression),
    }
}

/// The expression without the view conversions that wrap it.
pub fn without_upcasts(expression: &Expr) -> &Expr {
    match &expression.kind {
        ExprKind::ViewUpcast { value, .. } => without_upcasts(value),
        _ => expression,
    }
}

/// `new C(.., this, ..)` of a class whose constructor only stores its arguments into its own
/// fields: the new object holds the receiver and nothing has run that could read a field of it,
/// which is how a function value that reads `this` is made.
pub fn holds_receiver(functions: &HashMap<FunctionId, Function>, expression: &Expr) -> bool {
    receiver_holder(
        functions,
        without_upcasts(expression),
        |arg| is_this(without_upcasts(arg)),
        receiver_independent,
    )
    .is_some()
}

fn receiver_holder(
    functions: &HashMap<FunctionId, Function>,
    expression: &Expr,
    is_this: impl Fn(&Expr) -> bool,
    safe_argument: impl Fn(&Expr) -> bool,
) -> Option<(FunctionId, Option<ShapeId>)> {
    let ExprKind::New {
        target: NewTarget::Constructor { function, shape },
        arguments,
    } = &expression.kind
    else {
        return None;
    };
    (arguments.iter().any(&is_this)
        && arguments
            .iter()
            .all(|argument| is_this(argument) || safe_argument(argument))
        && only_stores(functions, *function))
    .then_some((*function, *shape))
}

/// A fresh holder can retain the actual receiver before the final field store
/// only if neither argument evaluation nor construction can expose that handle.
/// Unlike a store in the body, there is no constructor flow yet to account for
/// pending fields, parameter defaults or subsequent observations.
pub fn final_receiver_store(
    index: &typeudon_hir::flow::Index<'_>,
    constructor: FunctionId,
    position: usize,
    initialized: &HashSet<usize>,
) -> bool {
    let program = index.program();
    let owner = &program.functions[&constructor];
    let Some((last, earlier)) = owner
        .object_fields
        .as_deref()
        .and_then(|fields| fields.split_last())
    else {
        return false;
    };
    if position != earlier.len()
        || !owner.parameters.is_empty()
        || !owner.body.statements.is_empty()
        || earlier
            .iter()
            .enumerate()
            .any(|(i, field)| field.assigned_later || !initialized.contains(&i))
    {
        return false;
    }
    let Some(value) = &last.initializer else {
        return false;
    };
    // Accessors are calls by this point. A direct field load reads an
    // established cell and cannot hand the receiver to other code.
    let safe_argument = |arg: &Expr| match &arg.kind {
        ExprKind::Literal(_) => true,
        ExprKind::Get {
            target: FieldTarget::Object { field, shape },
            receiver,
        } => {
            Some(*shape) == owner.object_shape
                && direct_receiver(receiver)
                && earlier.iter().any(|prior| prior.identity == *field)
        }
        _ => false,
    };
    let Some((function, shape)) =
        receiver_holder(&program.functions, value, is_this, safe_argument)
    else {
        return false;
    };
    let holder = &program.functions[&function];
    shape.is_none_or(|shape| Some(shape) == holder.object_shape)
        && crate::receiver_objects::construction_receivers_for(index, [function])
            .unpublished(program, holder)
            .is_some()
}

/// A constructor that only stores literals and its parameters into fields of the new object.
pub fn only_stores(functions: &HashMap<FunctionId, Function>, function: FunctionId) -> bool {
    functions.get(&function).is_some_and(|constructor| {
        constructor
            .parameters
            .iter()
            .all(|parameter| !matches!(parameter.initialization, ParameterInit::Default(_)))
            && constructor.object_fields.iter().flatten().all(|field| {
                field.initializer.as_ref().is_none_or(|value| {
                    receiver_independent(value) && runs_no_code(functions, value)
                })
            })
            && constructor.body.statements.iter().all(|statement| {
                matches!(&statement.kind, StmtKind::Eval(Expr {
                    kind: ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target: Place::Field {
                            target: FieldTarget::Object { .. },
                            receiver,
                        },
                        value,
                    },
                    ..
                }) if direct_receiver(receiver)
                    && matches!(
                        without_upcasts(value).kind,
                        ExprKind::Local(_) | ExprKind::Literal(_)
                    ))
            })
    })
}

/// `actions::runs_no_code`, where a constructor that only stores runs none.
fn runs_no_code(functions: &HashMap<FunctionId, Function>, expression: &Expr) -> bool {
    typeudon_hir::actions::runs_no_code(expression, &|function| only_stores(functions, function))
}

pub(crate) fn direct_receiver(receiver: &Option<Box<Expr>>) -> bool {
    receiver.as_deref().is_none_or(is_this)
}

fn is_this(value: &Expr) -> bool {
    matches!(value.kind, ExprKind::This)
}

/// The first of `pending`, the fields of a behaviour that hold nothing until a constructor assigns
/// them, that `constructors`, run in this order, may read before the store, or may leave without
/// one: an exception ends a constructor but not the behaviour, whose later events still read them.
pub fn read_before_assigned(
    program: &Program,
    constructors: &[FunctionId],
    pending: &[FieldId],
) -> Result<Option<FieldId>> {
    let Some(&first) = pending.first() else {
        return Ok(None);
    };
    let mut bodies: Vec<&[Stmt]> = Vec::with_capacity(constructors.len());
    for constructor in constructors {
        let Some(function) = program.functions.get(constructor) else {
            return Ok(Some(first));
        };
        bodies.push(&function.body.statements);
    }
    if any_raises(program, constructors)? {
        return Ok(Some(first));
    }
    let assigned = assigned_before_reading(&program.functions, &bodies);
    Ok(pending
        .iter()
        .copied()
        .find(|field| !assigned.contains(field)))
}

/// Whether one of `functions` can end by raising. The ranges are solved, for the operands that
/// decide whether a primitive raises, only where one may raise with no range proved: what that
/// answer clears, the solved one clears too.
fn any_raises(program: &Program, functions: &[FunctionId]) -> Result<bool> {
    let any = |raising: &exception_flow::Analysis| functions.iter().any(|id| raising.escapes(*id));
    if !any(&exception_flow::analyze_unproven(program)) {
        return Ok(false);
    }
    let ranges = constructor_ranges(program, budget::CompilationBudget::unlimited());
    // Why no proofs of unreachable code: without them a raise in dead code counts too.
    let raising = exception_flow::analyze(
        program,
        &Default::default(),
        &ranges,
        typeudon_hir::budget::CompilationBudget::unlimited(),
    )?;
    Ok(any(&raising))
}

fn constructor_ranges(
    program: &Program,
    budget: &budget::CompilationBudget,
) -> integer_ranges::Analysis {
    let mutation = array_mutation::analyze_with_presence(program, &Default::default());
    let extents = array_extents::analyze(program, &mutation, Default::default());
    let diagnostics = typeudon_hir::diagnostics::Diagnostics::disabled();
    integer_ranges::solve(
        program,
        integer_ranges::prepare_with_budget(program, diagnostics, budget),
        &extents,
        &|intervals, covered| proof::integer_field_ranges(program, &extents, intervals, covered),
        diagnostics,
    )
    .ranges
}

/// The name of the first of `asserted`, the fields whose assignment is proved by reading their
/// class alone, that is read or stored on anything but `this` inside the class's text: the proof
/// is about the writes each method makes to `this`, and says nothing about another instance or
/// about code outside the class.
pub fn read_off_this<'n>(
    program: &Program,
    asserted: &'n [(FieldId, Origin, String)],
) -> Option<&'n str> {
    if asserted.is_empty() {
        return None;
    }
    struct Elsewhere<'n> {
        asserted: &'n [(FieldId, Origin, String)],
        found: Option<&'n str>,
    }
    impl Elsewhere<'_> {
        fn read(&mut self, target: &FieldTarget, receiver: &Option<Box<Expr>>, at: Origin) {
            let field = match target {
                FieldTarget::Object { field, .. }
                | FieldTarget::ObjectPresence { field, .. }
                | FieldTarget::Behavior(field) => field,
                FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => return,
            };
            let asserted = self.asserted;
            if let Some((_, _, name)) = asserted.iter().find(|(identity, class, _)| {
                identity == field
                    && !(direct_receiver(receiver)
                        && class.start <= at.start
                        && at.end <= class.end)
            }) {
                self.found.get_or_insert(name);
            }
        }
    }
    impl Visit for Elsewhere<'_> {
        fn expr(&mut self, expression: &Expr) {
            // Why a plain store is taken for a read too: only `object["name"] = value` writes a
            // private field from outside its class, so refusing it costs next to nothing.
            match &expression.kind {
                ExprKind::Get { target, receiver }
                | ExprKind::Assign {
                    target: Place::Field { target, receiver },
                    ..
                }
                | ExprKind::Update {
                    target: Place::Field { target, receiver },
                    ..
                } => self.read(target, receiver, expression.origin),
                ExprKind::Assign {
                    target: Place::Local(_) | Place::Module(_) | Place::Index { .. },
                    ..
                }
                | ExprKind::Update {
                    target: Place::Local(_) | Place::Module(_) | Place::Index { .. },
                    ..
                }
                | ExprKind::Await(_)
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
                | ExprKind::Call { .. }
                | ExprKind::New { .. }
                | ExprKind::Index(_)
                | ExprKind::Record { .. }
                | ExprKind::Array { .. }
                | ExprKind::Template { .. } => {}
            }
            visit::walk_expr(self, expression);
        }
    }
    let mut elsewhere = Elsewhere {
        asserted,
        found: None,
    };
    visit::program(&mut elsewhere, program);
    elsewhere.found
}

/// The fields that some code reads and the ones it writes.
#[derive(Default)]
pub struct FieldReach {
    pub reads: HashSet<FieldId>,
    pub writes: HashSet<FieldId>,
}

/// Whether a method call on the receiver from a field initializer may see the receiver as Ready
/// while its layout is still Initializing. The call's `reach` is already a closed walk with no
/// value use of `this`; every field of this layout that the call reads or writes must have been
/// stored by an earlier initializer. Fields of other layouts in the reach are unrelated to this
/// receiver and do not make it observable.
pub fn field_initializer_call_reaches_only_ready(
    fields: &[ObjectField],
    initialized: &HashSet<usize>,
    reach: &FieldReach,
) -> bool {
    let own: HashSet<FieldId> = fields.iter().map(|field| field.identity).collect();
    let ready: HashSet<FieldId> = fields
        .iter()
        .enumerate()
        .filter(|(index, _)| initialized.contains(index))
        .map(|(_, field)| field.identity)
        .collect();
    let touches_only_ready = |reached: &HashSet<FieldId>| {
        reached
            .iter()
            .all(|field| !own.contains(field) || ready.contains(field))
    };
    touches_only_ready(&reach.reads) && touches_only_ready(&reach.writes)
}

struct Reach<'f> {
    functions: &'f HashMap<FunctionId, Function>,
    reach: FieldReach,
    escapes: bool,
    pending: Vec<FunctionId>,
}

impl Reach<'_> {
    fn field(&mut self, target: &FieldTarget, read: bool, write: bool) {
        if let FieldTarget::Object { field, .. }
        | FieldTarget::ObjectPresence { field, .. }
        | FieldTarget::Behavior(field) = target
        {
            if read {
                self.reach.reads.insert(*field);
            }
            if write {
                self.reach.writes.insert(*field);
            }
        }
    }
    /// The receiver of a field access or a call: `this` names the object itself, which is no
    /// escape.
    fn receiver(&mut self, receiver: &Option<Box<Expr>>) {
        if let Some(receiver) = receiver
            && !is_this(receiver)
        {
            self.expr(receiver);
        }
    }
    fn target(&mut self, place: &Place, read: bool, write: bool) {
        if let Place::Field { target, receiver } = place {
            self.field(target, read, write);
            self.receiver(receiver);
        } else {
            visit::walk_place(self, place);
        }
    }
    fn follow(&mut self) -> bool {
        let mut seen: HashSet<FunctionId> = HashSet::default();
        while let Some(id) = self.pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            // A function that is not in the program is outside what this can read.
            let Some(function) = self.functions.get(&id) else {
                return false;
            };
            visit::function(self, function);
        }
        !self.escapes
    }
}

impl Visit for Reach<'_> {
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::This => self.escapes = true,
            ExprKind::Get { target, receiver } => {
                self.field(target, true, false);
                self.receiver(receiver);
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                self.target(target, *operator != AssignmentOperator::Assign, true);
                self.expr(value);
            }
            ExprKind::Update { target, .. } => self.target(target, true, true),
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                if let CallTarget::Project { function, .. } = target {
                    self.pending.push(*function);
                }
                self.receiver(receiver);
                for argument in arguments {
                    self.expr(argument);
                }
            }
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                ..
            } => {
                self.pending.push(*function);
                visit::walk_expr(self, expression);
            }
            _ => visit::walk_expr(self, expression),
        }
    }
    fn place(&mut self, place: &Place) {
        self.target(place, true, true);
    }
}

/// The fields of objects that `root` and every project function it can reach read or write, or
/// `None` when the receiver can leave through anything but a field access or a call on it (a
/// value use of `this`), where the reach of the code cannot be listed.
///
/// Why every field and not the receiver's: a function reached through another object's method
/// names fields of that object, which are other identities than the receiver's pending ones, so
/// the larger set costs nothing and needs no alias reasoning.
pub fn field_reach_of_function(
    functions: &HashMap<FunctionId, Function>,
    root: FunctionId,
) -> Option<FieldReach> {
    let mut reach = Reach {
        functions,
        reach: FieldReach::default(),
        escapes: false,
        pending: vec![root],
    };
    reach.follow().then_some(reach.reach)
}

/// The same for one expression and what it calls.
pub fn field_reach_of_expression(
    functions: &HashMap<FunctionId, Function>,
    expression: &Expr,
) -> Option<FieldReach> {
    let mut reach = Reach {
        functions,
        reach: FieldReach::default(),
        escapes: false,
        pending: Vec::new(),
    };
    reach.expr(expression);
    reach.follow().then_some(reach.reach)
}
