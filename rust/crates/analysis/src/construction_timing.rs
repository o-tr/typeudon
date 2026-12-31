//! Whether a behaviour constructor gives the same result when it runs at the first entry as when
//! it runs at construction.
//!
//! Unity builds a behaviour before any event, and the Inspector's values arrive after the
//! constructor. Lowering runs the constructor at the first entry instead, so the body may not
//! read or write what the host, another behaviour or a later event can change in between: the
//! Inspector's and synced fields, state of the engine, the clock and the random source, output,
//! and module variables that are not constants. The functions the body reaches count too.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{ArgSet, Length, host_effect};
use typeudon_hir::{HashMap, HashSet};

/// Why `construct`, a behaviour constructor, would see or do something else at the first entry
/// than at construction, if it would.
pub fn sensitive(program: &Program, construct: FunctionId) -> Option<String> {
    sensitive_from(program, vec![construct], None)
}

/// The same timing proof for an entire initializer, including evaluated constructor arguments.
pub fn sensitive_expression(program: &Program, initializer: &Expr) -> Option<String> {
    sensitive_from(program, Vec::new(), Some(initializer))
}

fn sensitive_from(
    program: &Program,
    mut pending: Vec<FunctionId>,
    initializer: Option<&Expr>,
) -> Option<String> {
    let shared: HashSet<FieldId> = program
        .fields
        .iter()
        .filter(|field| field.host_writable())
        .map(|field| field.identity)
        .collect();
    let changed = tables_that_change(program);
    let constants: HashMap<BindingId, bool> = program
        .modules
        .iter()
        .map(|declaration| {
            (
                declaration.binding.id,
                !declaration.binding.mutable
                    && (constant(&declaration.initializer)
                        || (flat_table(&declaration.initializer)
                            && !changed.contains(&declaration.binding.id))),
            )
        })
        .collect();
    let mut scan = Scan {
        shared: &shared,
        constants: &constants,
        constructors: &program.objects.constructors,
        reason: None,
        calls: Vec::new(),
    };
    // The program is not complete yet, so its call graph is not built: the functions are followed
    // from the calls the bodies make.
    let mut dispatchers: HashSet<FunctionId> = HashSet::default();
    let mut implementations: Vec<FunctionId> = Vec::new();
    for view in program.objects.views.values() {
        for member in view.members.values() {
            match member {
                ViewMember::Field { get, set, .. } => {
                    dispatchers.extend(std::iter::once(*get).chain(*set));
                }
                ViewMember::Method {
                    function, present, ..
                } => {
                    dispatchers.insert(*function);
                    dispatchers.extend(*present);
                }
            }
        }
        for target in view
            .implementations
            .values()
            .flat_map(|members| members.values())
        {
            match target {
                ViewTarget::Field(_) | ViewTarget::FieldCall(_) | ViewTarget::Absent => {}
                ViewTarget::Method(function)
                | ViewTarget::Getter(function)
                | ViewTarget::Setter(function) => {
                    implementations.push(*function);
                }
                ViewTarget::Accessors { getter, setter } => {
                    implementations.extend([*getter, *setter])
                }
            }
        }
    }
    let mut seen: HashSet<FunctionId> = HashSet::default();
    if let Some(initializer) = initializer {
        scan.expr(initializer);
        pending.append(&mut scan.calls);
    }
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(function) = program.functions.get(&id) else {
            // A call through a view names a dispatcher that is written later: any function an
            // implementation of a view gives it may run.
            if dispatchers.contains(&id) {
                pending.extend(implementations.iter().copied());
            } else {
                scan.refuse("a function that is not part of the program");
                break;
            }
            continue;
        };
        visit::function(&mut scan, function);
        pending.append(&mut scan.calls);
    }
    scan.reason
}

/// A value computed from literals alone: nothing can change it between construction and the first
/// event.
fn constant(expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::Literal(_) => true,
        ExprKind::Unary { argument, .. } => constant(argument),
        ExprKind::Binary { left, right, .. } => constant(left) && constant(right),
        _ => false,
    }
}

/// An array or record of constants, whose elements nothing changes unless the program stores
/// into it or lets it out of its reads.
fn flat_table(expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::Array { items, .. } => items
            .iter()
            .all(|item| matches!(item, ArrayItem::Element(element) if constant(element))),
        ExprKind::Record { fields, .. } => fields
            .iter()
            .all(|item| matches!(item, RecordItem::Field(_, value) if constant(value))),
        _ => false,
    }
}

/// The module variables that some function uses other than by reading an element or a field,
/// or by a call that only reads: such a use may store into the table, or keep it for a later store.
fn tables_that_change(program: &Program) -> HashSet<BindingId> {
    #[derive(Default)]
    struct Uses {
        all: HashMap<BindingId, usize>,
        reads: HashMap<BindingId, usize>,
    }
    impl Uses {
        fn read(&mut self, expression: &Expr) {
            if let ExprKind::Module(binding) = &expression.kind {
                *self.reads.entry(*binding).or_default() += 1;
            }
        }
    }
    impl Visit for Uses {
        fn expr(&mut self, expression: &Expr) {
            match &expression.kind {
                ExprKind::Module(binding) => *self.all.entry(*binding).or_default() += 1,
                ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => self.read(array),
                ExprKind::Record { fields, .. } => {
                    for item in fields {
                        if let RecordItem::Spread { value, .. } = item {
                            self.read(value);
                        }
                    }
                }
                ExprKind::Array { items, .. } => {
                    for item in items {
                        if let ArrayItem::Spread(value) = item {
                            self.read(value);
                        }
                    }
                }
                ExprKind::Get {
                    receiver: Some(receiver),
                    ..
                } => self.read(receiver),
                ExprKind::Call {
                    target: CallTarget::Host(call),
                    receiver,
                    arguments,
                } if is_read_only(call) => {
                    receiver
                        .iter()
                        .map(|value| &**value)
                        .chain(arguments)
                        .for_each(|value| self.read(value));
                }
                _ => {}
            }
            visit::walk_expr(self, expression);
        }
        fn stmt(&mut self, statement: &Stmt) {
            if let StmtKind::ForOf { iterable, .. } = &statement.kind {
                self.read(iterable);
            }
            visit::walk_stmt(self, statement);
        }
        fn place(&mut self, place: &Place) {
            if let Place::Module(binding) = place {
                *self.all.entry(*binding).or_default() += 2;
            }
            visit::walk_place(self, place);
        }
    }
    let mut uses = Uses::default();
    visit::program(&mut uses, program);
    uses.all
        .into_iter()
        .filter(|(binding, all)| uses.reads.get(binding).copied().unwrap_or(0) != *all)
        .map(|(binding, _)| binding)
        .collect()
}

/// A call that only reads its operands: it neither grows or shrinks them nor keeps one of them
/// where a later store could reach it.
fn is_read_only(call: &HostCall) -> bool {
    let effect = host_effect(call);
    effect.reads_only()
        && effect.length == Length::Same
        && !effect.retains
        && effect.stores == ArgSet::None
}

struct Scan<'p> {
    shared: &'p HashSet<FieldId>,
    constants: &'p HashMap<BindingId, bool>,
    constructors: &'p HashMap<ShapeId, FunctionId>,
    reason: Option<String>,
    calls: Vec<FunctionId>,
}
impl Scan<'_> {
    fn refuse(&mut self, reason: &str) {
        self.reason.get_or_insert_with(|| reason.to_owned());
    }
    fn field(&mut self, target: &FieldTarget, receiver: &Option<Box<Expr>>) {
        match target {
            FieldTarget::Behavior(field) if self.shared.contains(field) => self.refuse(
                "a field the Inspector or the network sets after construction (`@SerializeField`, `@UdonSynced`)",
            ),
            FieldTarget::Behavior(_) if receiver.is_some() => {
                self.refuse("a field of another behaviour, which may change before the first event");
            }
            FieldTarget::Native(_) => self.refuse("state of the engine"),
            _ => {}
        }
    }
    fn module(&mut self, binding: BindingId) {
        if !self.constants.get(&binding).copied().unwrap_or(false) {
            self.refuse(
                "a module variable that is not a constant computed from literals: it may change between construction and the first event",
            );
        }
    }
}
impl Visit for Scan<'_> {
    fn expr(&mut self, expression: &Expr) {
        if typeudon_hir::actions::suspends(expression) {
            self.refuse("an `await` or a Promise handler");
        }
        match &expression.kind {
            ExprKind::Call {
                target: CallTarget::Host(call),
                ..
            } if !host_effect(call).closed_graph_local => self.refuse(
                "a call that reads or changes state outside the program (the clock, the random source, output or the engine)",
            ),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.calls.push(*function),
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                ..
            } => self.calls.push(*function),
            ExprKind::New {
                target: NewTarget::Ready(shape),
                ..
            } => self
                .calls
                .extend(self.constructors.get(shape).copied()),
            ExprKind::Module(binding) => self.module(*binding),
            ExprKind::Get { target, receiver } => self.field(target, receiver),
            _ => {}
        }
        visit::walk_expr(self, expression);
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Module(binding) => self.module(*binding),
            Place::Field { target, receiver } => self.field(target, receiver),
            _ => {}
        }
        visit::walk_place(self, place);
    }
}

/// Why `construct`, the constructor of a class that others extend, may not run after the field
/// initializers of the classes below it, if it may not: Node runs it before them, so a call of a
/// method or an accessor on the instance would run an override of a class below with its fields
/// unset. The calls of a function it reaches are not followed: a call on the instance is refused
/// wherever it stands in the body.
pub fn calls_instance_before_subclass(
    program: &Program,
    construct: FunctionId,
) -> Option<&'static str> {
    struct Calls(bool);
    impl Visit for Calls {
        fn expr(&mut self, expression: &Expr) {
            if let ExprKind::Call {
                target:
                    CallTarget::Project {
                        kind: CallableKind::InstanceMethod,
                        ..
                    },
                receiver: None,
                ..
            } = &expression.kind
            {
                self.0 = true;
            }
            visit::walk_expr(self, expression);
        }
    }
    let mut calls = Calls(false);
    visit::function(&mut calls, program.functions.get(&construct)?);
    calls.0.then_some(
        "calls a method or an accessor on the instance, which an override of a class below would run before its fields are initialized",
    )
}

/// Whether `value`, the starting value of a field that a class below a constructor body declares,
/// runs nothing that could be seen: lowering evaluates it before that body, Node after it. It may
/// build literals, collections and the objects of constructors that only store into the object
/// they build, and read what it built. Anything else (a call of project code, a host call that is
/// not pure, a read or write of a behaviour field, a module variable or the engine, a throw)
/// leaves the order of effects visible.
pub fn starting_value_runs_nothing(program: &Program, value: &Expr) -> bool {
    struct Quiet<'p> {
        constructors: &'p HashMap<ShapeId, FunctionId>,
        ok: bool,
        in_constructor: bool,
        pending: Vec<FunctionId>,
    }
    impl Visit for Quiet<'_> {
        fn expr(&mut self, expression: &Expr) {
            match &expression.kind {
                ExprKind::Literal(_)
                | ExprKind::Local(_)
                | ExprKind::Unary { .. }
                | ExprKind::Binary { .. }
                | ExprKind::Logical { .. }
                | ExprKind::Conditional { .. }
                | ExprKind::Record { .. }
                | ExprKind::Array { .. }
                | ExprKind::Template { .. }
                | ExprKind::Index(_)
                | ExprKind::Assign { .. }
                | ExprKind::Update { .. } => {}
                // `this` is the object a constructor builds; in the value itself it is the behaviour.
                ExprKind::This => self.ok &= self.in_constructor,
                ExprKind::Get { target, .. } => {
                    self.ok &= !matches!(target, FieldTarget::Behavior(_) | FieldTarget::Native(_));
                }
                ExprKind::Call {
                    target: CallTarget::Host(call),
                    ..
                } => {
                    // Why `closed_graph_local` too: a pure read of the clock or the random source
                    // still answers differently before the constructor body than after it.
                    let effect = host_effect(call);
                    self.ok &= effect.pure() && effect.closed_graph_local;
                }
                // A call on `this` in a constructor runs a method of the object it builds, as
                // `super(...)` runs the base constructor: its body is checked like the constructor's.
                ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    receiver: Some(receiver),
                    ..
                } if self.in_constructor && matches!(receiver.kind, ExprKind::This) => {
                    self.pending.push(*function)
                }
                ExprKind::New { target, .. } => match target {
                    NewTarget::Constructor { function, .. } => self.pending.push(*function),
                    NewTarget::Ready(shape) => {
                        self.pending.extend(self.constructors.get(shape).copied())
                    }
                    NewTarget::Map(_) => {}
                    other => self.ok &= crate::effects::fresh(other),
                },
                _ => self.ok = false,
            }
            visit::walk_expr(self, expression);
        }
        fn stmt(&mut self, statement: &Stmt) {
            if matches!(statement.kind, StmtKind::Throw(_) | StmtKind::Try { .. }) {
                self.ok = false;
            }
            visit::walk_stmt(self, statement);
        }
        fn place(&mut self, place: &Place) {
            // A store goes to a local or to the object the constructor builds: an object that the
            // class below constructs is fresh, so no other code can have it yet.
            self.ok &= match place {
                Place::Local(_) | Place::Index { .. } => true,
                Place::Field { target, receiver } => {
                    receiver.is_none() && matches!(target, FieldTarget::Object { .. })
                }
                Place::Module(_) => false,
            };
            visit::walk_place(self, place);
        }
    }
    let mut quiet = Quiet {
        constructors: &program.objects.constructors,
        ok: true,
        in_constructor: false,
        pending: Vec::new(),
    };
    quiet.expr(value);
    quiet.in_constructor = true;
    let mut seen: HashSet<FunctionId> = HashSet::default();
    while quiet.ok
        && let Some(id) = quiet.pending.pop()
    {
        if !seen.insert(id) {
            continue;
        }
        match program.functions.get(&id) {
            Some(function) => visit::function(&mut quiet, function),
            None => quiet.ok = false,
        }
    }
    quiet.ok
}
