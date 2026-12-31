//! Whether some array may be given what an element read gave.
//!
//! An element read can find nothing, and the value can be moved through locals, fields, parameters
//! and returns before an array takes it. This follows those moves, flow-insensitively, from the reads
//! to the arrays. A value the presence walk proved present at its use ends the path there.
use crate::array_kinds::{Kind, Kinds, copy_sources};
use crate::hir::{visit, visit::Visit, *};
use crate::host_effects::{ResultKind, host_effect};
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Cell {
    Binding(BindingId),
    Field(FieldId),
    Return(FunctionId),
}

/// Where a value can come from.
#[derive(Default)]
struct Origin {
    /// From a read, or from a place this does not follow.
    read: bool,
    cells: Vec<Cell>,
}

/// Whether an array may be given an element read that nothing proves finds one: by an index store, as
/// an item of a literal, or as an operand a host call puts into its receiver or into the copy it
/// answers. Why no other value that may be `undefined`: its own type says so, and the array layout
/// follows it to the arrays it enters. The type of an element read leaves out that it may find nothing.
/// `live` leaves out the functions nothing can run. `inside` names the reads placed inside their
/// array: such a read can only hand on a hole, which the layout and the record of growth follow. The
/// variable of a `for...of` over an array is such a read too. A typed array holds a number at every
/// position, so neither its walk nor an index store into it counts.
pub(super) fn enter_an_array(
    program: &Program,
    present: &HashSet<ExprId>,
    inside: &dyn Fn(Option<FunctionId>, &IndexRead) -> bool,
    live: &HashSet<FunctionId>,
) -> bool {
    let mut walk = Walk {
        program,
        kinds: Kinds::new(program),
        present,
        inside,
        function: None,
        tainted: Vec::new(),
        edges: HashMap::default(),
        elements: Vec::new(),
    };
    for declaration in &program.modules {
        walk.flow(
            Cell::Binding(declaration.binding.id),
            &declaration.initializer,
        );
    }
    for field in &program.fields {
        if let FieldInitializer::Runtime(value) = &field.initializer {
            walk.flow(Cell::Field(field.identity), value);
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            walk.flow(Cell::Field(field.identity), value);
        }
    }
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                walk.flow(Cell::Field(field.identity), value);
            }
        }
    }
    visit::initializers(&mut walk, program);
    for function in program.functions.values().filter(|f| live.contains(&f.id)) {
        walk.function = Some(function.id);
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                walk.flow(Cell::Binding(parameter.binding), value);
            }
        }
        for field in function.object_fields.iter().flatten() {
            if let Some(value) = &field.initializer {
                walk.flow(Cell::Field(field.identity), value);
            }
        }
        visit::function(&mut walk, function);
    }
    walk.solve()
}

struct Walk<'a> {
    program: &'a Program,
    kinds: Kinds,
    present: &'a HashSet<ExprId>,
    inside: &'a dyn Fn(Option<FunctionId>, &IndexRead) -> bool,
    function: Option<FunctionId>,
    tainted: Vec<Cell>,
    /// The cells each cell's value moves into.
    edges: HashMap<Cell, Vec<Cell>>,
    /// Where the values given to arrays come from.
    elements: Vec<Origin>,
}

/// Whether the engine itself makes this value: a number, string or boolean that never was in an array
/// of the program. Where the engine may leave it out, its declared type says so.
fn engine_scalar(member: NativeMember) -> bool {
    matches!(member, NativeMember::External(member)
        if matches!(member.result().and_then(|ty| ty.payload), Some(PayloadKind::Scalar(_))))
}

impl Walk<'_> {
    fn origin(&self, value: &Expr, origin: &mut Origin) {
        if self.present.contains(&value.id) {
            return;
        }
        match &value.kind {
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                origin.cells.push(Cell::Binding(*binding));
            }
            ExprKind::Get {
                target: FieldTarget::Behavior(field) | FieldTarget::Object { field, .. },
                ..
            } => origin.cells.push(Cell::Field(*field)),
            ExprKind::Get {
                target:
                    FieldTarget::ArrayLength
                    | FieldTarget::StringLength
                    | FieldTarget::MapSize(_)
                    | FieldTarget::ObjectPresence { .. },
                ..
            } => {}
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => origin.cells.push(Cell::Return(*function)),
            ExprKind::Conditional { yes, no, .. } => {
                self.origin(yes, origin);
                self.origin(no, origin);
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                // `??` and `||` answer their left side only where it is present.
                if *operator == LogicalOperator::And {
                    self.origin(left, origin);
                }
                self.origin(right, origin);
            }
            ExprKind::Assign {
                operator, value, ..
            } => {
                if *operator == AssignmentOperator::Assign
                    || operator.to_logical_operator().is_some()
                {
                    self.origin(value, origin);
                    // `&&=` answers what its place holds where that is absent.
                    origin.read |= *operator == AssignmentOperator::LogicalAnd;
                }
            }
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. }
            | ExprKind::SetCaughtScalar { value, .. } => self.origin(value, origin),
            // A call's promise resolves with what its function returns.
            ExprKind::Await(promise) => match &promise.kind {
                ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    ..
                } => origin.cells.push(Cell::Return(*function)),
                _ => origin.read = true,
            },
            ExprKind::Get {
                target: FieldTarget::Native(member),
                ..
            }
            | ExprKind::Call {
                target: CallTarget::Host(HostCall::Native(member)),
                ..
            } => origin.read |= !engine_scalar(*member),
            ExprKind::Call {
                target: CallTarget::Host(host),
                ..
            } => {
                origin.read |= matches!(
                    host_effect(host).result,
                    ResultKind::Element | ResultKind::Unknown
                );
            }
            ExprKind::Index(read) => origin.read |= !(self.inside)(self.function, read),
            // A caught value may be a thrown element read.
            ExprKind::Caught(_)
            | ExprKind::Get {
                target: FieldTarget::Builtin(_),
                ..
            } => origin.read = true,
            // What these compute is no element of an array.
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Update { .. }
            | ExprKind::Template { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::New { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::PromiseThen { .. }
            | ExprKind::CaughtIsError(_)
            | ExprKind::ViewIs { .. } => {}
        }
    }
    fn flow(&mut self, into: Cell, value: &Expr) {
        let mut origin = Origin::default();
        self.origin(value, &mut origin);
        if origin.read {
            self.tainted.push(into);
        }
        for cell in origin.cells {
            self.edges.entry(cell).or_default().push(into);
        }
    }
    fn element(&mut self, value: &Expr) {
        let mut origin = Origin::default();
        self.origin(value, &mut origin);
        if origin.read || !origin.cells.is_empty() {
            self.elements.push(origin);
        }
    }
    fn arguments(&mut self, function: FunctionId, arguments: &[Expr]) {
        let Some(callee) = self.program.functions.get(&function) else {
            return;
        };
        for (parameter, argument) in callee.parameters.iter().zip(arguments) {
            self.flow(Cell::Binding(parameter.binding), argument);
        }
    }
    fn solve(mut self) -> bool {
        let mut reached = HashSet::default();
        while let Some(cell) = self.tainted.pop() {
            if reached.insert(cell)
                && let Some(next) = self.edges.get(&cell)
            {
                self.tainted.extend_from_slice(next);
            }
        }
        self.elements
            .iter()
            .any(|origin| origin.read || origin.cells.iter().any(|cell| reached.contains(cell)))
    }
}

impl Visit for Walk<'_> {
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.flow(
                        Cell::Binding(declaration.binding.id),
                        &declaration.initializer,
                    );
                }
            }
            StmtKind::ForOf {
                binding, iterable, ..
            } => {
                if !matches!(self.kinds.expr(iterable), Kind::Array(_) | Kind::Typed) {
                    self.tainted.push(Cell::Binding(binding.id));
                }
            }
            StmtKind::Return(value) => {
                if let (Some(function), Some(value)) = (self.function, value) {
                    self.flow(Cell::Return(function), value);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, statement);
    }
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Assign {
                target,
                operator,
                value,
            } if *operator == AssignmentOperator::Assign
                || operator.to_logical_operator().is_some() =>
            {
                match target {
                    Place::Local(binding) | Place::Module(binding) => {
                        self.flow(Cell::Binding(*binding), value);
                    }
                    Place::Index { array, .. } => {
                        if self.kinds.expr(array) != Kind::Typed {
                            self.element(value);
                        }
                    }
                    Place::Field {
                        target: FieldTarget::Behavior(field) | FieldTarget::Object { field, .. },
                        ..
                    } => self.flow(Cell::Field(*field), value),
                    Place::Field { .. } => {}
                }
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } => {
                for value in host_effect(host).receiver_elements.operands(arguments) {
                    self.element(value);
                }
                if let Some(copy) = receiver
                    .as_deref()
                    .and_then(|receiver| copy_sources(&self.kinds, host, receiver, arguments))
                {
                    for value in copy.appended() {
                        self.element(value);
                    }
                }
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Guarded { value, .. } => {
                            self.element(value);
                        }
                        // The holes of the array it spreads were left by a store or a value
                        // that is counted where it entered that array.
                        ArrayItem::Spread(_) => {}
                    }
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => self.arguments(*function, arguments),
            ExprKind::Record { fields, .. } => {
                for item in fields {
                    match item {
                        RecordItem::Field(field, value) => self.flow(Cell::Field(*field), value),
                        RecordItem::Presence(..) => {}
                        RecordItem::Spread { fields, .. } => {
                            for (from, to) in fields {
                                self.edges
                                    .entry(Cell::Field(*from))
                                    .or_default()
                                    .push(Cell::Field(*to));
                            }
                        }
                    }
                }
            }
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in fulfilled.iter().chain(rejected) {
                    for parameter in &handler.parameters {
                        self.tainted.push(Cell::Binding(parameter.id));
                    }
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expression);
    }
}
