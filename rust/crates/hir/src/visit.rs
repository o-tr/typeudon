//! Exhaustive, order-preserving traversal for context-independent IR analyses.
//! This visits dead branches too; flow-sensitive passes supply their own state.
use super::*;

pub trait Visit {
    fn expr(&mut self, expr: &Expr) {
        walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &Place) {
        walk_place(self, place);
    }
}
/// Collects explicit project call targets in traversal order. The caller chooses
/// the roots and whether the collection preserves duplicate targets.
pub struct ExplicitProjectCalls<'a, C>(pub &'a mut C);

impl<C: Extend<FunctionId>> Visit for ExplicitProjectCalls<'_, C> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(function) = crate::actions::explicit_project_call(expr) {
            self.0.extend(std::iter::once(function));
        }
        walk_expr(self, expr);
    }
}

pub fn program(visitor: &mut impl Visit, program: &Program) {
    initializers(visitor, program);
    for function in program.functions.values() {
        self::function(visitor, function);
    }
}

/// Entry roots and every function the call graph reaches from them.
pub fn reachable_program(
    visitor: &mut impl Visit,
    program: &Program,
    entry_reachable: impl Fn(FunctionId) -> bool,
) {
    initializers(visitor, program);
    for function in program.functions.values() {
        if program.is_entry(function.id) || entry_reachable(function.id) {
            self::function(visitor, function);
        }
    }
}

/// A storage root considered before an entry invokes its wrapper. A persistent object without an
/// explicit expression still allocates its implicit Ready layout. Scalar heap literals and the
/// metadata of nested Ready shapes are not separate entry initializers.
#[derive(Clone, Copy)]
pub enum EntryInitializer<'p> {
    Module(&'p Declaration),
    RuntimeField { field: FieldId, value: &'p Expr },
    Persistent(&'p PersistentObject),
}

impl<'p> EntryInitializer<'p> {
    pub fn expression(self) -> Option<&'p Expr> {
        match self {
            Self::Module(declaration) => Some(&declaration.initializer),
            Self::RuntimeField { value, .. } => Some(value),
            Self::Persistent(field) => field.initializer.as_ref(),
        }
    }
}

pub(crate) fn module_initializers(program: &Program) -> impl Iterator<Item = EntryInitializer<'_>> {
    program.modules.iter().map(EntryInitializer::Module)
}

pub(crate) fn field_initializers(program: &Program) -> impl Iterator<Item = EntryInitializer<'_>> {
    let runtime_fields = program
        .fields
        .iter()
        .filter_map(|field| match &field.initializer {
            FieldInitializer::Runtime(value) => Some(EntryInitializer::RuntimeField {
                field: field.identity,
                value,
            }),
            _ => None,
        });
    runtime_fields.chain(
        program
            .objects
            .persistent
            .iter()
            .map(EntryInitializer::Persistent),
    )
}

pub fn entry_initializers(program: &Program) -> impl Iterator<Item = EntryInitializer<'_>> {
    module_initializers(program).chain(field_initializers(program))
}

/// The explicit initializer expressions outside a function body.
pub fn initializers(visitor: &mut impl Visit, program: &Program) {
    for value in entry_initializers(program).filter_map(EntryInitializer::expression) {
        visitor.expr(value);
    }
}

/// Field initializers and parameter defaults, in the shared function traversal order.
pub fn function_initializers(function: &Function) -> impl Iterator<Item = &Expr> {
    function
        .object_fields
        .iter()
        .flatten()
        .filter_map(|field| field.initializer.as_ref())
        .chain(
            function
                .parameters
                .iter()
                .filter_map(|parameter| match &parameter.initialization {
                    ParameterInit::Default(value) => Some(value),
                    _ => None,
                }),
        )
}

/// The parts of a function that run when it is called: field initializers, parameter defaults and
/// the body.
pub fn function(visitor: &mut impl Visit, function: &Function) {
    for value in function_initializers(function) {
        visitor.expr(value);
    }
    for statement in &function.body.statements {
        visitor.stmt(statement);
    }
}
/// The immediate children of a HIR node, in traversal order. Borrowing the original HIR
/// lets a client retain the traversal as a transfer program without cloning the nodes.
pub enum Child<'p> {
    Expr(&'p Expr),
    Stmt(&'p Stmt),
    Place(&'p Place),
}

fn visit_child<V: Visit + ?Sized>(visitor: &mut V, child: Child<'_>) {
    match child {
        Child::Expr(expr) => visitor.expr(expr),
        Child::Stmt(stmt) => visitor.stmt(stmt),
        Child::Place(place) => visitor.place(place),
    }
}

pub fn walk_stmt<V: Visit + ?Sized>(visitor: &mut V, stmt: &Stmt) {
    for_each_stmt_child(stmt, |child| visit_child(visitor, child));
}

/// The direct lexical statement lists owned by this statement (without
/// merging the alternatives of a try or switch). A caller owns any control
/// or effect proof it makes for a list; this only exposes the written order.
pub fn for_each_direct_sequence<'p>(stmt: &'p Stmt, mut sequence: impl FnMut(&'p [Stmt])) {
    match &stmt.kind {
        StmtKind::Block(block) => sequence(&block.statements),
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => {
            for block in std::iter::once(body).chain(catch).chain(finalizer) {
                sequence(&block.statements);
            }
        }
        StmtKind::Switch { cases, .. } => {
            for case in cases {
                sequence(&case.body);
            }
        }
        StmtKind::Declare(_)
        | StmtKind::Eval(_)
        | StmtKind::Empty
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::DoWhile { .. }
        | StmtKind::For { .. }
        | StmtKind::ForOf { .. }
        | StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Return(_)
        | StmtKind::Throw(_) => {}
    }
}

pub fn for_each_stmt_child<'p>(stmt: &'p Stmt, mut child: impl FnMut(Child<'p>)) {
    match &stmt.kind {
        StmtKind::Block(block) => {
            for s in &block.statements {
                child(Child::Stmt(s));
            }
        }
        StmtKind::Declare(ds) => {
            for d in ds {
                child(Child::Expr(&d.initializer));
            }
        }
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => {
            for block in std::iter::once(body).chain(catch).chain(finalizer) {
                for statement in &block.statements {
                    child(Child::Stmt(statement));
                }
            }
        }
        StmtKind::Throw(value) | StmtKind::Eval(value) => child(Child::Expr(value)),
        StmtKind::Return(value) => {
            if let Some(value) = value {
                child(Child::Expr(value));
            }
        }
        StmtKind::If { test, yes, no } => {
            child(Child::Expr(test));
            child(Child::Stmt(yes));
            if let Some(no) = no {
                child(Child::Stmt(no));
            }
        }
        StmtKind::While { test, body } => {
            child(Child::Expr(test));
            child(Child::Stmt(body));
        }
        StmtKind::DoWhile { body, test } => {
            child(Child::Stmt(body));
            child(Child::Expr(test));
        }
        StmtKind::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(init) = init {
                match init {
                    ForInit::Declarations(ds) => {
                        for d in ds {
                            child(Child::Expr(&d.initializer));
                        }
                    }
                    ForInit::Expression(value) => child(Child::Expr(value)),
                }
            }
            if let Some(test) = test {
                child(Child::Expr(test));
            }
            child(Child::Stmt(body));
            if let Some(update) = update {
                child(Child::Expr(update));
            }
        }
        StmtKind::ForOf { iterable, body, .. } => {
            child(Child::Expr(iterable));
            child(Child::Stmt(body));
        }
        StmtKind::Switch {
            discriminant,
            cases,
        } => {
            child(Child::Expr(discriminant));
            for case in cases {
                if let Some(test) = &case.test {
                    child(Child::Expr(test));
                }
                for statement in &case.body {
                    child(Child::Stmt(statement));
                }
            }
        }
        StmtKind::Empty | StmtKind::Break | StmtKind::Continue => {}
    }
}
/// The statements directly nested in `stmt`, in the order `walk_stmt` visits them. Statements
/// inside expressions (promise handler blocks) are not included.
pub fn child_statements(stmt: &Stmt) -> Vec<&Stmt> {
    match &stmt.kind {
        StmtKind::Block(block) => block.statements.iter().collect(),
        StmtKind::Try {
            body,
            catch,
            finalizer,
            ..
        } => std::iter::once(body)
            .chain(catch)
            .chain(finalizer)
            .flat_map(|block| &block.statements)
            .collect(),
        StmtKind::If { yes, no, .. } => std::iter::once(&**yes).chain(no.as_deref()).collect(),
        StmtKind::While { body, .. }
        | StmtKind::DoWhile { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::ForOf { body, .. } => vec![&**body],
        StmtKind::Switch { cases, .. } => cases.iter().flat_map(|case| &case.body).collect(),
        StmtKind::Declare(_)
        | StmtKind::Throw(_)
        | StmtKind::Eval(_)
        | StmtKind::Return(_)
        | StmtKind::Empty
        | StmtKind::Break
        | StmtKind::Continue => Vec::new(),
    }
}
pub fn walk_place<V: Visit + ?Sized>(visitor: &mut V, place: &Place) {
    for_each_place_child(place, |child| visit_child(visitor, child));
}

pub fn for_each_place_child<'p>(place: &'p Place, mut child: impl FnMut(Child<'p>)) {
    match place {
        Place::Field { receiver, .. } => {
            if let Some(receiver) = receiver {
                child(Child::Expr(receiver));
            }
        }
        Place::Index { array, index } => {
            child(Child::Expr(array));
            child(Child::Expr(index));
        }
        Place::Local(_) | Place::Module(_) => {}
    }
}
pub fn walk_expr<V: Visit + ?Sized>(visitor: &mut V, expr: &Expr) {
    for_each_expr_child(expr, |child| visit_child(visitor, child));
}

pub fn for_each_expr_child<'p>(expr: &'p Expr, mut child: impl FnMut(Child<'p>)) {
    match &expr.kind {
        ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_) => {}
        ExprKind::Await(argument) | ExprKind::Unary { argument, .. } => {
            child(Child::Expr(argument))
        }
        ExprKind::SetCaughtScalar { value, .. }
        | ExprKind::ViewUpcast { value, .. }
        | ExprKind::ViewDowncast { value, .. }
        | ExprKind::MixedNarrow { value, .. }
        | ExprKind::NumberText { value, .. }
        | ExprKind::ViewIs { value, .. } => child(Child::Expr(value)),
        ExprKind::Binary { left, right, .. } | ExprKind::Logical { left, right, .. } => {
            child(Child::Expr(left));
            child(Child::Expr(right));
        }
        ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } => {
            child(Child::Expr(promise));
            for handler in [fulfilled, rejected].into_iter().flatten() {
                match &handler.body {
                    PromiseHandlerBody::Expression(value) => child(Child::Expr(value)),
                    PromiseHandlerBody::Block(block) => {
                        for statement in &block.statements {
                            child(Child::Stmt(statement));
                        }
                    }
                }
            }
        }
        ExprKind::Conditional { test, yes, no } => {
            child(Child::Expr(test));
            child(Child::Expr(yes));
            child(Child::Expr(no));
        }
        ExprKind::Assign { target, value, .. } => {
            child(Child::Place(target));
            child(Child::Expr(value));
        }
        ExprKind::Update { target, .. } => child(Child::Place(target)),
        ExprKind::Call {
            receiver,
            arguments,
            ..
        } => {
            if let Some(receiver) = receiver {
                child(Child::Expr(receiver));
            }
            for argument in arguments {
                child(Child::Expr(argument));
            }
        }
        ExprKind::New { arguments, .. } => {
            for argument in arguments {
                child(Child::Expr(argument));
            }
        }
        ExprKind::Get { receiver, .. } => {
            if let Some(receiver) = receiver {
                child(Child::Expr(receiver));
            }
        }
        ExprKind::Index(crate::IndexRead { array, index, .. }) => {
            child(Child::Expr(array));
            child(Child::Expr(index));
        }
        ExprKind::Record { fields, .. } => {
            for field in fields {
                child(Child::Expr(field.value()));
            }
        }
        ExprKind::Array { items, .. } => {
            for item in items {
                match item {
                    ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                        child(Child::Expr(value));
                    }
                    ArrayItem::Guarded { test, value, .. } => {
                        child(Child::Expr(test));
                        child(Child::Expr(value));
                    }
                }
            }
        }
        ExprKind::Template { expressions, .. } => {
            for value in expressions {
                child(Child::Expr(value));
            }
        }
    }
}

/// Whether evaluating this expression node itself may execute program code from outside the
/// known call graph. A traversal checks this for operands as well as the containing expression.
/// Built-in properties such as array length do not enter external code.
pub fn expr_leaves_call_graph(expr: &Expr) -> bool {
    outside_code(expr).is_some()
}

/// The part of `expr_leaves_call_graph` that can run program code before the expression is done:
/// an external member that may raise an event inside the call.
pub fn expr_runs_outside_code_inside_it(expr: &Expr) -> bool {
    outside_code(expr) == Some(OutsideCode::Inside)
}

/// When code outside the call graph runs.
#[derive(PartialEq, Eq)]
enum OutsideCode {
    /// Before the expression is done.
    Inside,
    /// Afterwards, as what an await or a reaction runs does.
    Later,
}

fn outside_code(expr: &Expr) -> Option<OutsideCode> {
    match &expr.kind {
        ExprKind::Await(_) | ExprKind::PromiseThen { .. } => Some(OutsideCode::Later),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PropagateCompletion),
            ..
        } => Some(OutsideCode::Later),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
            ..
        }
        | ExprKind::Get {
            target: FieldTarget::Native(NativeMember::External(member)),
            ..
        }
        | ExprKind::New {
            target: NewTarget::Native(NativeConstructor::External(member)),
            ..
        } => (!member.runs_no_program_code).then_some(OutsideCode::Inside),
        _ => None,
    }
}

/// Whether writing this place can run code not named by the call graph.
pub fn place_leaves_call_graph(place: &Place) -> bool {
    matches!(
        place,
        Place::Field {
            target: FieldTarget::Native(NativeMember::External(_)),
            ..
        }
    )
}

/// Whether the function can run other code of the program outside the call graph while an
/// instance is alive: a promise reaction or an await runs after the function returns, and an
/// external member (a host method, property or constructor) that the extern catalog does not
/// establish as running no program code, or the completion of a call into another behaviour, can
/// synchronously raise an event of this behaviour. Checked in the body, the
/// field initializers and the parameter defaults.
///
/// Why external members only: the other host operations (arrays, strings, Math, conversions, Map,
/// `Debug.Log`) are library code that never calls back into a behaviour.
pub fn leaves_call_graph(function: &Function) -> bool {
    let mut leaves = Leaves(false);
    self::function(&mut leaves, function);
    leaves.0
}

/// The same external entrance proof for initializers outside a named function, including
/// latent Ready shape initializers. The caller separately follows their indexed call edges.
pub fn initializers_leave_call_graph(program: &Program) -> bool {
    let mut leaves = Leaves(false);
    initializers(&mut leaves, program);
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                leaves.expr(value);
            }
        }
    }
    leaves.0
}

struct Leaves(bool);
impl Visit for Leaves {
    fn expr(&mut self, expr: &Expr) {
        self.0 |= expr_leaves_call_graph(expr);
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        self.0 |= place_leaves_call_graph(place);
        visit::walk_place(self, place);
    }
}
