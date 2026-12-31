//! `then` and `catch` whose Promise is used as a value become a started async function.
//!
//! The identity this pass rests on, for a Promise `p` that settles with `v` or rejects with `e`:
//!
//! ```text
//! p.then(f)     ==  start(async (p, ...caps) => { const v = await p; return f(v); })
//! p.then(f, g)  ==  start(async (p, ...caps) => { let v; try { v = await p; } catch (e) { return g(e); } return f(v); })
//! p.catch(g)    ==  start(async (p, ...caps) => { try { return await p; } catch (e) { return g(e); } })
//! ```
//!
//! Both sides run `f` or `g` in the job that follows the settlement of `p`, settle the derived
//! Promise with what the handler returns (a handler that throws rejects it) and take the same
//! number of jobs when the handler returns a Promise (the adoption of an async function's
//! `return cell`).
//!
//! The receiver becomes a Promise cell argument, the captures become arguments (a capture is an
//! immutable scalar, so a snapshot is the binding), and the expression becomes the started cell,
//! which every existing cell path awaits, stores, passes and returns. Directly under `await` the
//! call is awaited itself, which takes the same one job after the settlement as awaiting the cell.
//!
//! An async arrow handler is first made a function (`async_handlers`).
//!
//! A handler that only throws settles the derived Promise with no value, so it agrees with any
//! result of the other one.
//!
//! What stays as written, for the backend to admit as a statement or refuse: a `then` that is the
//! whole expression statement (and the chain it hangs on), a receiver that is not a project async
//! call, a held Promise cell or `Promise.resolve`, handlers that capture `this` outside a
//! behaviour method, an object method or a getter (in a constructor the object is not complete),
//! or a catch binding of the enclosing function, handlers whose result types the one result of the
//! derived Promise does not describe. An async function's `return` of a `then` inside `try` is not
//! rewritten here either: the frontend has already turned it into a value use.
use super::split_entries::Next;
use anyhow::{Error, Result, anyhow};
use typeudon_hir::actions::{read_member_mut, written_member_mut};
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

mod async_handlers;
mod packet_rejection;
mod then_plan;
use then_plan::returns_promise;
pub use then_plan::{
    Feed, ThenPlan, ThenStep, feed, handler_result_fits, may_return_promise, then_plan,
};

/// Request the actual source domain of a read-only rejection that selects the
/// same reason at its normal returns. A receipt, not this selection, proves a cell.
pub fn read_only_rejection_adoption_binding(handler: &PromiseHandler) -> Option<BindingId> {
    read_only_rejection_claim(handler).map(|(binding, _)| binding)
}

/// The checked ordinary result, if one was claimed by a selected read-only
/// return. It is a request, not evidence of the actual rejection payload.
pub fn read_only_rejection_claim(
    handler: &PromiseHandler,
) -> Option<(BindingId, Option<ValueType>)> {
    let (binding, _) = then_plan::read_only_adoption(handler)?;
    let ty = awaited(handler.return_kind);
    Some((
        binding,
        typeudon_hir::flow::ordinary_entry_carrier(ty).then_some(ty),
    ))
}

/// The actual project invocation whose result this started cell carries.
/// Neither an arbitrary cell read nor a plain project call is a started cell.
pub fn started_project_call(value: &Expr) -> Option<typeudon_hir::actions::ProjectInvocation<'_>> {
    let call = typeudon_hir::actions::call_invocation(value)?;
    match call.target {
        CallTarget::Host(HostCall::PromiseStart) => {
            typeudon_hir::actions::project_invocation(call.receiver?)
        }
        CallTarget::Host(_) | CallTarget::Project { .. } => None,
    }
}

/// The receiver of an actual physical settled-value read.
pub fn cell_read(value: &Expr) -> Option<&Expr> {
    let call = typeudon_hir::actions::call_invocation(value)?;
    match call.target {
        CallTarget::Host(HostCall::PromiseCellValue(..)) => call.receiver,
        CallTarget::Host(_) | CallTarget::Project { .. } => None,
    }
}

/// Physical read type of an already started cell. Held reads and plain calls
/// do not themselves carry a cell, even when their source types say Promise.
pub fn started_settlement(
    value: &Expr,
    signature: impl Fn(FunctionId) -> Option<ReturnKind>,
) -> Option<ValueType> {
    match &value.kind {
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseResolve(Some(ty))),
            ..
        } => Some(*ty),
        _ => signature(started_project_call(value)?.function).map(awaited),
    }
}

pub fn lift(
    program: &mut Program,
    rejection_domains: &HashMap<BindingId, RejectionEntry>,
    mut resolver_entries: ResolverEntries,
) -> Result<()> {
    let mut candidates = std::mem::take(&mut resolver_entries.candidates);
    candidates.extend(
        std::mem::take(&mut resolver_entries.read_only)
            .into_iter()
            .filter_map(|(function, bindings)| {
                bindings
                    .iter()
                    .any(|binding| rejection_domains.contains_key(binding))
                    .then_some(function)
            }),
    );
    if candidates.is_empty() {
        return Ok(());
    }
    candidates.sort();
    validate_resolver_entries(program, resolver_entries)?;
    let mut next = Next::after(program);
    let mut signatures: HashMap<FunctionId, (bool, ReturnKind)> = program
        .functions
        .values()
        .map(|function| (function.id, (function.is_async, function.return_kind)))
        .collect();
    let mut index = 0;
    while index < candidates.len() {
        let id = candidates[index];
        index += 1;
        let mut function = program
            .functions
            .remove(&id)
            .ok_or_else(|| anyhow!("lifted function disappeared"))?;
        let context = Context::of(&function, &signatures);
        let mut lifter = Lifter {
            next: &mut next,
            signatures: &mut signatures,
            operand_types: &program.operand_types,
            rejection_domains,
            program,
            created: Vec::new(),
            context,
            try_depth: 0,
            adopted: Vec::new(),
            error: None,
        };
        for statement in &mut function.body.statements {
            lifter.stmt(statement);
        }
        let Lifter { created, error, .. } = lifter;
        program.functions.insert(id, function);
        if let Some(error) = error {
            return Err(error);
        }
        for function in created {
            candidates.push(function.id);
            program.functions.insert(function.id, function);
        }
    }
    async_handlers::refuse_left(program)
}

/// A direct resolver parameter holds a cell. No ordinary call or dispatch
/// may supply a different callable representation to that method.
/// Shared pre-lift census of actual resolving entrances. Retaining their view
/// metadata and validating their carriers are two consumers of this same
/// occurrence walk. The intermediate read refinement changes no call target.
#[derive(Default)]
pub struct ResolverEntries {
    candidates: Vec<FunctionId>,
    read_only: HashMap<FunctionId, Vec<BindingId>>,
    methods: HashSet<FunctionId>,
    views: HashSet<(ViewId, FunctionId, usize)>,
}
impl Visit for ResolverEntries {
    fn expr(&mut self, expr: &Expr) {
        if let Some(Adoption::Thenable {
            dispatch,
            resolvers,
        }) = adoption(expr)
            && resolvers != 0
        {
            match dispatch {
                ThenableDispatch::Object { method, .. } => {
                    self.methods.insert(method);
                }
                ThenableDispatch::View { view, helper } => {
                    self.views.insert((view, helper, resolvers));
                }
            }
        }
        visit::walk_expr(self, expr);
    }
}

impl ResolverEntries {
    pub fn collect(program: &Program) -> Self {
        let mut entries = Self::default();
        for function in program.functions.values() {
            let mut found = Found::default();
            visit::function(&mut found, function);
            if found.required {
                entries.candidates.push(function.id);
            } else if !found.read_only.is_empty() {
                entries.read_only.insert(function.id, found.read_only);
            }
        }
        if !entries.candidates.is_empty()
            || !entries.read_only.is_empty()
            || !program.objects.views.is_empty()
        {
            visit::program(&mut entries, program);
        }
        entries
    }

    pub fn view_helpers(&self) -> HashSet<FunctionId> {
        self.views.iter().map(|(_, helper, _)| *helper).collect()
    }
}

fn validate_resolver_entries(program: &mut Program, mut entries: ResolverEntries) -> Result<()> {
    let mut selected = HashSet::default();
    for (view, helper, resolvers) in entries.views {
        let layout = program
            .objects
            .views
            .get(&view)
            .ok_or_else(|| anyhow!("missing resolving view"))?;
        let Some((&member, _)) = layout.members.iter().find(|(_, member)| matches!(
            member,
            ViewMember::Method { function, parameters, rest: false, function_value: false, present: None, .. }
                if *function == helper && parameters.len() == resolvers
        )) else { typeudon_hir::bail_unsupported!("a resolving view lacks its checked method entry") };
        typeudon_hir::ensure_supported!(
            !layout.implementations.is_empty(),
            "a resolving view has no actual implementation"
        );
        let mut count = 0;
        for targets in layout.implementations.values() {
            if matches!(targets.get(&member), Some(ViewTarget::Absent)) {
                continue;
            }
            let Some(ViewTarget::Method(method)) = targets.get(&member) else {
                typeudon_hir::bail_unsupported!(
                    "a resolving view requires a checked method on every implementation"
                )
            };
            entries.methods.insert(*method);
            count += 1;
        }
        typeudon_hir::ensure_supported!(
            count >= 2,
            "a resolving view lacks its selected implementations"
        );
        selected.insert((view, member, helper));
    }
    if !entries.methods.is_empty() {
        let adoption_helpers = selected.iter().map(|(_, _, helper)| *helper).collect();
        let entered = call_graph::pre_dispatch_entries(program, &adoption_helpers);
        typeudon_hir::ensure_supported!(
            entries.methods.is_disjoint(&entered)
                && selected
                    .iter()
                    .all(|(_, _, helper)| !entered.contains(helper)),
            "a resolving method also entered through ordinary calls needs callable resolver objects"
        );
        for id in entries.methods {
            let method = program
                .functions
                .get_mut(&id)
                .ok_or_else(|| anyhow!("missing resolving method"))?;
            for parameter in &mut method.parameters {
                parameter.ty = ValueType::builtin(BuiltinKind::Promise);
                parameter.stable_reference = false;
            }
        }
        for (view, member, _) in selected {
            let ViewMember::Method { parameters, .. } = program
                .objects
                .views
                .get_mut(&view)
                .and_then(|layout| layout.members.get_mut(&member))
                .ok_or_else(|| anyhow!("missing resolving view method"))?
            else {
                unreachable!()
            };
            parameters.fill(ValueType::builtin(BuiltinKind::Promise));
        }
    }
    Ok(())
}

/// Whether a function needs a lifted Promise handler or an actual finite fulfillment entry.
#[derive(Default)]
struct Found {
    required: bool,
    read_only: Vec<BindingId>,
}
impl Visit for Found {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Eval(
            expr @ Expr {
                kind:
                    ExprKind::PromiseThen {
                        promise, fulfilled, ..
                    },
                ..
            },
        ) = &stmt.kind
        {
            // The statement is the backend's unless a handler needs a frame.
            // An opaque fulfillment entry can also have a proved actual
            // finite storage; the same pass owns that entry on both routes.
            self.required |= !chain_is_statement_form(expr, |handler| {
                self.read_only
                    .extend(read_only_rejection_adoption_binding(handler));
                false
            }) || fulfilled
                .as_deref()
                .and_then(|handler| handler.parameters.first())
                .is_some_and(|parameter| parameter.declared == ValueType::UNKNOWN);
            self.expr(promise);
            return;
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        if matches!(expr.kind, ExprKind::PromiseThen { .. }) || adoption(expr).is_some() {
            self.required = true;
        }
        visit::walk_expr(self, expr);
    }
}

enum Adoption {
    Promise(ValueType),
    Thenable {
        dispatch: ThenableDispatch,
        resolvers: usize,
    },
}

fn adoption(expr: &Expr) -> Option<Adoption> {
    match expr.kind {
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseAdopt(ty)),
            ..
        } => Some(Adoption::Promise(ty)),
        ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseAdoptThenable {
                    dispatch,
                    resolvers,
                    ..
                }),
            ..
        } => Some(Adoption::Thenable {
            dispatch,
            resolvers,
        }),
        _ => None,
    }
}

/// What the lifting reads of the function it rewrites.
struct Context {
    is_async: bool,
    kind: CallableKind,
    object_shape: Option<ShapeId>,
    return_kind: ReturnKind,
    /// Each binding the function declares, and whether a closure over it sees a snapshot: it is
    /// never assigned after its declaration.
    bindings: HashMap<BindingId, (ValueType, bool)>,
    held_settlements: HashMap<BindingId, ValueType>,
}

impl Context {
    fn of(function: &Function, signatures: &HashMap<FunctionId, (bool, ReturnKind)>) -> Self {
        struct Collect {
            declared: Vec<(Binding, bool)>,
            assigned: HashSet<BindingId>,
        }
        impl Collect {
            fn block(&mut self, block: &Block) {
                for binding in &block.bindings {
                    self.declared.push((binding.clone(), true));
                }
            }
        }
        impl Visit for Collect {
            fn stmt(&mut self, stmt: &Stmt) {
                match &stmt.kind {
                    StmtKind::Block(block) => self.block(block),
                    StmtKind::Try {
                        body,
                        catch,
                        finalizer,
                        ..
                    } => {
                        for block in std::iter::once(body).chain(catch).chain(finalizer) {
                            self.block(block);
                        }
                    }
                    StmtKind::ForOf { binding, .. } => {
                        self.declared.push(((**binding).clone(), true));
                    }
                    _ => {}
                }
                visit::walk_stmt(self, stmt);
            }
            fn place(&mut self, place: &Place) {
                if let Place::Local(id) = place {
                    self.assigned.insert(*id);
                }
                visit::walk_place(self, place);
            }
        }
        let mut collect = Collect {
            declared: Vec::new(),
            assigned: HashSet::default(),
        };
        collect.block(&function.body);
        for binding in &function.default_locals {
            collect.declared.push((binding.clone(), true));
        }
        for statement in &function.body.statements {
            collect.stmt(statement);
        }
        let mut bindings: HashMap<BindingId, (ValueType, bool)> = collect
            .declared
            .into_iter()
            .map(|(binding, _)| {
                let snapshot = !binding.mutable && !collect.assigned.contains(&binding.id);
                (binding.id, (binding.declared, snapshot))
            })
            .collect();
        for parameter in &function.parameters {
            bindings.insert(
                parameter.binding,
                (parameter.ty, !collect.assigned.contains(&parameter.binding)),
            );
        }
        let definitions = typeudon_hir::definitions::Definitions::of_function(function);
        let held_settlements = definitions.derive(|declaration, known| {
            if declaration.binding.declared != ValueType::builtin(BuiltinKind::Promise) {
                return None;
            }
            if let Some(local) = declaration.initializer.direct_local() {
                return known.get(&local).copied();
            }
            started_settlement(&declaration.initializer, |id| match signatures.get(&id) {
                Some(&(true, kind)) => Some(kind),
                _ => None,
            })
            .filter(|ty| typeudon_hir::flow::ordinary_entry_carrier(*ty))
        });
        Self {
            is_async: function.is_async,
            kind: function.kind,
            object_shape: function.object_shape,
            return_kind: function.return_kind,
            bindings,
            held_settlements,
        }
    }
}

struct Lifter<'a> {
    next: &'a mut Next,
    signatures: &'a mut HashMap<FunctionId, (bool, ReturnKind)>,
    operand_types: &'a HashMap<ExprId, ValueType>,
    rejection_domains: &'a HashMap<BindingId, RejectionEntry>,
    program: &'a Program,
    created: Vec<Function>,
    context: Context,
    /// How many `try` statements the walk is inside, whichever of their blocks it is in.
    try_depth: usize,
    /// The bindings of the Promise a handler returned, declared by the function being built.
    adopted: Vec<Binding>,
    error: Option<Error>,
}

/// The value an awaited Promise of this result carries.
fn awaited(kind: ReturnKind) -> ValueType {
    match kind {
        ReturnKind::Void => ValueType::UNDEFINED,
        ReturnKind::Value(ty) => ty,
    }
}

fn returning(ty: ValueType) -> ReturnKind {
    match ty {
        ValueType::UNDEFINED => ReturnKind::Void,
        ty => ReturnKind::Value(ty),
    }
}

/// The one result type that describes both settlements, if one does.
fn either(a: ReturnKind, b: ReturnKind) -> Option<ReturnKind> {
    awaited(a).join(awaited(b)).ok().map(returning)
}

fn is_then(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::PromiseThen { .. })
}

/// How an expression that reads the Promise is replaced.
#[derive(Clone, Copy)]
enum Use {
    /// The Promise is awaited where it is written, which is waiting for the call.
    Awaited,
    /// The cell is kept, passed or returned.
    Cell,
}

impl VisitMut for Lifter<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        if self.error.is_some() {
            return;
        }
        match &mut stmt.kind {
            StmtKind::Eval(expr) if is_then(expr) => {
                self.discarded(expr);
            }
            StmtKind::Return(Some(expr)) if is_then(expr) => self.returned(stmt),
            StmtKind::Try { .. } => {
                self.try_depth += 1;
                visit_mut::walk_stmt(self, stmt);
                self.try_depth -= 1;
            }
            _ => visit_mut::walk_stmt(self, stmt),
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        if self.error.is_some() {
            return;
        }
        match &mut expr.kind {
            ExprKind::Await(operand) if is_then(operand) => self.replace(operand, Use::Awaited),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCombinator { .. }),
                arguments,
                ..
            } => {
                for argument in arguments {
                    // A combinator waits for calls, so an element is the call itself, as under `await`.
                    if is_then(argument) {
                        self.replace(argument, Use::Awaited);
                    } else {
                        self.expr(argument);
                    }
                }
            }
            ExprKind::PromiseThen { .. } => self.replace(expr, Use::Cell),
            _ => {
                visit_mut::walk_expr(self, expr);
                if let Some(plan) = adoption(expr) {
                    self.adopt_resolved(expr, plan);
                }
            }
        }
    }
}

impl Lifter<'_> {
    fn fail(&mut self, error: Error) {
        self.error.get_or_insert(error);
    }

    /// The Promise a dropped `then` observes, and the chain it hangs on: the statement is the
    /// backend's, but a value use inside the receiver is not.
    fn discarded(&mut self, expr: &mut Expr) -> Option<ValueType> {
        if !chain_is_statement_form(expr, |handler| {
            read_only_entry(handler, self.rejection_domains).is_some()
        }) {
            self.replace(expr, Use::Cell);
            return self.describe(expr).map(|(_, value)| value);
        }
        let ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } = &mut expr.kind
        else {
            return None;
        };
        let incoming = if is_then(promise) {
            self.discarded(promise)
        } else {
            self.expr(promise);
            self.describe(promise)
                .and_then(|(form, value)| (!matches!(form, Form::Rejected)).then_some(value))
        }?;
        if let Some(handler) = fulfilled.as_deref_mut() {
            self.prove_fulfillment_entry(handler, incoming);
        }
        // The statement route and lifted route observe the same settled carrier.
        // An unsupported result of an intermediate handler cannot mint a new entry.
        let throws = (
            fulfilled.as_deref().is_some_and(only_throws),
            rejected.as_deref().is_some_and(only_throws),
        );
        self.plan(
            fulfilled.as_deref(),
            rejected.as_deref(),
            incoming,
            throws,
            None,
        )
        .map(|plan| awaited(plan.result))
    }

    /// Lifts `expr`, which is a `then`, for the use `how`; it stays as written when the rewrite
    /// does not know the form.
    fn replace(&mut self, expr: &mut Expr, how: Use) {
        self.receiver(expr);
        if self.error.is_some() {
            return;
        }
        match self.lift(expr) {
            Ok(Some(call)) => {
                let origin = expr.origin;
                *expr = match how {
                    Use::Awaited => call,
                    Use::Cell => self.start(call, origin),
                };
            }
            Ok(None) => {}
            Err(error) => self.fail(error),
        }
    }

    /// The receivers of a chain are values of their own.
    fn receiver(&mut self, expr: &mut Expr) {
        if let ExprKind::PromiseThen { promise, .. } = &mut expr.kind {
            if is_then(promise) {
                self.replace(promise, Use::Cell);
            } else {
                self.expr(promise);
            }
        }
    }

    /// Replaces a Promise that adopts another with the started function
    /// `async (source) => { await undefined; ... }`. ECMAScript adopts by a job that calls the
    /// source's `then`; the `await undefined` is that job, so what follows takes as many jobs as
    /// the reaction that call registers.
    fn adopt_resolved(&mut self, expr: &mut Expr, plan: Adoption) {
        // Source and lock are evaluated in the caller. Even a thenable's receiver
        // travels as the source argument, never as the enclosing object's `this`.
        let Some(callee) = self.context.callee(Job::Adoption) else {
            return self.fail(typeudon_hir::Unsupported::reject(
                "a Promise that adopts another is supported only in a method or function",
            ));
        };
        let origin = expr.origin;
        let ExprKind::Call {
            target: _,
            receiver,
            mut arguments,
        } = std::mem::replace(&mut expr.kind, ExprKind::Literal(Literal::Undefined))
        else {
            unreachable!("an adopting Promise is a host call")
        };
        let (argument, lock, source_type, value, then) = match plan {
            Adoption::Promise(ty) => (
                *receiver.expect("the adopted Promise"),
                arguments.pop(),
                ValueType::builtin(BuiltinKind::Promise),
                ty,
                None,
            ),
            Adoption::Thenable {
                dispatch,
                resolvers,
            } => {
                let lock = (arguments.len() == 2).then(|| arguments.pop()).flatten();
                (
                    arguments.pop().expect("the adopted object"),
                    lock,
                    match dispatch {
                        // The single object may be an absent array element.
                        ThenableDispatch::Object { shape, .. } => ValueType {
                            undefined: true,
                            ..ValueType::object(shape)
                        },
                        // The checked complete view domain contains only completed objects.
                        ThenableDispatch::View { view, .. } => ValueType::view(view),
                    },
                    ValueType::UNDEFINED,
                    Some((dispatch, resolvers)),
                )
            }
        };
        let source = self.binding("source", source_type);
        let mut statements = Vec::new();
        let mut bindings = Vec::new();
        let executor = lock
            .as_ref()
            .map(|_| self.binding("executor", ValueType::builtin(BuiltinKind::Promise)));
        // The function runs to its first wait before the resolving call locks the executor, so a
        // cell that is locked here was locked by an earlier call.
        if let Some(executor) = &executor {
            let cell = self.local(executor.id, origin);
            let pending = self.expr_of(
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseExecutorPending),
                    receiver: Some(Box::new(cell)),
                    arguments: Vec::new(),
                },
                origin,
            );
            let (never, wait) = self.never_settles(origin);
            bindings.push(never);
            let proceed = self.stmt_of(StmtKind::Empty, origin);
            let locked = self.stmt_of(
                StmtKind::Block(Block {
                    bindings: Vec::new(),
                    statements: wait,
                }),
                origin,
            );
            statements.push(self.stmt_of(
                StmtKind::If {
                    test: pending,
                    yes: Box::new(proceed),
                    no: Some(Box::new(locked)),
                },
                origin,
            ));
        }
        let nothing = self.expr_of(ExprKind::Literal(Literal::Undefined), origin);
        let wait = self.expr_of(ExprKind::Await(Box::new(nothing)), origin);
        let job = self.stmt_of(StmtKind::Eval(wait), origin);
        let destination = then
            .filter(|(_, n)| *n != 0)
            .map(|_| self.binding("destination", ValueType::builtin(BuiltinKind::Promise)));
        let settled = if let Some((dispatch, resolvers)) = then {
            let receiver_type = match dispatch {
                ThenableDispatch::Object { shape, .. } => ValueType::object(shape),
                ThenableDispatch::View { view, .. } => ValueType::view(view),
            };
            let present = self.binding("object", receiver_type);
            let value = self.local(source.id, origin);
            let declare = self.declare(&present, value, origin);
            let object = self.local(present.id, origin);
            bindings.push(present);
            let mut arguments: Vec<_> = destination
                .iter()
                .cycle()
                .take(resolvers)
                .map(|cell| self.local(cell.id, origin))
                .collect();
            let (target, receiver) = match dispatch {
                ThenableDispatch::Object { method, shape } => (
                    CallTarget::Project {
                        function: method,
                        kind: CallableKind::ObjectMethod,
                        shape: Some(shape),
                    },
                    Some(Box::new(object)),
                ),
                ThenableDispatch::View { helper, .. } => {
                    arguments.insert(0, object);
                    (
                        CallTarget::Project {
                            function: helper,
                            kind: CallableKind::FreeFunction,
                            shape: None,
                        },
                        None,
                    )
                }
            };
            let call = self.expr_of(
                ExprKind::Call {
                    target,
                    receiver,
                    arguments,
                },
                origin,
            );
            let invoke = self.stmt_of(StmtKind::Eval(call), origin);
            let mut adoption = vec![declare, job];
            let absent = if let Some(cell) = &destination {
                let caught = CatchId(self.next.catch_id().expect("catch identity"));
                let packet = self.expr_of(ExprKind::Caught(caught), origin);
                let reject = self.finish_resolution(cell, Some(packet), origin);
                adoption.push(self.stmt_of(
                    StmtKind::Try {
                        body: Block {
                            bindings: Vec::new(),
                            statements: vec![invoke],
                        },
                        catch: Some(Block {
                            bindings: Vec::new(),
                            statements: vec![reject],
                        }),
                        catch_binding: Some(caught),
                        finalizer: None,
                    },
                    origin,
                ));
                Some(Box::new(self.finish_resolution(cell, None, origin)))
            } else {
                adoption.push(invoke);
                let (never, wait) = self.never_settles(origin);
                bindings.push(never);
                adoption.extend(wait);
                None
            };
            if source_type.undefined {
                // An absent object is not a thenable: the Promise fulfills at once with `undefined`.
                let left = self.local(source.id, origin);
                let right = self.expr_of(ExprKind::Literal(Literal::Undefined), origin);
                let test = self.expr_of(
                    ExprKind::Binary {
                        operator: BinaryOperator::StrictInequality,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    origin,
                );
                let yes = self.stmt_of(
                    StmtKind::Block(Block {
                        bindings: Vec::new(),
                        statements: adoption,
                    }),
                    origin,
                );
                statements.push(self.stmt_of(
                    StmtKind::If {
                        test,
                        yes: Box::new(yes),
                        no: absent,
                    },
                    origin,
                ));
            } else {
                statements.extend(adoption);
            }
            None
        } else {
            statements.push(job);
            let read = self.cell_read(&source, value, origin);
            Some(self.expr_of(ExprKind::Await(Box::new(read)), origin))
        };
        let return_kind = if value == ValueType::UNDEFINED {
            statements.extend(settled.map(|settled| self.stmt_of(StmtKind::Eval(settled), origin)));
            statements.push(self.stmt_of(StmtKind::Return(None), origin));
            ReturnKind::Void
        } else {
            statements.push(self.stmt_of(StmtKind::Return(settled), origin));
            ReturnKind::Value(value)
        };
        let id = self.next.reserve_function().expect("function identity");
        self.signatures.insert(id, (true, return_kind));
        let parameters: Vec<_> = std::iter::once(source)
            .chain(executor)
            .chain(destination.clone())
            .map(|binding| Parameter {
                binding: binding.id,
                name: binding.name,
                ty: binding.declared,
                initialization: ParameterInit::Required,
                stable_reference: false,
            })
            .collect();
        let worker = Function {
            id,
            is_async: true,
            kind: callee.kind,
            parameters,
            return_kind,
            body: Block {
                bindings,
                statements,
            },
            object_shape: callee.shape,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        };
        let arguments = std::iter::once(argument).chain(lock).collect();
        *expr = self.start_adoption(callee, worker, arguments, destination, origin);
    }

    /// A direct resolving function must settle the cell returned to the caller
    /// even when it is called before the method finishes or throws.
    fn start_adoption(
        &mut self,
        callee: Callee,
        worker: Function,
        mut arguments: Vec<Expr>,
        destination: Option<Binding>,
        origin: Origin,
    ) -> Expr {
        let returns_job = destination.is_none();
        let id = if let Some(destination) = destination {
            // The job's own completion is independent of the adopted cell.
            // Waiting for a result here would add a reaction and reorder jobs.
            let id = self.next.reserve_function().expect("function identity");
            let mut parameters = Vec::new();
            let mut inputs = Vec::new();
            for param in &worker.parameters {
                let binding = self.binding(&param.name, param.ty);
                inputs.push(self.local(binding.id, origin));
                parameters.push(Parameter {
                    binding: binding.id,
                    ..param.clone()
                });
            }
            let call = self.call_of(worker.id, callee, inputs, origin);
            let start = self.start(call, origin);
            let cell = self.local(parameters.last().expect("destination").binding, origin);
            let return_kind = ReturnKind::Value(destination.declared);
            self.signatures.insert(id, (false, return_kind));
            let body = Block {
                bindings: Vec::new(),
                statements: vec![
                    self.stmt_of(StmtKind::Eval(start), origin),
                    self.stmt_of(StmtKind::Return(Some(cell)), origin),
                ],
            };
            self.created.push(Function {
                id,
                is_async: false,
                kind: callee.kind,
                parameters,
                return_kind,
                body,
                object_shape: callee.shape,
                object_fields: None,
                default_locals: Vec::new(),
                never: false,
            });
            arguments.push(self.expr_of(
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseExecutorCell { may_pend: true }),
                    receiver: None,
                    arguments: Vec::new(),
                },
                origin,
            ));
            id
        } else {
            worker.id
        };
        self.created.push(worker);
        let call = self.call_of(id, callee, arguments, origin);
        if returns_job {
            self.start(call, origin)
        } else {
            call
        }
    }

    fn finish_resolution(&mut self, cell: &Binding, failure: Option<Expr>, origin: Origin) -> Stmt {
        let receiver = self.local(cell.id, origin);
        let call = self.expr_of(
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseExecutorSettle {
                    rejected: failure.is_some(),
                    later: true,
                    held: None,
                }),
                receiver: Some(Box::new(receiver)),
                arguments: failure.into_iter().collect(),
            },
            origin,
        );
        self.stmt_of(StmtKind::Eval(call), origin)
    }

    /// The statements that wait on a cell no one settles, and the binding that holds it.
    fn never_settles(&mut self, origin: Origin) -> (Binding, Vec<Stmt>) {
        let cell = self.binding("never", ValueType::builtin(BuiltinKind::Promise));
        let pending = self.expr_of(
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseExecutorCell { may_pend: true }),
                receiver: None,
                arguments: Vec::new(),
            },
            origin,
        );
        let declare = self.declare(&cell, pending, origin);
        let read = self.cell_read(&cell, ValueType::UNDEFINED, origin);
        let wait = self.expr_of(ExprKind::Await(Box::new(read)), origin);
        let wait = self.stmt_of(StmtKind::Eval(wait), origin);
        (cell, vec![declare, wait])
    }

    /// `return p.then(f)`: the Promise is adopted by the one of the function.
    fn returned(&mut self, stmt: &mut Stmt) {
        let origin = stmt.origin;
        let StmtKind::Return(Some(expr)) = &mut stmt.kind else {
            return;
        };
        self.receiver(expr);
        if self.error.is_some() || (self.context.is_async && self.try_depth > 0) {
            return;
        }
        let call = match self.lift(expr) {
            Ok(Some(call)) => call,
            Ok(None) => return,
            Err(error) => return self.fail(error),
        };
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &call.kind
        else {
            unreachable!("a lifted `then` is a call")
        };
        let ty = awaited(self.signatures[function].1);
        let started = self.start(call, origin);
        if !self.context.is_async {
            *expr = started;
            return;
        }
        let mut statements = Vec::new();
        let result = self.context.return_kind;
        let cell = self.adopt(started, (returning(ty), result), &mut statements, origin);
        stmt.kind = StmtKind::Block(Block {
            bindings: vec![cell],
            statements,
        });
    }

    fn expr_of(&mut self, kind: ExprKind, origin: Origin) -> Expr {
        Expr {
            id: self.next.expression_id().expect("expression identity"),
            origin,
            kind,
        }
    }
    fn stmt_of(&mut self, kind: StmtKind, origin: Origin) -> Stmt {
        Stmt {
            id: self.next.statement_id().expect("statement identity"),
            origin,
            kind,
        }
    }
    fn binding(&mut self, name: &str, declared: ValueType) -> Binding {
        Binding {
            id: BindingId(self.next.binding_id().expect("binding identity")),
            name: name.to_owned(),
            declared,
            mutable: false,
            generated: true,
            label_jump_flag: false,
        }
    }
    fn declare(&mut self, binding: &Binding, initializer: Expr, origin: Origin) -> Stmt {
        self.stmt_of(
            StmtKind::Declare(vec![Declaration {
                binding: binding.clone(),
                initializer,
            }]),
            origin,
        )
    }
    fn local(&mut self, binding: BindingId, origin: Origin) -> Expr {
        self.expr_of(ExprKind::Local(binding), origin)
    }
    /// The value of the Promise cell in `binding`, which an `await` waits for.
    fn cell_read(&mut self, binding: &Binding, ty: ValueType, origin: Origin) -> Expr {
        let cell = self.local(binding.id, origin);
        self.expr_of(
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellValue(ty, CellRead::Held)),
                receiver: Some(Box::new(cell)),
                arguments: Vec::new(),
            },
            origin,
        )
    }
    fn start(&mut self, call: Expr, origin: Origin) -> Expr {
        self.expr_of(
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseStart),
                receiver: Some(Box::new(call)),
                arguments: Vec::new(),
            },
            origin,
        )
    }
}

/// How the receiver of a `then` reaches the lifted function as a Promise cell.
#[derive(Clone, Copy)]
enum Form {
    /// A held Promise read through its value: the cell is the receiver of the read.
    Held,
    /// A call that the rewrite already started.
    Started,
    /// An already-rejected actual cell, with no fulfillment value.
    Rejected,
    /// A direct call of a project async function, not yet started.
    Call,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Then,
    Both,
    Catch,
}

enum Job {
    Adoption,
    Handler,
    CapturesThis { asynchronous: bool },
}

/// The lifted function and its receiver shape when it takes the enclosing object's `this`.
#[derive(Clone, Copy)]
struct Callee {
    kind: CallableKind,
    shape: Option<ShapeId>,
}

impl Context {
    /// A synchronous handler that uses the `this` of an object stays with the backend,
    /// which certifies the receiver it writes.
    fn callee(&self, job: Job) -> Option<Callee> {
        use Job::{Adoption, CapturesThis, Handler};
        let (kind, shape) = match (self.kind, job) {
            (CallableKind::InstanceMethod, _) => (CallableKind::InstanceMethod, None),
            (CallableKind::ObjectMethod, CapturesThis { asynchronous: true }) => {
                (CallableKind::ObjectMethod, Some(self.object_shape?))
            }
            (CallableKind::ObjectMethod, Adoption) => {
                self.object_shape?;
                (CallableKind::FreeFunction, None)
            }
            (CallableKind::ObjectMethod | CallableKind::Constructor, Handler) => {
                (CallableKind::FreeFunction, None)
            }
            (
                kind @ (CallableKind::FreeFunction | CallableKind::StaticMethod),
                Adoption | Handler,
            ) => (kind, None),
            // A constructor's object is not complete when it schedules the job.
            (CallableKind::Constructor, Adoption)
            | (
                CallableKind::ObjectMethod
                | CallableKind::Constructor
                | CallableKind::FreeFunction
                | CallableKind::StaticMethod,
                CapturesThis { .. },
            ) => return None,
        };
        Some(Callee { kind, shape })
    }
}

/// Whether `handler` never gives the derived Promise a value.
fn only_throws(handler: &PromiseHandler) -> bool {
    matches!(&handler.body, PromiseHandlerBody::Block(block)
        if typeudon_hir::completion_flow::only_throws(&block.statements))
}

/// What the lifted function returns: the result of the handler that runs.
struct Plan {
    shape: Shape,
    result: ReturnKind,
    retained_rejection: Option<RetainedRejection>,
    fulfilled: Option<HandlerSettlement>,
    rejected: Option<HandlerSettlement>,
}

#[derive(Clone, Copy)]
struct HandlerSettlement {
    result: ReturnKind,
    // An already-started cell must be adopted, never started again.
    held: Option<HeldReturn>,
}

#[derive(Clone, Copy)]
struct HeldReturn {
    binding: BindingId,
    settles: ReturnKind,
    defer_try: bool,
}

struct RetainedRejection {
    storage: ValueType,
    initial: RetainedInitial,
    /// Type the retained cell settles with when read for adoption.
    settles: ReturnKind,
    /// Lifted handler result, which may be wider than `settles`.
    result: ReturnKind,
    adopts: bool,
    defer_try: bool,
    retained_binding: BindingId,
    independent_returns: bool,
    packet: Option<packet_rejection::Storage>,
}

struct RetainedAdoption {
    packet_adoption: Option<packet_rejection::PacketAdoption>,
    binding: BindingId,
    settles: ReturnKind,
    result: ReturnKind,
    defer_try: bool,
    independent_returns: bool,
}

enum RetainedInitial {
    Neutral(Literal),
    Reason(RejectionEntry),
}

impl RetainedInitial {
    fn needs_cell(&self) -> bool {
        matches!(self, Self::Reason(_))
    }
}

fn join_entries(entry: RejectionEntry, other: RejectionEntry) -> Option<RejectionEntry> {
    use typeudon_hir::flow::ordinary_entry_carrier;
    let combine =
        |a: ValueType, b: ValueType| a.join(b).ok().filter(|ty| ordinary_entry_carrier(*ty));
    match (entry, other) {
        (RejectionEntry::Value(a), RejectionEntry::Value(b)) => {
            combine(a, b).map(RejectionEntry::Value)
        }
        (RejectionEntry::Started(a), RejectionEntry::Started(b)) => {
            combine(a, b).map(RejectionEntry::Started)
        }
        _ => None,
    }
}

impl Lifter<'_> {
    /// The form of the receiver and what it settles with, or `None` when it is not a Promise the
    /// rewrite can hand over as a cell.
    fn describe(&self, promise: &Expr) -> Option<(Form, ValueType)> {
        let signature = |id| match self.signatures.get(&id) {
            Some(&(true, kind)) => Some(kind),
            _ => None,
        };
        if let Some(ty) = started_settlement(promise, signature) {
            return Some((Form::Started, ty));
        }
        match &promise.kind {
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseReject),
                ..
            } => Some((Form::Rejected, ValueType::UNDEFINED)),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellValue(ty, CellRead::Held)),
                receiver: Some(_),
                ..
            } => Some((Form::Held, *ty)),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => signature(*function).map(|kind| (Form::Call, awaited(kind))),
            _ => None,
        }
    }

    /// The actual settled value can supply a finite ordinary storage even when the
    /// authored callback accepts unknown. Every replacement must fit that same
    /// storage and no deferred capture may observe a different representation.
    fn prove_fulfillment_entry(&mut self, handler: &mut PromiseHandler, incoming: ValueType) {
        use typeudon_hir::flow::{
            opaque_live_entry_domain, ordinary_entry_carrier, ordinary_live_entry_domain,
            preserves_narrowed_entry_reads,
        };
        let opaque = incoming == ValueType::OPAQUE_NON_THENABLE;
        if !ordinary_entry_carrier(incoming) && !opaque {
            return;
        }
        let [parameter] = handler.parameters.as_mut_slice() else {
            return;
        };
        if parameter.declared != ValueType::UNKNOWN {
            return;
        }
        let binding = parameter.id;
        let body = (&handler.body).into();
        let storage = if opaque {
            opaque_live_entry_domain(body, binding, incoming, self.operand_types)
        } else {
            ordinary_live_entry_domain(body, binding, incoming, self.operand_types)
        };
        let Some(storage) = storage else {
            return;
        };
        if !preserves_narrowed_entry_reads((&handler.body).into(), binding, storage) {
            return;
        }
        parameter.declared = storage;
        if let Some(mut text) = super::entry_number_text::NumberTextEntry::new(
            binding,
            storage,
            self.operand_types,
            self.next,
        ) {
            walk_body(&mut text, &mut handler.body);
        }
        // If a later handler observes this one, the existing selected-return
        // proof can establish its actual result independently of the annotation.
        if handler.return_kind == ReturnKind::Value(ValueType::UNKNOWN)
            && let Some(result) =
                then_plan::retained_result(handler, binding, storage, self.operand_types)
        {
            handler.return_kind = result;
        }
    }

    /// Which handlers run and what they return, or `None` when the forms differ in a way the
    /// derived Promise's one result type does not describe.
    fn plan(
        &self,
        fulfilled: Option<&PromiseHandler>,
        rejected: Option<&PromiseHandler>,
        value: ValueType,
        throws: (bool, bool),
        retained_result: Option<ReturnKind>,
    ) -> Option<Plan> {
        let f = fulfilled.and_then(|handler| self.settles_with(handler));
        let g = rejected.and_then(|handler| self.settles_with(handler));
        let ordinary = |settlement: Option<HandlerSettlement>| settlement.map(|item| item.result);
        let (shape, result) = match (fulfilled, rejected) {
            (Some(_), None) => (Shape::Then, ordinary(f)?),
            (Some(handler), Some(_)) => {
                if !scalar_slot(value, handler) {
                    return None;
                }
                let result = match throws {
                    (true, true) => ReturnKind::Void,
                    (true, false) => retained_result.or_else(|| ordinary(g))?,
                    (false, true) => ordinary(f)?,
                    (false, false) => {
                        either(ordinary(f)?, retained_result.or_else(|| ordinary(g))?)?
                    }
                };
                (Shape::Both, result)
            }
            (None, Some(_)) => {
                let passed = returning(value);
                let result = if throws.1 {
                    passed
                } else {
                    either(passed, retained_result.or_else(|| ordinary(g))?)?
                };
                (Shape::Catch, result)
            }
            (None, None) => return None,
        };
        Some(Plan {
            shape,
            result,
            retained_rejection: None,
            fulfilled: f,
            rejected: g,
        })
    }

    /// The physical outcome of an ordinary handler, a direct async call, or an actual
    /// immutable captured cell. A Promise annotation alone supplies no settlement.
    fn settles_with(&self, handler: &PromiseHandler) -> Option<HandlerSettlement> {
        if !returns_promise(handler) {
            return Some(HandlerSettlement {
                result: handler.return_kind,
                held: None,
            });
        }
        if let PromiseHandlerBody::Expression(body) = &handler.body
            && let Some(result) = self.call_settles_with(body)
        {
            return Some(HandlerSettlement { result, held: None });
        }
        let returns = then_plan::HandlerReturns::of(handler);
        let binding = returns.values.iter().flatten().next()?.direct_local()?;
        if !handler.captures.contains(&binding) {
            return None;
        }
        let settled = *self.context.held_settlements.get(&binding)?;
        let selection = returns.adoption(binding)?;
        let result = if selection.mixed_bare {
            settled.join(ValueType::UNDEFINED).ok()?
        } else {
            settled
        };
        Some(HandlerSettlement {
            result: returning(result),
            held: Some(HeldReturn {
                binding,
                settles: returning(settled),
                defer_try: selection.defer_try,
            }),
        })
    }

    /// What the Promise of `call`, a started or direct call of an async project function,
    /// settles with.
    fn call_settles_with(&self, call: &Expr) -> Option<ReturnKind> {
        let call = match &call.kind {
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseStart),
                receiver: Some(call),
                ..
            } => call,
            _ => call,
        };
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } = &call.kind
        else {
            return None;
        };
        match self.signatures.get(function)? {
            &(true, result) => Some(result),
            _ => None,
        }
    }

    /// The call of the function that stands for `expr`, a `then`, or `None` for a form the rewrite
    /// leaves to the backend. The receiver has been lifted already.
    fn lift(&mut self, expr: &mut Expr) -> Result<Option<Expr>> {
        let origin = expr.origin;
        let hoisted = async_handlers::has_async_handler(expr);
        let ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } = &mut expr.kind
        else {
            return Ok(None);
        };
        let handlers: Vec<&PromiseHandler> = [fulfilled.as_deref(), rejected.as_deref()]
            .into_iter()
            .flatten()
            .collect();
        typeudon_hir::ensure_supported!(
            !handlers.iter().any(
                |handler| handler.asynchronous.is_some() && !handler.captures_caught.is_empty()
            ),
            "an async Promise callback that captures a caught value or an outer handler's rejection reason is unsupported"
        );
        if handlers
            .iter()
            .any(|handler| handler.parameters.len() > 1 || !handler.captures_caught.is_empty())
        {
            return Ok(None);
        }
        let captures_this = handlers.iter().any(|handler| handler.captures_this);
        let job = if captures_this {
            Job::CapturesThis {
                asynchronous: hoisted,
            }
        } else {
            Job::Handler
        };
        let Some(callee) = self.context.callee(job) else {
            return Ok(None);
        };
        let Some((form, value)) = self.describe(promise) else {
            return Ok(None);
        };
        let read_only = rejected
            .as_deref()
            .is_some_and(|handler| read_only_entry(handler, self.rejection_domains).is_some());
        if matches!(form, Form::Rejected) && !read_only {
            return Ok(None);
        }
        if let Some(handler) = fulfilled.as_deref_mut() {
            self.prove_fulfillment_entry(handler, value);
        }
        let throws = (
            fulfilled.as_deref().is_some_and(only_throws),
            rejected.as_deref().is_some_and(only_throws),
        );
        let cell_parameter = self.binding("promise", ValueType::builtin(BuiltinKind::Promise));
        self.hoist(expr, &cell_parameter, callee)?;
        let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &expr.kind
        else {
            unreachable!("matched above")
        };
        let handlers: Vec<&PromiseHandler> = [fulfilled, rejected]
            .into_iter()
            .flatten()
            .map(|handler| &**handler)
            .collect();
        let retained = rejected.as_deref().and_then(|handler| {
            if typeudon_hir::catch_mutations::rejection_parameter_requires_storage(handler) {
                self.retained_rejection(handler)
            } else {
                self.read_only_rejection(handler)
            }
        });
        if read_only && retained.is_none() {
            return Ok(None);
        }
        let Some(mut plan) = self.plan(
            fulfilled.as_deref(),
            rejected.as_deref(),
            value,
            throws,
            retained.as_ref().map(|proof| proof.result),
        ) else {
            typeudon_hir::ensure_supported!(!hoisted, "{}", async_handlers::UNREACHED);
            return Ok(None);
        };
        // Captures are arguments, so each must be a binding no closure could see change.
        let mut captures: Vec<BindingId> = handlers
            .iter()
            .flat_map(|handler| handler.captures.iter().copied())
            .collect();
        captures.sort();
        captures.dedup();
        let mut captured = Vec::new();
        for id in captures {
            let Some(&(ty, snapshot)) = self.context.bindings.get(&id) else {
                return Ok(None);
            };
            let by_value = handlers
                .iter()
                .all(|handler| !handler.captures.contains(&id) || handler.snapshots.contains(&id));
            typeudon_hir::ensure_supported!(
                (snapshot || by_value)
                    && matches!(
                        ty.payload,
                        None | Some(
                            PayloadKind::Scalar(_)
                                | PayloadKind::Object(_)
                                | PayloadKind::Builtin(BuiltinKind::Promise)
                        )
                    ),
                "Promise handlers currently capture only immutable scalar bindings"
            );
            captured.push((id, ty));
        }

        // A writable lexical entry needs a proved carrier for every live value.
        plan.retained_rejection = retained;
        if let Some(handler) = rejected.as_deref()
            && typeudon_hir::catch_mutations::rejection_parameter_requires_storage(handler)
        {
            typeudon_hir::ensure_supported!(
                plan.retained_rejection.is_some(),
                "a lifted rejection handler that assigns its reason requires writable catch-parameter storage"
            );
        }

        // Everything is decided; take the pieces.
        let ExprKind::PromiseThen {
            promise,
            fulfilled,
            rejected,
        } = std::mem::replace(&mut expr.kind, ExprKind::Literal(Literal::Undefined))
        else {
            unreachable!("matched above")
        };
        let cell = match (form, promise.kind) {
            (
                Form::Held,
                ExprKind::Call {
                    receiver: Some(cell),
                    ..
                },
            ) => *cell,
            (Form::Started | Form::Rejected, kind) => Expr { kind, ..*promise },
            (_, kind) => {
                let call = Expr { kind, ..*promise };
                self.start(call, origin)
            }
        };
        let function = self.build(
            plan,
            fulfilled.map(|handler| *handler),
            rejected.map(|handler| *handler),
            (cell_parameter, value),
            &captured,
            callee,
            origin,
        );
        let id = function.id;
        self.signatures.insert(id, (true, function.return_kind));
        self.created.push(function);
        let mut arguments = vec![cell];
        for (capture, _) in &captured {
            arguments.push(self.local(*capture, origin));
        }
        Ok(Some(self.call_of(id, callee, arguments, origin)))
    }

    /// A call of a lifted function.
    fn call_of(
        &mut self,
        function: FunctionId,
        callee: Callee,
        arguments: Vec<Expr>,
        origin: Origin,
    ) -> Expr {
        let receiver = callee
            .shape
            .map(|_| Box::new(self.expr_of(ExprKind::This, origin)));
        self.expr_of(
            ExprKind::Call {
                target: CallTarget::Project {
                    function,
                    kind: callee.kind,
                    shape: callee.shape,
                },
                receiver,
                arguments,
            },
            origin,
        )
    }

    /// `async (cell, ...captures) => ...` for the shape of the `then`.
    #[allow(clippy::too_many_arguments)]
    fn build(
        &mut self,
        mut plan: Plan,
        fulfilled: Option<PromiseHandler>,
        rejected: Option<PromiseHandler>,
        (cell, value): (Binding, ValueType),
        captured: &[(BindingId, ValueType)],
        callee: Callee,
        origin: Origin,
    ) -> Function {
        let id = self.next.reserve_function().expect("function identity");
        let mut parameters = vec![Parameter {
            binding: cell.id,
            name: cell.name.clone(),
            ty: cell.declared,
            initialization: ParameterInit::Required,
            stable_reference: false,
        }];
        // The bindings the handlers read are the function's own parameters now.
        let mut renames: HashMap<BindingId, BindingId> = HashMap::default();
        for (capture, ty) in captured {
            let binding = self.binding("capture", *ty);
            renames.insert(*capture, binding.id);
            parameters.push(Parameter {
                binding: binding.id,
                name: binding.name,
                ty: *ty,
                initialization: ParameterInit::Required,
                stable_reference: false,
            });
        }
        for settlement in [plan.fulfilled.as_mut(), plan.rejected.as_mut()]
            .into_iter()
            .flatten()
        {
            if let Some(held) = &mut settlement.held {
                held.binding = renames[&held.binding];
            }
        }
        let mut bindings = Vec::new();
        let mut statements = Vec::new();
        self.adopted.clear();
        let wait = |this: &mut Self| {
            let read = this.cell_read(&cell, value, origin);
            this.expr_of(ExprKind::Await(Box::new(read)), origin)
        };
        let rename = |handler: &mut PromiseHandler| {
            rename_captures(&mut handler.body, &renames);
        };
        match plan.shape {
            Shape::Then => {
                let mut f = fulfilled.expect("a fulfillment handler");
                rename(&mut f);
                let awaited_value = wait(self);
                match f.parameters.first() {
                    Some(parameter) => {
                        bindings.push(parameter.clone());
                        statements.push(self.declare(parameter, awaited_value, origin));
                    }
                    None => statements.push(self.stmt_of(StmtKind::Eval(awaited_value), origin)),
                }
                self.run(f, &mut statements, &plan, plan.fulfilled, origin);
            }
            Shape::Both => {
                let (mut f, mut g) = (
                    fulfilled.expect("a fulfillment handler"),
                    rejected.expect("a rejection handler"),
                );
                rename(&mut f);
                rename(&mut g);
                let awaited_value = wait(self);
                let mut attempt = Vec::new();
                match f.parameters.first() {
                    Some(parameter) => {
                        bindings.push(parameter.clone());
                        let zero = self.zero(parameter.declared, origin);
                        statements.push(self.declare(parameter, zero, origin));
                        let target = Place::Local(parameter.id);
                        let store = self.expr_of(
                            ExprKind::Assign {
                                operator: AssignmentOperator::Assign,
                                target,
                                value: Box::new(awaited_value),
                            },
                            origin,
                        );
                        attempt.push(self.stmt_of(StmtKind::Eval(store), origin));
                    }
                    None => attempt.push(self.stmt_of(StmtKind::Eval(awaited_value), origin)),
                }
                let mut recover = Vec::new();
                let (caught, retained) = self.reject(&mut g, &mut recover, &plan, &cell, origin);
                let mut adopted = std::mem::take(&mut self.adopted);
                adopted.extend(retained);
                let attempt_block = Block {
                    bindings: Vec::new(),
                    statements: attempt,
                };
                let recover_block = Block {
                    bindings: adopted,
                    statements: recover,
                };
                statements.push(self.stmt_of(
                    StmtKind::Try {
                        body: attempt_block,
                        catch: Some(recover_block),
                        catch_binding: caught,
                        finalizer: None,
                    },
                    origin,
                ));
                self.run(f, &mut statements, &plan, plan.fulfilled, origin);
            }
            Shape::Catch => {
                let mut g = rejected.expect("a rejection handler");
                rename(&mut g);
                let awaited_value = wait(self);
                let attempt = if value == ValueType::UNDEFINED {
                    vec![
                        self.stmt_of(StmtKind::Eval(awaited_value), origin),
                        self.stmt_of(StmtKind::Return(None), origin),
                    ]
                } else {
                    vec![self.stmt_of(StmtKind::Return(Some(awaited_value)), origin)]
                };
                let mut recover = Vec::new();
                let (caught, retained) = self.reject(&mut g, &mut recover, &plan, &cell, origin);
                let mut adopted = std::mem::take(&mut self.adopted);
                adopted.extend(retained);
                statements.push(self.stmt_of(
                    StmtKind::Try {
                        body: Block {
                            bindings: Vec::new(),
                            statements: attempt,
                        },
                        catch: Some(Block {
                            bindings: adopted,
                            statements: recover,
                        }),
                        catch_binding: caught,
                        finalizer: None,
                    },
                    origin,
                ));
            }
        }
        Function {
            id,
            is_async: true,
            kind: callee.kind,
            parameters,
            return_kind: plan.result,
            body: Block {
                bindings: bindings.into_iter().chain(self.adopted.drain(..)).collect(),
                statements,
            },
            object_shape: callee.shape,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        }
    }

    /// The statements that run a handler body and return what it returns.
    fn run(
        &mut self,
        handler: PromiseHandler,
        statements: &mut Vec<Stmt>,
        plan: &Plan,
        settlement: Option<HandlerSettlement>,
        origin: Origin,
    ) {
        let adopts = returns_promise(&handler);
        let settles = settlement.map_or(plan.result, |item| item.result);
        if let Some(held) = settlement.and_then(|item| item.held) {
            let body = self.adopt_retained_body(
                handler.body,
                RetainedAdoption {
                    binding: held.binding,
                    packet_adoption: None,
                    settles: held.settles,
                    result: plan.result,
                    defer_try: held.defer_try,
                    independent_returns: false,
                },
                origin,
            );
            let PromiseHandlerBody::Block(block) = body else {
                unreachable!("adoption rewrites the body as a block");
            };
            statements.push(self.stmt_of(StmtKind::Block(block), origin));
            return;
        }
        match handler.body {
            // The derived Promise adopts what the handler returns (`return cell` of an async
            // function).
            PromiseHandlerBody::Expression(value) if adopts => {
                let call = match value.kind {
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::PromiseStart),
                        receiver: Some(call),
                        ..
                    } => *call,
                    _ => *value,
                };
                let started = self.start(call, origin);
                let cell = self.adopt(started, (settles, plan.result), statements, origin);
                self.adopted.push(cell);
            }
            PromiseHandlerBody::Expression(value) => match settles {
                ReturnKind::Value(_) => {
                    statements.push(self.stmt_of(StmtKind::Return(Some(*value)), origin));
                }
                ReturnKind::Void => statements.push(self.stmt_of(StmtKind::Eval(*value), origin)),
            },
            PromiseHandlerBody::Block(block) => {
                statements.push(self.stmt_of(StmtKind::Block(block), origin));
            }
        }
    }

    /// Ends an async function of result `result` by the Promise cell `promise`, in the two jobs
    /// `return cell` takes; returns the binding the statements declare. `settles` is the type the
    /// cell was written with, which `result` may be wider than.
    fn adopt(
        &mut self,
        promise: Expr,
        (settles, result): (ReturnKind, ReturnKind),
        statements: &mut Vec<Stmt>,
        origin: Origin,
    ) -> Binding {
        // A cell that only rejects settles with no value: in a function that has one, its read
        // takes the function's type, and no value is ever read.
        let settles = if settles == ReturnKind::Void && !awaited(result).undefined {
            result
        } else {
            settles
        };
        let cell = self.binding("cell", ValueType::builtin(BuiltinKind::Promise));
        statements.push(self.declare(&cell, promise, origin));
        let nothing = self.expr_of(ExprKind::Literal(Literal::Undefined), origin);
        let wait = self.expr_of(ExprKind::Await(Box::new(nothing)), origin);
        statements.push(self.stmt_of(StmtKind::Eval(wait), origin));
        let read = self.cell_read(&cell, awaited(settles), origin);
        let settled = self.expr_of(ExprKind::Await(Box::new(read)), origin);
        if settles == ReturnKind::Void || result == ReturnKind::Void {
            statements.push(self.stmt_of(StmtKind::Eval(settled), origin));
            statements.push(self.stmt_of(StmtKind::Return(None), origin));
        } else {
            statements.push(self.stmt_of(StmtKind::Return(Some(settled)), origin));
        }
        cell
    }

    /// The actual stored Promise cell and its settlement. Immutable local aliases use the
    /// shared definition census; the value of the assignment is not reevaluated or replaced.
    fn retained_independent_promise_adoption(
        &self,
        handler: &PromiseHandler,
        binding: BindingId,
        storage: ValueType,
        initial: RetainedInitial,
    ) -> Option<RetainedRejection> {
        let parameter = handler.parameters.first()?;
        let returns = then_plan::HandlerReturns::of(handler);
        if returns.falls_through || returns.values.is_empty() {
            return None;
        }
        let definitions = typeudon_hir::definitions::Definitions::of_handler(&handler.body);
        let mut settled: Option<ValueType> = None;
        for value in returns.values {
            let expr = value?;
            if then_plan::returns_binding(expr, binding) {
                return None;
            }
            let cell = self.retained_promise_value(expr, &definitions)?;
            settled = Some(match settled {
                None => cell,
                Some(previous) => previous.join(cell).ok()?,
            });
        }
        let settled = settled?;
        let kind = returning(settled);
        Some(RetainedRejection {
            storage,
            initial,
            settles: kind,
            result: kind,
            adopts: true,
            defer_try: returns.has_try,
            retained_binding: parameter.id,
            independent_returns: true,
            packet: None,
        })
    }

    fn retained_promise_value(
        &self,
        value: &Expr,
        definitions: &typeudon_hir::definitions::Definitions<'_>,
    ) -> Option<ValueType> {
        fn origin<'a>(
            value: &'a Expr,
            definitions: &'a typeudon_hir::definitions::Definitions<'a>,
            seen: &mut HashSet<BindingId>,
        ) -> Option<&'a Expr> {
            if let Some(local) = value.direct_local() {
                if !seen.insert(local) {
                    return None;
                }
                let declaration = definitions.declaration(local)?;
                if declaration.binding.declared != ValueType::builtin(BuiltinKind::Promise) {
                    return None;
                }
                origin(&declaration.initializer, definitions, seen)
            } else {
                Some(value)
            }
        }
        let value = origin(value, definitions, &mut HashSet::default())?;
        let (form, settled) = self.describe(value)?;
        // A direct call still needs to be started, and a Held descriptor is a value
        // read, not the cell being stored. Only an actual started cell may seed this proof.
        (matches!(form, Form::Started) && typeudon_hir::flow::ordinary_entry_carrier(settled))
            .then_some(settled)
    }

    fn read_only_rejection(&self, handler: &PromiseHandler) -> Option<RetainedRejection> {
        let (binding, selection) = then_plan::read_only_adoption(handler)?;
        let entry = *self.rejection_domains.get(&binding)?;
        let settled = match entry {
            RejectionEntry::Value(ty) if typeudon_hir::flow::ordinary_entry_carrier(ty) => {
                return self.retained_ordinary_result(
                    handler,
                    binding,
                    ty,
                    RetainedInitial::Reason(entry),
                );
            }
            RejectionEntry::Value(_) => return None,
            RejectionEntry::Started(settled) => settled,
        };
        let result = if selection.mixed_bare {
            settled.join(ValueType::UNDEFINED).ok()?
        } else {
            settled
        };
        let storage = packet_rejection::Storage::with_writes(
            handler,
            binding,
            &HashMap::default(),
            Some(packet_rejection::PacketAdoption::Started),
        )?;
        Some(RetainedRejection {
            storage: ValueType::builtin(BuiltinKind::ReasonPacket),
            initial: RetainedInitial::Reason(RejectionEntry::Started(settled)),
            settles: returning(settled),
            result: returning(result),
            adopts: true,
            defer_try: selection.defer_try,
            retained_binding: binding,
            independent_returns: false,
            packet: Some(storage),
        })
    }

    fn mixed_rejection(
        &self,
        handler: &PromiseHandler,
        binding: BindingId,
        entry: RejectionEntry,
        classify: impl Fn(&Expr) -> Option<RejectionEntry>,
    ) -> Option<RetainedRejection> {
        let selection = then_plan::retained_adoption_proof(handler, binding)?;
        // Unlike the joined callback result, a stored cell must be read with
        // its original physical settlement type. Keep the two domains separate.
        let mut ordinary: Option<ValueType> = None;
        let mut settled = None;
        let mut include = |source| match source {
            RejectionEntry::Value(ty) if typeudon_hir::flow::ordinary_entry_carrier(ty) => {
                ordinary = Some(match ordinary {
                    Some(previous) => previous.join(ty).ok()?,
                    None => ty,
                });
                Some(ty)
            }
            RejectionEntry::Started(ty) if settled.is_none_or(|previous| previous == ty) => {
                settled = Some(ty);
                Some(ValueType::builtin(BuiltinKind::Promise))
            }
            _ => None,
        };
        include(entry)?;
        let mut writes = HashMap::default();
        typeudon_hir::flow::live_entry_domain(
            (&handler.body).into(),
            binding,
            (),
            |value| {
                writes.insert(value.id, include(classify(value)?)?);
                Some(())
            },
            |(), ()| Some(()),
        )?;
        let (ordinary, settled) = (ordinary?, settled?);
        let mut result = ordinary.join(settled).ok()?;
        if selection.mixed_bare {
            result = result.join(ValueType::UNDEFINED).ok()?;
        }
        let storage = packet_rejection::Storage::with_writes(
            handler,
            binding,
            &writes,
            Some(packet_rejection::PacketAdoption::Mixed(ordinary)),
        )?;
        Some(RetainedRejection {
            storage: ValueType::builtin(BuiltinKind::ReasonPacket),
            initial: RetainedInitial::Reason(entry),
            settles: returning(settled),
            result: returning(result),
            adopts: true,
            defer_try: selection.defer_try,
            retained_binding: binding,
            independent_returns: false,
            packet: Some(storage),
        })
    }

    fn retained_rejection(&self, handler: &PromiseHandler) -> Option<RetainedRejection> {
        use typeudon_hir::flow::{
            checked_expression_carrier, ordinary_entry_carrier, ordinary_entry_storage,
        };
        let parameter = handler.parameters.first()?;
        let definitions = typeudon_hir::definitions::Definitions::of_handler(&handler.body);
        let classify = |value: &Expr| {
            let checked = checked_expression_carrier(value, self.operand_types);
            if let Some(settled) = self.retained_promise_value(value, &definitions) {
                // The checked scalar of an asserted expression cannot authenticate a
                // Promise cell; retain the existing refusal on inconsistent receipts.
                return (!checked.is_some_and(ordinary_entry_carrier))
                    .then_some(RejectionEntry::Started(settled));
            }
            checked
                .filter(|ty| ordinary_entry_carrier(*ty))
                .map(RejectionEntry::Value)
        };
        let domain = typeudon_hir::flow::dead_entry_domain(
            (&handler.body).into(),
            parameter.id,
            classify,
            join_entries,
        );
        let Some(domain) = domain else {
            let entry = *self.rejection_domains.get(&parameter.id)?;
            let RejectionEntry::Value(initial) = entry else {
                return self.mixed_rejection(handler, parameter.id, entry, classify);
            };
            if initial == ValueType::builtin(BuiltinKind::ReasonPacket) {
                let storage = packet_rejection::Storage::prove(
                    handler,
                    parameter.id,
                    self.operand_types,
                    self.program,
                )?;
                let mut proof = self.retained_ordinary_result(
                    handler,
                    parameter.id,
                    storage.result_carrier(),
                    RetainedInitial::Reason(entry),
                )?;
                proof.storage = initial;
                proof.packet = Some(storage);
                return Some(proof);
            }
            let ty = typeudon_hir::flow::ordinary_live_entry_domain(
                (&handler.body).into(),
                parameter.id,
                initial,
                self.operand_types,
            );
            let Some(ty) = ty else {
                return self.mixed_rejection(handler, parameter.id, entry, classify);
            };
            return self.retained_ordinary_result(
                handler,
                parameter.id,
                ty,
                RetainedInitial::Reason(entry),
            );
        };
        match domain {
            RejectionEntry::Value(ty) => {
                let storage = ordinary_entry_storage(ty)?;
                self.retained_ordinary_result(
                    handler,
                    parameter.id,
                    storage.ty,
                    RetainedInitial::Neutral(storage.initializer),
                )
            }
            RejectionEntry::Started(settled) => {
                let storage = ValueType::builtin(BuiltinKind::Promise);
                let initial = RetainedInitial::Neutral(Literal::Unset(PayloadKind::Builtin(
                    BuiltinKind::Promise,
                )));
                if let Some(result) =
                    then_plan::retained_result(handler, parameter.id, storage, self.operand_types)
                {
                    Some(RetainedRejection {
                        storage,
                        initial,
                        settles: result,
                        result,
                        adopts: false,
                        defer_try: false,
                        retained_binding: parameter.id,
                        independent_returns: false,
                        packet: None,
                    })
                } else if let Some(proof) =
                    then_plan::retained_adoption_proof(handler, parameter.id)
                {
                    let joined = if proof.mixed_bare {
                        settled.join(ValueType::UNDEFINED).ok()?
                    } else {
                        settled
                    };
                    Some(RetainedRejection {
                        storage,
                        initial,
                        settles: returning(settled),
                        result: returning(joined),
                        adopts: true,
                        defer_try: proof.defer_try,
                        retained_binding: parameter.id,
                        independent_returns: false,
                        packet: None,
                    })
                } else {
                    None
                }
            }
        }
    }

    /// Storage formation and selected completion are independent: a proved live or dead ordinary
    /// entry can feed an ordinary return, or a distinct actual started cell selected by a return.
    fn retained_ordinary_result(
        &self,
        handler: &PromiseHandler,
        binding: BindingId,
        storage: ValueType,
        initial: RetainedInitial,
    ) -> Option<RetainedRejection> {
        if let Some(result) =
            then_plan::retained_result(handler, binding, storage, self.operand_types)
        {
            Some(RetainedRejection {
                storage,
                initial,
                settles: result,
                result,
                adopts: false,
                defer_try: false,
                retained_binding: binding,
                independent_returns: false,
                packet: None,
            })
        } else {
            self.retained_independent_promise_adoption(handler, binding, storage, initial)
        }
    }

    fn assign_local(&mut self, binding: BindingId, value: Expr, origin: Origin) -> Stmt {
        let assign = self.expr_of(
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Local(binding),
                value: Box::new(value),
            },
            origin,
        );
        self.stmt_of(StmtKind::Eval(assign), origin)
    }

    fn adopt_retained_at_return(
        &mut self,
        value: Expr,
        (settles, result): (ReturnKind, ReturnKind),
        origin: Origin,
    ) -> Block {
        let mut statements = Vec::new();
        let cell = self.adopt(value, (settles, result), &mut statements, origin);
        Block {
            bindings: vec![cell],
            statements,
        }
    }

    fn prepend_catch_leave_guard(
        &mut self,
        flag: BindingId,
        catch_binding: CatchId,
        catch: &mut Block,
        origin: Origin,
    ) {
        let test = self.local(flag, origin);
        let packet = self.expr_of(ExprKind::Caught(catch_binding), origin);
        let rethrow = self.stmt_of(StmtKind::Throw(packet), origin);
        catch.statements.insert(
            0,
            self.stmt_of(
                StmtKind::If {
                    test,
                    yes: Box::new(rethrow),
                    no: None,
                },
                origin,
            ),
        );
    }

    fn guard_returned_finalizer(
        &mut self,
        flag: BindingId,
        held: BindingId,
        finalizer: Block,
        origin: Origin,
    ) -> Block {
        let saved_flag = self.binding("saved flag", ValueType::plain(ScalarKind::Boolean));
        let saved_held = self.binding("saved held", ValueType::builtin(BuiltinKind::Promise));
        let flag_read = self.local(flag, origin);
        let held_read = self.local(held, origin);
        let off = self.expr_of(ExprKind::Literal(Literal::Boolean(false)), origin);
        let restore_flag = self.local(saved_flag.id, origin);
        let restore_held = self.local(saved_held.id, origin);
        let statements = vec![
            self.declare(&saved_flag, flag_read, origin),
            self.declare(&saved_held, held_read, origin),
            self.assign_local(flag, off, origin),
            self.stmt_of(StmtKind::Block(finalizer), origin),
            self.assign_local(flag, restore_flag, origin),
            self.assign_local(held, restore_held, origin),
        ];
        Block {
            bindings: vec![saved_flag, saved_held],
            statements,
        }
    }

    fn wrap_try_deferred_adoption(
        &mut self,
        try_stmt: StmtKind,
        flag: BindingId,
        held: BindingId,
        settles: ReturnKind,
        result: ReturnKind,
        origin: Origin,
    ) -> StmtKind {
        let caught = CatchId(origin.start);
        let held_local = self.local(held, origin);
        let adopted = self.adopt_retained_at_return(held_local, (settles, result), origin);
        let off = self.expr_of(ExprKind::Literal(Literal::Boolean(false)), origin);
        let mut owe = adopted.statements;
        owe.insert(0, self.assign_local(flag, off, origin));
        let test = self.local(flag, origin);
        let owed_block = self.stmt_of(
            StmtKind::Block(Block {
                bindings: adopted.bindings,
                statements: owe,
            }),
            origin,
        );
        let owed = self.stmt_of(
            StmtKind::If {
                test,
                yes: Box::new(owed_block),
                no: None,
            },
            origin,
        );
        let packet = self.expr_of(ExprKind::Caught(caught), origin);
        StmtKind::Try {
            body: Block {
                bindings: Vec::new(),
                statements: vec![self.stmt_of(try_stmt, origin)],
            },
            catch: Some(Block {
                bindings: Vec::new(),
                statements: vec![owed, self.stmt_of(StmtKind::Throw(packet), origin)],
            }),
            catch_binding: Some(caught),
            finalizer: None,
        }
    }

    /// Adopt each proved own return at its actual evaluation site. Bare returns stay bare;
    /// returns inside `try` defer adoption until after every `finally` completes.
    fn adopt_retained_body(
        &mut self,
        body: PromiseHandlerBody,
        plan: RetainedAdoption,
        origin: Origin,
    ) -> PromiseHandlerBody {
        let RetainedAdoption {
            binding: retained_binding,
            packet_adoption,
            settles,
            result,
            defer_try,
            independent_returns,
        } = plan;
        use then_plan::returns_binding;
        let mut block = match body {
            PromiseHandlerBody::Expression(value) => Block {
                bindings: Vec::new(),
                statements: vec![self.stmt_of(StmtKind::Return(Some(*value)), origin)],
            },
            PromiseHandlerBody::Block(block) => block,
        };
        let deferred = if defer_try {
            let mut flag = self.binding("adopt", ValueType::plain(ScalarKind::Boolean));
            flag.mutable = true;
            let mut held = self.binding("held", ValueType::builtin(BuiltinKind::Promise));
            held.mutable = true;
            let off = self.expr_of(ExprKind::Literal(Literal::Boolean(false)), origin);
            let unset = self.expr_of(
                ExprKind::Literal(Literal::Unset(PayloadKind::Builtin(BuiltinKind::Promise))),
                origin,
            );
            block.bindings.push(flag.clone());
            block.bindings.push(held.clone());
            block
                .statements
                .insert(0, self.declare(&held, unset, origin));
            block.statements.insert(0, self.declare(&flag, off, origin));
            Some((flag, held))
        } else {
            None
        };
        let handler_for_defs = PromiseHandlerBody::Block(block.clone());
        let definitions_storage = independent_returns
            .then(|| typeudon_hir::definitions::Definitions::of_handler(&handler_for_defs));
        struct Returns<'a, 'b, 'd> {
            lifter: &'a mut Lifter<'b>,
            retained_binding: BindingId,
            settles: ReturnKind,
            result: ReturnKind,
            packet_adoption: Option<packet_rejection::PacketAdoption>,
            tries: usize,
            owed: bool,
            flag: Option<BindingId>,
            held: Option<BindingId>,
            independent_returns: bool,
            definitions: Option<&'d typeudon_hir::definitions::Definitions<'d>>,
        }
        impl<'a, 'b, 'd> Returns<'a, 'b, 'd> {
            fn adopts_return(&self, value: &Expr) -> bool {
                returns_binding(value, self.retained_binding)
                    || self.independent_returns
                        && self.definitions.is_some_and(|definitions| {
                            self.lifter
                                .retained_promise_value(value, definitions)
                                .is_some()
                        })
            }
        }
        impl VisitMut for Returns<'_, '_, '_> {
            fn stmt(&mut self, stmt: &mut Stmt) {
                match std::mem::replace(&mut stmt.kind, StmtKind::Empty) {
                    StmtKind::Return(Some(value)) if self.adopts_return(&value) => {
                        let origin = stmt.origin;
                        let packet_read = |lifter: &mut Lifter<'_>, host| {
                            let packet = lifter.local(self.retained_binding, origin);
                            lifter.expr_of(
                                ExprKind::Call {
                                    target: CallTarget::Host(host),
                                    receiver: Some(Box::new(packet)),
                                    arguments: Vec::new(),
                                },
                                origin,
                            )
                        };
                        let value = if self.packet_adoption.is_some() {
                            packet_read(
                                self.lifter,
                                HostCall::ReasonPacketValue(ValueType::builtin(
                                    BuiltinKind::Promise,
                                )),
                            )
                        } else {
                            value
                        };
                        if self.tries > 0
                            && let (Some(flag), Some(held)) = (self.flag, self.held)
                        {
                            self.owed = true;
                            let on = self
                                .lifter
                                .expr_of(ExprKind::Literal(Literal::Boolean(true)), stmt.origin);
                            let packet = self
                                .lifter
                                .expr_of(ExprKind::Literal(Literal::Undefined), stmt.origin);
                            let keep = self.lifter.assign_local(held, value, stmt.origin);
                            let set = self.lifter.assign_local(flag, on, stmt.origin);
                            let leave = self.lifter.stmt_of(StmtKind::Throw(packet), stmt.origin);
                            stmt.kind = StmtKind::Block(Block {
                                bindings: Vec::new(),
                                statements: vec![keep, set, leave],
                            });
                        } else {
                            stmt.kind = StmtKind::Block(self.lifter.adopt_retained_at_return(
                                value,
                                (self.settles, self.result),
                                stmt.origin,
                            ));
                        }
                        if let Some(packet_rejection::PacketAdoption::Mixed(ordinary)) =
                            self.packet_adoption
                        {
                            let test = packet_read(self.lifter, HostCall::ReasonPacketIsPromise);
                            let ordinary =
                                packet_read(self.lifter, HostCall::ReasonPacketValue(ordinary));
                            let adopt = std::mem::replace(&mut stmt.kind, StmtKind::Empty);
                            stmt.kind = StmtKind::If {
                                test,
                                yes: Box::new(self.lifter.stmt_of(adopt, origin)),
                                no: Some(Box::new(
                                    self.lifter
                                        .stmt_of(StmtKind::Return(Some(ordinary)), origin),
                                )),
                            };
                        }
                    }
                    StmtKind::Return(Some(value)) => {
                        stmt.kind = StmtKind::Return(Some(value));
                        visit_mut::walk_stmt(self, stmt);
                    }
                    StmtKind::Try {
                        body,
                        catch,
                        catch_binding,
                        finalizer,
                    } => {
                        let owed_before = self.owed;
                        self.tries += 1;
                        let mut body = body;
                        for statement in &mut body.statements {
                            self.stmt(statement);
                        }
                        let body_owed = self.owed && !owed_before;
                        let mut catch_binding = catch_binding;
                        let catch = catch.map(|mut catch| {
                            if body_owed && let Some(flag) = self.flag {
                                let catch_id =
                                    *catch_binding.get_or_insert(CatchId(stmt.origin.start));
                                self.lifter.prepend_catch_leave_guard(
                                    flag,
                                    catch_id,
                                    &mut catch,
                                    stmt.origin,
                                );
                            }
                            for statement in &mut catch.statements {
                                self.stmt(statement);
                            }
                            catch
                        });
                        let finalizer = finalizer.map(|mut finalizer| {
                            for statement in &mut finalizer.statements {
                                self.stmt(statement);
                            }
                            if self.owed
                                && let (Some(flag), Some(held)) = (self.flag, self.held)
                            {
                                self.lifter.guard_returned_finalizer(
                                    flag,
                                    held,
                                    finalizer,
                                    stmt.origin,
                                )
                            } else {
                                finalizer
                            }
                        });
                        self.tries -= 1;
                        let try_owned = self.owed && !owed_before;
                        let try_stmt = StmtKind::Try {
                            body,
                            catch,
                            catch_binding,
                            finalizer,
                        };
                        stmt.kind = if self.tries == 0
                            && try_owned
                            && let (Some(flag), Some(held)) = (self.flag, self.held)
                        {
                            self.lifter.wrap_try_deferred_adoption(
                                try_stmt,
                                flag,
                                held,
                                self.settles,
                                self.result,
                                stmt.origin,
                            )
                        } else {
                            try_stmt
                        };
                    }
                    kind => {
                        stmt.kind = kind;
                        visit_mut::walk_stmt(self, stmt);
                    }
                }
            }
            fn expr(&mut self, _: &mut Expr) {}
        }
        let deferred_ids = deferred.map(|(flag, held)| (flag.id, held.id));
        let (flag, held) = deferred_ids
            .map(|(flag, held)| (Some(flag), Some(held)))
            .unwrap_or((None, None));
        let mut returns = Returns {
            lifter: self,
            retained_binding,
            settles,
            result,
            packet_adoption,
            tries: 0,
            owed: false,
            flag,
            held,
            independent_returns,
            definitions: definitions_storage.as_ref(),
        };
        for statement in &mut block.statements {
            returns.stmt(statement);
        }
        PromiseHandlerBody::Block(block)
    }

    fn retain_parameter(
        &mut self,
        parameter: &Binding,
        proof: &RetainedRejection,
        cell: Option<&Binding>,
        origin: Origin,
    ) -> (Binding, Stmt) {
        let mut binding = parameter.clone();
        binding.declared = proof.storage;
        let initializer = match &proof.initial {
            RetainedInitial::Reason(entry) => {
                let cell = self.local(cell.expect("proved actual rejection cell").id, origin);
                let host = match entry {
                    RejectionEntry::Value(ty) if proof.packet.is_none() => {
                        HostCall::PromiseCellReasonValue(*ty)
                    }
                    RejectionEntry::Value(ty) => HostCall::PromiseCellReasonPacket(*ty),
                    RejectionEntry::Started(ty) => HostCall::PromiseCellStartedReasonPacket(*ty),
                };
                self.expr_of(
                    ExprKind::Call {
                        target: CallTarget::Host(host),
                        receiver: Some(Box::new(cell)),
                        arguments: Vec::new(),
                    },
                    origin,
                )
            }
            RetainedInitial::Neutral(initial) => {
                self.expr_of(ExprKind::Literal(initial.clone()), origin)
            }
        };
        let declaration = self.declare(&binding, initializer, origin);
        (binding, declaration)
    }

    /// A rejection handler as the body of a `catch`: its parameter is the caught value.
    fn reject(
        &mut self,
        handler: &mut PromiseHandler,
        statements: &mut Vec<Stmt>,
        plan: &Plan,
        cell: &Binding,
        origin: Origin,
    ) -> (Option<CatchId>, Option<Binding>) {
        let retained = plan.retained_rejection.as_ref().map(|proof| {
            if let Some(storage) = &proof.packet {
                packet_rejection::rewrite(self, &mut handler.body, storage);
            }
            let (binding, declaration) = self.retain_parameter(
                handler
                    .parameters
                    .first()
                    .expect("proved rejection parameter"),
                proof,
                Some(cell),
                origin,
            );
            statements.push(declaration);
            binding
        });
        let caught = handler
            .parameters
            .first()
            .filter(|_| retained.is_none())
            .map(|parameter| {
                let caught = CatchId(self.next.catch_id().expect("catch identity"));
                (
                    parameter.id,
                    caught,
                    parameter.declared != ValueType::UNKNOWN,
                )
            });
        if let Some((parameter, caught, annotated)) = caught {
            substitute_caught(&mut handler.body, parameter, caught, annotated);
        }
        let mut taken = PromiseHandler {
            parameters: Vec::new(),
            captures: Vec::new(),
            snapshots: Vec::new(),
            captures_caught: Vec::new(),
            captures_this: false,
            thenable_free_source: false,
            return_kind: plan
                .retained_rejection
                .as_ref()
                .map_or(handler.return_kind, |proof| proof.result),
            asynchronous: None,
            body: std::mem::replace(
                &mut handler.body,
                PromiseHandlerBody::Block(Block {
                    bindings: Vec::new(),
                    statements: Vec::new(),
                }),
            ),
        };
        if let Some(proof) = plan
            .retained_rejection
            .as_ref()
            .filter(|proof| proof.adopts)
        {
            taken.body = self.adopt_retained_body(
                taken.body,
                RetainedAdoption {
                    binding: proof.retained_binding,
                    packet_adoption: proof.packet.as_ref().and_then(|s| s.adoption),
                    settles: proof.settles,
                    result: plan.result,
                    defer_try: proof.defer_try,
                    independent_returns: proof.independent_returns,
                },
                origin,
            );
        }
        let settlement = plan
            .retained_rejection
            .as_ref()
            .map_or(plan.rejected, |proof| {
                Some(HandlerSettlement {
                    result: proof.result,
                    held: None,
                })
            });
        self.run(taken, statements, plan, settlement, origin);
        if awaited(plan.result).undefined || plan.result == ReturnKind::Void {
            statements.push(self.stmt_of(StmtKind::Return(None), origin));
        }
        (caught.map(|(_, caught, _)| caught), retained)
    }

    /// The value a local that waits for its first assignment holds meanwhile.
    fn zero(&mut self, ty: ValueType, origin: Origin) -> Expr {
        let literal = match ty.payload {
            Some(PayloadKind::Scalar(ScalarKind::Number)) => Literal::Number(0.0),
            Some(PayloadKind::Scalar(ScalarKind::Boolean)) => Literal::Boolean(false),
            Some(PayloadKind::Scalar(ScalarKind::String)) => Literal::String(String::new()),
            _ => unreachable!("`scalar_slot` admitted the type"),
        };
        self.expr_of(ExprKind::Literal(literal), origin)
    }
}

/// Whether the parameter of `handler` can wait for its value in a plain local that starts as the
/// zero of its type: `then(f, g)` assigns it inside the `try` that `g` guards, and `f` runs outside.
fn scalar_slot(value: ValueType, handler: &PromiseHandler) -> bool {
    let Some(parameter) = handler.parameters.first() else {
        return true;
    };
    !parameter.declared.null
        && !parameter.declared.undefined
        && parameter.declared == value
        && matches!(
            parameter.declared.payload,
            Some(PayloadKind::Scalar(
                ScalarKind::Number | ScalarKind::Boolean | ScalarKind::String
            ))
        )
}

/// Reads of the captured bindings, which are the lifted function's parameters under new names.
pub fn rename_captures(body: &mut PromiseHandlerBody, renames: &HashMap<BindingId, BindingId>) {
    struct Rename<'a>(&'a HashMap<BindingId, BindingId>);
    impl VisitMut for Rename<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            if let ExprKind::Local(id) = &mut expr.kind
                && let Some(new) = self.0.get(id)
            {
                *id = *new;
            }
            // A nested handler names what it captures beside its body, renamed with the reads.
            for handler in nested_handlers(expr) {
                for id in handler.captures.iter_mut().chain(&mut handler.snapshots) {
                    if let Some(new) = self.0.get(id) {
                        *id = *new;
                    }
                }
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    walk_body(&mut Rename(renames), body);
}

/// Reads of a rejection handler's parameter, which a `catch` clause names by its identity.
fn substitute_caught(
    body: &mut PromiseHandlerBody,
    parameter: BindingId,
    caught: CatchId,
    annotated: bool,
) {
    struct Substitute(BindingId, CatchId, bool);
    impl Substitute {
        /// A read or write through an annotated reason carries the proof it needs.
        fn demand(&self, target: &mut FieldTarget, receiver: &Expr) {
            if self.2
                && let Some(projection) = LiftedErrorMember::from_target(target)
                && receiver.direct_local() == Some(self.0)
            {
                *target = FieldTarget::Builtin(BuiltinMember::LiftedErrorMember(projection));
            }
        }
    }
    impl VisitMut for Substitute {
        fn expr(&mut self, expr: &mut Expr) {
            if let Some((target, receiver)) = read_member_mut(&mut expr.kind) {
                self.demand(target, receiver);
            }
            if let ExprKind::Local(id) = &expr.kind
                && *id == self.0
            {
                expr.kind = ExprKind::Caught(self.1);
            }
            for handler in nested_handlers(expr) {
                if let Some(at) = handler.captures.iter().position(|id| *id == self.0) {
                    handler.captures.remove(at);
                    handler.captures_caught.push(self.1);
                }
            }
            visit_mut::walk_expr(self, expr);
        }

        fn place(&mut self, place: &mut Place) {
            if let Some((target, receiver)) = written_member_mut(place) {
                self.demand(target, receiver);
            }
            visit_mut::walk_place(self, place);
        }
    }
    walk_body(&mut Substitute(parameter, caught, annotated), body);
}

/// The handlers of `expr` when it is a `then`.
fn nested_handlers(expr: &mut Expr) -> impl Iterator<Item = &mut PromiseHandler> {
    let handlers = match &mut expr.kind {
        ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } => [fulfilled.as_deref_mut(), rejected.as_deref_mut()],
        _ => [None, None],
    };
    handlers.into_iter().flatten()
}

fn walk_body(visitor: &mut impl VisitMut, body: &mut PromiseHandlerBody) {
    match body {
        PromiseHandlerBody::Expression(value) => visitor.expr(value),
        PromiseHandlerBody::Block(block) => {
            for statement in &mut block.statements {
                visitor.stmt(statement);
            }
        }
    }
}

fn fulfils(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::PromiseThen {
            fulfilled: Some(_),
            ..
        }
    )
}

/// A read-only reason can become a selected started-cell receipt after the
/// shared producer analysis. Before that analysis retain just its binding ID.
fn read_only_reason_binding(handler: &PromiseHandler) -> Option<BindingId> {
    let parameter = handler.parameters.first()?;
    (handler.asynchronous.is_none()
        && !typeudon_hir::catch_mutations::rejection_parameter_requires_storage(handler))
    .then_some(parameter.id)
}

fn read_only_entry(
    handler: &PromiseHandler,
    domains: &HashMap<BindingId, RejectionEntry>,
) -> Option<RejectionEntry> {
    // The producer-side request already authenticated selected returns.
    // The actual body is checked once again when it is lifted.
    let entry = *domains.get(&read_only_reason_binding(handler)?)?;
    match entry {
        RejectionEntry::Started(_) => Some(entry),
        RejectionEntry::Value(ty) => {
            typeudon_hir::flow::ordinary_entry_carrier(ty).then_some(entry)
        }
    }
}

/// Whether every handler of a dropped chain can run as a statement of the dispatch routine.
fn chain_is_statement_form(
    expr: &Expr,
    mut read_only_receipt: impl FnMut(&PromiseHandler) -> bool,
) -> bool {
    if let ExprKind::PromiseThen {
        promise,
        fulfilled,
        rejected,
    } = &expr.kind
        && !then_plan::dispatchable(promise, fulfilled, rejected)
    {
        return false;
    }
    let mut next = Some(expr);
    // Why lifted: the dispatch routine takes the value a later stage reads from an expression
    // only. A chain of `catch` stages alone reads none and stays.
    let mut intermediate = false;
    let mut read_above = false;
    while let Some(Expr {
        kind:
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            },
        ..
    }) = next
    {
        if rejected.as_deref().is_some_and(&mut read_only_receipt) {
            return false;
        }
        if fulfilled.iter().chain(rejected).any(|handler| {
            !statement_form(handler)
                || returns_promise(handler)
                || (intermediate
                    && (read_above || fulfils(promise))
                    && matches!(handler.body, PromiseHandlerBody::Block(_)))
        }) {
            return false;
        }
        intermediate = true;
        read_above |= fulfilled.is_some();
        next = Some(promise);
    }
    true
}

/// Whether a dropped `then` handler can run as a statement of the dispatch routine: it reads and
/// writes locals and the behaviour's own fields, reads the fields of its object parameter and
/// calls. Anything else (module variables, indexing, updates, other objects' fields, `try`,
/// `this`, an await or a nested `then`) needs the frame of a function, so the pass lifts the
/// `then` into one instead of leaving it for the dispatch routine, which would refuse it.
pub fn statement_form(handler: &PromiseHandler) -> bool {
    if handler.asynchronous.is_some() {
        return false;
    }
    let object_parameter = handler.parameters.first().and_then(|parameter| {
        if parameter.declared.nullable() {
            return None;
        }
        match parameter.declared.payload {
            Some(PayloadKind::Object(shape)) => Some((parameter.id, shape)),
            _ => None,
        }
    });
    struct Form {
        plain: bool,
        object_parameter: Option<(BindingId, ShapeId)>,
    }
    impl Visit for Form {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Get { target, receiver } = &expr.kind {
                // The behaviour's own field is read when the handler runs, as a write to it
                // is, and as the same handler reads it in Node.
                self.plain &= match (target, receiver.as_deref(), self.object_parameter) {
                    (FieldTarget::Behavior(_), None, _) => true,
                    (FieldTarget::Native(member), None, _) if member.is_behaviour_owner() => true,
                    (
                        FieldTarget::Object { shape, .. },
                        Some(Expr {
                            kind: ExprKind::Local(id),
                            ..
                        }),
                        Some((parameter, expected)),
                    ) => *id == parameter && *shape == expected,
                    _ => false,
                };
            }
            if let ExprKind::Assign {
                operator, target, ..
            } = &expr.kind
            {
                self.plain &= *operator == AssignmentOperator::Assign
                    && matches!(
                        target,
                        Place::Local(_)
                            | Place::Field {
                                target: FieldTarget::Behavior(_),
                                receiver: None
                            }
                    );
            }
            // An adopting Promise becomes a function, and only the lifting of a handler reaches
            // the ones in its body.
            self.plain &= adoption(expr).is_none();
            // Every kind is named so that a new one must be classified here rather than
            // inheriting "plain" from a wildcard.
            self.plain &= match &expr.kind {
                ExprKind::Module(_)
                | ExprKind::This
                | ExprKind::Caught(_)
                | ExprKind::CaughtIsError(_)
                | ExprKind::SetCaughtScalar { .. }
                | ExprKind::Index(_)
                | ExprKind::Update { .. }
                | ExprKind::Await(_)
                | ExprKind::PromiseThen { .. } => false,
                // Starting a call or a combinator adds jobs, which the dispatch routine cannot do
                // while its handlers are emitted. Making a settled cell does not.
                ExprKind::Call {
                    target:
                        CallTarget::Host(HostCall::PromiseStart | HostCall::PromiseCombinator { .. }),
                    ..
                } => false,
                ExprKind::Literal(_)
                | ExprKind::Local(_)
                | ExprKind::ViewUpcast { .. }
                | ExprKind::ViewDowncast { .. }
                | ExprKind::MixedNarrow { .. }
                | ExprKind::NumberText { .. }
                | ExprKind::ViewIs { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Binary { .. }
                | ExprKind::Logical { .. }
                | ExprKind::Conditional { .. }
                | ExprKind::Assign { .. }
                | ExprKind::Get { .. }
                | ExprKind::New { .. }
                | ExprKind::Call { .. }
                | ExprKind::Record { .. }
                | ExprKind::Array { .. }
                | ExprKind::Template { .. } => true,
            };
            visit::walk_expr(self, expr);
        }
        fn stmt(&mut self, stmt: &Stmt) {
            self.plain &= match &stmt.kind {
                StmtKind::Try { .. } => false,
                StmtKind::Throw(_)
                | StmtKind::Block(_)
                | StmtKind::Declare(_)
                | StmtKind::Eval(_)
                | StmtKind::Empty
                | StmtKind::If { .. }
                | StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
                | StmtKind::Switch { .. }
                | StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Return(_) => true,
            };
            visit::walk_stmt(self, stmt);
        }
    }
    let mut form = Form {
        plain: true,
        object_parameter,
    };
    match &handler.body {
        PromiseHandlerBody::Expression(body) => form.expr(body),
        PromiseHandlerBody::Block(block) => {
            for statement in &block.statements {
                form.stmt(statement);
            }
        }
    }
    form.plain
}
