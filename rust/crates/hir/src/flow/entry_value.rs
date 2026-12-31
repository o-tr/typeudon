//! A lexical entry value may be omitted only when every observation is preceded by a real
//! replacement. The stored value and its carrier are independent of the omitted entrance.
use crate::actions::{assigned_local, plain_local_replacement};
use crate::completion_flow::{
    AbruptStates, LoopIteration, SwitchWalk, loop_fixed_point, switch_exit,
};
use crate::visit::{self, Visit};
use crate::*;

pub enum EntryBody<'a> {
    Expression(&'a Expr),
    Statements(&'a [Stmt]),
}

impl<'a> From<&'a PromiseHandlerBody> for EntryBody<'a> {
    fn from(body: &'a PromiseHandlerBody) -> Self {
        match body {
            PromiseHandlerBody::Expression(value) => Self::Expression(value),
            PromiseHandlerBody::Block(block) => Self::Statements(&block.statements),
        }
    }
}

/// The ordinary storage that can hold every replacement of an unobserved entry value.
/// The initializer is unobservable, not a substitute for a possibly observed input.
#[derive(Clone, Debug)]
pub struct DeadEntryStorage {
    pub ty: ValueType,
    pub initializer: Literal,
}

/// An ordinary primitive scalar-set carrier and absence. It may join the exact tagged
/// primitive kinds, but not an opaque value or a Promise without an adoption proof.
pub fn ordinary_entry_carrier(ty: ValueType) -> bool {
    let supported = |kind| {
        matches!(
            kind,
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean
        )
    };
    match ty.payload {
        None => true,
        Some(PayloadKind::Scalar(kind)) => supported(kind),
        Some(PayloadKind::Mixed(kinds)) => kinds.kinds().all(supported),
        _ => false,
    }
}

/// A source operand receipt or an actual typed value in the IR; an internal unset
/// initializer is not evidence of a value the program can store or return.
pub fn checked_expression_carrier(
    expr: &Expr,
    checked: &HashMap<ExprId, ValueType>,
) -> Option<ValueType> {
    match &expr.kind {
        ExprKind::Literal(Literal::Unset(_)) => None,
        ExprKind::Literal(literal) => Some(literal.value_type()),
        ExprKind::MixedNarrow { to, .. } => Some(*to),
        ExprKind::Await(_)
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::NumberText { .. }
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
        | ExprKind::PromiseThen { .. } => checked.get(&expr.id).copied(),
    }
}

fn initial(ty: ValueType) -> Option<Literal> {
    if !ordinary_entry_carrier(ty) {
        return None;
    }
    if ty.undefined {
        return Some(Literal::Undefined);
    }
    if ty.null {
        return Some(Literal::Null);
    }
    let kind = match ty.payload? {
        PayloadKind::Scalar(kind) => kind,
        PayloadKind::Mixed(kinds) => kinds.kinds().next()?,
        _ => return None,
    };
    Some(match kind {
        ScalarKind::Number => Literal::Number(0.0),
        ScalarKind::String => Literal::String(String::new()),
        ScalarKind::Boolean => Literal::Boolean(false),
        _ => return None,
    })
}

/// The ordinary carrier and neutral initializer for a proven dead entry.
pub fn ordinary_entry_storage(ty: ValueType) -> Option<DeadEntryStorage> {
    Some(DeadEntryStorage {
        ty,
        initializer: initial(ty)?,
    })
}

/// A sound, deliberately bounded entry-use proof. Conditional and logical paths join; loops,
/// switches and try scopes preserve the incoming possibility and may not prove a replacement.
/// Nested jobs cannot carry a writable alias of this local. Ordinary sequential evaluation uses
/// the shared HIR child order and `assigned_local` action, not source expressions' spelling.
/// The consumer classifies each actual replacement and joins its own carrier domain; neither
/// source type nor a literal initializer can establish that the entry value is unobserved.
pub fn dead_entry_domain<D>(
    body: EntryBody<'_>,
    binding: BindingId,
    mut classify: impl FnMut(&Expr) -> Option<D>,
    mut join: impl FnMut(D, D) -> Option<D>,
) -> Option<D> {
    entry_domain(body, binding, None, &mut classify, &mut join, None).map(|(domain, _)| domain)
}

/// Retain an actual initial value and every replacement in one proved storage domain.
/// The caller supplies the actual entry receipt; unknown or captured state cannot stand in
/// for it. The same evaluation and write authority proves both live and dead entry storage.
pub fn live_entry_domain<D>(
    body: EntryBody<'_>,
    binding: BindingId,
    initial: D,
    mut classify: impl FnMut(&Expr) -> Option<D>,
    mut join: impl FnMut(D, D) -> Option<D>,
) -> Option<D> {
    entry_domain(body, binding, Some(initial), &mut classify, &mut join, None)
        .map(|(domain, _)| domain)
}

/// A consumer-authenticated observation or replacement of one entry value.
/// A replacement must have no receiver evaluation beyond its supplied RHS.
pub enum EntryAction<'e> {
    Ignore,
    Observe,
    Replace(&'e Expr),
    Reject,
}

/// Proves that every actual observation of a selected storage entry follows
/// a replacement in this invocation. The consumer identifies its storage
/// and effects; this walk owns evaluation order, alternatives, loops and
/// abrupt completions for both lexical and nonlexical entry values.
pub fn observations_after_replacement(
    body: EntryBody<'_>,
    action: &dyn for<'e> Fn(&'e Expr) -> EntryAction<'e>,
) -> bool {
    let mut walk = EntryWalk {
        binding: None,
        action: Some(action),
        track_local_values: false,
        classify: &mut |_| Some(()),
        join: &mut |(), ()| Some(()),
        original: true,
        live_original: false,
        replacement: true,
        deferred: false,
        valid: true,
        stored: Some(()),
        guards: Some(Guards {
            predicate: &|_| false,
            replacement: &|_| false,
            current: false,
            value: None,
            reachable: true,
            exits: AbruptStates::default(),
            reads: HashMap::default(),
        }),
    };
    walk.body(body);
    walk.valid
}

/// The exact lexical reads after an entry replacement and the reads whose current
/// value is established by an authenticated predicate or replacement. A guard is
/// never a receipt for an older value of a mutable binding.
#[derive(Default)]
pub struct EntryReadFacts {
    pub replaced: HashSet<ExprId>,
    pub guarded: HashSet<ExprId>,
    /// An exact RHS whose store reaches every execution of this read.
    pub values: HashMap<ExprId, ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct EntryPath {
    original: bool,
    guarded: bool,
    value: Option<ExprId>,
}
impl EntryPath {
    fn with_guard(self, guarded: bool) -> Self {
        Self { guarded, ..self }
    }
}
/// `None` is an unreachable normal path, not an unproved value.
type Reach = Option<EntryPath>;
fn join_paths(a: Reach, b: Reach) -> Reach {
    match (a, b) {
        (Some(a), Some(b)) => Some(EntryPath {
            original: a.original || b.original,
            guarded: a.guarded && b.guarded,
            value: (a.value == b.value).then_some(a.value).flatten(),
        }),
        (state, None) | (None, state) => state,
    }
}

#[derive(Clone, Copy)]
struct ReadReceipt {
    replaced: bool,
    guarded: bool,
    value: Option<ExprId>,
}

struct Guards<'a> {
    predicate: &'a dyn Fn(&Expr) -> bool,
    replacement: &'a dyn Fn(&Expr) -> bool,
    current: bool,
    value: Option<ExprId>,
    reachable: bool,
    exits: AbruptStates<EntryPath>,
    reads: HashMap<ExprId, ReadReceipt>,
}
impl Guards<'_> {
    fn finish(self) -> EntryReadFacts {
        let mut facts = EntryReadFacts::default();
        for (id, receipt) in self.reads {
            if receipt.replaced {
                facts.replaced.insert(id);
            }
            if receipt.guarded {
                facts.guarded.insert(id);
            }
            if let Some(value) = receipt.value {
                facts.values.insert(id, value);
            }
        }
        facts
    }
    fn observe(&mut self, id: ExprId, receipt: ReadReceipt) {
        // A repeated iteration or cleanup must not let one visited path prove
        // a read reached without that same current value on another path.
        self.reads
            .entry(id)
            .and_modify(|prior| {
                prior.replaced &= receipt.replaced;
                prior.guarded &= receipt.guarded;
                if prior.value != receipt.value {
                    prior.value = None;
                }
            })
            .or_insert(receipt);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopKind {
    Tested,
    Do,
    Of,
}
#[derive(Clone, Copy)]
enum Abrupt {
    Break,
    Continue,
    Return,
    Throw,
}

pub fn entry_read_facts(
    body: EntryBody<'_>,
    binding: BindingId,
    predicate: &dyn Fn(&Expr) -> bool,
    replacement: &dyn Fn(&Expr) -> bool,
) -> Option<EntryReadFacts> {
    entry_domain(
        body,
        binding,
        Some(()),
        &mut |_| Some(()),
        &mut |(), ()| Some(()),
        Some(Guards {
            predicate,
            replacement,
            current: false,
            value: None,
            reachable: true,
            exits: AbruptStates::default(),
            reads: HashMap::default(),
        }),
    )
    .and_then(|(_, guards)| guards.map(Guards::finish))
}

/// The actual local stores that reach each read on every path of one
/// ordinary body. A join of different sources, an unsupported write, or
/// an unexecuted declaration cannot prove a selected value. Unlike an
/// entrance-only query, the selected local's declaration is itself a store.
pub(super) fn local_read_values(
    body: EntryBody<'_>,
    binding: BindingId,
) -> Option<HashMap<ExprId, ExprId>> {
    let mut walk = EntryWalk {
        binding: Some(binding),
        action: None,
        track_local_values: true,
        classify: &mut |_| Some(()),
        join: &mut |(), ()| Some(()),
        original: true,
        live_original: true,
        replacement: true,
        deferred: false,
        valid: true,
        stored: Some(()),
        guards: Some(Guards {
            predicate: &|_| false,
            replacement: &|_| false,
            current: false,
            value: None,
            reachable: true,
            exits: AbruptStates::default(),
            reads: HashMap::default(),
        }),
    };
    walk.body(body);
    walk.valid.then(|| walk.guards.unwrap().finish().values)
}

/// The same finite ordinary representation for an actual live entry and all
/// its independent checked replacements. The producer authenticates the
/// initial value; the shared entry walk proves every written replacement.
pub fn ordinary_live_entry_domain(
    body: EntryBody<'_>,
    binding: BindingId,
    initial: ValueType,
    checked: &HashMap<ExprId, ValueType>,
) -> Option<ValueType> {
    live_entry_domain(
        body,
        binding,
        initial,
        |value| checked_expression_carrier(value, checked).filter(|ty| ordinary_entry_carrier(*ty)),
        |a, b| a.join(b).ok().filter(|ty| ordinary_entry_carrier(*ty)),
    )
}

/// The proved opaque non-thenable carrier for an actual live entry and all its
/// independent checked primitive replacements. The producer authenticates the
/// initial carrier; only primitives may enter the same finite opaque storage.
pub fn opaque_live_entry_domain(
    body: EntryBody<'_>,
    binding: BindingId,
    initial: ValueType,
    checked: &HashMap<ExprId, ValueType>,
) -> Option<ValueType> {
    if initial != ValueType::OPAQUE_NON_THENABLE {
        return None;
    }
    live_entry_domain(
        body,
        binding,
        initial,
        |value| {
            checked_expression_carrier(value, checked)
                .filter(|ty| ordinary_entry_carrier(*ty) || *ty == ValueType::OPAQUE_NON_THENABLE)
        },
        |a, b| {
            a.join(b)
                .ok()
                .filter(|ty| *ty == ValueType::OPAQUE_NON_THENABLE)
        },
    )
}

/// Preserve the actual representation required by authenticated narrowing
/// projections even in an emitted branch which is impossible at this entry.
pub fn preserves_narrowed_entry_reads(
    body: EntryBody<'_>,
    binding: BindingId,
    storage: ValueType,
) -> bool {
    struct NarrowedRead {
        binding: BindingId,
        storage: ValueType,
        preserves: bool,
    }

    impl Visit for NarrowedRead {
        fn expr(&mut self, expr: &Expr) {
            if let Some((value, to)) = expr.narrowed_projection()
                && value.direct_local() == Some(self.binding)
            {
                self.preserves &= match to.payload {
                    Some(PayloadKind::Scalar(wanted)) => {
                        self.storage.opaque_primitive_projection(wanted).is_some()
                    }
                    _ => false,
                };
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut walk = NarrowedRead {
        binding,
        storage,
        preserves: true,
    };
    match body {
        EntryBody::Expression(value) => walk.expr(value),
        EntryBody::Statements(statements) => {
            for statement in statements {
                walk.stmt(statement);
            }
        }
    }
    walk.preserves
}

#[derive(Clone, Copy)]
struct BranchGuards {
    yes: bool,
    no: bool,
}

impl BranchGuards {
    fn both(current: bool) -> Self {
        Self {
            yes: current,
            no: current,
        }
    }
}

fn entry_domain<'g, D>(
    body: EntryBody<'_>,
    binding: BindingId,
    initial: Option<D>,
    classify: &mut dyn FnMut(&Expr) -> Option<D>,
    join: &mut dyn FnMut(D, D) -> Option<D>,
    guards: Option<Guards<'g>>,
) -> Option<(D, Option<Guards<'g>>)> {
    let mut walk = EntryWalk {
        binding: Some(binding),
        action: None,
        track_local_values: false,
        classify,
        join,
        original: true,
        live_original: initial.is_some(),
        replacement: true,
        deferred: false,
        valid: true,
        stored: initial,
        guards,
    };
    walk.body(body);
    walk.valid.then_some((walk.stored?, walk.guards))
}

struct EntryWalk<'a, 'g, D> {
    binding: Option<BindingId>,
    action: Option<&'a dyn for<'e> Fn(&'e Expr) -> EntryAction<'e>>,
    track_local_values: bool,
    classify: &'a mut dyn FnMut(&Expr) -> Option<D>,
    join: &'a mut dyn FnMut(D, D) -> Option<D>,
    original: bool,
    live_original: bool,
    replacement: bool,
    deferred: bool,
    valid: bool,
    stored: Option<D>,
    guards: Option<Guards<'g>>,
}

/// A `switch` whose comparisons say nothing about the entry value.
struct Cases<'w, 'a, 'g, 'c, D> {
    walk: &'w mut EntryWalk<'a, 'g, D>,
    cases: &'c [SwitchCase],
}

impl<D> SwitchWalk for Cases<'_, '_, '_, '_, D> {
    type State = EntryPath;

    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }

    fn test(&mut self, case: usize, state: Reach) -> Reach {
        self.walk.restore(state);
        if let Some(test) = &self.cases[case].test {
            self.walk.expr(test);
        }
        self.walk.path()
    }

    fn body(&mut self, case: usize, state: Reach) -> Reach {
        self.walk.restore(state);
        self.walk.statements(&self.cases[case].body);
        self.walk.path()
    }

    fn join(&self, left: Reach, right: Reach) -> Reach {
        join_paths(left, right)
    }
}

impl<D> EntryWalk<'_, '_, D> {
    fn body(&mut self, body: EntryBody<'_>) {
        match body {
            EntryBody::Expression(value) => self.expr(value),
            EntryBody::Statements(statements) => {
                for statement in statements {
                    self.stmt(statement);
                }
            }
        }
    }

    fn guarded(&self) -> bool {
        self.guards.as_ref().is_some_and(|guard| guard.current)
    }

    fn set_guard(&mut self, current: bool) {
        if let Some(guard) = &mut self.guards {
            guard.current = current;
        }
    }

    fn current_value(&self) -> Option<ExprId> {
        self.guards.as_ref().and_then(|guard| guard.value)
    }

    fn set_value(&mut self, value: Option<ExprId>) {
        if let Some(guard) = &mut self.guards {
            guard.value = value;
        }
    }

    fn path(&self) -> Reach {
        self.guards
            .as_ref()
            .is_none_or(|guard| guard.reachable)
            .then_some(EntryPath {
                original: self.original,
                guarded: self.guarded(),
                value: self.current_value(),
            })
    }

    fn restore(&mut self, path: Reach) {
        self.original = path.is_none_or(|state| state.original);
        if let Some(guard) = &mut self.guards {
            guard.reachable = path.is_some();
            guard.current = path.is_some_and(|state| state.guarded);
            guard.value = path.and_then(|state| state.value);
        }
    }

    fn structured(&self) -> bool {
        self.guards.is_some() && self.replacement && !self.deferred
    }

    fn choice(
        &mut self,
        branches: BranchGuards,
        yes: impl FnOnce(&mut Self),
        no: impl FnOnce(&mut Self),
    ) {
        let start = self.path();
        self.restore(start.map(|state| state.with_guard(branches.yes)));
        yes(self);
        let left = self.path();
        self.restore(start.map(|state| state.with_guard(branches.no)));
        no(self);
        self.restore(join_paths(left, self.path()));
    }

    /// Evaluation of a condition yields separate actual-exit facts. A short
    /// circuit may skip its RHS, and an RHS store invalidates the older test.
    fn condition(&mut self, expr: &Expr) -> BranchGuards {
        match &expr.kind {
            ExprKind::Unary {
                operator: UnaryOperator::LogicalNot,
                argument,
            } => {
                let inner = self.condition(argument);
                BranchGuards {
                    yes: inner.no,
                    no: inner.yes,
                }
            }
            ExprKind::Logical {
                operator: operator @ (LogicalOperator::And | LogicalOperator::Or),
                left,
                right,
            } => {
                let left = self.condition(left);
                let original = self.original;
                let value = self.current_value();
                let and = *operator == LogicalOperator::And;
                self.set_guard(if and { left.yes } else { left.no });
                let right = self.condition(right);
                self.original |= original;
                if self.current_value() != value {
                    self.set_value(None);
                }
                let branches = if and {
                    BranchGuards {
                        yes: right.yes,
                        no: left.no && right.no,
                    }
                } else {
                    BranchGuards {
                        yes: left.yes && right.yes,
                        no: right.no,
                    }
                };
                self.set_guard(branches.yes && branches.no);
                branches
            }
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
            | ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                ..
            }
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
            | ExprKind::PromiseThen { .. } => {
                self.expr(expr);
                if self
                    .guards
                    .as_ref()
                    .is_some_and(|guard| (guard.predicate)(expr))
                {
                    BranchGuards {
                        yes: true,
                        no: false,
                    }
                } else {
                    BranchGuards::both(self.guarded())
                }
            }
        }
    }

    fn store(&mut self, value: &Expr) {
        self.expr(value);
        let Some(ty) = (self.classify)(value) else {
            self.valid = false;
            return;
        };
        self.stored = match self.stored.take() {
            Some(previous) => (self.join)(previous, ty),
            None => Some(ty),
        };
        self.valid &= self.stored.is_some() && !self.deferred;
        if let Some(guard) = &mut self.guards {
            guard.current = self.replacement && (guard.replacement)(value);
            guard.value =
                (self.track_local_values && self.replacement && !self.deferred).then_some(value.id);
        }
        if self.replacement {
            self.original = false;
        }
        // Without an exact raising analysis, a try can throw at its entrance
        // or after any actual state change, as in the constructor flow.
        self.note_throw_state();
    }

    fn nested(&mut self, handler: &PromiseHandler) {
        self.valid &= self
            .binding
            .is_none_or(|binding| !handler.captures.contains(&binding));
        let state = (self.original, self.replacement, self.deferred);
        let guard = self.guarded();
        let value = self.current_value();
        self.set_guard(false);
        self.set_value(None);
        self.original = true;
        self.replacement = false;
        self.deferred = true;
        self.body((&handler.body).into());
        (self.original, self.replacement, self.deferred) = state;
        self.set_guard(guard);
        self.set_value(value);
    }

    /// Why never from a structured walk: a jump inside would not be recorded as a way out, and
    /// the paths after it would miss the state it leaves.
    fn conservative(&mut self, statement: &Stmt) {
        debug_assert!(!self.structured());
        let state = (self.original, self.replacement);
        self.replacement = false;
        self.set_guard(false);
        self.set_value(None);
        visit::walk_stmt(self, statement);
        (self.original, self.replacement) = state;
        self.set_guard(false);
        self.set_value(None);
    }

    fn note_throw_state(&mut self) {
        let path = self.path();
        if !self.deferred
            && let Some(guard) = &mut self.guards
        {
            guard.exits.throws = join_paths(guard.exits.throws.take(), path);
        }
    }

    fn abrupt(&mut self, kind: Abrupt) {
        let path = self.path();
        let exits = &mut self.guards.as_mut().expect("structured entry path").exits;
        let destination = match kind {
            Abrupt::Break => &mut exits.breaks,
            Abrupt::Continue => &mut exits.continues,
            Abrupt::Return => &mut exits.returns,
            Abrupt::Throw => &mut exits.throws,
        };
        *destination = join_paths(destination.take(), path);
        self.restore(None);
    }

    fn declarations(&mut self, declarations: &[Declaration]) {
        for declaration in declarations {
            if self.track_local_values && Some(declaration.binding.id) == self.binding {
                self.store(&declaration.initializer);
            } else {
                self.valid &= Some(declaration.binding.id) != self.binding;
                self.expr(&declaration.initializer);
            }
        }
    }

    fn statements(&mut self, statements: &[Stmt]) {
        for statement in statements {
            self.stmt(statement);
        }
    }

    fn test_paths(&mut self, test: Option<&Expr>, entry: Reach, kind: LoopKind) -> (Reach, Reach) {
        self.restore(entry);
        if entry.is_none() {
            return (None, None);
        }
        let Some(test) = test else {
            return (entry, (kind == LoopKind::Of).then_some(entry).flatten());
        };
        let branches = self.condition(test);
        let end = self.path();
        let yes = end.map(|state| state.with_guard(branches.yes));
        let no = end.map(|state| state.with_guard(branches.no));
        match crate::completion_flow::normal_boolean_literal(test) {
            Some(true) => (yes, None),
            Some(false) => (None, no),
            None => (yes, no),
        }
    }

    fn continued(&mut self) -> Reach {
        let normal = self.path();
        let exits = &mut self.guards.as_mut().expect("structured loop").exits;
        join_paths(normal, exits.continues.take())
    }

    fn structured_loop(
        &mut self,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
        kind: LoopKind,
    ) {
        let entry = self.path();
        let exits = &mut self.guards.as_mut().expect("structured loop").exits;
        let outer_breaks = exits.breaks.take();
        let outer_continues = exits.continues.take();
        let end = loop_fixed_point(
            entry,
            |head| {
                let exits = &mut self.guards.as_mut().expect("structured loop").exits;
                exits.breaks = None;
                exits.continues = None;
                let (backedge, test_exit) = if kind == LoopKind::Do {
                    self.restore(head);
                    self.stmt(body);
                    let at_test = self.continued();
                    self.test_paths(test, at_test, kind)
                } else {
                    let (body_entry, test_exit) = self.test_paths(test, head, kind);
                    self.restore(body_entry);
                    self.stmt(body);
                    let backedge = self.continued();
                    self.restore(backedge);
                    if backedge.is_some()
                        && let Some(update) = update
                    {
                        self.expr(update);
                    }
                    (self.path(), test_exit)
                };
                let breaks = self
                    .guards
                    .as_mut()
                    .expect("structured loop")
                    .exits
                    .breaks
                    .take();
                LoopIteration {
                    test_exit,
                    backedge,
                    breaks,
                }
            },
            join_paths,
        );
        let exits = &mut self.guards.as_mut().expect("structured loop").exits;
        exits.breaks = outer_breaks;
        exits.continues = outer_continues;
        self.restore(end);
    }

    fn structured_switch(&mut self, discriminant: &Expr, cases: &[SwitchCase]) {
        self.expr(discriminant);
        let entry = self.path();
        let end = switch_exit(&mut Cases { walk: self, cases }, entry, |switch| {
            let guards = switch.walk.guards.as_mut();
            &mut guards.expect("structured switch").exits.breaks
        });
        self.restore(end);
    }

    fn attempt(&mut self, body: &Block, catch: Option<&Block>, finalizer: Option<&Block>) {
        let entry = self.path();
        let exits = &mut self.guards.as_mut().expect("structured try").exits;
        let outer = std::mem::take(exits);
        exits.throws = entry;
        self.statements(&body.statements);
        let mut normal = self.path();
        if let Some(catch) = catch {
            let caught = self
                .guards
                .as_mut()
                .expect("structured try")
                .exits
                .throws
                .take();
            self.guards.as_mut().expect("structured catch").exits.throws = caught;
            self.restore(caught);
            self.statements(&catch.statements);
            normal = join_paths(normal, self.path());
        }
        let inner = std::mem::replace(
            &mut self.guards.as_mut().expect("structured try").exits,
            outer,
        );
        if let Some(finalizer) = finalizer {
            // Every pending completion enters the same cleanup, with a
            // conservative common fact. Walk it once; only its normal paths
            // resume each original kind of completion.
            let entrance = inner.joined_with(normal, join_paths);
            self.restore(entrance);
            self.statements(&finalizer.statements);
            let cleanup = self.path();
            let leaving = inner.through_finalizer(|_| cleanup);
            self.guards
                .as_mut()
                .expect("structured cleanup")
                .exits
                .merge_with(leaving, join_paths);
            self.restore(normal.and(cleanup));
        } else {
            self.guards
                .as_mut()
                .expect("structured try")
                .exits
                .merge_with(inner, join_paths);
            self.restore(normal);
        }
    }
}

impl<D> Visit for EntryWalk<'_, '_, D> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(action) = self.action {
            match action(expr) {
                EntryAction::Ignore => {}
                EntryAction::Observe => {
                    self.valid &= (!self.original || self.live_original) && !self.deferred;
                }
                EntryAction::Replace(value) => {
                    self.store(value);
                    return;
                }
                EntryAction::Reject => {
                    self.valid = false;
                    return;
                }
            }
        }
        if self.binding.is_some() && expr.direct_local() == self.binding {
            self.valid &= (!self.original || self.live_original) && !self.deferred;
            if !self.deferred
                && let Some(guard) = &mut self.guards
            {
                guard.observe(
                    expr.id,
                    ReadReceipt {
                        replaced: !self.original,
                        guarded: guard.current && self.replacement,
                        value: if self.replacement { guard.value } else { None },
                    },
                );
            }
        }
        if let Some(binding) = self.binding
            && assigned_local(expr) == Some(binding)
        {
            if let Some(value) = plain_local_replacement(expr, binding) {
                self.store(value);
            } else {
                // A compound assignment or update reads the incoming value and has no
                // independent checked RHS carrier for its resulting store.
                self.valid = false;
            }
            return;
        }
        match &expr.kind {
            ExprKind::Conditional { test, yes, no } => {
                let branches = self.condition(test);
                self.choice(branches, |walk| walk.expr(yes), |walk| walk.expr(no));
            }
            ExprKind::Logical {
                operator: LogicalOperator::And | LogicalOperator::Or,
                ..
            } => {
                self.condition(expr);
            }
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => {
                self.expr(left);
                let branches = BranchGuards::both(self.guarded());
                self.choice(branches, |walk| walk.expr(right), |_| {});
            }
            ExprKind::Assign {
                operator:
                    AssignmentOperator::LogicalAnd
                    | AssignmentOperator::LogicalOr
                    | AssignmentOperator::LogicalNullish,
                target,
                value,
            } => {
                visit::walk_place(self, target);
                let branches = BranchGuards::both(self.guarded());
                self.choice(branches, |walk| walk.expr(value), |_| {});
            }
            ExprKind::Array { .. } => {
                // Guarded array items may skip their value. No nested item may
                // establish the replacement on every subsequent path.
                let state = (self.original, self.replacement);
                self.replacement = false;
                self.set_guard(false);
                visit::walk_expr(self, expr);
                (self.original, self.replacement) = state;
                self.set_guard(false);
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.expr(promise);
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    self.nested(handler);
                }
            }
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
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Template { .. } => visit::walk_expr(self, expr),
        }
    }

    fn stmt(&mut self, stmt: &Stmt) {
        if self.structured() && self.path().is_none() {
            return;
        }
        match &stmt.kind {
            StmtKind::If { test, yes, no } => {
                let branches = self.condition(test);
                self.choice(
                    branches,
                    |walk| walk.stmt(yes),
                    |walk| {
                        if let Some(no) = no {
                            walk.stmt(no);
                        }
                    },
                );
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.valid &= Some(binding.id) != self.binding;
                if self.structured() {
                    self.expr(iterable);
                    self.structured_loop(None, None, body, LoopKind::Of);
                } else {
                    self.conservative(stmt);
                }
            }
            StmtKind::While { test, body } if self.structured() => {
                self.structured_loop(Some(test), None, body, LoopKind::Tested)
            }
            StmtKind::DoWhile { body, test } if self.structured() => {
                self.structured_loop(Some(test), None, body, LoopKind::Do)
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } if self.structured() => {
                match init {
                    Some(ForInit::Declarations(declarations)) => self.declarations(declarations),
                    Some(ForInit::Expression(value)) => self.expr(value),
                    None => {}
                }
                self.structured_loop(test.as_ref(), update.as_ref(), body, LoopKind::Tested);
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } if self.structured() => self.attempt(body, catch.as_ref(), finalizer.as_ref()),
            StmtKind::Switch {
                discriminant,
                cases,
            } if self.structured() => self.structured_switch(discriminant, cases),
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Try { .. } => self.conservative(stmt),
            StmtKind::Declare(declarations) => self.declarations(declarations),
            StmtKind::Break if self.structured() => self.abrupt(Abrupt::Break),
            StmtKind::Continue if self.structured() => self.abrupt(Abrupt::Continue),
            StmtKind::Return(value) if self.structured() => {
                if let Some(value) = value {
                    self.expr(value);
                }
                self.abrupt(Abrupt::Return);
            }
            StmtKind::Throw(value) if self.structured() => {
                self.expr(value);
                self.abrupt(Abrupt::Throw);
            }
            StmtKind::Block(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_) => visit::walk_stmt(self, stmt),
        }
    }
}
