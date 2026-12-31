//! The entry-value hypothesis behind the counter fields the range solve holds at or above zero,
//! and the bound that sums their steps over the runs of the program.
//!
//! ```ts
//! class Stack {
//!   depth = 0;
//!   push(): void { const d = this.depth; this.depth = d + 1; }
//!   pop(): void { const d = this.depth - 1; this.depth = d; }
//!   probe(): void { this.push(); this.pop(); }
//! }
//! ```
//!
//! The range solve keeps a field in the non-negative Int32s only when every store keeps it
//! there, and `d - 1` cannot show that from the range of `d` alone. Each walk of a method that
//! moves one field of `this` keeps that field's distance from its entry value as a relation
//! (`relations::Term::Moved`) and ends with `calls::FieldDelta`: the entry value the method
//! needs so that none of its steps goes below zero. A call checks the callee's need against what
//! the caller has put there since its own entry, or passes it on as its own need, and the
//! function a host event or a view can enter must need nothing. The field is then never below
//! zero by induction over the steps of the program, whatever number of times the methods run.
//!
//! Why the proof is per field and gives up on anything the walks do not follow: a store through
//! another object, a store a caught fault can cut short, a call that may lower the field on an object the walk does not
//! track, or a recursion would each need a different argument, and a field the proof gives up on
//! is judged by the ranges of its stores as before.
use super::*;
use crate::call_graph;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::write::{Change, Operand, Write};

fn on_this(receiver: Option<&Expr>) -> bool {
    receiver.is_none_or(|receiver| matches!(receiver.kind, ExprKind::This))
}

pub(super) type Key = (ShapeId, FieldId);

fn reads(key: Key, target: &FieldTarget) -> bool {
    matches!(target, FieldTarget::Object { shape, field } if (*shape, *field) == key)
}

fn field_write(expr: &Expr, key: Key) -> Option<(Write<'_>, Option<&Expr>)> {
    let write = expr.write()?;
    let Place::Field { target, receiver } = write.target else {
        return None;
    };
    reads(key, target).then_some((write, receiver.as_deref()))
}

type Deltas = HashMap<FunctionId, Vec<calls::FieldDelta>>;

fn delta_of(deltas: &Deltas, function: FunctionId, key: Key) -> Option<&calls::FieldDelta> {
    deltas
        .get(&function)?
        .iter()
        .find(|delta| delta.field == key)
}

/// What every function of the program does that no walk of one shape's methods covers, and the
/// functions an event or a view can enter.
pub(super) struct Entries {
    pub(super) outside: Outside,
    pub(super) open: HashSet<FunctionId>,
}
impl Entries {
    pub(super) fn scan(program: &Program, effects: &write_effects::Analysis) -> Self {
        Self {
            outside: Outside::scan(program, effects),
            open: call_graph::open_functions(program),
        }
    }
    /// Whether nothing outside the methods of the field's class could break a pair of steps.
    pub(super) fn admits(&self, key: Key) -> bool {
        !self.outside.caught.unnamed
            && !self.outside.caught.objects.contains(&key)
            && !self.outside.foreign.contains(&key)
    }
}

/// What every function of the program does that no walk of one shape's methods covers.
pub(super) struct Outside {
    /// Fields stored through anything but the `this` of a method of their own shape.
    foreign: HashSet<Key>,
    /// What may be left half done by a fault the program goes on after, calls included: the
    /// writes of a `try`, of an async function, whose throw only rejects its promise, and of a
    /// function that makes promise handlers.
    caught: write_effects::Effects,
    /// Project functions called from a function, with the shape of the caller's `this`.
    calls: Vec<(Option<ShapeId>, FunctionId)>,
    /// The actual project-call sites that use the current receiver.
    own_calls: HashSet<ExprId>,
}

impl Outside {
    pub(super) fn scan(program: &Program, effects: &write_effects::Analysis) -> Self {
        struct Scan<'a> {
            effects: &'a write_effects::Analysis,
            outside: &'a mut Outside,
            shape: Option<ShapeId>,
        }
        impl Visit for Scan<'_> {
            fn stmt(&mut self, stmt: &Stmt) {
                // Why the whole statement and not the body: a `catch` or `finally` can throw
                // into an outer `try` or be left by a jump, and the union only gives up more.
                if let StmtKind::Try { .. } = &stmt.kind {
                    self.outside
                        .caught
                        .union(&self.effects.statement_writes(stmt));
                }
                visit::walk_stmt(self, stmt);
            }
            fn expr(&mut self, expr: &Expr) {
                match &expr.kind {
                    ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => {
                        if let Place::Field {
                            target: FieldTarget::Object { shape, field },
                            receiver,
                        } = target
                            && (self.shape != Some(*shape) || !on_this(receiver.as_deref()))
                        {
                            self.outside.foreign.insert((*shape, *field));
                        }
                    }
                    ExprKind::Call {
                        target: CallTarget::Project { function, .. },
                        receiver,
                        ..
                    } => {
                        self.outside.calls.push((self.shape, *function));
                        if self.shape == Some(crate::behaviour_object::SHAPE)
                            && on_this(receiver.as_deref())
                        {
                            self.outside.own_calls.insert(expr.id);
                        }
                    }
                    ExprKind::New {
                        target: NewTarget::Constructor { function, .. },
                        ..
                    } => self.outside.calls.push((self.shape, *function)),
                    _ => {}
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut outside = Self {
            foreign: HashSet::default(),
            caught: write_effects::Effects::default(),
            calls: Vec::new(),
            own_calls: HashSet::default(),
        };
        for function in program.functions.values() {
            let mut scan = Scan {
                effects,
                outside: &mut outside,
                shape: function.object_shape,
            };
            visit::function(&mut scan, function);
            // Why not `unnamed` here: a suspension sets it, and the code that runs meanwhile
            // is not cut short by a rejection of this function.
            if let Some(footprint) = effects.get(function.id)
                && (function.is_async || footprint.suspends)
            {
                outside.caught.objects.extend(&footprint.objects);
            }
        }
        let mut initializers = Scan {
            effects,
            outside: &mut outside,
            shape: None,
        };
        let mut suspends = false;
        for value in
            visit::entry_initializers(program).filter_map(visit::EntryInitializer::expression)
        {
            initializers.expr(value);
            suspends |= effects.of(|collector| collector.expr(value)).suspends;
        }
        // Why everything: no footprint names what a handler made outside any function calls.
        outside.caught.unnamed |= suspends;
        outside
    }
}

/// What bounds a counter field from above: `field <= init + sum(rise * runs) + peak`, where the
/// sum runs over every method of the field's class and `rise` is the most a run of it leaves the
/// field above its entry value, `runs` the times it runs for one object, leaving out the calls a
/// followed method makes on its own `this`, which that method's summary already includes.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Cap {
    /// The functions the walks follow the field through, whose calls their summaries include.
    followed: HashSet<FunctionId>,
    init: i64,
    peak: i64,
    rises: Vec<(FunctionId, i64)>,
    /// The stores a counted plan (`counted`) sums one by one, with the most each adds.
    added: Vec<(ExprId, i64)>,
    /// Actual earlier reads used by the counted stores (including immutable
    /// local copies). The reset receipt must precede these, not unrelated reads.
    reads: HashSet<ExprId>,
    /// The stores that move the field by an exact amount, which the bound accounts for: no other
    /// store raises it above the value it starts as.
    pub(super) steps: HashSet<ExprId>,
    /// The bound is assumed, not yet summed: the solve that assumed it has not ended.
    pub(super) pending: bool,
    /// Counts belong to one reset-bounded activation, not the whole program.
    pub(super) each_entry: bool,
}

impl Cap {
    /// The bound a solve assumes until its own walks give the plan: the steps are clamped to the
    /// Int32s, and the other stores are literals, locals or sums that `assume_entries` checked.
    pub(super) fn pending(steps: HashSet<ExprId>) -> Self {
        Self {
            followed: HashSet::default(),
            init: 0,
            peak: 0,
            rises: Vec::new(),
            added: Vec::new(),
            reads: HashSet::default(),
            steps,
            pending: true,
            each_entry: false,
        }
    }
    /// The bound under the runs of the functions in `executions`, or `None` where a function that
    /// raises the field has none or the sum leaves the Int32s.
    pub(super) fn bound(&self, executions: &executions::Executions) -> Option<i64> {
        if self.pending {
            return None;
        }
        let mut total = i128::from(self.init) + i128::from(self.peak);
        for (function, rise) in &self.rises {
            let runs =
                executions.runs_outside(*function, |caller| self.followed.contains(&caller))?;
            total += i128::from(*rise) * i128::from(runs);
        }
        for (store, added) in &self.added {
            total += i128::from(*added) * i128::from(executions.of_store(*store)?);
        }
        i64::try_from(total)
            .ok()
            .filter(|total| *total <= i64::from(i32::MAX))
    }
}

/// The stores of `key` whose result the walks prove at or above zero, or `None` when they cannot
/// prove the field is never below zero.
pub(super) fn certify(
    program: &Program,
    effects: &write_effects::Analysis,
    entries: &Entries,
    deltas: &Deltas,
    key: Key,
) -> Option<HashSet<ExprId>> {
    if !entries.admits(key) {
        return None;
    }
    let mut steps = HashSet::default();
    let mut needs = HashMap::default();
    for function in program.functions.values() {
        if function.object_shape != Some(key.0) {
            continue;
        }
        let delta = delta_of(deltas, function.id, key);
        let Some(delta) = delta else {
            // Why a function that writes the field without a delta fails: no walk followed what
            // it does to the distance.
            let footprint = effects.get(function.id)?;
            if footprint.objects.contains(&key) && !builds_only(effects, function, key) {
                return None;
            }
            continue;
        };
        let need = delta.need?;
        if need > 0 && entries.open.contains(&function.id) {
            return None;
        }
        needs.insert(function.id, need);
        steps.extend(delta.steps.iter().copied());
    }
    for (caller, callee) in &entries.outside.calls {
        if *caller != Some(key.0) && needs.get(callee).is_some_and(|need| *need > 0) {
            return None;
        }
    }
    Some(steps)
}

/// The plan of the upper bound of `key`, which starts at most at `init`: every store of it is a
/// step the walks follow or a literal at or below `init`, and every method that raises it
/// leaves it a known amount above where it found it. `None` when the field has no such bound.
pub(super) fn cap(
    program: &Program,
    effects: &write_effects::Analysis,
    entries: &Entries,
    deltas: &Deltas,
    key: Key,
    init: i64,
) -> Option<Cap> {
    certify(program, effects, entries, deltas, key)?;
    let mut cap = Cap {
        followed: HashSet::default(),
        init,
        peak: 0,
        rises: Vec::new(),
        added: Vec::new(),
        reads: HashSet::default(),
        steps: HashSet::default(),
        pending: false,
        each_entry: false,
    };
    for function in program.functions.values() {
        if function.object_shape != Some(key.0) {
            continue;
        }
        let Some(delta) = delta_of(deltas, function.id, key) else {
            continue;
        };
        cap.followed.insert(function.id);
        if init < 0 || delta.literals > init {
            return None;
        }
        cap.peak = cap.peak.max(delta.peak?);
        let rise = [delta.defined, delta.undefined]
            .into_iter()
            .flatten()
            .try_fold(0, |rise: i64, span| Some(rise.max(span.most?)))?;
        if rise > 0 {
            cap.rises.push((function.id, rise));
        }
        cap.steps.extend(delta.steps.iter().copied());
    }
    Some(cap)
}

/// The plan that bounds `key` by counting, for a field whose steps the walks cannot follow
/// through a loop or a reset. It reads only the stores: each one of `stores` must write a literal
/// at or above zero, or a value the field held before plus a literal. Then, at every point of the
/// program, the field is at most `init` (or the greatest literal) plus what all the adding stores
/// run so far have added: a reset or a decrease never raises it above that, and a value read
/// earlier was bounded by the smaller sum of that time. `bases` are the stores whose values are
/// already among what the field starts as.
///
/// Why it says nothing of the lower bound: that stays with the ranges and `certify`.
pub(super) fn counted(
    program: &Program,
    key: Key,
    stores: &[ExprId],
    bases: &[ExprId],
    init: i64,
) -> Option<Cap> {
    /// The most `value` is above what the field `key` held at some earlier point, where `held`
    /// has that for the unchanged locals.
    #[derive(Clone, Copy)]
    struct Above {
        amount: i64,
        read: ExprId,
    }
    impl Above {
        fn shift(self, amount: i64) -> Option<Self> {
            Some(Self {
                amount: self.amount.checked_add(amount)?,
                ..self
            })
        }

        fn subtract(self, amount: i64) -> Option<Self> {
            Some(Self {
                amount: self.amount.checked_sub(amount)?,
                ..self
            })
        }
    }
    fn above(key: Key, held: &HashMap<BindingId, Above>, value: &Expr) -> Option<Above> {
        let literal = typeudon_hir::literals::integer_literal;
        let above = |value| above(key, held, value);
        match &value.kind {
            ExprKind::Get { target, .. } if reads(key, target) => Some(Above {
                amount: 0,
                read: value.id,
            }),
            ExprKind::Local(id) => held.get(id).copied(),
            ExprKind::Binary {
                operator: BinaryOperator::Addition,
                left,
                right,
            } => match (literal(left), literal(right)) {
                (None, Some(step)) => above(left)?.shift(step),
                (Some(step), None) => above(right)?.shift(step),
                _ => None,
            },
            ExprKind::Binary {
                operator: BinaryOperator::Subtraction,
                left,
                right,
            } => above(left)?.subtract(literal(right)?),
            _ => None,
        }
    }
    struct Scan {
        key: Key,
        /// The unchanged locals that hold what the field held, plus the literal.
        held: HashMap<BindingId, Above>,
        /// What each store adds, or the literal it writes.
        found: HashMap<ExprId, Result<Above, i64>>,
    }
    impl Visit for Scan {
        fn expr(&mut self, expr: &Expr) {
            let written = field_write(expr, self.key).and_then(|(write, _)| match write.change {
                Change::Combine(operator, operand) => {
                    let amount = match operand {
                        Operand::One => Some(1),
                        Operand::Value(value) => typeudon_hir::literals::integer_literal(value),
                    };
                    match operator {
                        BinaryOperator::Addition => amount.map(|amount| {
                            Ok(Above {
                                amount,
                                read: expr.id,
                            })
                        }),
                        BinaryOperator::Subtraction => {
                            amount.and_then(i64::checked_neg).map(|amount| {
                                Ok(Above {
                                    amount,
                                    read: expr.id,
                                })
                            })
                        }
                        _ => None,
                    }
                    .or_else(|| above(self.key, &self.held, write.stored?).map(Ok))
                }
                Change::Replace(value) => typeudon_hir::literals::integer_literal(value)
                    .map(Err)
                    .or_else(|| above(self.key, &self.held, value).map(Ok)),
                Change::Logical(..) => None,
            });
            if let Some(written) = written {
                self.found.insert(expr.id, written);
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut scan = Scan {
        key,
        held: Definitions::of(program)
            .derive(|declaration, held| above(key, held, &declaration.initializer)),
        found: HashMap::default(),
    };
    for function in program.functions.values() {
        visit::function(&mut scan, function);
    }
    let mut cap = Cap::pending(stores.iter().copied().collect());
    cap.pending = false;
    cap.init = init.max(0);
    for store in stores.iter().filter(|store| !bases.contains(store)) {
        match *scan.found.get(store)? {
            Ok(above) => {
                cap.reads.insert(above.read);
                if above.amount > 0 {
                    cap.added.push((*store, above.amount));
                }
            }
            Err(literal) if literal >= 0 => cap.init = cap.init.max(literal),
            Err(_) => return None,
        }
    }
    Some(cap)
}

/// A repeated host entry can use the finite count of one invocation only
/// when the same singleton field is reset before any step or old value can
/// be observed. The common entry flow proves this on every actual path;
/// an unknown, reentrant or deferred writer cannot use the proof.
pub(super) fn reset_counted(
    mut cap: Cap,
    program: &Program,
    effects: &write_effects::Analysis,
    entries: &Entries,
    key: Key,
) -> Option<Cap> {
    if key.0 != crate::behaviour_object::SHAPE || !entries.admits(key) || cap.added.is_empty() {
        return None;
    }
    let mut found = false;
    for id in &entries.open {
        let function = program.functions.get(id)?;
        let footprint = effects.get(*id)?;
        if !footprint.objects.contains(&key) {
            if footprint.fields.contains(&key.1) {
                return None;
            }
            continue;
        }
        found = true;
        if footprint.unnamed
            || footprint.incomplete_replacements
            || footprint.suspends
            || function.object_shape != Some(key.0)
            || function
                .parameters
                .iter()
                .any(|p| matches!(p.initialization, ParameterInit::Default(_)))
        {
            return None;
        }
        if !flow::observations_after_replacement(
            flow::EntryBody::Statements(&function.body.statements),
            &|expr| reset_action(expr, effects, key, &cap.reads, &entries.outside.own_calls),
        ) {
            return None;
        }
    }
    if !found {
        return None;
    }
    cap.each_entry = true;
    Some(cap)
}

fn reset_action<'e>(
    expr: &'e Expr,
    effects: &write_effects::Analysis,
    key: Key,
    contributing_reads: &HashSet<ExprId>,
    own_calls: &HashSet<ExprId>,
) -> flow::EntryAction<'e> {
    use flow::EntryAction;
    use typeudon_hir::actions::{Action, action};
    if let Some((write, receiver)) = field_write(expr, key) {
        if !on_this(receiver) {
            return EntryAction::Reject;
        }
        return match write.change {
            Change::Replace(value)
                if typeudon_hir::literals::integer_literal(value).is_some_and(|n| n >= 0) =>
            {
                EntryAction::Replace(value)
            }
            _ => EntryAction::Observe,
        };
    }
    if let Some((target, receiver)) = expr.direct_field_get()
        && reads(key, &target)
        && contributing_reads.contains(&expr.id)
    {
        return if on_this(receiver) {
            EntryAction::Observe
        } else {
            EntryAction::Reject
        };
    }
    match action(expr) {
        Action::Enter(function, flow::CallKind::Call) => {
            let Some(footprint) = effects.get(function) else {
                return EntryAction::Reject;
            };
            if footprint.objects.contains(&key) {
                if own_calls.contains(&expr.id) {
                    EntryAction::Observe
                } else {
                    EntryAction::Reject
                }
            } else {
                EntryAction::Ignore
            }
        }
        Action::Nothing => EntryAction::Ignore,
        Action::Enter(_, flow::CallKind::New)
        | Action::Write(_)
        | Action::Host(_)
        | Action::Construct(_)
        | Action::NativeRead(_)
        | Action::Wait
        | Action::Register
        | Action::ReplaceCaught(_) => {
            let footprint = effects.node(expr);
            if footprint.objects.contains(&key) || footprint.fields.contains(&key.1) {
                EntryAction::Reject
            } else {
                EntryAction::Ignore
            }
        }
    }
}

/// Whether a constructor only sets the field outright and calls nothing that lowers it: the
/// values it sets are what the field starts as, which the bounds check against their ranges.
fn builds_only(effects: &write_effects::Analysis, function: &Function, key: Key) -> bool {
    struct Scan<'a> {
        effects: &'a write_effects::Analysis,
        key: Key,
        only: bool,
    }
    impl Visit for Scan<'_> {
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                ExprKind::Update {
                    target:
                        Place::Field {
                            target: FieldTarget::Object { shape, field },
                            ..
                        },
                    ..
                } if (*shape, *field) == self.key => self.only = false,
                ExprKind::Assign {
                    target:
                        Place::Field {
                            target: FieldTarget::Object { shape, field },
                            ..
                        },
                    operator,
                    ..
                } if (*shape, *field) == self.key && *operator != AssignmentOperator::Assign => {
                    self.only = false;
                }
                ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    ..
                }
                | ExprKind::New {
                    target: NewTarget::Constructor { function, .. },
                    ..
                } if self.effects.get(*function).is_none_or(|footprint| {
                    footprint.unknown || footprint.lowered.contains(&self.key)
                }) =>
                {
                    self.only = false;
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut scan = Scan {
        effects,
        key,
        only: function.kind == CallableKind::Constructor,
    };
    // Why not the field initializers (`object_fields`): they run before the object is reachable
    // from anything but the constructor.
    for parameter in &function.parameters {
        if let ParameterInit::Default(value) = &parameter.initialization {
            scan.expr(value);
        }
    }
    for statement in &function.body.statements {
        scan.stmt(statement);
    }
    scan.only
}
