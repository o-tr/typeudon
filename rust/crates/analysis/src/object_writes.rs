//! Field writes that only reach objects allocated during the same invocation.
//!
//! A write on a local whose value is a fresh allocation cannot change an object that already
//! existed when the allocation ran. The locals and function results are solved from immutable
//! declarations and `new`/record/object allocations; the indexed write sites name the actual
//! receiver of each field write; Escape supplies the private-allocation identity. A caller that
//! only asks whether two allocations can be the same reuses the same fact.
use crate::effects::{self, Analysis as Writes, Reference};
use crate::escape::Escape;
use crate::hir::visit::{self, Visit};
use crate::hir::*;
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet};

/// Immutable locals initialized with a fresh object and functions whose every return allocates
/// a new object. The owner map keeps captured outer locals out of a function's own fresh set.
pub(crate) struct FreshObjects {
    bindings: HashSet<BindingId>,
    owners: HashMap<BindingId, FunctionId>,
}

impl FreshObjects {
    pub(crate) fn of(program: &Program) -> Self {
        let owners = binding_owners(program);
        let definitions = Definitions::of(program);
        let mut known = Returning {
            objects: HashSet::default(),
            bindings: HashSet::default(),
        };
        loop {
            let before = (known.objects.len(), known.bindings.len());
            for declaration in definitions.iter() {
                if known.object(&declaration.initializer)
                    && owners.contains_key(&declaration.binding.id)
                {
                    known.bindings.insert(declaration.binding.id);
                }
            }
            for function in program.functions.values() {
                if function.is_async || !matches!(function.return_kind, ReturnKind::Value(_)) {
                    continue;
                }
                let mut returns = Returns {
                    known: &known,
                    owners: &owners,
                    function: function.id,
                    objects: true,
                    any: false,
                };
                for statement in &function.body.statements {
                    returns.stmt(statement);
                }
                if returns.any && returns.objects {
                    known.objects.insert(function.id);
                }
            }
            if before == (known.objects.len(), known.bindings.len()) {
                break;
            }
        }
        Self {
            bindings: known.bindings,
            owners,
        }
    }

    /// Whether `binding` is an immutable local of `function` initialized with a fresh object.
    pub(crate) fn local_of(&self, function: FunctionId, binding: BindingId) -> bool {
        self.owners.get(&binding) == Some(&function) && self.bindings.contains(&binding)
    }

    pub(crate) fn bindings(&self) -> &HashSet<BindingId> {
        &self.bindings
    }

    fn same_function_distinct(&self, first: BindingId, second: BindingId) -> bool {
        let Some(&function) = self.owners.get(&first) else {
            return false;
        };
        self.owners.get(&second) == Some(&function)
            && self.bindings.contains(&first)
            && self.bindings.contains(&second)
    }
}

#[derive(Default)]
struct Returning {
    objects: HashSet<FunctionId>,
    bindings: HashSet<BindingId>,
}

impl Returning {
    fn object(&self, expr: &Expr) -> bool {
        match &without_views(expr).kind {
            ExprKind::New {
                target: NewTarget::Constructor { .. } | NewTarget::Ready(_),
                ..
            }
            | ExprKind::Record { .. } => true,
            ExprKind::Conditional { yes, no, .. } => self.object(yes) && self.object(no),
            ExprKind::Logical { left, right, .. } => self.object(left) && self.object(right),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.objects.contains(function),
            _ => false,
        }
    }
}

struct Returns<'a> {
    known: &'a Returning,
    owners: &'a HashMap<BindingId, FunctionId>,
    function: FunctionId,
    objects: bool,
    any: bool,
}

impl Visit for Returns<'_> {
    // A `return` inside a promise reaction is not this function's return.
    fn expr(&mut self, _expr: &Expr) {}

    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Return(value) = &stmt.kind {
            self.any |= value.is_some();
            match value {
                Some(value) => {
                    let value = without_views(value);
                    // A returned local is fresh only when it is this function's own immutable
                    // declaration; a captured outer name may already have existed before entry.
                    let local_object = matches!(
                        &value.kind,
                        ExprKind::Local(id)
                            if self.owners.get(id) == Some(&self.function)
                                && self.known.bindings.contains(id)
                    );
                    self.objects &= local_object || self.known.object(value);
                }
                None => self.objects = false,
            }
        }
        visit::walk_stmt(self, stmt);
    }
}

fn without_views(mut expr: &Expr) -> &Expr {
    loop {
        match &expr.kind {
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. } => expr = value,
            _ => return expr,
        }
    }
}

fn binding_owners(program: &Program) -> HashMap<BindingId, FunctionId> {
    struct Owners<'a> {
        function: FunctionId,
        owners: &'a mut HashMap<BindingId, FunctionId>,
    }
    impl Visit for Owners<'_> {
        fn stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } = &stmt.kind
            {
                for declaration in declarations {
                    self.owners.insert(declaration.binding.id, self.function);
                }
            }
            visit::walk_stmt(self, stmt);
        }
    }
    let mut owners = HashMap::default();
    for function in program.functions.values() {
        let mut visit = Owners {
            function: function.id,
            owners: &mut owners,
        };
        for value in visit::function_initializers(function) {
            visit.expr(value);
        }
        for statement in &function.body.statements {
            visit.stmt(statement);
        }
    }
    owners
}

fn receiver_root(receiver: &Expr) -> Option<Reference> {
    match receiver.kind {
        ExprKind::Local(binding) => Some(Reference::Local(binding)),
        ExprKind::This => Some(Reference::This),
        _ => None,
    }
}

fn local_receiver(receiver: &Expr) -> Option<BindingId> {
    match receiver_root(without_views(receiver)) {
        Some(Reference::Local(binding)) => Some(binding),
        _ => None,
    }
}

/// The local receiver of a plain object-field assignment whose value only reads.
pub(crate) fn direct_write_receiver(
    operator: AssignmentOperator,
    target: &Place,
    value: &Expr,
) -> Option<BindingId> {
    if operator != AssignmentOperator::Assign || !effects::reads_only(value) {
        return None;
    }
    match target {
        Place::Field {
            target: FieldTarget::Object { .. },
            receiver: Some(receiver),
        } => local_receiver(receiver),
        _ => None,
    }
}

/// Whether a direct object-field assignment cannot reach the object named by `root`.
pub(crate) fn direct_write_misses(
    escape: &Escape,
    root: BindingId,
    operator: AssignmentOperator,
    target: &Place,
    value: &Expr,
) -> bool {
    direct_write_receiver(operator, target, value)
        .is_some_and(|receiver| escape.private_disjoint_bindings(root, receiver))
}

/// The fields whose every write through a function call reaches an object allocated by the
/// invocation itself, so no object that existed before the call can hold the written field.
pub(crate) struct ObjectWrites {
    escape: Escape,
    fresh: FreshObjects,
    fresh_only: HashMap<FunctionId, HashSet<FieldId>>,
    method_writes: HashMap<(ExprId, FieldId), MethodWrite>,
    transparent_reads: HashMap<FunctionId, (ShapeId, FieldId)>,
    view_stores: HashMap<FunctionId, (FunctionId, Vec<FieldId>)>,
    leaf_receivers: HashMap<(FunctionId, FieldId), Vec<BindingId>>,
}

impl ObjectWrites {
    pub(crate) fn new(
        program: &Program,
        index: &flow::Index<'_>,
        writes: &Writes,
        escape: Escape,
    ) -> Self {
        let fresh = FreshObjects::of(program);
        let prove_completion = !program.literals.call_stores.is_empty();
        let mut states: HashMap<(FunctionId, FieldId), FieldState> = HashMap::default();
        for (key, sites) in index.fields() {
            let field = match key {
                flow::FieldKey::Object(_, field) | flow::FieldKey::Behavior(field) => field,
                flow::FieldKey::Module(_) => continue,
            };
            for write in &sites.writes {
                let Some(function) = index.unit(write.unit).function else {
                    continue;
                };
                let unit = index.unit(write.unit).kind;
                let object = matches!(key, flow::FieldKey::Object(_, _))
                    && matches!(unit, flow::UnitKind::Function(_));
                let own = object
                    && matches!(
                        write.receiver,
                        flow::Receiver::This | flow::Receiver::Implicit
                    );
                let fresh_write = if own {
                    // The constructor's own `this` is the object `new` allocates.
                    program
                        .functions
                        .get(&function)
                        .is_some_and(|function| function.kind == CallableKind::Constructor)
                } else {
                    object
                        && write.receiver == flow::Receiver::Other
                        && write.kind == flow::WriteKind::Assign(AssignmentOperator::Assign)
                        && write.value.is_some_and(effects::reads_only)
                        && write
                            .receiver_expr
                            .and_then(local_receiver)
                            .is_some_and(|binding| {
                                fresh.local_of(function, binding) && escape.private_binding(binding)
                            })
                };
                let state = states.entry((function, field)).or_default();
                state.foreign |= !own;
                let parameter = (own
                    && write.kind == flow::WriteKind::Assign(AssignmentOperator::Assign))
                .then(|| {
                    write.value.and_then(|value| {
                        crate::liveness::unchanged_parameter_input(index, function, value)
                    })
                })
                .flatten();
                state.parameter = Some(match state.parameter {
                    None => parameter,
                    Some(previous) if previous == parameter => previous,
                    Some(_) => None,
                });
                if prove_completion {
                    if state.parameter.flatten().is_some() {
                        state.parameter_sites.push(write.expr);
                    } else {
                        state.parameter_sites.clear();
                    }
                }
                if fresh_write {
                    state.fresh = true;
                } else {
                    state.existing = true;
                }
            }
        }
        let method_writes = method_writes(index, writes, &states, prove_completion);
        let transparent_reads = program
            .functions
            .values()
            .filter_map(|function| {
                typeudon_hir_passes::inline_accessors::transparent_receiver_field(function)
                    .map(|field| (function.id, field))
            })
            .collect();
        // A generated view setter writes the exact plain storage selected by
        // its matching getter. Every possible implementation must be real
        // data; an absent member or accessor is not a field transfer.
        let mut view_stores = HashMap::default();
        if prove_completion {
            for view in program.objects.views.values() {
                for (&id, member) in &view.members {
                    let ViewMember::Field {
                        get,
                        set: Some(set),
                        ..
                    } = member
                    else {
                        continue;
                    };
                    let Some(mut fields) = view
                        .implementations
                        .values()
                        .map(|members| match members.get(&id)? {
                            ViewTarget::Field(field) => Some(*field),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    else {
                        continue;
                    };
                    if fields.is_empty() {
                        continue;
                    }
                    fields.sort_unstable_by_key(|field| field.0);
                    fields.dedup();
                    if !writes.get(*set).is_some_and(|effect| {
                        !effect.unknown
                            && !effect.unnamed
                            && !effect.suspends
                            && effect.fields.len() == fields.len()
                            && fields.iter().all(|field| effect.fields.contains(field))
                    }) || !writes.get(*get).is_some_and(|effect| {
                        !effect.reads.unknown
                            && !effect.suspends
                            && !effect.writes_storage()
                            && fields
                                .iter()
                                .all(|field| effect.reads.fields.contains(field))
                    }) {
                        continue;
                    }
                    view_stores.insert(*set, (*get, fields));
                }
            }
        }
        let mut fresh_writes: HashMap<FunctionId, HashSet<FieldId>> = HashMap::default();
        let mut existing_writes: HashMap<FunctionId, HashSet<FieldId>> = HashMap::default();
        for ((function, field), state) in states {
            if state.fresh && !state.existing {
                fresh_writes.entry(function).or_default().insert(field);
            } else if state.existing {
                existing_writes.entry(function).or_default().insert(field);
            }
        }
        loop {
            let mut changed = false;
            for function in program.functions.keys().copied() {
                for call in index.calls(function) {
                    if let Some(fields) = fresh_writes.get(&call.callee).cloned() {
                        changed |= extend(
                            fresh_writes.entry(function).or_default(),
                            fields.iter().copied(),
                        );
                    }
                    if let Some(fields) = existing_writes.get(&call.callee).cloned() {
                        changed |= extend(
                            existing_writes.entry(function).or_default(),
                            fields.iter().copied(),
                        );
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut fresh_only: HashMap<FunctionId, HashSet<FieldId>> = HashMap::default();
        for &function in program.functions.keys() {
            let Some(effect) = writes.get(function) else {
                continue;
            };
            if effect.unknown || effect.unnamed || effect.suspends {
                continue;
            }
            let Some(fresh) = fresh_writes.get(&function) else {
                continue;
            };
            let existing = existing_writes.get(&function);
            let fields: HashSet<FieldId> = fresh
                .iter()
                .copied()
                .filter(|field| {
                    effect.fields.contains(field)
                        && !existing.is_some_and(|existing| existing.contains(field))
                })
                .collect();
            if !fields.is_empty() {
                fresh_only.insert(function, fields);
            }
        }
        let mut leaf_receivers = HashMap::default();
        if program.checked_direct_calls.has_free() {
            for (key, receivers) in writes.closed_leaf_receivers(index) {
                let bindings = receivers
                    .into_iter()
                    .map(local_receiver)
                    .collect::<Option<Vec<_>>>();
                if let Some(bindings) = bindings {
                    leaf_receivers.insert(key, bindings);
                }
            }
        }
        Self {
            method_writes,
            transparent_reads,
            view_stores,
            leaf_receivers,
            escape,
            fresh,
            fresh_only,
        }
    }

    /// A callee binding can denote objects from several invocations. Only
    /// disjoint, nonempty private allocation sets exclude all of them.
    pub(crate) fn call_misses(
        &self,
        root: BindingId,
        function: FunctionId,
        call: ExprId,
        field: FieldId,
    ) -> bool {
        if let Some(receiver) = self
            .method_writes
            .get(&(call, field))
            .and_then(|write| write.receiver)
        {
            return self.direct_store_disjoint(root, receiver);
        }
        self.leaf_receivers
            .get(&(function, field))
            .is_some_and(|receivers| {
                receivers
                    .iter()
                    .all(|&receiver| self.escape.private_disjoint_bindings(root, receiver))
            })
    }

    /// The actual argument domain of all complete own-field replacements by this call.
    pub(crate) fn stored_argument<'e>(&self, call: &'e Expr, field: FieldId) -> Option<&'e Expr> {
        let write = self.method_writes.get(&(call.id, field))?;
        typeudon_hir::actions::project_invocation(call)?
            .arguments
            .get(write.parameter?)
    }

    /// A successful actual call has replaced this precise receiver field
    /// with the supplied value on every normal completion.
    pub(crate) fn definite_store<'e>(
        &self,
        call: &'e Expr,
        field: FieldId,
    ) -> Option<(BindingId, &'e Expr)> {
        let write = self.method_writes.get(&(call.id, field))?;
        if !write.complete {
            return None;
        }
        Some((write.receiver?, self.stored_argument(call, field)?))
    }

    /// The complete plain-field dispatch, and the actual receiver and input.
    /// No ordinary free function can borrow this generated helper identity.
    pub(crate) fn view_store<'e>(
        &self,
        expr: &'e Expr,
    ) -> Option<(BindingId, &'e Expr, FunctionId, &[FieldId])> {
        let call = typeudon_hir::actions::project_invocation(expr)?;
        let (getter, fields) = self.view_stores.get(&call.function)?;
        let [receiver, value] = call.arguments else {
            return None;
        };
        (call.kind == CallableKind::FreeFunction && call.receiver.is_none() && call.shape.is_none())
            .then_some((local_receiver(receiver)?, value, *getter, fields))
    }

    /// Authenticate the matching plain getter invocation and actual local.
    pub(crate) fn view_read(&self, expr: &Expr, getter: FunctionId) -> Option<BindingId> {
        let call = typeudon_hir::actions::project_invocation(expr)?;
        let [receiver] = call.arguments else {
            return None;
        };
        (call.function == getter
            && call.kind == CallableKind::FreeFunction
            && call.receiver.is_none()
            && call.shape.is_none())
        .then_some(local_receiver(receiver)?)
    }

    pub(crate) fn transparent_read(&self, call: &Expr) -> Option<FieldId> {
        let call = typeudon_hir::actions::project_invocation(call)?;
        let (owner, field) = self.transparent_reads.get(&call.function)?;
        (call.shape == Some(*owner)).then_some(*field)
    }

    pub(crate) fn fresh_fields(&self, function: FunctionId) -> Option<&HashSet<FieldId>> {
        self.fresh_only.get(&function)
    }

    pub(crate) fn direct_store_disjoint(&self, root: BindingId, receiver: BindingId) -> bool {
        if self.escape.private_disjoint_bindings(root, receiver) {
            return true;
        }
        // Distinct immutable fresh locals of one function each evaluate a new allocation, so
        // even one allocation site stands for two different objects.
        root != receiver
            && self.fresh.same_function_distinct(root, receiver)
            && self.escape.private_binding(root)
            && self.escape.private_binding(receiver)
    }
}

#[derive(Default)]
struct FieldState {
    foreign: bool,
    fresh: bool,
    existing: bool,
    parameter: Option<Option<usize>>,
    parameter_sites: Vec<ExprId>,
}

#[derive(Clone, Copy)]
struct MethodWrite {
    receiver: Option<BindingId>,
    parameter: Option<usize>,
    complete: bool,
}

/// Project a method footprint onto each checked call. In callee-first order
/// every contributing edge must already be proved to write only through
/// the caller's `this`. A foreign store vetoes the whole field, even when
/// the method also assigns that field on its own receiver.
fn method_writes(
    index: &flow::Index<'_>,
    writes: &Writes,
    direct: &HashMap<(FunctionId, FieldId), FieldState>,
    prove_completion: bool,
) -> HashMap<(ExprId, FieldId), MethodWrite> {
    let mut actual = HashMap::default();
    // This proof is about where one selected body writes, not about every
    // entrance's arguments. A generated accessor call has the same body
    // effects even though it has no authored invocation census.
    let mut entries: HashMap<FunctionId, Vec<typeudon_hir::actions::ProjectInvocation<'_>>> =
        HashMap::default();
    for site in index.project_calls() {
        if let Some(call) = index.lowered_object_call(site.expr) {
            entries.entry(site.callee).or_default().push(call);
        }
    }
    let mut on_this: HashMap<(ExprId, FieldId), MethodWrite> = HashMap::default();
    for function in writes.order() {
        let (Some(calls), Some(effect)) = (entries.get(&function), writes.get(function)) else {
            continue;
        };
        if writes.recursive(function) || effect.unknown || effect.unnamed || effect.suspends {
            continue;
        }
        for &field in &effect.fields {
            let stores = direct.get(&(function, field));
            // Presence writes are missing from the field index. As with free
            // leaves, require complete replacement information as well.
            if stores.is_some_and(|s| s.foreign)
                || writes.replacement_values(function, field).is_none()
            {
                continue;
            }
            let mut contributing = index
                .calls(function)
                .iter()
                .filter(|edge| writes.may_write(edge.callee, field))
                .peekable();
            if stores.is_none() && contributing.peek().is_none() {
                continue;
            }
            let mut parameter = stores.and_then(|s| s.parameter);
            let mut complete_sites = stores.map_or_else(Vec::new, |s| s.parameter_sites.clone());
            let mut own = true;
            for edge in contributing {
                let Some(&passed) = on_this.get(&(edge.expr, field)) else {
                    own = false;
                    break;
                };
                let forwarded = passed.parameter.and_then(|position| {
                    let call = index.lowered_object_call(edge.expr)?;
                    crate::liveness::unchanged_parameter_input(
                        index,
                        function,
                        call.arguments.get(position)?,
                    )
                });
                parameter = Some(match parameter {
                    None => forwarded,
                    Some(previous) if previous == forwarded => previous,
                    Some(_) => None,
                });
                if prove_completion && passed.complete && forwarded.is_some() {
                    complete_sites.push(edge.expr);
                }
            }
            if !own {
                continue;
            }
            let parameter = parameter.flatten();
            let complete =
                prove_completion && parameter.is_some() && !complete_sites.is_empty() && {
                    complete_sites.sort_unstable_by_key(|site| site.0);
                    !crate::hir::completion_flow::may_end_without(
                        &index.program().functions[&function].body.statements,
                        |expr| {
                            complete_sites
                                .binary_search_by_key(&expr.id.0, |site| site.0)
                                .is_ok()
                        },
                    )
                };
            for call in calls {
                if let Some(receiver) = call.receiver {
                    let write = MethodWrite {
                        receiver: local_receiver(receiver),
                        parameter,
                        complete,
                    };
                    if receiver_root(receiver) == Some(Reference::This) {
                        on_this.insert((call.expression.id, field), write);
                    }
                    actual.insert((call.expression.id, field), write);
                }
            }
        }
    }
    actual
}

fn extend(into: &mut HashSet<FieldId>, from: impl IntoIterator<Item = FieldId>) -> bool {
    let before = into.len();
    into.extend(from);
    into.len() != before
}
