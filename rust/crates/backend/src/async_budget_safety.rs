use super::*;
use analysis::{
    effects,
    escape::{self, Escape},
    flat_shapes::flat_shapes,
    handover, receiver_objects,
};
use hir::visit::{self, Visit};
use std::cell::OnceCell;
use typeudon_externs::host_effects::host_effect;

/// The async functions something other than an analysed call can start, whose parameters are
/// therefore unknown: the host or a view, and load-time code.
fn external_starts(
    program: &Program,
    reachable: &HashSet<FunctionId>,
    index: &hir::flow::Index,
) -> HashSet<FunctionId> {
    let mut starts = call_graph::open_functions(program);
    starts.extend(helper_links::initializer_calls(index));
    index.collect_explicit_module_calls(&mut starts);
    starts.retain(|id| reachable.contains(id) && program.functions[id].is_async);
    starts
}

/// The effects of one function other than on objects only its own invocation reaches.
struct Scan<'a, U> {
    program: &'a Program,
    escape: &'a Escape,
    function: FunctionId,
    shapes: &'a HashSet<ShapeId>,
    /// `this` is the object under construction, which no other code holds yet. Why this beside
    /// `private_this`: the object may be handed anywhere once `new` returns.
    unpublished_this: bool,
    /// `Escape::analyze_unread_results` of the same program, solved on the first use.
    unread: U,
    /// The behaviour fields and module bindings the work may use.
    persistent: &'a Persistent,
    local_cells: &'a HashSet<ExprId>,
    safe: bool,
}

/// Storage that outlasts an invocation and that nothing else changes or watches while it is cut.
struct Persistent {
    fields: HashSet<FieldId>,
    modules: HashSet<BindingId>,
    stable: effects::CutStable,
}

impl Persistent {
    fn new(
        program: &Program,
        call_graph: &call_graph::Analysis,
        shapes: &HashSet<ShapeId>,
        reachable: &HashSet<FunctionId>,
    ) -> Self {
        let primitive = |ty: ValueType| matches!(ty.payload, None | Some(PayloadKind::Scalar(_)));
        // A view names the member it reaches and not the field, which the walk cannot follow.
        let viewed: HashSet<FieldId> = program
            .objects
            .views
            .values()
            .flat_map(|view| view.implementations.values())
            .flat_map(|members| members.values())
            .filter_map(|target| match target {
                hir::ViewTarget::Field(id) => Some(*id),
                _ => None,
            })
            .collect();
        // Why these four: the inspector, the network or another behaviour can reach the others.
        let eligible = |field: &&hir::Field| {
            field.serialized_name.is_none()
                && field.sync_mode.is_none()
                && field.owner.is_none()
                && field.sub_behaviour.is_none()
                && !viewed.contains(&field.identity)
        };
        let references = program
            .fields
            .iter()
            .filter(eligible)
            .filter(|field| flat_value(program, shapes, field.ty))
            .map(|field| (field.identity, field.ty))
            .chain(program.objects.persistent.iter().filter_map(|object| {
                let ty = ValueType::object(object.shape);
                (object.initializer.is_some()
                    && object.child_slots.is_empty()
                    && !viewed.contains(&object.identity)
                    && flat_value(program, shapes, ty))
                .then_some((object.identity, ty))
            }))
            .collect::<Vec<_>>();
        let reference_modules = program
            .modules
            .iter()
            .filter(|declaration| flat_value(program, shapes, declaration.binding.declared))
            .map(|declaration| (declaration.binding.id, declaration.binding.declared))
            .collect::<Vec<_>>();
        let stable = effects::CutStable::of(
            program,
            call_graph,
            shapes,
            reachable,
            &references,
            &reference_modules,
        );
        let fields = program
            .fields
            .iter()
            .filter(eligible)
            .filter(|field| primitive(field.ty) && stable.field(field.identity))
            .map(|field| field.identity)
            .chain(
                references
                    .iter()
                    .filter_map(|(id, _)| stable.reference_field(*id).then_some(*id)),
            )
            .collect();
        let modules = program
            .modules
            .iter()
            .filter(|declaration| {
                (primitive(declaration.binding.declared) && stable.module(declaration.binding.id))
                    || stable.reference_module(declaration.binding.id)
            })
            .map(|declaration| declaration.binding.id)
            .collect();
        Self {
            fields,
            modules,
            stable,
        }
    }
}
impl<'e, U: Fn() -> &'e Escape> Scan<'_, U> {
    /// Whether only this invocation reaches the value while it runs. The ownership solve excludes
    /// delivery of this invocation's result, not aliases or values received from elsewhere.
    fn isolated_reference(&self, value: &Expr) -> bool {
        self.persistent
            .stable
            .reference_expr(self.function, value)
            .unwrap_or_else(|| (self.unread)().private(self.function, value))
    }
    fn own_this(&self) -> bool {
        self.unpublished_this
            || self
                .persistent
                .stable
                .reference_receiver(self.function)
                .unwrap_or_else(|| (self.unread)().private_this(self.function))
    }
    fn private_owner(&self, receiver: Option<&Expr>) -> bool {
        match receiver {
            Some(receiver) if !matches!(receiver.kind, ExprKind::This) => {
                self.isolated_reference(receiver)
            }
            _ => self.own_this(),
        }
    }
}
impl<'e, U: Fn() -> &'e Escape> Visit for Scan<'_, U> {
    fn stmt(&mut self, stmt: &Stmt) {
        // An async result leaves the invocation: only an object the `return` builds itself is
        // named by nothing else.
        if let StmtKind::Return(Some(value)) = &stmt.kind
            && self.program.functions[&self.function].is_async
            && !escape::builds_unheld(self.program, value)
            && self.escape.names_object(self.function, value)
        {
            self.safe = false;
        }
        // A thrown object leaves the invocation through the rejection.
        if let StmtKind::Throw(value) = &stmt.kind
            && self.escape.names_object(self.function, value)
        {
            self.safe = false;
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Module(id) => self.safe &= self.persistent.modules.contains(id),
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                receiver: None,
            } => self.safe &= self.persistent.fields.contains(field),
            ExprKind::This => self.safe &= self.own_this(),
            ExprKind::Get {
                target: FieldTarget::Object { .. },
                receiver,
            } => self.safe &= self.private_owner(receiver.as_deref()),
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } => self.safe &= self.isolated_reference(array),
            ExprKind::Get {
                target: FieldTarget::StringLength,
                ..
            } => {}
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                self.safe &= self.isolated_reference(array);
            }
            ExprKind::Get { .. } => self.safe = false,
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        kind: CallableKind::ObjectMethod,
                        ..
                    },
                receiver,
                ..
            } => self.safe &= self.private_owner(receiver.as_deref()),
            ExprKind::Call {
                target: CallTarget::Host(host),
                ..
            } => {
                self.safe &=
                    host_effect(host).closed_graph_local || self.local_cells.contains(&expr.id);
            }
            ExprKind::Call {
                target: CallTarget::Project { .. },
                ..
            } => {}
            ExprKind::New { target, .. } => match target {
                NewTarget::Ready(shape) => self.safe &= self.shapes.contains(shape),
                NewTarget::Native(_) => self.safe = false,
                NewTarget::Constructor { .. }
                | NewTarget::Builtin(..)
                | NewTarget::Map(_)
                | NewTarget::TypedArray(_)
                | NewTarget::TypedArrayLiteral(_)
                | NewTarget::Array(_)
                | NewTarget::JoinTexts
                | NewTarget::NativeArray(_)
                | NewTarget::List(_)
                | NewTarget::ListOf(_)
                | NewTarget::ListFromNative(..)
                | NewTarget::NativeArrayOfElements(_)
                | NewTarget::NativeArrayOfPositions(_)
                | NewTarget::NativeArrayOfNulls
                | NewTarget::NativeArrayOfPresence
                | NewTarget::ArrayFromNative(_)
                | NewTarget::ArrayFromNativeElements(_)
                | NewTarget::ArrayFromNativeNulls
                | NewTarget::BoxedArrayOfElements
                | NewTarget::ArrayFromBoxedElements(_)
                | NewTarget::JaggedPositions
                | NewTarget::JaggedPresence
                | NewTarget::ArrayFromJagged(_) => {}
            },
            // The walk reaches their operands.
            ExprKind::Literal(_)
            | ExprKind::Local(_)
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
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => {}
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &hir::Place) {
        match place {
            hir::Place::Field {
                target: FieldTarget::Object { .. },
                receiver,
            } => self.safe &= self.private_owner(receiver.as_deref()),
            hir::Place::Module(id) => self.safe &= self.persistent.modules.contains(id),
            hir::Place::Field {
                target: FieldTarget::Behavior(field),
                receiver: None,
            } => self.safe &= self.persistent.fields.contains(field),
            hir::Place::Field { .. } => self.safe = false,
            hir::Place::Index { array, .. } => {
                self.safe &= self.isolated_reference(array);
            }
            hir::Place::Local(_) => {}
        }
        visit::walk_place(self, place);
    }
}

/// Whether the parameter holds one object or array that `escape` can answer for: a flat object (or
/// a view of flat objects), or an array of primitives.
pub(super) fn flat_reference(
    program: &Program,
    shapes: &HashSet<ShapeId>,
    parameter: &Parameter,
) -> bool {
    matches!(parameter.initialization, ParameterInit::Required)
        && flat_value(program, shapes, parameter.ty)
}

fn flat_value(program: &Program, shapes: &HashSet<ShapeId>, ty: ValueType) -> bool {
    !ty.nullable()
        && match ty.payload {
            Some(PayloadKind::Object(shape)) => shapes.contains(&shape),
            Some(PayloadKind::View(view)) => program.objects.views.get(&view).is_some_and(|view| {
                !view.implementations.is_empty()
                    && view
                        .implementations
                        .keys()
                        .all(|shape| shapes.contains(shape))
            }),
            Some(PayloadKind::TypedArray(_) | PayloadKind::Array(ArrayElementKind::Scalar(_))) => {
                true
            }
            _ => false,
        }
}

/// The configuration belongs to the same immutable HIR as the other backend escape queries.
pub(super) struct Inputs {
    /// The sliced closure: what `validate` walks.
    reachable: HashSet<FunctionId>,
    pub(super) shapes: HashSet<ShapeId>,
    /// What escape analysis reads: the closure and every function that calls an async one, so
    /// that each argument an async function receives from a call is seen.
    analysed: HashSet<FunctionId>,
    external: HashSet<FunctionId>,
    /// The calls of async functions that keep no name for what they pass.
    handed: HashSet<ExprId>,
}

impl Inputs {
    pub(super) fn new(
        program: &Program,
        suspending: &HashSet<FunctionId>,
        call_graph: &call_graph::Analysis,
        index: &hir::flow::Index<'_>,
    ) -> Self {
        let roots = suspending
            .iter()
            .copied()
            .filter(|id| call_graph.entry_reachable(*id));
        let reachable = call_graph.reachable_from(roots);
        let shapes = flat_shapes(program);
        let mut external = external_starts(program, &reachable, index);
        let asynchronous: HashSet<FunctionId> = reachable
            .iter()
            .copied()
            .filter(|id| program.functions[id].is_async)
            .collect();
        let mut analysed = reachable.clone();
        for id in program.functions.keys() {
            if !reachable.contains(id)
                && call_graph
                    .callees(*id)
                    .iter()
                    .any(|callee| asynchronous.contains(callee))
            {
                analysed.insert(*id);
                // Its own callers are not analysed.
                external.insert(*id);
            }
        }
        let handed = handover::calls_handing_over(program, &asynchronous);
        Self {
            reachable,
            shapes,
            analysed,
            external,
            handed,
        }
    }

    pub(super) fn config(&self) -> escape::Config<'_> {
        escape::Config {
            reachable: &self.analysed,
            shapes: &self.shapes,
            external: &self.external,
            unknown_inputs: None,
            handed: &self.handed,
            aliasing: false,
            array_members: escape::ArrayMembers::PrivateOutsideFields,
            private_statics: false,
        }
    }
}

pub(super) struct Answer {
    pub(super) inputs: Inputs,
    pub(super) escape: Escape,
}

/// Budget yields can expose shared state to other events before a function completes.
pub(super) fn validate(program: &Program, facts: &ProgramFacts<'_>, answer: &Answer) -> Result<()> {
    let Answer { inputs, escape } = answer;
    let Inputs {
        reachable, shapes, ..
    } = inputs;
    let unread = OnceCell::new();
    let local_cells = analysis::exception_flow::local_read_cells(&facts.index, reachable);
    let persistent = Persistent::new(program, &facts.call_graph, shapes, reachable);
    let constructions =
        receiver_objects::construction_receivers_for(&facts.index, reachable.iter().copied());
    for id in reachable {
        let function = &program.functions[id];
        if !(!function.is_async || !facts.call_graph.recursive(*id)) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AsyncBudgetSlicingDoesNotYetSupport,
                format_args!("async budget slicing does not yet support recursive async calls"),
            ));
        };
        let mut scan = Scan {
            program,
            escape,
            function: *id,
            shapes,
            unread: || {
                unread.get_or_init(|| Escape::analyze_unread_results(program, &inputs.config()))
            },
            unpublished_this: constructions.unpublished(program, function).is_some(),
            persistent: &persistent,
            local_cells: &local_cells,
            safe: true,
        };
        hir::visit::function(&mut scan, function);
        if !(scan.safe) {
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::AsyncBudgetSlicingRequiresIsolatedEffects,
                format_args!("async budget slicing requires isolated effects"),
            ));
        };
    }
    Ok(())
}
