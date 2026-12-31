//! Which `subarray` calls may be lowered as a copy. A view shares its source's bytes, and a copy
//! does not, so a copy is the view only when nothing writes to either: the origins of every array
//! a write can reach (an element store, `set`, `fill`, a call that is not known to leave its
//! arguments alone) must be disjoint from the origins of the source and of the view. A write that
//! cannot run once the view exists (`flow::order`) is in the copy, so it does not count.
//! Why allocation origins and not a count of writes: a program that fills an output array and only
//! reads its input is the usual use of a view, and its writes are to other arrays.
use crate::call_graph::CallScopes;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{Reach, ResultKind, fresh, host_effect};
use std::collections::VecDeque;
use typeudon_hir::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Expression(ExprId),
    Binding(BindingId),
    Behavior(FieldId),
    Field(ShapeId, FieldId),
    Return(FunctionId),
}
#[derive(Clone, Default)]
struct Origins {
    /// Possibly any array, such as an element of an array of arrays or a value from the engine.
    unknown: bool,
    /// An array that the caller supplied (an entry parameter, a field of the behaviour): a copy
    /// made on the way in, so it is none of the arrays the program allocates, but two of them
    /// may be one array.
    external: bool,
    sites: HashSet<ExprId>,
    /// The `subarray` calls whose value may be this one. Why apart from `sites`: an unknown node
    /// drops its sites, but a view that reached one must still be seen to have escaped.
    views: HashSet<ExprId>,
}
impl Origins {
    fn join(&mut self, other: &Self) -> bool {
        let views = self.views.len();
        self.views.extend(other.views.iter().copied());
        let mut changed = self.views.len() != views;
        if self.unknown {
            return changed;
        }
        if other.unknown {
            self.unknown = true;
            self.sites.clear();
            return true;
        }
        let before = (self.sites.len(), self.external);
        self.sites.extend(other.sites.iter().copied());
        self.external |= other.external;
        changed |= (self.sites.len(), self.external) != before;
        changed
    }
}

/// A `subarray` value that is a direct argument of a project call: it lives only as long as the
/// call, so only what runs during the call can tell a copy from a view.
struct Scoped {
    /// The positions in `calls` of the callee and of the functions the operands call.
    calls: std::ops::Range<usize>,
    /// The positions of the writes and of the suspension points inside the call expression.
    writes: std::ops::Range<usize>,
    suspensions: std::ops::Range<usize>,
}

/// The `subarray` calls whose copy a write could observe, with the span of the first.
#[derive(Default)]
pub struct Analysis {
    aliased: Option<Origin>,
}
impl Analysis {
    /// The span of a `subarray` call that cannot be a copy, if the program has one.
    pub fn aliased(&self) -> Option<Origin> {
        self.aliased
    }
}

struct Collect<'a> {
    program: &'a Program,
    nodes: HashMap<Node, usize>,
    edges: Vec<Vec<usize>>,
    origins: Vec<Origins>,
    /// The arrays an expression that may write to them names.
    writes: Vec<ExprId>,
    /// The expression that writes to each of `writes`.
    writers: Vec<ExprId>,
    /// The functions of the program that expressions call, in the order they are visited.
    calls: Vec<FunctionId>,
    /// The expression being visited, the writer of a place it assigns.
    visiting: ExprId,
    views: Vec<(ExprId, Origin)>,
    current: Option<FunctionId>,
    function_writes: HashMap<FunctionId, Vec<ExprId>>,
    suspensions: usize,
    scoped: HashMap<ExprId, Scoped>,
}
impl Collect<'_> {
    fn node(&mut self, node: Node) -> usize {
        *self.nodes.entry(node).or_insert_with(|| {
            self.edges.push(Vec::new());
            self.origins.push(Origins::default());
            self.origins.len() - 1
        })
    }
    fn edge(&mut self, from: Node, to: Node) {
        let source = self.node(from);
        let target = self.node(to);
        self.edges[source].push(target);
    }
    fn unknown(&mut self, node: Node) {
        let node = self.node(node);
        self.origins[node].unknown = true;
    }
    fn external(&mut self, node: Node) {
        let node = self.node(node);
        self.origins[node].external = true;
    }
    fn fresh(&mut self, expression: ExprId) {
        let node = self.node(Node::Expression(expression));
        self.origins[node].sites.insert(expression);
    }
    fn field(target: FieldTarget) -> Option<Node> {
        match target {
            FieldTarget::Object { shape, field } => Some(Node::Field(shape, field)),
            FieldTarget::Behavior(field) => Some(Node::Behavior(field)),
            _ => None,
        }
    }
    fn place_node(place: &Place) -> Option<Node> {
        match place {
            Place::Local(binding) | Place::Module(binding) => Some(Node::Binding(*binding)),
            Place::Field { target, .. } => Self::field(*target),
            Place::Index { .. } => None,
        }
    }
    fn declarations(&mut self, declarations: &[Declaration]) {
        for declaration in declarations {
            self.edge(
                Node::Expression(declaration.initializer.id),
                Node::Binding(declaration.binding.id),
            );
        }
    }
    fn call(&mut self, function: FunctionId, arguments: &[Expr]) {
        self.calls.push(function);
        for (parameter, argument) in self.program.functions[&function]
            .parameters
            .iter()
            .zip(arguments)
        {
            self.edge(
                Node::Expression(argument.id),
                Node::Binding(parameter.binding),
            );
        }
    }
    fn written(&mut self, writer: ExprId, expression: &Expr) {
        self.writes.push(expression.id);
        self.writers.push(writer);
        if let Some(function) = self.current {
            self.function_writes
                .entry(function)
                .or_default()
                .push(expression.id);
        }
    }
    fn suspension(&mut self) {
        self.suspensions += 1;
    }
}
impl Visit for Collect<'_> {
    fn place(&mut self, place: &Place) {
        if let Place::Index { array, .. } = place {
            self.written(self.visiting, array);
        }
        if matches!(
            place,
            Place::Field {
                target: FieldTarget::Native(NativeMember::External(_)),
                ..
            }
        ) {
            self.suspension();
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Declare(declarations) => self.declarations(declarations),
            StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declarations(declarations),
            StmtKind::ForOf { binding, .. } => {
                if matches!(
                    binding.declared.payload,
                    Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_))
                ) {
                    self.unknown(Node::Binding(binding.id));
                }
            }
            StmtKind::Return(Some(value)) => {
                if let Some(function) = self.current {
                    self.edge(Node::Expression(value.id), Node::Return(function));
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, statement);
    }
    fn expr(&mut self, expression: &Expr) {
        let result = Node::Expression(expression.id);
        self.node(result);
        self.visiting = expression.id;
        let start = (self.writes.len(), self.suspensions, self.calls.len());
        // Why every external member, though `leaves_call_graph` spares the ones the extern catalog
        // clears: nothing here depends on that answer yet, and more suspensions only decline more.
        if matches!(
            expression.kind,
            ExprKind::Call {
                target: CallTarget::Host(
                    HostCall::Native(NativeMember::External(_)) | HostCall::PropagateCompletion
                ),
                ..
            } | ExprKind::Get {
                target: FieldTarget::Native(NativeMember::External(_)),
                ..
            } | ExprKind::New {
                target: NewTarget::Native(NativeConstructor::External(_)),
                ..
            }
        ) {
            self.suspension();
        }
        if typeudon_hir::actions::suspends(expression) {
            self.suspension();
        }
        match &expression.kind {
            ExprKind::Array { .. } => self.fresh(expression.id),
            ExprKind::Local(binding) | ExprKind::Module(binding) => {
                self.edge(Node::Binding(*binding), result)
            }
            ExprKind::Logical { left, right, .. } => {
                self.edge(Node::Expression(left.id), result);
                self.edge(Node::Expression(right.id), result);
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.edge(Node::Expression(yes.id), result);
                self.edge(Node::Expression(no.id), result);
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                if *operator == AssignmentOperator::Assign
                    || operator.to_logical_operator().is_some()
                {
                    self.edge(Node::Expression(value.id), result);
                    if let Some(target) = Self::place_node(target) {
                        self.edge(Node::Expression(value.id), target);
                        if operator.to_logical_operator().is_some() {
                            self.edge(target, result);
                        }
                    } else if operator.to_logical_operator().is_some() {
                        self.unknown(result);
                    }
                }
            }
            ExprKind::Get { target, .. } => {
                if let Some(field) = Self::field(*target) {
                    self.edge(field, result);
                } else if matches!(target, FieldTarget::Native(_) | FieldTarget::Builtin(_)) {
                    self.unknown(result);
                }
            }
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                self.unknown(result);
                // A handler receives the settled value, which may be any array a promise carried.
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    for parameter in &handler.parameters {
                        self.unknown(Node::Binding(parameter.id));
                    }
                }
            }
            ExprKind::Await(_) | ExprKind::Index(_) | ExprKind::Caught(_) => self.unknown(result),
            ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
                self.edge(Node::Expression(value.id), result)
            }
            ExprKind::Record { shape, fields } => {
                for field in fields {
                    match field {
                        RecordItem::Presence(..) => {}
                        RecordItem::Field(field, value) => {
                            self.edge(Node::Expression(value.id), Node::Field(*shape, *field))
                        }
                        RecordItem::Spread {
                            shape: source,
                            fields,
                            ..
                        } => {
                            for (from, to) in fields {
                                self.edge(Node::Field(*source, *from), Node::Field(*shape, *to));
                            }
                        }
                    }
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } => {
                self.call(*function, arguments);
                self.edge(Node::Return(*function), result);
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } => self.host(expression, *host, receiver.as_deref(), arguments),
            ExprKind::New { target, arguments } => match target {
                NewTarget::Constructor { function, .. } => self.call(*function, arguments),
                // A construction left without an origin here is one no write reaches.
                target if fresh(target) => self.fresh(expression.id),
                _ => {}
            },
            _ => {}
        }
        visit::walk_expr(self, expression);
        // A constructor call keeps its arguments only as the callee stores them, which `Escapes`
        // sees through the callee's parameters, so it is scoped like a project call.
        let (ExprKind::Call {
            target: CallTarget::Project { .. },
            arguments,
            ..
        }
        | ExprKind::New {
            target: NewTarget::Constructor { .. },
            arguments,
        }) = &expression.kind
        else {
            return;
        };
        for argument in arguments {
            if matches!(
                argument.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::TypedArraySubarray),
                    ..
                }
            ) {
                self.scoped.insert(
                    argument.id,
                    Scoped {
                        calls: start.2..self.calls.len(),
                        writes: start.0..self.writes.len(),
                        suspensions: start.1..self.suspensions,
                    },
                );
            }
        }
    }
}
impl Collect<'_> {
    fn host(
        &mut self,
        expression: &Expr,
        host: HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) {
        let result = Node::Expression(expression.id);
        let effect = host_effect(&host);
        match host {
            HostCall::TypedArraySubarray => {
                // The view's origins hold the source's, so that a write through a view of a view
                // reaches the first source.
                if let Some(receiver) = receiver {
                    self.edge(Node::Expression(receiver.id), result);
                } else {
                    self.unknown(result);
                }
                self.fresh(expression.id);
                let node = self.node(result);
                self.origins[node].views.insert(expression.id);
                self.views.push((expression.id, expression.origin));
            }
            _ => match effect.result {
                ResultKind::Fresh => self.fresh(expression.id),
                // The receiver is the result.
                ResultKind::Receiver => {
                    if let Some(receiver) = receiver {
                        self.edge(Node::Expression(receiver.id), result);
                    } else {
                        self.unknown(result);
                    }
                }
                ResultKind::Scalar | ResultKind::Unknown | ResultKind::Element => {
                    self.unknown(result)
                }
            },
        }
        if effect.written_argument.is_some() {
            if let Some(argument) = effect.written_operand(receiver, arguments) {
                self.written(expression.id, argument);
            }
        } else if !effect.reads_only() {
            if let Some(receiver) = receiver {
                self.written(expression.id, receiver);
            }
            // `set` stores into its receiver and reads its source.
            if host != HostCall::TypedArraySet {
                for argument in arguments {
                    self.written(expression.id, argument);
                }
            }
        }
    }
}

pub fn analyze_with_index(index: &flow::Index<'_>) -> Analysis {
    let program = index.program();
    let mut collect = Collect {
        program,
        nodes: HashMap::default(),
        edges: Vec::new(),
        origins: Vec::new(),
        writes: Vec::new(),
        writers: Vec::new(),
        calls: Vec::new(),
        visiting: ExprId(0),
        views: Vec::new(),
        current: None,
        function_writes: HashMap::default(),
        suspensions: 0,
        scoped: HashMap::default(),
    };
    collect.declarations(&program.modules);
    for declaration in &program.modules {
        collect.expr(&declaration.initializer);
    }
    for field in &program.fields {
        // A field of the behaviour can be assigned by the Inspector or another behaviour.
        if matches!(
            field.ty.payload,
            Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_))
        ) {
            collect.external(Node::Behavior(field.identity));
        }
        if let FieldInitializer::Runtime(value) = &field.initializer {
            collect.edge(Node::Expression(value.id), Node::Behavior(field.identity));
            collect.expr(value);
        }
    }
    for field in &program.objects.persistent {
        if let Some(value) = &field.initializer {
            collect.expr(value);
        }
    }
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                collect.expr(value);
            }
        }
    }
    let calls = CallScopes::from_index(index);
    for function in program.functions.values() {
        collect.current = Some(function.id);
        for parameter in &function.parameters {
            if matches!(
                parameter.ty.payload,
                Some(PayloadKind::Array(_) | PayloadKind::TypedArray(_))
            ) && (program.is_entry(function.id) || !calls.entry_reachable(function.id))
            {
                collect.external(Node::Binding(parameter.binding));
            }
            if let ParameterInit::Default(value) = &parameter.initialization {
                collect.edge(Node::Expression(value.id), Node::Binding(parameter.binding));
                collect.expr(value);
            }
        }
        if let Some(fields) = &function.object_fields {
            for field in fields {
                if let Some(value) = &field.initializer {
                    let target = function
                        .object_shape
                        .map_or(Node::Behavior(field.identity), |shape| {
                            Node::Field(shape, field.identity)
                        });
                    collect.edge(Node::Expression(value.id), target);
                    collect.expr(value);
                }
            }
        }
        for statement in &function.body.statements {
            collect.stmt(statement);
        }
    }
    let mut pending: VecDeque<_> = (0..collect.origins.len()).collect();
    while let Some(source) = pending.pop_front() {
        let value = collect.origins[source].clone();
        for target in &collect.edges[source] {
            if collect.origins[*target].join(&value) {
                pending.push_back(*target);
            }
        }
    }
    // A write to an array that no origin reaches is to no array.
    let reaching = |id: &ExprId| {
        let origins = &collect.origins[collect.nodes[&Node::Expression(*id)]];
        (origins.unknown || origins.external || !origins.sites.is_empty()).then_some(origins)
    };
    let writes: Vec<(ExprId, &Origins)> = collect
        .writers
        .iter()
        .zip(&collect.writes)
        .filter_map(|(writer, array)| Some((*writer, reaching(array)?)))
        .collect();
    let conflicts = |written: &Origins, view: &Origins| {
        written.unknown
            || view.unknown
            || (written.external && view.external)
            || !written.sites.is_disjoint(&view.sites)
    };
    let escapes = Escapes::new(program, &collect);
    let origins_of = |view: ExprId| &collect.origins[collect.nodes[&Node::Expression(view)]];
    // Why asked only for a program that would be refused: the order is a walk of the program.
    let mut order = None;
    let aliased = collect
        .views
        .iter()
        .find(|(view, _)| {
            let origins = origins_of(*view);
            let Some(scoped) = collect.scoped.get(view) else {
                let mut conflicting = writes
                    .iter()
                    .filter(|(_, written)| conflicts(written, origins))
                    .peekable();
                if conflicting.peek().is_none() {
                    return false;
                }
                let order = order.get_or_insert_with(|| {
                    let values: Vec<ExprId> = collect.views.iter().map(|(view, _)| *view).collect();
                    let kept = values
                        .iter()
                        .copied()
                        .filter(|view| escapes.outlives_entry(*view))
                        .collect();
                    let writers = writes.iter().map(|(writer, _)| *writer).collect();
                    flow::order(index, &values, &writers, &kept)
                });
                return order.as_ref().is_none_or(|order| {
                    conflicting.any(|(writer, _)| order.may_follow(*writer, *view))
                });
            };
            if !scoped.suspensions.is_empty() {
                return true;
            }
            let mut reachable = HashSet::default();
            for callee in &collect.calls[scoped.calls.clone()] {
                let Some(more) = calls.closed_call(*callee) else {
                    return true;
                };
                reachable.extend(more);
            }
            if escapes.escapes(*view) {
                return true;
            }
            let during = collect.writes[scoped.writes.clone()].iter().chain(
                reachable
                    .iter()
                    .filter_map(|function| collect.function_writes.get(function))
                    .flatten(),
            );
            during
                .filter_map(reaching)
                .any(|written| conflicts(written, origins))
        })
        .map(|(_, origin)| *origin);
    Analysis { aliased }
}

/// Which `subarray` values may outlive the call they are passed to. A value is kept past a call
/// only by being stored where the program reads it again: a return value, a field, a module
/// variable, an element of an array, or an operand the engine keeps. Why every other use is
/// harmless: a parameter and a local die with their frame, and the callee that reads a copy reads
/// what it would read of the view, because nothing writes to either while it runs.
struct Escapes {
    stored: HashSet<ExprId>,
    /// The values that only a return to a caller keeps, which die with the run of the entry.
    returned: HashSet<ExprId>,
}
impl Escapes {
    fn new(program: &Program, collect: &Collect) -> Self {
        let mut modules: HashSet<BindingId> = HashSet::default();
        modules.extend(program.modules.iter().map(|d| d.binding.id));
        let mut stored = HashSet::default();
        let mut returned = HashSet::default();
        for (node, index) in &collect.nodes {
            let kept = match node {
                Node::Return(function) if !program.is_entry(*function) => {
                    returned.extend(collect.origins[*index].views.iter().copied());
                    false
                }
                Node::Return(_) | Node::Field(..) | Node::Behavior(_) => true,
                Node::Binding(binding) => modules.contains(binding),
                Node::Expression(_) => false,
            };
            if kept {
                stored.extend(collect.origins[*index].views.iter().copied());
            }
        }
        let mut sinks = Sinks {
            collect,
            stored: &mut stored,
        };
        visit::program(&mut sinks, program);
        Self { stored, returned }
    }
    /// Whether the value may outlive the call it is made for.
    fn escapes(&self, view: ExprId) -> bool {
        self.stored.contains(&view) || self.returned.contains(&view)
    }
    /// Whether the value may outlive the run of the entry that makes it.
    fn outlives_entry(&self, view: ExprId) -> bool {
        self.stored.contains(&view)
    }
}
/// Adds the views that reach an operand whose use keeps the value.
struct Sinks<'a, 'c> {
    collect: &'a Collect<'c>,
    stored: &'a mut HashSet<ExprId>,
}
impl Sinks<'_, '_> {
    fn keep(&mut self, expression: &Expr) {
        if let Some(index) = self.collect.nodes.get(&Node::Expression(expression.id)) {
            self.stored
                .extend(self.collect.origins[*index].views.iter().copied());
        }
    }
}
impl Visit for Sinks<'_, '_> {
    fn expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => self.keep(value),
                        ArrayItem::Guarded { value, .. } => self.keep(value),
                    }
                }
            }
            ExprKind::Assign {
                target: Place::Index { .. },
                value,
                ..
            } => self.keep(value),
            ExprKind::Await(value) => self.keep(value),
            ExprKind::PromiseThen { promise, .. } => self.keep(promise),
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } => {
                let effect = host_effect(host);
                // An operand can outlive the host call even when no array element is written.
                // Unknown results are not followed by the origin graph; keep them conservative.
                // The known receiver and fresh results are already handled by Collect::host.
                if effect.retains
                    || effect.reach != Reach::Contained
                    || effect.runs_project_code
                    || matches!(effect.result, ResultKind::Unknown | ResultKind::Element)
                {
                    for operand in receiver.iter().map(|r| &**r).chain(arguments) {
                        self.keep(operand);
                    }
                }
            }
            ExprKind::New {
                target: NewTarget::Constructor { .. } | NewTarget::Ready(_),
                ..
            } => {}
            ExprKind::New { arguments, .. } => {
                for argument in arguments {
                    self.keep(argument);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expression);
    }
    fn stmt(&mut self, statement: &Stmt) {
        if let StmtKind::Throw(value) = &statement.kind {
            self.keep(value);
        }
        visit::walk_stmt(self, statement);
    }
}
