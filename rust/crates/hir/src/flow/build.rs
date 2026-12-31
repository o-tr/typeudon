use super::calls;
use super::events::{Event, Events};
use super::index::*;
use super::spans::Kind;
use crate::*;

pub(super) fn build(program: &Program) -> Index<'_> {
    let mut ids: Vec<FunctionId> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    let mut index = collect(program, &ids);
    let positions: HashMap<FunctionId, usize> = ids.iter().copied().zip(0..).collect();
    let mut graph = Vec::with_capacity(ids.len());
    for id in &ids {
        let mut callees: Vec<FunctionId> = index.calls(*id).iter().map(|c| c.callee).collect();
        callees.sort_unstable();
        callees.dedup();
        graph.push(callees.iter().map(|callee| positions[callee]).collect());
        index.callees.insert(*id, callees);
    }
    index.components = calls::components(&ids, &graph);
    index
}
pub(super) fn collect<'p>(program: &'p Program, ids: &[FunctionId]) -> Index<'p> {
    let mut builder = Builder {
        program,
        index: Index {
            program,
            answers: super::Answers::new(program),
            project_call_graph: Default::default(),
            units: Vec::new(),
            function_units: HashMap::default(),
            occurrences: HashMap::default(),
            actions: Vec::new(),
            stmt_units: HashMap::default(),
            repeated: Vec::new(),
            declared: HashSet::default(),
            locals: HashMap::default(),
            absent_initializers: HashMap::default(),
            text_initializers: HashMap::default(),
            local_store_values: HashMap::default(),
            index_text_operands: Vec::new(),
            calls: HashMap::default(),
            behaviour_sites: HashMap::default(),
            direct_calls: HashMap::default(),
            module_calls: Vec::new(),
            initialiser_calls: Vec::new(),
            ready_calls: Vec::new(),
            callees: HashMap::default(),
            components: Default::default(),
            events: Events::default(),
            fields: Vec::new(),
            field_positions: HashMap::default(),
            records: HashMap::default(),
            record_deletes: HashMap::default(),
            spans: Default::default(),
            handler_jobs: Default::default(),
            promise_starts: Vec::new(),
            promise_reactions: Vec::new(),
            pending_executor: false,
            reads_reason_box: false,
            held_combinator: false,
            rejected_cells: false,
        },
        unit: UnitId(0),
        function: None,
        modules: false,
        ready: false,
        body: false,
        handlers: 0,
        region: 0,
        next_region: 0,
    };
    for id in ids {
        builder.function(&program.functions[id]);
    }
    builder.initialisers(program);
    let mut index = builder.index;
    index.spans.finish();
    index
}

struct Builder<'p> {
    program: &'p Program,
    index: Index<'p>,
    unit: UnitId,
    function: Option<FunctionId>,
    /// Whether the walk is in the module initialisers, whose handlers are part of them.
    modules: bool,
    /// Whether the walk is in the initialisers of ready objects.
    ready: bool,
    /// Whether the walk is in the statements of a function body, not its defaults or field
    /// initialisers.
    body: bool,
    /// How many promise handlers enclose the node.
    handlers: usize,
    region: u32,
    next_region: u32,
}

impl<'p> Builder<'p> {
    fn split(&mut self) {
        self.next_region += 1;
        self.region = self.next_region;
    }

    /// An optional operand or arm has its own entry. Rejoin only if no
    /// abrupt completion, suspension or control barrier split it again.
    fn optional(&mut self, visit: impl FnOnce(&mut Self)) {
        let enclosing = self.region;
        self.split();
        let entry = self.region;
        visit(self);
        if self.region == entry {
            self.region = enclosing;
        } else {
            self.split();
        }
    }

    fn open(&mut self, kind: UnitKind) -> UnitId {
        let id = UnitId(self.index.units.len() as u32);
        self.index.units.push(Unit {
            kind,
            function: self.function,
        });
        self.unit = id;
        id
    }

    fn function(&mut self, function: &'p Function) {
        self.function = Some(function.id);
        let unit = self.open(UnitKind::Function(function.id));
        self.index.function_units.insert(function.id, unit);
        for parameter in &function.parameters {
            self.declare(parameter.binding);
        }
        for value in visit::function_initializers(function) {
            self.expr(value, Role::Value);
        }
        self.body = true;
        self.split();
        for statement in &function.body.statements {
            self.stmt(statement);
        }
        self.body = false;
        self.function = None;
    }

    fn initialisers(&mut self, program: &'p Program) {
        self.open(UnitKind::ModuleInitialisers);
        self.modules = true;
        for value in
            visit::module_initializers(program).filter_map(visit::EntryInitializer::expression)
        {
            self.expr(value, Role::Stored);
        }
        self.modules = false;
        self.open(UnitKind::FieldInitialisers);
        for value in
            visit::field_initializers(program).filter_map(visit::EntryInitializer::expression)
        {
            self.expr(value, Role::Stored);
        }
        self.open(UnitKind::ReadyInitialisers);
        self.ready = true;
        let mut shapes: Vec<_> = program.objects.shapes.iter().collect();
        shapes.sort_unstable_by_key(|(shape, _)| **shape);
        for (_, fields) in shapes {
            for field in fields {
                if let ReadyField::Object(field) = field
                    && let Some(value) = &field.initializer
                {
                    self.expr(value, Role::Stored);
                }
            }
        }
        self.ready = false;
    }

    fn mention(&mut self, binding: BindingId) -> &mut Mentions<'p> {
        self.index.locals.entry(binding).or_default()
    }

    fn declare(&mut self, binding: BindingId) {
        if !self.index.declared.insert(binding) {
            self.index.repeated.push(Repeated::Binding(binding));
        }
    }

    fn write(&mut self, binding: BindingId, site: Site, kind: WriteKind) {
        let unit = self.unit;
        let write = Write { site, unit, kind };
        self.index.events.list.push(Event::Write { binding, write });
        self.mention(binding).writes.push(write);
    }

    fn sites(&mut self, key: FieldKey) -> &mut FieldSites<'p> {
        let position = *self.index.field_positions.entry(key).or_insert_with(|| {
            self.index.fields.push((key, FieldSites::default()));
            self.index.fields.len() - 1
        });
        &mut self.index.fields[position].1
    }

    fn stmts(&mut self, statements: &'p [Stmt]) {
        for statement in statements {
            self.stmt(statement);
        }
    }

    fn declarations(&mut self, declarations: &'p [Declaration], owner: StmtId) {
        for declaration in declarations {
            self.declare(declaration.binding.id);
            if declaration.binding.declared == ValueType::plain(ScalarKind::String) {
                self.index
                    .text_initializers
                    .insert(declaration.binding.id, declaration);
            }
            if matches!(
                declaration.initializer.kind,
                ExprKind::Literal(Literal::Undefined)
            ) && declaration.binding.mutable
            {
                self.index
                    .absent_initializers
                    .insert(declaration.binding.id, declaration.initializer.id);
            }
            self.index
                .local_store_values
                .insert(declaration.initializer.id, &declaration.initializer);
            self.expr(&declaration.initializer, Role::Stored);
            self.write(
                declaration.binding.id,
                Site::Stmt(owner),
                WriteKind::Initialiser,
            );
        }
    }

    fn stmt(&mut self, stmt: &'p Stmt) {
        if self.index.stmt_units.insert(stmt.id, self.unit).is_some() {
            self.index.repeated.push(Repeated::Stmt(stmt.id));
        }
        let start = self.index.events.list.len();
        let number = self.index.spans.tick();
        if let Some(kind) = Kind::of_stmt(&stmt.kind) {
            self.index.spans.kind(kind, number);
        }
        if let StmtKind::Throw(Expr {
            kind: ExprKind::Local(binding),
            ..
        }) = &stmt.kind
        {
            self.index.spans.thrown(*binding, number);
        }
        self.stmt_kind(stmt);
        let is_loop = matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        if is_loop {
            self.index.events.span(stmt.id, start);
        }
        self.index.spans.stmt(stmt.id, number, is_loop);
    }

    fn stmt_kind(&mut self, stmt: &'p Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => {
                if let Some(delete) = super::deletes::OwnedRecordDelete::of(block) {
                    self.index.record_deletes.insert(delete.presence.id, delete);
                }
                self.stmts(&block.statements);
            }
            StmtKind::Declare(declarations) => self.declarations(declarations, stmt.id),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.split();
                    self.stmts(&block.statements);
                }
                self.split();
            }
            StmtKind::Eval(value) => self.expr(value, Role::Value),
            StmtKind::Throw(value) => {
                self.expr(value, Role::Value);
                self.split();
            }
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    self.expr(value, Role::Returned);
                }
                self.split();
            }
            StmtKind::If { test, yes, no } => {
                self.expr(test, Role::Value);
                self.optional(|b| b.stmt(yes));
                if let Some(no) = no {
                    self.optional(|b| b.stmt(no));
                }
            }
            StmtKind::While { test, body } => {
                self.split();
                self.expr(test, Role::Value);
                self.split();
                self.stmt(body);
                self.split();
            }
            StmtKind::DoWhile { body, test } => {
                self.split();
                self.stmt(body);
                self.split();
                self.expr(test, Role::Value);
                self.split();
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                self.split();
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        self.declarations(declarations, stmt.id)
                    }
                    Some(ForInit::Expression(value)) => self.expr(value, Role::Value),
                    None => {}
                }
                self.split();
                if let Some(test) = test {
                    self.expr(test, Role::Value);
                }
                self.split();
                self.stmt(body);
                self.split();
                if let Some(update) = update {
                    self.expr(update, Role::Value);
                }
                self.split();
            }
            StmtKind::ForOf {
                binding,
                iterable,
                body,
            } => {
                self.expr(iterable, Role::Iterated);
                self.declare(binding.id);
                self.write(binding.id, Site::Stmt(stmt.id), WriteKind::ForOf);
                self.split();
                self.stmt(body);
                self.split();
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant, Role::Value);
                for case in cases {
                    self.split();
                    if let Some(test) = &case.test {
                        self.expr(test, Role::Value);
                    }
                    self.split();
                    self.stmts(&case.body);
                }
                self.split();
            }
            StmtKind::Break | StmtKind::Continue => self.split(),
            StmtKind::Empty => {}
        }
    }

    /// The target of the assignment or update `owner`, which stores `value` when it is a plain `=`.
    fn place(&mut self, place: &'p Place, owner: ExprId, kind: WriteKind, value: Option<&'p Expr>) {
        let unit = self.unit;
        let store = |key, receiver: Option<&'p Expr>, builder: &mut Self| {
            let value = match kind {
                WriteKind::Assign(AssignmentOperator::Assign) => value,
                _ => None,
            };
            builder.sites(key).writes.push(FieldWrite {
                expr: owner,
                unit,
                kind,
                receiver: receiver_of(receiver),
                receiver_expr: receiver,
                value,
            });
        };
        match place {
            Place::Local(binding) => {
                self.index.spans.mention(*binding);
                if let (WriteKind::Assign(AssignmentOperator::Assign), Some(value)) = (kind, value)
                {
                    self.index.local_store_values.insert(value.id, value);
                }
                self.write(*binding, Site::Expr(owner), kind)
            }
            Place::Module(binding) => store(FieldKey::Module(*binding), None, self),
            Place::Field { target, receiver } => {
                let key = match target {
                    FieldTarget::Object { shape, field } => Some(FieldKey::Object(*shape, *field)),
                    FieldTarget::Behavior(field) => Some(FieldKey::Behavior(*field)),
                    _ => None,
                };
                if let Some(key) = key {
                    store(key, receiver.as_deref(), self);
                }
                if let Some(receiver) = receiver {
                    self.expr(receiver, Role::Value);
                }
            }
            Place::Index { array, index } => {
                self.note_index_text(index);
                self.expr(array, Role::IndexedStore { index, kind });
                self.expr(index, Role::Value);
            }
        }
    }

    fn call(&mut self, expr: ExprId, callee: FunctionId, kind: CallKind) {
        if self.body && self.handlers > 0 {
            self.index.handler_jobs.calls.insert(callee);
        }
        let site = CallSite {
            expr,
            unit: self.unit,
            callee,
            kind,
        };
        match self.function {
            Some(function) => self.index.calls.entry(function).or_default().push(site),
            None if self.modules => self.index.module_calls.push(site),
            None if self.ready => self.index.ready_calls.push(site),
            None => self.index.initialiser_calls.push(site),
        }
    }

    fn arguments(&mut self, call: ExprId, arguments: &'p [Expr]) {
        for (position, argument) in arguments.iter().enumerate() {
            self.expr(argument, Role::Argument { call, position });
        }
    }

    fn note_index_text(&mut self, index: &'p Expr) {
        use super::{TextOrigin, text_origin};
        let candidate = match text_origin(index) {
            TextOrigin::Number(_) => true,
            TextOrigin::Local(binding) => self.index.text_initializers.contains_key(&binding),
            TextOrigin::Other => false,
        };
        if candidate {
            self.index.index_text_operands.push(index);
        }
    }

    fn expr(&mut self, expr: &'p Expr, role: Role<'p>) {
        let number = self.index.spans.tick();
        self.expr_kind(expr, role, number);
        self.index.spans.expr(expr.id, number);
        if self.body && self.handlers == 0 {
            let site = self.index.occurrences.get_mut(&expr.id).unwrap();
            site.region = self.region;
            site.position = self.index.actions.len() as u32;
            self.index.actions.push(expr);
        }
    }

    fn expr_kind(&mut self, expr: &'p Expr, role: Role<'p>, number: u32) {
        if !self.ready
            && matches!(
                expr.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseStart),
                    ..
                }
            )
        {
            self.index.promise_starts.push(expr);
        }
        self.index.reads_reason_box |= match &expr.kind {
            // A verified concrete lexical projection reads the physical
            // object cell, not the opaque reason box.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ReasonPacketValue(ty)),
                ..
            } if !ty.nullable() && matches!(ty.payload, Some(PayloadKind::Object(_))) => false,
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::PromiseCellReasonValue(_)
                        | HostCall::PromiseCellReasonPacket(_)
                        | HostCall::PromiseCellStartedReasonPacket(_)
                        | HostCall::ReasonPacketValue(_),
                    ),
                ..
            } => true,
            ExprKind::PromiseThen {
                rejected: Some(handler),
                ..
            } => !handler.parameters.is_empty(),
            ExprKind::Unary {
                operator: UnaryOperator::Typeof,
                argument: value,
            }
            | ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(_)),
                receiver: Some(value),
                ..
            } => matches!(value.kind, ExprKind::Caught(_)),
            _ => false,
        };
        self.index.held_combinator |= matches!(
            expr.kind,
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCombinator { held: Some(_), .. }),
                ..
            }
        );
        self.index.pending_executor |= matches!(
            expr.kind,
            ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseExecutorCell { may_pend: true }),
                ..
            }
        );
        self.index.rejected_cells |= matches!(
            expr.kind,
            ExprKind::Call {
                target: CallTarget::Host(
                    HostCall::PromiseReject
                        | HostCall::PromiseExecutorSettle { rejected: true, .. }
                ),
                ..
            }
        );
        Kind::of_expr(&expr.kind, |kind| self.index.spans.kind(kind, number));
        if let Some(function) = crate::actions::explicit_project_call(expr) {
            self.index.spans.project_call(number, function);
        }
        let repeated = self
            .index
            .occurrences
            .insert(
                expr.id,
                Occurrence {
                    unit: self.unit,
                    region: 0,
                    position: 0,
                },
            )
            .is_some();
        if repeated {
            self.index.repeated.push(Repeated::Expr(expr.id));
            self.index.records.remove(&expr.id);
            self.index.direct_calls.remove(&expr.id);
            self.index.behaviour_sites.remove(&expr.id);
        } else if let Some(call) = crate::actions::project_invocation(expr) {
            let calls = &self.program.checked_direct_calls;
            // Index actual syntax once. The checked entrance and lowered-body
            // observations deliberately authenticate different contracts.
            self.index.direct_calls.insert(expr.id, expr);
            if call.kind == crate::CallableKind::FreeFunction
                && call.shape.is_none()
                && call.receiver.is_none()
                && !calls.matches_invocation(expr.id, call.kind, call.function, call.shape, None)
                && calls.matches_behaviour(expr, self.program, call.function, call.arguments)
            {
                self.index.behaviour_sites.insert(expr.id, expr);
            }
        }
        // Why only these roles pass into an operand: the value of a conditional or a view cast is
        // the operand's, so it is named by the same node; an index or a length is read of the
        // operand's own value and says nothing about a conditional around it.
        let flowing = if role.aliases() { role } else { Role::Value };
        match &expr.kind {
            ExprKind::Local(binding) => {
                self.index.spans.mention(*binding);
                let unit = self.unit;
                self.mention(*binding).reads.push(Read {
                    expr: expr.id,
                    unit,
                    role,
                });
            }
            ExprKind::Module(binding) => {
                let unit = self.unit;
                self.sites(FieldKey::Module(*binding))
                    .reads
                    .push(FieldRead {
                        expression: expr,
                        expr: expr.id,
                        unit,
                        receiver: Receiver::Implicit,
                        role,
                    });
            }
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => {}
            ExprKind::Await(argument) => {
                self.expr(argument, Role::Value);
                self.split();
            }
            ExprKind::Unary { argument, .. } => self.expr(argument, Role::Value),
            ExprKind::MixedNarrow { value, .. } | ExprKind::SetCaughtScalar { value, .. } => {
                self.expr(value, Role::Value)
            }
            ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
                self.expr(value, flowing)
            }
            ExprKind::ViewIs { value, .. } => self.expr(value, Role::Value),
            ExprKind::Binary { left, right, .. } => {
                self.expr(left, Role::Value);
                self.expr(right, Role::Value);
            }
            ExprKind::Logical { left, right, .. } => {
                self.expr(left, flowing);
                self.optional(|b| b.expr(right, flowing));
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.split();
                self.index.promise_reactions.push(expr);
                self.expr(promise, Role::Value);
                for (handler, is_rejected) in [(fulfilled, false), (rejected, true)] {
                    if let Some(handler) = handler {
                        self.handler(expr.id, handler, is_rejected);
                    }
                }
                self.split();
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test, Role::Value);
                self.optional(|b| b.expr(yes, flowing));
                self.optional(|b| b.expr(no, flowing));
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                self.place(target, expr.id, WriteKind::Assign(*operator), Some(value));
                if operator.to_logical_operator().is_some() {
                    self.optional(|b| b.expr(value, Role::Stored));
                } else {
                    self.expr(value, Role::Stored);
                }
            }
            ExprKind::Update {
                operator, target, ..
            } => self.place(target, expr.id, WriteKind::Update(*operator), None),
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                if let CallTarget::Project { function, .. } = target {
                    self.call(expr.id, *function, CallKind::Call);
                }
                if let Some(receiver) = receiver {
                    self.expr(receiver, Role::Receiver { call: expr.id });
                }
                self.arguments(expr.id, arguments);
            }
            // The operand is the printer's argument, as it is of the call the lowering would
            // otherwise have written.
            ExprKind::NumberText { value, .. } => {
                if let Some(printer) = self.program.number_text {
                    self.call(expr.id, printer, CallKind::Call);
                }
                self.expr(
                    value,
                    Role::Argument {
                        call: expr.id,
                        position: 0,
                    },
                );
            }
            ExprKind::New { target, arguments } => {
                let constructor = match target {
                    NewTarget::Constructor { function, .. } => Some(*function),
                    NewTarget::Ready(shape) => {
                        self.program.objects.constructors.get(shape).copied()
                    }
                    _ => None,
                };
                if let Some(function) = constructor {
                    self.call(expr.id, function, CallKind::New);
                }
                self.arguments(expr.id, arguments);
            }
            ExprKind::Get { target, receiver } => {
                let key = match target {
                    FieldTarget::Object { shape, field } => Some(FieldKey::Object(*shape, *field)),
                    FieldTarget::Behavior(field) => Some(FieldKey::Behavior(*field)),
                    _ => None,
                };
                if let Some(key) = key {
                    let unit = self.unit;
                    self.sites(key).reads.push(FieldRead {
                        expression: expr,
                        expr: expr.id,
                        unit,
                        receiver: receiver_of(receiver.as_deref()),
                        role,
                    });
                }
                if let Some(receiver) = receiver {
                    let role = if matches!(target, FieldTarget::ArrayLength) {
                        Role::Length
                    } else {
                        Role::Value
                    };
                    self.expr(receiver, role);
                }
            }
            ExprKind::Index(crate::IndexRead { array, index, .. }) => {
                self.note_index_text(index);
                self.expr(array, Role::Indexed { index });
                self.expr(index, Role::Value);
            }
            ExprKind::Record { shape, fields } => {
                if !repeated {
                    self.index.records.insert(expr.id, (*shape, fields));
                }
                for field in fields {
                    let role = match field {
                        RecordItem::Spread { .. } => Role::Value,
                        _ => Role::Element,
                    };
                    self.expr(field.value(), role);
                }
            }
            ExprKind::Array { items, .. } => {
                for item in items {
                    match item {
                        ArrayItem::Element(value) => self.expr(value, Role::Element),
                        ArrayItem::Spread(value) => self.expr(value, Role::Value),
                        ArrayItem::Guarded { test, value, .. } => {
                            self.expr(test, Role::Value);
                            self.optional(|b| b.expr(value, Role::Element));
                        }
                    }
                }
            }
            ExprKind::Template { expressions, .. } => {
                for value in expressions {
                    self.expr(value, Role::Value);
                }
            }
        }
    }

    fn handler(&mut self, then: ExprId, handler: &'p PromiseHandler, rejected: bool) {
        let enclosing = self.unit;
        for capture in &handler.captures {
            self.index.events.list.push(Event::Capture {
                binding: *capture,
                then,
            });
            self.mention(*capture).reads.push(Read {
                expr: then,
                unit: enclosing,
                role: Role::Captured,
            });
        }
        self.handlers += 1;
        self.open(UnitKind::Handler { then, rejected });
        for parameter in &handler.parameters {
            self.declare(parameter.id);
        }
        match &handler.body {
            PromiseHandlerBody::Expression(value) => self.expr(value, Role::Returned),
            PromiseHandlerBody::Block(block) => self.stmts(&block.statements),
        }
        self.unit = enclosing;
        self.handlers -= 1;
    }
}

fn receiver_of(receiver: Option<&Expr>) -> Receiver {
    match receiver.map(|receiver| &receiver.kind) {
        None => Receiver::Implicit,
        Some(ExprKind::This) => Receiver::This,
        Some(_) => Receiver::Other,
    }
}
