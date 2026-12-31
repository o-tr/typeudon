//! Receiver-specific key order and presence proof for deferred key queries and JSON writers.
//!
//! The proof follows closed fresh record and class allocations through the lowered program and connects each
//! actual observation helper call to the allocation whose present own keys it observes. A path is
//! kept only while every operation on the object is an authenticated field write, a checked delete
//! pair, an exact copy, or an overwrite. Branches are kept apart; calls are followed with their
//! actual argument values and returns; an unknown mutation or effect ends the proof.
use crate::effects::Analysis;
use crate::hir::flow::FieldKey;
use crate::hir::record_order::{RecordOrderRequest, RecordOrderResult};
use crate::hir::visit::{self, Visit};
use crate::hir::write;
use crate::hir::*;
use std::collections::BTreeSet;

type R<T> = Result<T, ()>;

const MAX_PATHS: usize = 64;
const MAX_CALL_DEPTH: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ObjId {
    alloc: ExprId,
    context: Vec<ExprId>,
}

#[derive(Clone, Debug)]
struct ObjState {
    shape: ShapeId,
    order: Vec<FieldId>,
    dirty: bool,
}

#[derive(Clone, Debug)]
enum Val {
    Obj(ObjId),
    Unknown,
}

#[derive(Clone, Debug)]
struct Thread {
    heap: HashMap<ObjId, ObjState>,
    members: HashMap<(ObjId, FieldId), Val>,
    elements: HashMap<ObjId, Vec<Val>>,
    modules: HashMap<BindingId, Val>,
    locals: HashMap<BindingId, Val>,
    context: Vec<ExprId>,
    stack: Vec<FunctionId>,
}

impl Thread {
    fn invalidate_elements(&mut self, array: &Val) {
        match array {
            Val::Obj(id) => {
                self.elements.remove(id);
            }
            Val::Unknown => self.elements.clear(),
        }
    }

    fn empty() -> Self {
        Self {
            heap: HashMap::default(),
            members: HashMap::default(),
            elements: HashMap::default(),
            modules: HashMap::default(),
            locals: HashMap::default(),
            context: Vec::new(),
            stack: Vec::new(),
        }
    }
}

#[derive(Clone)]
struct Spec {
    shape: ShapeId,
    fields: Vec<Field>,
    by_id: HashMap<FieldId, usize>,
    query: Query,
}

#[derive(Clone)]
struct Field {
    id: FieldId,
    name: String,
    optional: bool,
}

#[derive(Clone)]
enum Query {
    Keys,
    Presence,
}

#[derive(Clone)]
struct DeletePair {
    field: FieldKey,
    receiver: BindingId,
}

enum Flow {
    Next(Thread),
    Return(Thread, Val),
    Throw(Thread),
    Break,
    Continue,
}

struct Machine<'p> {
    program: &'p Program,
    index: &'p flow::Index<'p>,
    effects: Analysis,
    specs: Vec<Spec>,
    class_orders: HashMap<ShapeId, Vec<FieldId>>,
    by_helper: HashMap<FunctionId, usize>,
    call_sites: Vec<HashSet<ExprId>>,
    seen: Vec<HashSet<ExprId>>,
    sequences: Vec<Vec<Vec<FieldId>>>,
    deletes: HashMap<ExprId, DeletePair>,
}

pub fn prove(
    program: &Program,
    requests: &[RecordOrderRequest],
) -> anyhow::Result<Vec<RecordOrderResult>> {
    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let index = flow::Index::build(program);
    let effects = Analysis::new(program, &index);
    let mut class_orders = HashMap::default();
    let mut specs = Vec::with_capacity(requests.len());
    let mut by_helper = HashMap::default();
    for (position, request) in requests.iter().enumerate() {
        if by_helper.insert(request.helper, position).is_some() {
            return Err(reject());
        }
        let fields: Vec<Field> = request
            .fields
            .iter()
            .map(|field| Field {
                id: field.id,
                name: field.name.clone(),
                optional: field.optional,
            })
            .collect();
        let by_id = fields
            .iter()
            .enumerate()
            .map(|(index, field)| (field.id, index))
            .collect();
        let query = match &request.query {
            record_order::RecordOrderQuery::ClassKeys => {
                class_orders.insert(request.shape, fields.iter().map(|field| field.id).collect());
                Query::Keys
            }
            record_order::RecordOrderQuery::Keys { for_in: _ } => Query::Keys,
            record_order::RecordOrderQuery::Presence { name: _ } => Query::Presence,
        };
        specs.push(Spec {
            shape: request.shape,
            fields,
            by_id,
            query,
        });
    }
    let mut machine = Machine {
        program,
        index: &index,
        effects,
        specs,
        class_orders,
        by_helper,
        call_sites: vec![HashSet::default(); requests.len()],
        seen: vec![HashSet::default(); requests.len()],
        sequences: vec![Vec::new(); requests.len()],
        deletes: collect_deletes(&index, program),
    };
    machine.collect_call_sites(program);
    machine.run(program).map_err(|_| reject())?;
    machine.finish(requests.len())
}

fn reject() -> anyhow::Error {
    typeudon_hir::Unsupported::reject("the record key order is not proven at this observation")
}

fn collect_deletes(index: &flow::Index<'_>, program: &Program) -> HashMap<ExprId, DeletePair> {
    struct Collect<'a, 'p> {
        index: &'a flow::Index<'p>,
        found: HashMap<ExprId, DeletePair>,
    }
    impl Visit for Collect<'_, '_> {
        fn expr(&mut self, expr: &Expr) {
            let Some(receipt) = self.index.owned_record_delete(expr) else {
                visit::walk_expr(self, expr);
                return;
            };
            if let FieldKey::Object(shape, field) = receipt.field {
                // The exact owned pair is authenticated by the index; the block consumer
                // re-checks the actual statement pointers and the declaration initializer.
                self.found.insert(
                    expr.id,
                    DeletePair {
                        field: FieldKey::Object(shape, field),
                        receiver: receipt.receiver,
                    },
                );
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut collect = Collect {
        index,
        found: HashMap::default(),
    };
    visit::program(&mut collect, program);
    collect.found
}

impl<'p> Machine<'p> {
    fn collect_call_sites(&mut self, program: &Program) {
        struct Calls<'a> {
            by_helper: &'a HashMap<FunctionId, usize>,
            sites: &'a mut Vec<HashSet<ExprId>>,
        }
        impl Visit for Calls<'_> {
            fn expr(&mut self, expr: &Expr) {
                if let Some(function) = actions::explicit_project_call(expr)
                    && let Some(&position) = self.by_helper.get(&function)
                {
                    self.sites[position].insert(expr.id);
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut calls = Calls {
            by_helper: &self.by_helper,
            sites: &mut self.call_sites,
        };
        visit::program(&mut calls, program);
    }

    fn run(&mut self, program: &'p Program) -> R<()> {
        // Module initializers run before every entry. Keep the entry start state from each
        // surviving module path; branch paths are kept apart just like function branches.
        let mut module_paths = vec![Thread::empty()];
        for declaration in &program.modules {
            let mut next = Vec::new();
            for thread in module_paths {
                let binding = declaration.binding.clone();
                for (thread, value) in self.eval(thread, &declaration.initializer)? {
                    let mut thread = thread;
                    thread.locals.remove(&binding.id);
                    thread.modules.insert(binding.id, value);
                    next.push(thread);
                }
                cap(&next)?;
            }
            module_paths = next;
        }
        for entry in &program.entries {
            let function = program.functions.get(&entry.method).ok_or(())?;
            for thread in &module_paths {
                let mut thread = thread.clone();
                // Another event invocation can rewrite module bindings between calls of this
                // entry, so only allocations made by this invocation start out tracked.
                thread.modules.clear();
                thread.locals.clear();
                thread.context.clear();
                thread.stack.clear();
                let outcomes = self.call_function(thread, function, Vec::new())?;
                for outcome in outcomes {
                    match outcome {
                        CallOutcome::Value(_, _) | CallOutcome::Throw(_) => {}
                    }
                }
            }
            cap(&module_paths)?;
        }
        Ok(())
    }

    fn finish(&mut self, count: usize) -> anyhow::Result<Vec<RecordOrderResult>> {
        let mut results = Vec::with_capacity(count);
        for position in 0..count {
            if self.call_sites[position].is_empty()
                || self.seen[position].len() != self.call_sites[position].len()
            {
                return Err(reject());
            }
            let spec = self.specs[position].clone();
            let result = match spec.query {
                Query::Presence => {
                    if self.sequences[position].is_empty() && self.seen[position].is_empty() {
                        return Err(reject());
                    }
                    RecordOrderResult::Presence
                }
                Query::Keys => {
                    let sequences = self.sequences[position].clone();
                    if sequences.is_empty() {
                        return Err(reject());
                    }
                    let mut canonical = Vec::new();
                    for sequence in &sequences {
                        if sequence.iter().any(|key| !spec.by_id.contains_key(key)) {
                            return Err(reject());
                        }
                        for field in &spec.fields {
                            if !field.optional && !sequence.contains(&field.id) {
                                return Err(reject());
                            }
                        }
                        let mut ordered = sequence.clone();
                        ordered.sort_by_key(|id| {
                            let name = &spec.fields[spec.by_id[id]].name;
                            match name.parse::<u32>() {
                                Ok(index)
                                    if typeudon_semantics::integer_keys::is_array_index(name) =>
                                {
                                    (0, index)
                                }
                                _ => (1, 0),
                            }
                        });
                        canonical.push(ordered);
                    }
                    let order = linearize(&spec, &canonical).map_err(|_| reject())?;
                    RecordOrderResult::Keys(order)
                }
            };
            results.push(result);
        }
        Ok(results)
    }

    fn fail_all_dirty(&self, thread: &mut Thread) {
        for state in thread.heap.values_mut() {
            state.dirty = true;
        }
    }

    fn observe(
        &mut self,
        thread: &mut Thread,
        expr: &Expr,
        _helper: FunctionId,
        position: usize,
        args: &[Val],
    ) -> R<Val> {
        let spec = self.specs[position].clone();
        if args.len() != 1 {
            return Err(());
        }
        let Val::Obj(id) = &args[0] else {
            return Err(());
        };
        let Some(state) = thread.heap.get(id) else {
            return Err(());
        };
        if state.dirty || state.shape != spec.shape {
            return Err(());
        }
        if state.order.iter().any(|key| !spec.by_id.contains_key(key)) {
            return Err(());
        }
        self.seen[position].insert(expr.id);
        self.sequences[position].push(state.order.clone());
        Ok(Val::Unknown)
    }

    fn call_function(
        &mut self,
        mut thread: Thread,
        function: &'p Function,
        args: Vec<Val>,
    ) -> R<Vec<CallOutcome>> {
        if thread.stack.len() >= MAX_CALL_DEPTH || thread.stack.contains(&function.id) {
            return Err(());
        }
        thread.stack.push(function.id);
        let caller_frame = std::mem::take(&mut thread.locals);
        thread.locals = HashMap::default();
        // Field initializers run before the body in a constructor/method.
        if let Some(fields) = &function.object_fields {
            for field in fields {
                let Some(value) = &field.initializer else {
                    continue;
                };
                let mut paths = self.eval(thread.clone(), value)?;
                if paths.len() != 1 {
                    return Err(());
                }
                thread = paths.pop().ok_or(())?.0;
            }
        }
        let mut bound = vec![thread];
        for (index, parameter) in function.parameters.iter().enumerate() {
            let mut next = Vec::new();
            for mut thread in bound {
                let value = if let Some(value) = args.get(index) {
                    value.clone()
                } else {
                    match &parameter.initialization {
                        ParameterInit::Default(expr) => {
                            let results = self.eval(thread.clone(), expr)?;
                            let mut last = Vec::new();
                            for (state, value) in results {
                                last.push((state, value));
                            }
                            if last.len() != 1 {
                                return Err(());
                            }
                            thread = last[0].0.clone();
                            last[0].1.clone()
                        }
                        ParameterInit::Required | ParameterInit::Optional => Val::Unknown,
                    }
                };
                thread.locals.insert(parameter.binding, value);
                next.push(thread);
            }
            bound = next;
            cap(&bound)?;
        }
        let mut outcomes = Vec::new();
        for thread in bound {
            let flows = self.run_statements(thread, &function.body.statements)?;
            for flow in flows {
                match flow {
                    Flow::Return(mut thread, value) => {
                        thread.locals = caller_frame.clone();
                        thread.stack.pop();
                        outcomes.push(CallOutcome::Value(thread, value));
                    }
                    Flow::Next(mut thread) => {
                        thread.locals = caller_frame.clone();
                        thread.stack.pop();
                        outcomes.push(CallOutcome::Value(thread, Val::Unknown));
                    }
                    Flow::Throw(mut thread) => {
                        thread.locals = caller_frame.clone();
                        thread.stack.pop();
                        outcomes.push(CallOutcome::Throw(thread));
                    }
                    Flow::Break | Flow::Continue => return Err(()),
                }
            }
            cap(&outcomes)?;
        }
        Ok(outcomes)
    }

    fn run_statements(&mut self, thread: Thread, statements: &[Stmt]) -> R<Vec<Flow>> {
        let mut current = vec![thread];
        let mut done = Vec::new();
        for statement in statements {
            let mut next = Vec::new();
            for thread in current {
                for flow in self.exec_stmt(thread, statement)? {
                    match flow {
                        Flow::Next(thread) => next.push(thread),
                        other => done.push(other),
                    }
                }
            }
            cap(&next)?;
            cap(&done)?;
            current = next;
            if current.is_empty() {
                break;
            }
        }
        done.extend(current.into_iter().map(Flow::Next));
        cap(&done)?;
        Ok(done)
    }

    fn exec_stmt(&mut self, thread: Thread, statement: &Stmt) -> R<Vec<Flow>> {
        match &statement.kind {
            StmtKind::Block(block) => self.exec_block(thread, block),
            StmtKind::Declare(declarations) => {
                let mut states = vec![thread];
                for declaration in declarations {
                    let mut next = Vec::new();
                    for thread in states {
                        for (mut after, value) in self.eval(thread, &declaration.initializer)? {
                            after.locals.insert(declaration.binding.id, value);
                            next.push(after);
                        }
                        cap(&next)?;
                    }
                    states = next;
                }
                Ok(states.into_iter().map(Flow::Next).collect())
            }
            StmtKind::Eval(expr) => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, expr)? {
                    out.push(Flow::Next(thread));
                }
                Ok(out)
            }
            StmtKind::Empty => Ok(vec![Flow::Next(thread)]),
            StmtKind::If { test, yes, no } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, test)? {
                    let mut yes_paths = self.exec_stmt(thread.clone(), yes)?;
                    out.append(&mut yes_paths);
                    if let Some(no) = no {
                        let mut no_paths = self.exec_stmt(thread, no)?;
                        out.append(&mut no_paths);
                    } else {
                        out.push(Flow::Next(thread));
                    }
                    cap(&out)?;
                }
                Ok(out)
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                self.exec_loop(thread, statement.id, &[test], body)
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                let mut states = vec![thread];
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(declarations) => {
                            let mut current = states;
                            for declaration in declarations {
                                let mut next = Vec::new();
                                for thread in current {
                                    for (mut after, value) in
                                        self.eval(thread, &declaration.initializer)?
                                    {
                                        after.locals.insert(declaration.binding.id, value);
                                        next.push(after);
                                    }
                                    cap(&next)?;
                                }
                                current = next;
                            }
                            states = current;
                        }
                        ForInit::Expression(expr) => {
                            let mut next = Vec::new();
                            for thread in states {
                                for (after, _) in self.eval(thread, expr)? {
                                    next.push(after);
                                }
                                cap(&next)?;
                            }
                            states = next;
                        }
                    }
                }
                let repeated: Vec<&Expr> = test.iter().chain(update).collect();
                let mut out = Vec::new();
                for thread in states {
                    out.append(&mut self.exec_loop(thread, statement.id, &repeated, body)?);
                }
                Ok(out)
            }
            StmtKind::ForOf {
                binding: _,
                iterable,
                body,
            } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, iterable)? {
                    out.append(&mut self.exec_loop(thread, statement.id, &[], body)?);
                }
                Ok(out)
            }
            StmtKind::Switch { .. } => Err(()),
            StmtKind::Break => Ok(vec![Flow::Break]),
            StmtKind::Continue => Ok(vec![Flow::Continue]),
            StmtKind::Return(value) => match value {
                Some(expr) => {
                    let mut out = Vec::new();
                    for (thread, value) in self.eval(thread, expr)? {
                        out.push(Flow::Return(thread, value));
                    }
                    Ok(out)
                }
                None => Ok(vec![Flow::Return(thread, Val::Unknown)]),
            },
            StmtKind::Throw(expr) => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, expr)? {
                    out.push(Flow::Throw(thread));
                }
                Ok(out)
            }
            StmtKind::Try { .. } => Err(()),
        }
    }

    /// Repeated evaluation must leave the tracked storage invariant. A body that may leave the
    /// function is walked from what holds at every iteration, and those actual completions must
    /// reach the caller alongside the possible normal exit.
    fn exec_loop(
        &mut self,
        mut thread: Thread,
        loop_id: StmtId,
        repeated: &[&Expr],
        body: &Stmt,
    ) -> R<Vec<Flow>> {
        self.ensure_loop_safe(repeated, body, &thread)?;
        if !completion_flow::leaves_past_loop(body) {
            return Ok(vec![Flow::Next(thread)]);
        }
        // Why not reuse an arbitrary first-iteration read: even when no tracked storage can be
        // changed, a previously untracked name may hold another object on a subsequent pass.
        // The shared occurrence census includes implicit for-of writes and nested declarations.
        // Dropping even one-time header writes here is conservative; no value is reconstructed.
        for event in self.index.events().within(loop_id) {
            thread.locals.remove(&event.binding());
        }
        let mut out = vec![Flow::Next(thread.clone())];
        for flow in self.exec_stmt(thread, body)? {
            match flow {
                Flow::Return(_, _) | Flow::Throw(_) => out.push(flow),
                // These paths stay at the loop. The invariant already covers their normal exit
                // and every later entrance; it is not valid to use their first-pass local values.
                Flow::Next(_) | Flow::Break | Flow::Continue => {}
            }
        }
        cap(&out)?;
        Ok(out)
    }

    fn exec_block(&mut self, thread: Thread, block: &Block) -> R<Vec<Flow>> {
        if let Some(delete) = self.authenticated_delete(block) {
            let declarations = match &block.statements[0].kind {
                StmtKind::Declare(declarations) => declarations,
                StmtKind::Block(_)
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
                | StmtKind::Return(_)
                | StmtKind::Try { .. }
                | StmtKind::Throw(_) => return Err(()),
            };
            let declaration = declarations.first().ok_or(())?;
            let (shape, field) = match delete.field {
                FieldKey::Object(shape, field) => (shape, field),
                FieldKey::Module(_) | FieldKey::Behavior(_) => return Err(()),
            };
            let mut out = Vec::new();
            for (mut after, value) in self.eval(thread, &declaration.initializer)? {
                match value {
                    Val::Obj(id) => {
                        let state = after.heap.get_mut(&id).ok_or(())?;
                        if state.dirty || state.shape != shape {
                            return Err(());
                        }
                        state.order.retain(|key| *key != field);
                        after.members.remove(&(id, field));
                    }
                    Val::Unknown => {
                        self.fail_all_dirty(&mut after);
                    }
                }
                after.locals.remove(&delete.receiver);
                out.push(Flow::Next(after));
            }
            return Ok(out);
        }
        self.run_statements(thread, &block.statements)
    }

    fn authenticated_delete(&self, block: &Block) -> Option<DeletePair> {
        let [binding] = block.bindings.as_slice() else {
            return None;
        };
        let [first, second, third] = block.statements.as_slice() else {
            return None;
        };
        let [declaration] = first.direct_declarations() else {
            return None;
        };
        let payload = second.direct_eval()?;
        let presence = third.direct_eval()?;
        let receipt = self.index.owned_record_delete(presence)?;
        if binding.mutable
            || declaration.binding.id != binding.id
            || receipt.receiver != binding.id
            || !std::ptr::eq(receipt.payload, payload)
            || !std::ptr::eq(receipt.captured_value, &declaration.initializer)
        {
            return None;
        }
        self.deletes.get(&presence.id).cloned()
    }

    fn ensure_loop_safe(&self, repeated: &[&Expr], body: &Stmt, thread: &Thread) -> R<()> {
        struct Scan<'a, 'p> {
            machine: &'a Machine<'p>,
            thread: &'a Thread,
            bad: bool,
        }
        impl Visit for Scan<'_, '_> {
            fn stmt(&mut self, stmt: &Stmt) {
                match &stmt.kind {
                    StmtKind::Declare(declarations) => {
                        for declaration in declarations {
                            if matches!(
                                self.thread.locals.get(&declaration.binding.id),
                                Some(Val::Obj(_))
                            ) {
                                self.bad = true;
                            }
                        }
                    }
                    StmtKind::Try { .. } => {
                        self.bad = true;
                        return;
                    }
                    StmtKind::Block(_)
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
                    | StmtKind::Return(_)
                    | StmtKind::Throw(_) => {}
                }
                if !self.bad && self.machine.effects.statement_writes(stmt).writes_storage() {
                    self.bad = true;
                }
                if !self.bad {
                    visit::walk_stmt(self, stmt);
                }
            }
            fn expr(&mut self, expr: &Expr) {
                match &expr.kind {
                    ExprKind::Record { .. } | ExprKind::New { .. } => {
                        self.bad = true;
                        return;
                    }
                    ExprKind::Await(_) | ExprKind::PromiseThen { .. } => {
                        self.bad = true;
                        return;
                    }
                    ExprKind::Caught(_)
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
                    | ExprKind::Logical { .. }
                    | ExprKind::Conditional { .. }
                    | ExprKind::Assign { .. }
                    | ExprKind::Update { .. }
                    | ExprKind::Call { .. }
                    | ExprKind::Get { .. }
                    | ExprKind::Index(_)
                    | ExprKind::Array { .. }
                    | ExprKind::Template { .. } => {}
                }
                if let Some(place) = expr.written_place() {
                    match place {
                        Place::Local(binding) => {
                            if matches!(self.thread.locals.get(binding), Some(Val::Obj(_))) {
                                self.bad = true;
                                return;
                            }
                        }
                        Place::Module(binding) => {
                            if matches!(self.thread.modules.get(binding), Some(Val::Obj(_))) {
                                self.bad = true;
                                return;
                            }
                        }
                        Place::Field { .. } | Place::Index { .. } => {
                            self.bad = true;
                            return;
                        }
                    }
                }
                if let actions::Action::Enter(function, _) = actions::action(expr)
                    && self.machine.function_id_mentions_request(function)
                {
                    self.bad = true;
                    return;
                }
                if !self.bad {
                    visit::walk_expr(self, expr);
                }
            }
        }
        let mut scan = Scan {
            machine: self,
            thread,
            bad: false,
        };
        for expr in repeated {
            Visit::expr(&mut scan, expr);
            scan.bad |= self.effects.evaluation(expr).writes_storage();
        }
        Visit::stmt(&mut scan, body);
        if scan.bad {
            return Err(());
        }
        Ok(())
    }

    fn eval(&mut self, thread: Thread, expr: &Expr) -> R<Vec<(Thread, Val)>> {
        match &expr.kind {
            ExprKind::Literal(_) => Ok(vec![(thread, Val::Unknown)]),
            ExprKind::Local(binding) => Ok(vec![(
                thread.clone(),
                thread.locals.get(binding).cloned().unwrap_or(Val::Unknown),
            )]),
            ExprKind::Module(binding) => Ok(vec![(
                thread.clone(),
                thread.modules.get(binding).cloned().unwrap_or(Val::Unknown),
            )]),
            ExprKind::This => Ok(vec![(thread, Val::Unknown)]),
            ExprKind::ViewUpcast { value, .. }
            | ExprKind::ViewDowncast { value, .. }
            | ExprKind::MixedNarrow { value, .. } => self.eval(thread, value),
            ExprKind::ViewIs { value, .. } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, value)? {
                    out.push((thread, Val::Unknown));
                }
                Ok(out)
            }
            ExprKind::NumberText { value, .. } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, value)? {
                    out.push((thread, Val::Unknown));
                }
                Ok(out)
            }
            ExprKind::Unary { operator, argument } => {
                if *operator == UnaryOperator::Void {
                    let mut out = Vec::new();
                    for (thread, _) in self.eval(thread, argument)? {
                        out.push((thread, Val::Unknown));
                    }
                    return Ok(out);
                }
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, argument)? {
                    out.push((thread, Val::Unknown));
                }
                Ok(out)
            }
            ExprKind::Binary { left, right, .. } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, left)? {
                    for (thread, _) in self.eval(thread, right)? {
                        out.push((thread, Val::Unknown));
                    }
                    cap(&out)?;
                }
                Ok(out)
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                let mut out = Vec::new();
                for (thread, left_value) in self.eval(thread, left)? {
                    match (&left_value, operator) {
                        (Val::Obj(_), LogicalOperator::And) => {
                            for (thread, right_value) in self.eval(thread, right)? {
                                out.push((thread, right_value));
                            }
                        }
                        (Val::Obj(_), LogicalOperator::Or | LogicalOperator::Coalesce) => {
                            out.push((thread, left_value));
                        }
                        (Val::Unknown, _) => {
                            out.push((thread.clone(), Val::Unknown));
                            for (thread, right_value) in self.eval(thread, right)? {
                                out.push((thread, right_value));
                            }
                        }
                    }
                    cap(&out)?;
                }
                Ok(out)
            }
            ExprKind::Conditional { test, yes, no } => {
                let mut out = Vec::new();
                for (thread, _) in self.eval(thread, test)? {
                    let yes_values = self.eval(thread.clone(), yes)?;
                    let no_values = self.eval(thread, no)?;
                    let all_values: Vec<&Val> = yes_values
                        .iter()
                        .chain(no_values.iter())
                        .map(|(_, value)| value)
                        .collect();
                    let all_same_obj = all_values.windows(2).all(|pair| match (pair[0], pair[1]) {
                        (Val::Obj(a), Val::Obj(b)) => a == b,
                        _ => false,
                    }) && !all_values.is_empty();
                    let merged = if all_same_obj {
                        match all_values[0] {
                            Val::Obj(id) => Val::Obj(id.clone()),
                            Val::Unknown => Val::Unknown,
                        }
                    } else {
                        Val::Unknown
                    };
                    for (thread, _) in yes_values {
                        out.push((thread, merged.clone()));
                    }
                    for (thread, _) in no_values {
                        out.push((thread, merged.clone()));
                    }
                    cap(&out)?;
                }
                Ok(out)
            }
            ExprKind::Assign { .. } | ExprKind::Update { .. } => self.eval_write(thread, expr),
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.eval_call(thread, expr, target, receiver.as_deref(), arguments),
            ExprKind::New { target, arguments } => {
                self.eval_new(thread, expr.id, target, arguments)
            }
            ExprKind::Get { target, receiver } => {
                let Some(receiver) = receiver else {
                    return Ok(vec![(thread, Val::Unknown)]);
                };
                let mut out = Vec::new();
                for (thread, value) in self.eval(thread, receiver)? {
                    let member = match target {
                        FieldTarget::Object { shape, field } => match value {
                            Val::Obj(id) if !self.class_orders.is_empty() => {
                                let state = thread.heap.get(&id).ok_or(())?;
                                if state.dirty || state.shape != *shape {
                                    return Err(());
                                }
                                thread
                                    .members
                                    .get(&(id, *field))
                                    .cloned()
                                    .unwrap_or(Val::Unknown)
                            }
                            Val::Obj(_) | Val::Unknown => Val::Unknown,
                        },
                        FieldTarget::Builtin(_)
                        | FieldTarget::MapSize(_)
                        | FieldTarget::Behavior(_)
                        | FieldTarget::ObjectPresence { .. }
                        | FieldTarget::Native(_)
                        | FieldTarget::ArrayLength
                        | FieldTarget::StringLength => Val::Unknown,
                    };
                    out.push((thread, member));
                }
                Ok(out)
            }
            ExprKind::Index(read) => {
                let index = constant::evaluate(&read.index, &mut |_| None)
                    .and_then(|value| value.number())
                    .filter(|n| literals::is_ecmascript_array_index(*n));
                let mut out = Vec::new();
                for (thread, array) in self.eval(thread, &read.array)? {
                    for (thread, _) in self.eval(thread, &read.index)? {
                        let element = match (&array, index) {
                            (Val::Obj(id), Some(i)) => thread
                                .elements
                                .get(id)
                                .and_then(|items| items.get(i as usize))
                                .cloned()
                                .unwrap_or(Val::Unknown),
                            _ => Val::Unknown,
                        };
                        out.push((thread, element));
                    }
                    cap(&out)?;
                }
                Ok(out)
            }
            ExprKind::Record { shape, fields } => self.eval_record(thread, expr, *shape, fields),
            ExprKind::Array { items, .. } => self.eval_array(thread, expr.id, items),
            ExprKind::Template { expressions, .. } => {
                let mut out = Vec::new();
                for thread in self.eval_exprs(thread, expressions)? {
                    out.push((thread, Val::Unknown));
                }
                Ok(out)
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. } => Err(()),
        }
    }

    fn eval_exprs(&mut self, thread: Thread, exprs: &[Expr]) -> R<Vec<Thread>> {
        let mut states = vec![thread];
        for expr in exprs {
            let mut next = Vec::new();
            for thread in states {
                for (thread, _) in self.eval(thread, expr)? {
                    next.push(thread);
                }
                cap(&next)?;
            }
            states = next;
        }
        Ok(states)
    }

    fn eval_array(
        &mut self,
        thread: Thread,
        alloc: ExprId,
        items: &[ArrayItem],
    ) -> R<Vec<(Thread, Val)>> {
        let id = ObjId {
            alloc,
            context: thread.context.clone(),
        };
        let dense = !self.class_orders.is_empty()
            && items.iter().all(|item| match item {
                ArrayItem::Element(_) => true,
                ArrayItem::Spread(_) | ArrayItem::Guarded { .. } => false,
            });
        let mut states = vec![thread];
        for item in items {
            let mut next = Vec::new();
            for thread in states {
                match item {
                    ArrayItem::Element(expr) | ArrayItem::Spread(expr) => {
                        for (mut thread, value) in self.eval(thread, expr)? {
                            if dense {
                                thread.elements.entry(id.clone()).or_default().push(value);
                            }
                            next.push(thread);
                        }
                    }
                    ArrayItem::Guarded { test, value, .. } => {
                        for (thread, _) in self.eval(thread, test)? {
                            for (thread, _) in self.eval(thread, value)? {
                                next.push(thread);
                            }
                        }
                    }
                }
                cap(&next)?;
            }
            states = next;
        }
        Ok(states
            .into_iter()
            .map(|mut thread| {
                if thread.elements.get(&id).is_some_and(|values| {
                    values.len() == items.len()
                        && values.iter().any(|value| matches!(value, Val::Obj(_)))
                }) {
                    (thread, Val::Obj(id.clone()))
                } else {
                    thread.elements.remove(&id);
                    (thread, Val::Unknown)
                }
            })
            .collect())
    }

    fn eval_record(
        &mut self,
        thread: Thread,
        expr: &Expr,
        shape: ShapeId,
        fields: &[RecordItem],
    ) -> R<Vec<(Thread, Val)>> {
        // Exact copy: a sole identity spread of the same shape preserves the source's present key
        // order and presence into a new independent object.
        if let [
            RecordItem::Spread {
                value,
                shape: source_shape,
                fields: mapping,
            },
        ] = fields
        {
            if *source_shape != shape || !mapping.iter().all(|(from, to)| from == to) {
                return Err(());
            }
            let mut out = Vec::new();
            for (thread, value) in self.eval(thread, value)? {
                let Val::Obj(source) = value else {
                    return Err(());
                };
                let source_state = thread.heap.get(&source).cloned().ok_or(())?;
                if source_state.dirty
                    || source_state.shape != *source_shape
                    || source_state
                        .order
                        .iter()
                        .any(|key| !mapping.iter().any(|(from, _)| from == key))
                {
                    return Err(());
                }
                let id = ObjId {
                    alloc: expr.id,
                    context: thread.context.clone(),
                };
                let mut after = thread;
                after.heap.insert(
                    id.clone(),
                    ObjState {
                        shape,
                        order: source_state.order,
                        dirty: false,
                    },
                );
                out.push((after, Val::Obj(id)));
            }
            return Ok(out);
        }
        let id = ObjId {
            alloc: expr.id,
            context: thread.context.clone(),
        };
        let mut states: Vec<(Thread, Vec<FieldId>)> = vec![(thread, Vec::new())];
        let mut index = 0usize;
        while index < fields.len() {
            match &fields[index] {
                RecordItem::Field(field, value) => {
                    let skip = match fields.get(index + 1) {
                        Some(RecordItem::Presence(of, flag)) if of == field => {
                            let present = crate::hir::completion_flow::normal_boolean_literal(flag)
                                .ok_or(())?;
                            Some(!present)
                        }
                        _ => None,
                    };
                    let mut next = Vec::new();
                    for (thread, mut order) in states {
                        for (mut thread, member) in self.eval(thread, value)? {
                            let present = !matches!(skip, Some(true));
                            if !self.class_orders.is_empty() && present {
                                thread.members.insert((id.clone(), *field), member);
                            }
                            if present && !self.internal_tag(*field) && !order.contains(field) {
                                order.push(*field);
                            }
                            next.push((thread, order.clone()));
                        }
                        cap(&next)?;
                    }
                    states = next;
                    if skip.is_some() {
                        index += 2;
                    } else {
                        index += 1;
                    }
                }
                RecordItem::Presence(_, value) => {
                    let mut next = Vec::new();
                    for (thread, order) in states {
                        for (thread, _) in self.eval(thread, value)? {
                            next.push((thread, order.clone()));
                        }
                        cap(&next)?;
                    }
                    states = next;
                    index += 1;
                }
                RecordItem::Spread { .. } => return Err(()),
            }
        }
        let mut out = Vec::new();
        for (thread, order) in states {
            let mut after = thread;
            after.heap.insert(
                id.clone(),
                ObjState {
                    shape,
                    order,
                    dirty: false,
                },
            );
            out.push((after, Val::Obj(id.clone())));
        }
        Ok(out)
    }

    fn internal_tag(&self, field: FieldId) -> bool {
        field.0 >= 0xF000_0000
    }

    fn eval_write(&mut self, thread: Thread, expr: &Expr) -> R<Vec<(Thread, Val)>> {
        let write = expr.write().ok_or(())?;
        match write.target {
            Place::Local(binding) => match write.change {
                write::Change::Replace(value) => {
                    let mut out = Vec::new();
                    for (mut after, value) in self.eval(thread, value)? {
                        after.locals.insert(*binding, value);
                        out.push((after, Val::Unknown));
                    }
                    Ok(out)
                }
                write::Change::Combine(_, operand) => {
                    let mut out = Vec::new();
                    match operand {
                        write::Operand::Value(value) => {
                            for (mut after, _) in self.eval(thread, value)? {
                                after.locals.insert(*binding, Val::Unknown);
                                out.push((after, Val::Unknown));
                            }
                        }
                        write::Operand::One => {
                            let mut after = thread;
                            after.locals.insert(*binding, Val::Unknown);
                            out.push((after, Val::Unknown));
                        }
                    }
                    Ok(out)
                }
                write::Change::Logical(_, value) => {
                    let mut out = Vec::new();
                    let mut run = self.eval(thread.clone(), value)?;
                    for (mut after, _) in run.drain(..) {
                        after.locals.insert(*binding, Val::Unknown);
                        out.push((after, Val::Unknown));
                    }
                    let mut skip = thread;
                    skip.locals.insert(*binding, Val::Unknown);
                    out.push((skip, Val::Unknown));
                    Ok(out)
                }
            },
            Place::Module(binding) => match write.change {
                write::Change::Replace(value) => {
                    let mut out = Vec::new();
                    for (mut after, value) in self.eval(thread, value)? {
                        after.modules.insert(*binding, value);
                        out.push((after, Val::Unknown));
                    }
                    Ok(out)
                }
                write::Change::Combine(_, operand) => {
                    let mut out = Vec::new();
                    match operand {
                        write::Operand::Value(value) => {
                            for (mut after, _) in self.eval(thread, value)? {
                                after.modules.insert(*binding, Val::Unknown);
                                out.push((after, Val::Unknown));
                            }
                        }
                        write::Operand::One => {
                            let mut after = thread;
                            after.modules.insert(*binding, Val::Unknown);
                            out.push((after, Val::Unknown));
                        }
                    }
                    Ok(out)
                }
                write::Change::Logical(_, value) => {
                    let mut out = Vec::new();
                    let mut run = self.eval(thread.clone(), value)?;
                    for (mut after, _) in run.drain(..) {
                        after.modules.insert(*binding, Val::Unknown);
                        out.push((after, Val::Unknown));
                    }
                    let mut skip = thread;
                    skip.modules.insert(*binding, Val::Unknown);
                    out.push((skip, Val::Unknown));
                    Ok(out)
                }
            },
            Place::Field { target, receiver } => {
                let receiver_values = match receiver {
                    Some(receiver) => self.eval(thread, receiver)?,
                    None => vec![(thread, Val::Unknown)],
                };
                let mut out = Vec::new();
                for (thread, receiver_value) in receiver_values {
                    match write.change {
                        write::Change::Replace(value) => {
                            for (mut after, _) in self.eval(thread, value)? {
                                self.apply_field_store(&mut after, &receiver_value, target)?;
                                out.push((after, Val::Unknown));
                            }
                            cap(&out)?;
                        }
                        write::Change::Logical(operator, value) => {
                            let present = self.field_present(&thread, &receiver_value, target)?;
                            if !present {
                                match operator {
                                    LogicalOperator::And => {
                                        // An absent property reads undefined, which is falsy:
                                        // the right side does not run and no key is added.
                                        out.push((thread, Val::Unknown));
                                    }
                                    LogicalOperator::Or | LogicalOperator::Coalesce => {
                                        // An absent property reads undefined, which is falsy and
                                        // nullish: the right side runs and stores the key at the
                                        // end (after any key the right side itself adds).
                                        for (mut after, _) in self.eval(thread, value)? {
                                            self.apply_field_store(
                                                &mut after,
                                                &receiver_value,
                                                target,
                                            )?;
                                            out.push((after, Val::Unknown));
                                        }
                                    }
                                }
                            } else {
                                // The present value may make either branch run. Skipping keeps
                                // the key where it is; running evaluates the right side first
                                // and then stores through the captured receiver.
                                out.push((thread.clone(), Val::Unknown));
                                for (mut after, _) in self.eval(thread, value)? {
                                    self.apply_field_store(&mut after, &receiver_value, target)?;
                                    out.push((after, Val::Unknown));
                                }
                            }
                            cap(&out)?;
                        }
                        write::Change::Combine(_, operand) => {
                            let mut evaluated = Vec::new();
                            match operand {
                                write::Operand::Value(value) => {
                                    evaluated = self.eval(thread, value)?;
                                }
                                write::Operand::One => {
                                    evaluated.push((thread, Val::Unknown));
                                }
                            }
                            for (mut after, _) in evaluated {
                                self.apply_field_store(&mut after, &receiver_value, target)?;
                                out.push((after, Val::Unknown));
                            }
                            cap(&out)?;
                        }
                    }
                }
                Ok(out)
            }
            Place::Index { array, index } => {
                let mut next = Vec::new();
                for (mut thread, array) in self.eval(thread, array)? {
                    // A later read through any alias may now select a different allocation.
                    thread.invalidate_elements(&array);
                    for (thread, _) in self.eval(thread, index)? {
                        next.push(thread);
                    }
                    cap(&next)?;
                }
                let mut out = Vec::new();
                match write.change {
                    write::Change::Replace(value) => {
                        for thread in next {
                            for (thread, _) in self.eval(thread, value)? {
                                out.push((thread, Val::Unknown));
                            }
                            cap(&out)?;
                        }
                    }
                    write::Change::Combine(_, operand) => {
                        let value = match operand {
                            write::Operand::Value(value) => Some(value),
                            write::Operand::One => None,
                        };
                        for thread in next {
                            if let Some(value) = value {
                                for (thread, _) in self.eval(thread, value)? {
                                    out.push((thread, Val::Unknown));
                                }
                            } else {
                                out.push((thread, Val::Unknown));
                            }
                            cap(&out)?;
                        }
                    }
                    write::Change::Logical(_, value) => {
                        for thread in next {
                            let mut run = self.eval(thread.clone(), value)?;
                            let mut skip = vec![(thread, Val::Unknown)];
                            out.append(&mut skip);
                            out.append(&mut run);
                            cap(&out)?;
                        }
                    }
                }
                Ok(out)
            }
        }
    }

    fn field_present(&self, thread: &Thread, receiver: &Val, target: &FieldTarget) -> R<bool> {
        match target {
            FieldTarget::Object { shape, field } => match receiver {
                Val::Obj(id) => {
                    let state = thread.heap.get(id).ok_or(())?;
                    if state.dirty || state.shape != *shape {
                        return Err(());
                    }
                    Ok(state.order.contains(field) || self.internal_tag(*field))
                }
                Val::Unknown => Err(()),
            },
            FieldTarget::Builtin(_)
            | FieldTarget::MapSize(_)
            | FieldTarget::Behavior(_)
            | FieldTarget::ObjectPresence { .. }
            | FieldTarget::Native(_)
            | FieldTarget::ArrayLength
            | FieldTarget::StringLength => Err(()),
        }
    }

    fn apply_field_store(&self, after: &mut Thread, receiver: &Val, target: &FieldTarget) -> R<()> {
        match target {
            FieldTarget::Object { shape, field } => {
                match receiver {
                    Val::Obj(id) => {
                        let state = after.heap.get_mut(id).ok_or(())?;
                        if state.dirty || state.shape != *shape {
                            return Err(());
                        }
                        after.members.remove(&(id.clone(), *field));
                        if !state.order.contains(field) && !self.internal_tag(*field) {
                            state.order.push(*field);
                        }
                    }
                    Val::Unknown => {
                        self.fail_all_dirty(after);
                    }
                }
                Ok(())
            }
            FieldTarget::ObjectPresence { effect, .. } => match effect {
                PropertyPresenceEffect::CheckedRecordDelete => Err(()),
                PropertyPresenceEffect::Ordinary => match receiver {
                    Val::Obj(id) => {
                        let state = after.heap.get_mut(id).ok_or(())?;
                        if state.dirty {
                            return Err(());
                        }
                        Ok(())
                    }
                    Val::Unknown => {
                        self.fail_all_dirty(after);
                        Ok(())
                    }
                },
            },
            FieldTarget::ArrayLength => {
                after.invalidate_elements(receiver);
                Ok(())
            }
            FieldTarget::Builtin(_)
            | FieldTarget::MapSize(_)
            | FieldTarget::Behavior(_)
            | FieldTarget::Native(_)
            | FieldTarget::StringLength => Ok(()),
        }
    }

    fn eval_call(
        &mut self,
        thread: Thread,
        expr: &Expr,
        target: &CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> R<Vec<(Thread, Val)>> {
        let mut states = vec![thread];
        if let Some(receiver) = receiver {
            let mut next = Vec::new();
            for thread in states {
                for (thread, _) in self.eval(thread, receiver)? {
                    next.push(thread);
                }
                cap(&next)?;
            }
            states = next;
        }
        let mut with_args: Vec<(Thread, Vec<Val>)> = Vec::new();
        for thread in states {
            let mut current = vec![(thread, Vec::new())];
            for argument in arguments {
                let mut next = Vec::new();
                for (thread, values) in current {
                    for (thread, value) in self.eval(thread, argument)? {
                        let mut values = values.clone();
                        values.push(value);
                        next.push((thread, values));
                    }
                    cap(&next)?;
                }
                current = next;
            }
            with_args.extend(current);
            cap(&with_args)?;
        }
        let mut out = Vec::new();
        match target {
            CallTarget::Host(call) => {
                let effect = crate::host_effects::host_effect(call);
                let safe = !effect.runs_project_code
                    && effect.reach != crate::host_effects::Reach::Engine
                    && effect.reach != crate::host_effects::Reach::Program
                    && !effect.writes_elements
                    && effect.length == crate::host_effects::Length::Same
                    && !effect.native_container
                    && !effect.retains;
                if !safe {
                    return Err(());
                }
                for (thread, values) in with_args {
                    if values.iter().any(|value| matches!(value, Val::Obj(_))) {
                        return Err(());
                    }
                    out.push((thread, Val::Unknown));
                }
                Ok(out)
            }
            CallTarget::Project { function, .. } => {
                if let Some(&position) = self.by_helper.get(function) {
                    let mut out = Vec::new();
                    for (mut thread, values) in with_args {
                        let value =
                            self.observe(&mut thread, expr, *function, position, &values)?;
                        out.push((thread, value));
                    }
                    return Ok(out);
                }
                let program = self.program;
                let Some(callee) = program.functions.get(function) else {
                    // A generated/foreign call that is not in the program may change any live
                    // tracked object.
                    for (mut thread, _) in with_args {
                        self.fail_all_dirty(&mut thread);
                        out.push((thread, Val::Unknown));
                    }
                    return Ok(out);
                };
                let scalar_result = match &callee.return_kind {
                    ReturnKind::Void => true,
                    ReturnKind::Value(ty) => {
                        matches!(ty.payload, None | Some(PayloadKind::Scalar(_)))
                    }
                };
                // Asked of the call and not of the callee: entering a constructor by a call writes
                // the fields that a construction would keep to its own object.
                if scalar_result
                    && !self.effects.node(expr).writes_storage()
                    && !self.function_mentions_request(callee)
                {
                    for (thread, _) in with_args {
                        out.push((thread, Val::Unknown));
                    }
                    return Ok(out);
                }
                let mut callee_paths = Vec::new();
                for (thread, values) in with_args {
                    let mut thread = thread;
                    thread.context.push(expr.id);
                    let outcomes = self.call_function(thread, callee, values)?;
                    for outcome in outcomes {
                        match outcome {
                            CallOutcome::Value(mut thread, value) => {
                                thread.context.pop();
                                callee_paths.push((thread, value));
                            }
                            CallOutcome::Throw(mut thread) => {
                                thread.context.pop();
                                // A path that throws cannot reach the next expression.
                            }
                        }
                    }
                    cap(&callee_paths)?;
                }
                out.extend(callee_paths);
                Ok(out)
            }
        }
    }

    fn function_mentions_request(&self, function: &Function) -> bool {
        self.function_id_mentions_request(function.id)
    }

    fn function_id_mentions_request(&self, id: FunctionId) -> bool {
        struct Find<'a> {
            by_helper: &'a HashMap<FunctionId, usize>,
            pending: &'a mut Vec<FunctionId>,
            found: bool,
        }
        impl Visit for Find<'_> {
            fn expr(&mut self, expr: &Expr) {
                if let actions::Action::Enter(function, _) = actions::action(expr) {
                    if self.by_helper.contains_key(&function) {
                        self.found = true;
                        return;
                    }
                    self.pending.push(function);
                }
                if !self.found {
                    visit::walk_expr(self, expr);
                }
            }
        }
        let mut pending = vec![id];
        let mut seen = HashSet::default();
        while let Some(id) = pending.pop() {
            if self.by_helper.contains_key(&id) {
                return true;
            }
            if !seen.insert(id) {
                continue;
            }
            let Some(body) = self.program.functions.get(&id) else {
                return true;
            };
            let mut find = Find {
                by_helper: &self.by_helper,
                pending: &mut pending,
                found: false,
            };
            visit::function(&mut find, body);
            if find.found {
                return true;
            }
        }
        false
    }

    fn class_instances(
        &self,
        states: Vec<Thread>,
        alloc: ExprId,
        shape: ShapeId,
    ) -> R<Vec<(Thread, Val)>> {
        let fields = self.program.objects.shapes.get(&shape).ok_or(())?;
        if self.class_orders.is_empty()
            || fields
                .iter()
                .any(|field| matches!(field, ReadyField::Object(_)))
        {
            return Err(());
        }
        // A sibling shape can still decide whether a logical assignment runs.
        let order = self
            .class_orders
            .get(&shape)
            .cloned()
            .unwrap_or_else(|| fields.iter().map(ReadyField::identity).collect());
        Ok(states
            .into_iter()
            .map(|mut thread| {
                let id = ObjId {
                    alloc,
                    context: thread.context.clone(),
                };
                thread.heap.insert(
                    id.clone(),
                    ObjState {
                        shape,
                        order: order.clone(),
                        dirty: false,
                    },
                );
                (thread, Val::Obj(id))
            })
            .collect())
    }

    fn eval_new(
        &mut self,
        thread: Thread,
        alloc: ExprId,
        target: &NewTarget,
        arguments: &[Expr],
    ) -> R<Vec<(Thread, Val)>> {
        let mut states = vec![thread];
        for argument in arguments {
            let mut next = Vec::new();
            for thread in states {
                for (thread, _) in self.eval(thread, argument)? {
                    next.push(thread);
                }
                cap(&next)?;
            }
            states = next;
        }
        match target {
            NewTarget::Ready(shape) => self.class_instances(states, alloc, *shape),
            NewTarget::Constructor {
                shape: Some(shape),
                function,
            } => {
                if self.class_orders.is_empty() {
                    return Err(());
                }
                let constructor = self.program.functions.get(function).ok_or(())?;
                if !arguments.is_empty()
                    || !constructor.parameters.is_empty()
                    || !constructor.body.statements.is_empty()
                {
                    return Err(());
                }
                let mut next = Vec::new();
                for mut thread in states {
                    thread.context.push(alloc);
                    for outcome in self.call_function(thread, constructor, Vec::new())? {
                        let CallOutcome::Value(mut thread, _) = outcome else {
                            return Err(());
                        };
                        thread.context.pop();
                        next.push(thread);
                    }
                    cap(&next)?;
                }
                self.class_instances(next, alloc, *shape)
            }
            NewTarget::Constructor { shape: None, .. }
            | NewTarget::Builtin(..)
            | NewTarget::Map(_) => Err(()),
            NewTarget::TypedArray(_)
            | NewTarget::TypedArrayLiteral(_)
            | NewTarget::NativeArray(_)
            | NewTarget::JoinTexts
            | NewTarget::List(_)
            | NewTarget::ListOf(_)
            | NewTarget::ListFromNative(..)
            | NewTarget::ArrayFromNative(_)
            | NewTarget::ArrayFromNativeNulls
            | NewTarget::NativeArrayOfNulls
            | NewTarget::NativeArrayOfElements(_)
            | NewTarget::NativeArrayOfPositions(_)
            | NewTarget::NativeArrayOfPresence
            | NewTarget::ArrayFromNativeElements(_)
            | NewTarget::BoxedArrayOfElements
            | NewTarget::ArrayFromBoxedElements(_)
            | NewTarget::JaggedPositions
            | NewTarget::JaggedPresence
            | NewTarget::ArrayFromJagged(_)
            | NewTarget::Native(_)
            | NewTarget::Array(_) => Ok(states
                .into_iter()
                .map(|thread| (thread, Val::Unknown))
                .collect()),
        }
    }
}

enum CallOutcome {
    Value(Thread, Val),
    Throw(Thread),
}

fn cap<T>(values: &[T]) -> R<()> {
    if values.len() > MAX_PATHS {
        Err(())
    } else {
        Ok(())
    }
}

fn linearize(spec: &Spec, sequences: &[Vec<FieldId>]) -> R<Vec<FieldId>> {
    let mut before: BTreeSet<(FieldId, FieldId)> = BTreeSet::new();
    for sequence in sequences {
        for (index, earlier) in sequence.iter().enumerate() {
            for later in &sequence[index + 1..] {
                if before.contains(&(*later, *earlier)) {
                    return Err(());
                }
                before.insert((*earlier, *later));
            }
        }
    }
    let mut order = Vec::new();
    let mut remaining: Vec<FieldId> = spec.fields.iter().map(|field| field.id).collect();
    while !remaining.is_empty() {
        let Some(position) = remaining.iter().position(|candidate| {
            !remaining
                .iter()
                .any(|other| other != candidate && before.contains(&(*other, *candidate)))
        }) else {
            return Err(());
        };
        let next = remaining.remove(position);
        order.push(next);
    }
    Ok(order)
}
