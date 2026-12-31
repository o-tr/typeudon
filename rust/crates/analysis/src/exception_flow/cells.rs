//! Which values fulfill Promise cells and which cells can be rejected.
//! Reading a cell raises only if some value that reaches it was rejected.
use super::*;
use typeudon_hir::definitions::Definitions;

/// Where the cell an expression or a binding holds comes from.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Source {
    /// `Promise.resolve` of a value that is not a thenable.
    Resolved(Option<ExprId>),
    /// An immediate rejection, whose actual payload belongs to this call occurrence.
    Rejected(ExprId),
    /// Selected nominal thenable whose direct resolver can only fulfill with undefined.
    /// Unlike Resolved, this producer may reject or remain pending.
    AdoptedUndefined,
    /// The started call of an async project function, which rejects when the function raises.
    Started(FunctionId),
    /// The cell another binding holds.
    Binding(BindingId),
    /// The selected normal cell result of an ordinary project call. A closed
    /// return-source census must separately establish its actual value.
    Returned(FunctionId),
    /// An inline executor cell whose resolving arguments are followed.
    Executor(BindingId),
    /// The declaration that builds an inline executor cell.
    ExecutorCell,
    /// A non-rejecting settlement of an executor cell with its resolved operand.
    ExecutorSettle(BindingId, ExprId),
    /// An executor operation that neither creates nor resolves a followed cell.
    ExecutorEffect,
    /// An executor operation that may defer or adopt and is not followed.
    ExecutorInvalid(BindingId),
    /// A field, an element, or anything else that is not followed.
    Unknown,
}

fn source(expr: &Expr) -> Source {
    if let Some(cell) = cell_read(expr) {
        return source(cell);
    }
    if let Some(call) = typeudon_hir_passes::lift_promise_handlers::started_project_call(expr) {
        return Source::Started(call.function);
    }
    match &expr.kind {
        ExprKind::Local(binding) => Source::Binding(*binding),
        ExprKind::Await(inner) => source(inner),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseResolve(_)),
            arguments,
            ..
        } => Source::Resolved(arguments.first().map(|value| value.id)),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseReject),
            ..
        } => Source::Rejected(expr.id),
        ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseAdoptThenable {
                    empty_fulfillment: true,
                    ..
                }),
            ..
        } => Source::AdoptedUndefined,
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseExecutorCell { may_pend: false }),
            ..
        } => Source::ExecutorCell,
        ExprKind::Call {
            target:
                CallTarget::Host(
                    HostCall::PromiseExecutorCell { .. }
                    | HostCall::PromiseExecutorAdopt
                    | HostCall::PromiseExecutorPending
                    | HostCall::PromiseExecutorResult,
                ),
            receiver,
            ..
        } => receiver
            .as_deref()
            .and_then(Expr::direct_local)
            .map_or(Source::ExecutorEffect, Source::ExecutorInvalid),
        ExprKind::Call {
            target:
                CallTarget::Host(HostCall::PromiseExecutorSettle {
                    rejected: false, ..
                }),
            receiver,
            arguments,
            ..
        } => match (
            receiver.as_deref().and_then(Expr::direct_local),
            arguments.first(),
        ) {
            (Some(binding), Some(value)) => Source::ExecutorSettle(binding, value.id),
            _ => Source::ExecutorEffect,
        },
        ExprKind::Call {
            target: CallTarget::Host(HostCall::PromiseExecutorSettle { .. }),
            ..
        } => Source::ExecutorEffect,
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => Source::Returned(*function),
        _ => Source::Unknown,
    }
}

/// Add every actual value selected by an ordered conditional. A test does
/// not itself supply a cell; assignments/effects in it are still visited by
/// the caller census. Other expressions keep their existing one-source rule.
fn append_sources(expr: &Expr, out: &mut Vec<Source>) {
    let Some((_, yes, no)) = expr.conditional_parts() else {
        out.push(source(expr));
        return;
    };
    let mut pending = vec![no, yes];
    while let Some(value) = pending.pop() {
        if let Some((_, yes, no)) = value.conditional_parts() {
            pending.extend([no, yes]);
        } else {
            out.push(source(value));
        }
    }
}

/// The value a closed Promise cell can settle with. `Settled` names the
/// expressions whose evaluated values were passed to `Promise.resolve`, and
/// `Started` names the async function whose normal return supplies it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Fulfillment {
    Settled(Vec<ExprId>),
    Started(FunctionId),
}

/// A cell read remembers its receiver, which the shared `Cells` value flow
/// resolves after the walk of the whole program. A started job or a settled
/// producer is followed; adoption, executors and unknown producers are opaque.
#[derive(Default)]
pub(crate) struct CellTransfers {
    reads: Vec<(ExprId, ExprId)>,
    opaque: bool,
}

impl CellTransfers {
    pub(crate) fn observe(&mut self, expr: &Expr) {
        if let Some(receiver) = cell_read(expr) {
            self.reads.push((expr.id, receiver.id));
        } else if !matches!(
            source(expr),
            Source::Resolved(_)
                | Source::Started(_)
                | Source::ExecutorCell
                | Source::ExecutorSettle(..)
                | Source::ExecutorEffect
        ) {
            self.opaque = true;
        }
    }

    pub(crate) fn closed(self, program: &Program) -> Option<HashMap<ExprId, Fulfillment>> {
        if self.opaque || self.reads.is_empty() {
            return None;
        }
        let cells = Cells::of(program);
        let wanted: HashSet<ExprId> = self.reads.iter().map(|(_, receiver)| *receiver).collect();
        struct Receivers<'a> {
            wanted: &'a HashSet<ExprId>,
            found: HashMap<ExprId, Expr>,
        }
        impl Visit for Receivers<'_> {
            fn expr(&mut self, expr: &Expr) {
                if self.wanted.contains(&expr.id) {
                    self.found.insert(expr.id, expr.clone());
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut receivers = Receivers {
            wanted: &wanted,
            found: HashMap::default(),
        };
        visit::program(&mut receivers, program);
        self.reads
            .into_iter()
            .map(|(read, receiver)| {
                let value = receivers.found.get(&receiver)?;
                Some((read, cells.fulfillment(value)?))
            })
            .collect()
    }
}

/// The sources of the bindings that are never assigned after they get their value: an unchanged
/// local or constant, or a parameter of a function whose every caller is a call in the program. A binding without an
/// entry may hold any cell.
#[derive(Default)]
pub(super) struct Cells {
    sources: HashMap<BindingId, Vec<Source>>,
    value_sources: HashMap<BindingId, Vec<Source>>,
    results: HashMap<FunctionId, Vec<Source>>,
    started: HashMap<FunctionId, Vec<Source>>,
    executors: HashMap<BindingId, Vec<Source>>,
}

/// Ordinary functions may return a cell without starting or reading it. The
/// physical return carrier only selects work; every actual returned expression
/// still has to supply a cell source through the shared normal-return census.
fn returned_cells(
    program: &Program,
    open: &HashSet<FunctionId>,
) -> HashMap<FunctionId, Vec<Source>> {
    let include = |function: &Function| {
        !function.is_async
            && !open.contains(&function.id)
            && matches!(function.return_kind, ReturnKind::Value(ty) if ty.payload == Some(PayloadKind::Builtin(BuiltinKind::Promise)))
    };
    if !program.functions.values().any(include) {
        return HashMap::default();
    }
    typeudon_hir::completion_flow::direct_return_sources_matching(program, include)
        .into_iter()
        .map(|(function, returned)| {
            let mut sources = Vec::new();
            if returned.undefined || returned.values.is_empty() {
                sources.push(Source::Unknown);
            }
            for value in returned.values {
                append_sources(value, &mut sources);
            }
            (function, sources)
        })
        .collect()
}

fn direct_return_values(function: &Function) -> Vec<&Expr> {
    fn collect<'a>(statement: &'a Stmt, out: &mut Vec<&'a Expr>) {
        match &statement.kind {
            StmtKind::Return(Some(value)) => out.push(value),
            StmtKind::Return(None)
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
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => {}
        }
        for child in visit::child_statements(statement) {
            collect(child, out);
        }
    }
    let mut values = Vec::new();
    for statement in &function.body.statements {
        collect(statement, &mut values);
    }
    values
}

/// An actual rejection-producing root, not a possible value type or a fabricated function.
#[derive(Clone, Copy)]
pub(super) enum RejectionRoot {
    Function(FunctionId),
    Immediate(ExprId),
}

impl Cells {
    pub(super) fn of(program: &Program) -> Self {
        let open = typeudon_hir::call_graph::open_functions(program);
        let results = returned_cells(program, &open);
        let mut collect = Collect {
            program,
            open,
            sources: HashMap::default(),
            param_values: HashMap::default(),
            assigned: HashSet::default(),
        };
        visit::program(&mut collect, program);
        let Collect {
            mut sources,
            param_values,
            assigned,
            ..
        } = collect;
        sources.retain(|binding, _| !assigned.contains(binding));
        let declarations: Vec<_> = Definitions::of(program).iter().collect();
        for declaration in &declarations {
            append_sources(
                &declaration.initializer,
                sources.entry(declaration.binding.id).or_default(),
            );
        }
        let mut value_sources = sources.clone();
        for (binding, values) in param_values {
            if !assigned.contains(&binding) {
                value_sources.insert(binding, values);
            }
        }
        let mut executor_candidates = HashSet::default();
        for declaration in declarations {
            let binding = declaration.binding.id;
            if matches!(source(&declaration.initializer), Source::ExecutorCell) {
                executor_candidates.insert(binding);
                value_sources.insert(binding, vec![Source::Executor(binding)]);
                continue;
            }
            let mut values = Vec::new();
            append_sources(&declaration.initializer, &mut values);
            if !values.is_empty() {
                value_sources.insert(binding, values);
            }
        }
        let mut started = HashMap::default();
        for function in program
            .functions
            .values()
            .filter(|function| function.is_async)
        {
            let mut values = Vec::new();
            for value in direct_return_values(function) {
                append_sources(value, &mut values);
            }
            if !values.is_empty() {
                started.insert(function.id, values);
            }
        }
        struct Executors<'a> {
            candidates: &'a HashSet<BindingId>,
            executors: HashMap<BindingId, Vec<Source>>,
            invalid: HashSet<BindingId>,
        }
        impl Visit for Executors<'_> {
            fn expr(&mut self, expr: &Expr) {
                match source(expr) {
                    Source::ExecutorSettle(binding, value)
                        if self.candidates.contains(&binding) =>
                    {
                        self.executors
                            .entry(binding)
                            .or_default()
                            .push(Source::Resolved(Some(value)));
                    }
                    Source::ExecutorInvalid(binding) if self.candidates.contains(&binding) => {
                        self.invalid.insert(binding);
                    }
                    _ => {}
                }
                visit::walk_expr(self, expr);
            }
        }
        let mut executors = Executors {
            candidates: &executor_candidates,
            executors: HashMap::default(),
            invalid: HashSet::default(),
        };
        visit::program(&mut executors, program);
        let executors = executors
            .executors
            .into_iter()
            .filter(|(binding, sources)| {
                !executors.invalid.contains(binding) && !sources.is_empty()
            })
            .collect();
        Self {
            sources,
            value_sources,
            results,
            started,
            executors,
        }
    }

    /// Whether the cell `expr` holds can be rejected; `raises` answers for the async functions.
    pub(super) fn may_reject(
        &self,
        expr: &Expr,
        raises: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        !self.all_sources(expr, false, &mut |producer| match producer {
            Source::Started(function) => !raises(function),
            Source::Resolved(_) => true,
            _ => false,
        })
    }

    /// Unlike the may-reject fixed point, an Error-read authority must have an
    /// actual producer: an unanchored alias cycle cannot issue it.
    pub(super) fn all_rejection_sources_proved(
        &self,
        expr: &Expr,
        proves: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        self.all_rejection_roots(expr, &mut |root| match root {
            RejectionRoot::Function(function) => proves(function),
            RejectionRoot::Immediate(_) => false,
        })
    }

    /// The actual rejection roots of the same closed cell source graph. Existing
    /// function-only consumers keep refusing immediate roots they cannot characterize.
    pub(super) fn all_rejection_roots(
        &self,
        expr: &Expr,
        proves: &mut dyn FnMut(RejectionRoot) -> bool,
    ) -> bool {
        self.all_sources(expr, true, &mut |producer| match producer {
            Source::Started(function) => proves(RejectionRoot::Function(function)),
            Source::Rejected(id) => proves(RejectionRoot::Immediate(id)),
            Source::Resolved(_) => true,
            _ => false,
        })
    }

    /// A carrier read needs an actual started producer at every root, not a
    /// resolved raw value with an unrelated physical representation.
    fn all_started_sources_proved(
        &self,
        expr: &Expr,
        proves: &mut dyn FnMut(FunctionId) -> bool,
    ) -> bool {
        self.all_sources(
            expr,
            true,
            &mut |producer| matches!(producer, Source::Started(function) if proves(function)),
        )
    }

    fn all_sources(
        &self,
        expr: &Expr,
        require_producer: bool,
        accepts: &mut dyn FnMut(Source) -> bool,
    ) -> bool {
        // Bindings that pass a cell round a recursion add no producer of their own.
        let mut rooted = false;
        let mut seen = HashSet::default();
        let mut pending = Vec::new();
        append_sources(expr, &mut pending);
        while let Some(next) = pending.pop() {
            match next {
                producer @ (Source::Resolved(_)
                | Source::Rejected(_)
                | Source::Started(_)
                | Source::AdoptedUndefined) => {
                    if !accepts(producer) {
                        return false;
                    }
                    rooted = true;
                }
                link @ (Source::Binding(_) | Source::Returned(_)) => {
                    if seen.insert(link) {
                        match self.linked_sources(link) {
                            Some(sources) => pending.extend(sources),
                            None => return false,
                        }
                    }
                }
                Source::Unknown
                | Source::Executor(_)
                | Source::ExecutorCell
                | Source::ExecutorSettle(..)
                | Source::ExecutorEffect
                | Source::ExecutorInvalid(_) => return false,
            }
        }
        rooted || !require_producer
    }

    fn linked_sources(&self, link: Source) -> Option<&[Source]> {
        match link {
            Source::Binding(binding) => self.sources.get(&binding).map(Vec::as_slice),
            Source::Returned(function) => self.results.get(&function).map(Vec::as_slice),
            _ => None,
        }
    }

    fn value_linked_sources(&self, link: Source) -> Option<&[Source]> {
        match link {
            Source::Binding(binding) => self.value_sources.get(&binding).map(Vec::as_slice),
            Source::Returned(function) => self.results.get(&function).map(Vec::as_slice),
            Source::Executor(binding) => self.executors.get(&binding).map(Vec::as_slice),
            _ => None,
        }
    }

    fn resolve_started(
        &self,
        function: FunctionId,
        seen: &mut HashSet<Source>,
    ) -> Option<Vec<ExprId>> {
        let key = Source::Started(function);
        if !seen.insert(key) {
            return None;
        }
        let result = (|| {
            let sources = self.started.get(&function)?;
            let mut operands = Vec::new();
            let mut pending = sources.clone();
            while let Some(next) = pending.pop() {
                match next {
                    Source::Resolved(Some(id)) => {
                        if !operands.contains(&id) {
                            operands.push(id);
                        }
                    }
                    Source::Resolved(None)
                    | Source::Rejected(_)
                    | Source::AdoptedUndefined
                    | Source::Unknown
                    | Source::ExecutorCell
                    | Source::ExecutorSettle(..)
                    | Source::ExecutorEffect
                    | Source::ExecutorInvalid(_) => return None,
                    link @ (Source::Binding(_) | Source::Returned(_) | Source::Executor(_)) => {
                        if seen.insert(link) {
                            pending.extend(self.value_linked_sources(link)?.iter().copied());
                        }
                    }
                    Source::Started(inner) => {
                        let expanded = self.resolve_started(inner, seen)?;
                        for id in expanded {
                            if !operands.contains(&id) {
                                operands.push(id);
                            }
                        }
                    }
                }
            }
            (!operands.is_empty()).then_some(operands)
        })();
        seen.remove(&key);
        result
    }

    /// Every controlled producer this expression can carry, through unchanged
    /// bindings, closed ordinary returns, inline executor settlement and
    /// conditional choices. A started function is followed through its normal
    /// returns when every return resolves to a settled operand; otherwise it
    /// stays a started producer for the caller's own function facts.
    pub(crate) fn fulfillment(&self, expr: &Expr) -> Option<Fulfillment> {
        let mut operands = Vec::new();
        let mut started: Option<FunctionId> = None;
        let mut seen = HashSet::default();
        let mut pending = Vec::new();
        append_sources(expr, &mut pending);
        while let Some(next) = pending.pop() {
            match next {
                Source::Resolved(Some(id)) => {
                    if !operands.contains(&id) {
                        operands.push(id);
                    }
                }
                Source::Resolved(None)
                | Source::Rejected(_)
                | Source::AdoptedUndefined
                | Source::Unknown
                | Source::ExecutorCell
                | Source::ExecutorSettle(..)
                | Source::ExecutorEffect
                | Source::ExecutorInvalid(_) => return None,
                Source::Started(function) => {
                    if let Some(expanded) = self.resolve_started(function, &mut seen) {
                        for id in expanded {
                            if !operands.contains(&id) {
                                operands.push(id);
                            }
                        }
                    } else {
                        if !operands.is_empty() || started.is_some_and(|other| other != function) {
                            return None;
                        }
                        started = Some(function);
                    }
                }
                link @ (Source::Binding(_) | Source::Returned(_) | Source::Executor(_)) => {
                    if seen.insert(link) {
                        pending.extend(self.value_linked_sources(link)?.iter().copied());
                    }
                }
            }
        }
        match (operands.is_empty(), started) {
            (false, None) => Some(Fulfillment::Settled(operands)),
            (true, Some(function)) => Some(Fulfillment::Started(function)),
            _ => None,
        }
    }
}

/// Carry the actual lifted producer's compiler-issued ordinary opaque result
/// through a held cell read. The source descriptor is still the checked read
/// of the same representation; neither its annotation nor an alias can issue
/// the nonthenable receipt. Every closed origin must store that exact carrier.
pub fn refine_held_fulfillment_reads(program: &mut Program) {
    refine_opaque_fulfillment_reads(program, false);
}

/// Before adoption is expanded into a job and cell wrapper, the checked source
/// receipt is still attached to the actual cell-producing operation.
pub fn refine_adopted_fulfillment_reads(program: &mut Program) {
    refine_opaque_fulfillment_reads(program, true);
}

fn refine_opaque_fulfillment_reads(program: &mut Program, adopted: bool) {
    use typeudon_hir::visit_mut::{self, VisitMut};
    let producers: HashSet<_> = program
        .functions
        .values()
        .filter(|function| {
            function.is_async
                && function.return_kind == ReturnKind::Value(ValueType::OPAQUE_NON_THENABLE)
        })
        .map(|function| function.id)
        .collect();
    if producers.is_empty() && !adopted {
        return;
    }
    let cells = Cells::of(program);
    struct Refine<'a> {
        cells: &'a Cells,
        producers: &'a HashSet<FunctionId>,
        adopted: bool,
        checked: HashMap<BindingId, bool>,
    }
    impl Refine<'_> {
        fn proved(&mut self, cell: &Expr) -> bool {
            let cells = self.cells;
            let producers = self.producers;
            let adopted = self.adopted;
            let proves = || {
                if adopted {
                    cells.all_sources(cell, true, &mut |source| match source {
                        Source::Started(id) => producers.contains(&id),
                        Source::AdoptedUndefined => true,
                        _ => false,
                    })
                } else {
                    cells.all_started_sources_proved(cell, &mut |id| producers.contains(&id))
                }
            };
            match cell.direct_local() {
                Some(binding) => *self.checked.entry(binding).or_insert_with(proves),
                None => proves(),
            }
        }
    }
    impl VisitMut for Refine<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            if let ExprKind::Call {
                target: CallTarget::Host(HostCall::PromiseCellValue(ty, _)),
                receiver: Some(cell),
                ..
            } = &mut expr.kind
                && *ty == ValueType::UNKNOWN
                && self.proved(cell)
            {
                *ty = ValueType::OPAQUE_NON_THENABLE;
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    visit_mut::program(
        &mut Refine {
            cells: &cells,
            producers: &producers,
            adopted,
            checked: HashMap::default(),
        },
        program,
    );
}

struct Collect<'a> {
    program: &'a Program,
    open: HashSet<FunctionId>,
    sources: HashMap<BindingId, Vec<Source>>,
    param_values: HashMap<BindingId, Vec<Source>>,
    assigned: HashSet<BindingId>,
}

impl Visit for Collect<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
            && !self.open.contains(function)
            && let Some(callee) = self.program.functions.get(function)
        {
            for (position, parameter) in callee.parameters.iter().enumerate() {
                let sources = self.sources.entry(parameter.binding).or_default();
                let argument = arguments.get(position);
                match (&parameter.initialization, argument) {
                    (ParameterInit::Required, Some(argument)) => {
                        append_sources(argument, sources);
                        if matches!(parameter.ty.payload, Some(PayloadKind::Array(_))) {
                            self.param_values
                                .entry(parameter.binding)
                                .or_default()
                                .push(Source::Resolved(Some(argument.id)));
                        }
                    }
                    _ => sources.push(Source::Unknown),
                }
            }
        }
        visit::walk_expr(self, expr);
    }

    fn place(&mut self, place: &Place) {
        if let Place::Local(binding) = place {
            self.assigned.insert(*binding);
        }
        visit::walk_place(self, place);
    }
}

/// Creations and reads that communicate only through a fresh job-local cell. A
/// cell may retain a waiter, so proving only the origin of the read would miss
/// other observers of the same cell. All its uses must be reads within this
/// activation. The caller separately checks a started producer's body.
pub fn local_read_cells(index: &flow::Index<'_>, checked: &HashSet<FunctionId>) -> HashSet<ExprId> {
    #[derive(Default)]
    struct Reads(HashMap<ExprId, ExprId>);
    impl Visit for Reads {
        fn expr(&mut self, expr: &Expr) {
            if let Some(receiver) = cell_read(expr) {
                self.0.insert(receiver.id, expr.id);
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut local = HashSet::default();
    if !index.repeated().is_empty() {
        return local;
    }
    let mut reads = Reads::default();
    let program = index.program();
    visit::program(&mut reads, program);
    for declaration in Definitions::of(program).iter() {
        let start = &declaration.initializer;
        let binding = declaration.binding.id;
        let fresh = match source(start) {
            Source::Started(producer) => checked.contains(&producer),
            // The direct checked physical carrier is authoritative, not the source's
            // apparent Promise type. Adoption, unknown and aggregate payloads do not
            // establish an isolated scalar cell.
            Source::Resolved(_) => {
                typeudon_hir_passes::lift_promise_handlers::started_settlement(start, |_| None)
                    .is_some_and(|ty| matches!(ty.payload, Some(PayloadKind::Scalar(_))))
            }
            Source::Rejected(_)
            | Source::AdoptedUndefined
            | Source::Binding(_)
            | Source::Returned(_)
            | Source::Executor(_)
            | Source::ExecutorCell
            | Source::ExecutorSettle(..)
            | Source::ExecutorEffect
            | Source::ExecutorInvalid(_)
            | Source::Unknown => false,
        };
        if fresh
            && let Some(unit) = index.expr_unit(start.id)
            && let flow::UnitKind::Function(owner) = index.unit(unit).kind
            && checked.contains(&owner)
            && index
                .sole_local_initialization(binding, start.id, owner)
                .is_some()
        {
            let uses = &index.mentions(binding).reads;
            if uses.iter().all(|read| reads.0.contains_key(&read.expr)) {
                local.insert(start.id);
                local.extend(uses.iter().map(|read| reads.0[&read.expr]));
            }
        }
    }
    local
}
