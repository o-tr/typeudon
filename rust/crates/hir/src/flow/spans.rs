use crate::*;
use std::collections::HashMap as Map;

/// Where a statement or an expression lies in the walk that built the index.
///
/// The walk numbers every node in the order it enters it, so a node covers the numbers from its
/// own to the number after its last descendant, and a mention, a suspension or a loop is a number
/// inside the cover of every node around it. A question about a stretch of the program ("does
/// this statement name the local?") is then a search in a sorted list of numbers, and a block that
/// a pass has rewritten is answered like any other once the index is built over the new program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span(u32, u32);

impl Span {
    /// The span of a node the index does not hold. Every question about it is answered with the
    /// side that a caller must not rely on being absent: it mentions, suspends and loops.
    pub const UNKNOWN: Span = Span(0, u32::MAX);

    pub fn is_unknown(self) -> bool {
        self == Self::UNKNOWN
    }

    /// The number of the node itself, which comes before every node inside it.
    pub fn start(self) -> u32 {
        self.0
    }

    /// The number after the last node inside, which every node that follows this one has passed.
    pub fn end(self) -> u32 {
        self.1
    }

    /// Whether `other` lies inside this span. An unknown span on either side answers yes: it is
    /// the side a caller must not rely on being absent.
    pub fn encloses(self, other: Span) -> bool {
        self.is_unknown() || other.is_unknown() || (self.0 <= other.0 && other.1 <= self.1)
    }
}

/// What a node is, for "does this stretch contain a ...". A kind is added by the change that first
/// reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Return,
    Throw,
    Try,
    Await,
    PromiseThen,
    /// A call of `Array.copy` or `Array.copyRange`, which raises on a bad range.
    ArrayCopy,
    This,
    /// A call of any target.
    Call,
    /// A read of a behaviour field.
    BehaviorGet,
    /// An assignment or update of a behaviour field.
    BehaviorStore,
    /// A `new` of anything but an array.
    ObjectNew,
    /// A call of a project function.
    ProjectCall,
    /// A read of an object field.
    ObjectGet,
    /// An assignment or update of an object field.
    ObjectStore,
    /// An expression that is not a literal, a variable, `this`, an operator, a field read or an
    /// index: one that can run other code, suspend or assign.
    Active,
}

impl Kind {
    const COUNT: usize = 15;

    pub(super) fn of_stmt(kind: &StmtKind) -> Option<Self> {
        match kind {
            StmtKind::Return(_) => Some(Self::Return),
            StmtKind::Throw(_) => Some(Self::Throw),
            StmtKind::Try { .. } => Some(Self::Try),
            _ => None,
        }
    }

    /// Reports the kinds of an expression: a node may have several, as a copy is also a call.
    pub(super) fn of_expr(kind: &ExprKind, mut put: impl FnMut(Self)) {
        match kind {
            ExprKind::Await(_) => put(Self::Await),
            ExprKind::PromiseThen { .. } => put(Self::PromiseThen),
            ExprKind::This => put(Self::This),
            ExprKind::Call { target, .. } => {
                put(Self::Call);
                match target {
                    CallTarget::Project { .. } => put(Self::ProjectCall),
                    CallTarget::Host(HostCall::SystemArray(
                        SystemArrayCall::Copy | SystemArrayCall::CopyRange,
                    )) => put(Self::ArrayCopy),
                    _ => {}
                }
            }
            ExprKind::Get { target, .. } => match target {
                FieldTarget::Behavior(_) => put(Self::BehaviorGet),
                FieldTarget::Object { .. } => put(Self::ObjectGet),
                _ => {}
            },
            ExprKind::Assign { target, .. } | ExprKind::Update { target, .. } => match target {
                Place::Field {
                    target: FieldTarget::Behavior(_),
                    ..
                } => put(Self::BehaviorStore),
                Place::Field {
                    target: FieldTarget::Object { .. },
                    ..
                } => put(Self::ObjectStore),
                _ => {}
            },
            ExprKind::New { target, .. }
                if !matches!(
                    target,
                    NewTarget::Array(_)
                        | NewTarget::TypedArray(_)
                        | NewTarget::NativeArray(_)
                        | NewTarget::JoinTexts
                ) =>
            {
                put(Self::ObjectNew)
            }
            _ => {}
        }
        if !matches!(
            kind,
            ExprKind::Literal(_)
                | ExprKind::Local(_)
                | ExprKind::Module(_)
                | ExprKind::This
                | ExprKind::Unary { .. }
                | ExprKind::Binary { .. }
                | ExprKind::Logical { .. }
                | ExprKind::Conditional { .. }
                | ExprKind::Get { .. }
                | ExprKind::Index(_)
        ) {
            put(Self::Active);
        }
    }
}

#[derive(Debug, Default)]
pub(super) struct Spans {
    clock: u32,
    stmts: Map<StmtId, Span>,
    exprs: Map<ExprId, Span>,
    /// The numbers of the reads of a local and of the stores that assign or update it, ascending.
    mentions: Map<BindingId, Vec<u32>>,
    /// The numbers of the loop statements, ascending.
    loops: Vec<u32>,
    /// The numbers of the nodes of each `Kind`, ascending.
    kinds: [Vec<u32>; Kind::COUNT],
    /// The numbers of the `throw` statements whose operand is the local, ascending.
    thrown: Map<BindingId, Vec<u32>>,
    /// The numbers of the calls of project functions with the callee, ascending.
    calls: Vec<(u32, FunctionId)>,
}

impl Spans {
    pub(super) fn tick(&mut self) -> u32 {
        self.clock += 1;
        self.clock
    }

    pub(super) fn stmt(&mut self, id: StmtId, start: u32, is_loop: bool) {
        // Why unknown on a repeat: a second node with the identity would hide the mentions of the
        // first, and an unknown span answers as if it mentioned everything.
        let span = Span(start, self.clock + 1);
        if self.stmts.insert(id, span).is_some() {
            self.stmts.insert(id, Span::UNKNOWN);
        }
        if is_loop {
            self.loops.push(start);
        }
    }

    pub(super) fn expr(&mut self, id: ExprId, start: u32) {
        let span = Span(start, self.clock + 1);
        if self.exprs.insert(id, span).is_some() {
            self.exprs.insert(id, Span::UNKNOWN);
        }
    }

    pub(super) fn mention(&mut self, binding: BindingId) {
        let number = self.tick();
        self.mentions.entry(binding).or_default().push(number);
    }

    pub(super) fn kind(&mut self, kind: Kind, number: u32) {
        self.kinds[kind as usize].push(number);
    }

    pub(super) fn project_call(&mut self, number: u32, callee: FunctionId) {
        self.calls.push((number, callee));
    }

    pub(super) fn thrown(&mut self, binding: BindingId, number: u32) {
        self.thrown.entry(binding).or_default().push(number);
    }

    /// Orders what the walk met out of order: a loop is pushed after the loops inside it.
    pub(super) fn finish(&mut self) {
        self.loops.sort_unstable();
    }
}

fn within(numbers: &[u32], span: Span) -> bool {
    let first = numbers.partition_point(|number| *number < span.0);
    numbers.get(first).is_some_and(|number| *number < span.1)
}

/// Exact statement facts projected from one immutable program's existing flow index.
/// Only known statement identities, loop-header initialisers and their local mentions are retained.
pub struct StatementFacts<'p> {
    program: &'p Program,
    known: Vec<(StmtId, Span, bool)>,
    suspensions: bool,
    /// None at an ambiguous declaration: the exact statement must be consulted.
    loop_headers: Map<BindingId, Option<LoopHeaderFacts>>,
}

struct LoopHeaderFacts {
    span: Span,
    mentions: Box<[u32]>,
}

impl StatementFacts<'_> {
    /// The caller supplies an actual statement of the supplied immutable program, not a
    /// detached copy with a reused identity.
    fn known_statement(&self, program: &Program, statement: &Stmt) -> Option<(Span, bool)> {
        if !std::ptr::eq(self.program, program) {
            return None;
        }
        let at = self
            .known
            .binary_search_by_key(&statement.id, |(id, _, _)| *id)
            .ok()?;
        let (_, span, suspends) = self.known[at];
        Some((span, suspends))
    }

    /// A foreign program, unknown identity or omitted suspension projection must
    /// consult the actual statement, not a negative fact.
    pub fn suspends(&self, program: &Program, statement: &Stmt) -> bool {
        if self.suspensions
            && let Some((_, suspends)) = self.known_statement(program, statement)
        {
            return suspends;
        }
        statement_suspends(statement)
    }

    /// Whether this actual statement reads or writes a known For-header local.
    /// Unknown or ambiguous facts cannot exclude any occurrence.
    pub fn loop_header_mentioned_in(
        &self,
        program: &Program,
        statement: &Stmt,
        binding: BindingId,
    ) -> Option<bool> {
        let (span, _) = self.known_statement(program, statement)?;
        let header = self.loop_headers.get(&binding)?.as_ref()?;
        Some(within(&header.mentions, span))
    }

    /// Whether a For-header declaration of the binding is within this actual statement.
    /// Missing/repeated statements, ambiguous header declarations and foreign programs
    /// return None for the exact visitor fallback. An absent binding has no header role.
    pub fn nested_loop_header(
        &self,
        program: &Program,
        statement: &Stmt,
        binding: BindingId,
    ) -> Option<bool> {
        let (body, _) = self.known_statement(program, statement)?;
        match self.loop_headers.get(&binding) {
            Some(Some(header)) => Some(body.encloses(header.span)),
            Some(None) => None,
            None => Some(false),
        }
    }
}

/// Whether this actual statement contains a wait or registration, even when its indexed
/// identity is unavailable. This is the same action authority as the shared suspension query.
pub fn statement_suspends(statement: &Stmt) -> bool {
    use crate::visit::{self, Visit};
    struct Suspends(bool);
    impl Visit for Suspends {
        fn expr(&mut self, expr: &Expr) {
            self.0 |= crate::actions::suspends(expr);
            visit::walk_expr(self, expr);
        }
    }
    let mut found = Suspends(false);
    found.stmt(statement);
    found.0
}

impl<'p> super::index::Index<'p> {
    pub fn stmt_span(&self, stmt: StmtId) -> Span {
        self.spans
            .stmts
            .get(&stmt)
            .copied()
            .unwrap_or(Span::UNKNOWN)
    }

    pub fn expr_span(&self, expr: ExprId) -> Span {
        self.spans
            .exprs
            .get(&expr)
            .copied()
            .unwrap_or(Span::UNKNOWN)
    }

    /// Whether the local is read, or assigned or updated, inside the span.
    pub fn mentioned_in(&self, binding: BindingId, span: Span) -> bool {
        span.is_unknown()
            || self
                .spans
                .mentions
                .get(&binding)
                .is_some_and(|numbers| within(numbers, span))
    }

    /// The span from the first to the last statement of a list of the program, as it is written;
    /// the span of an empty list holds nothing. A list that a pass rewrote is the index's business
    /// only if the index was built after the pass.
    pub fn stmts_span(&self, statements: &[Stmt]) -> Span {
        match (statements.first(), statements.last()) {
            (Some(first), Some(last)) => {
                let (first, last) = (self.stmt_span(first.id), self.stmt_span(last.id));
                if first.is_unknown() || last.is_unknown() {
                    Span::UNKNOWN
                } else {
                    Span(first.0, last.1)
                }
            }
            _ => Span(0, 0),
        }
    }

    /// The span of a promise handler's body, as the handler is written.
    pub fn handler_span(&self, body: &PromiseHandlerBody) -> Span {
        match body {
            PromiseHandlerBody::Expression(value) => self.expr_span(value.id),
            PromiseHandlerBody::Block(block) => self.stmts_span(&block.statements),
        }
    }

    /// Whether the span holds a `throw` of the local itself.
    pub fn throws_in(&self, binding: BindingId, span: Span) -> bool {
        span.is_unknown()
            || self
                .spans
                .thrown
                .get(&binding)
                .is_some_and(|numbers| within(numbers, span))
    }

    /// The functions that project calls inside the span name, handlers included.
    pub fn callees_in(&self, span: Span) -> impl Iterator<Item = FunctionId> + '_ {
        let calls: &[(u32, FunctionId)] = if span.is_unknown() {
            &self.spans.calls
        } else {
            let first = self
                .spans
                .calls
                .partition_point(|(number, _)| *number < span.0);
            let end = self
                .spans
                .calls
                .partition_point(|(number, _)| *number < span.1);
            &self.spans.calls[first..end]
        };
        calls.iter().map(|(_, callee)| *callee)
    }

    /// Explicit project calls rooted in the actual module initializers of this
    /// index's program. A repeated or missing identity cannot prove a narrow
    /// span: walk only that initializer in that case, not all indexed calls.
    pub fn collect_explicit_module_calls(&self, output: &mut impl Extend<FunctionId>) {
        for declaration in &self.program().modules {
            let value = &declaration.initializer;
            let span = self.expr_span(value.id);
            if span.is_unknown() {
                visit::Visit::expr(&mut visit::ExplicitProjectCalls(output), value);
            } else {
                output.extend(self.callees_in(span));
            }
        }
    }

    /// Project known statements once, for either suspension or nested loop-header queries.
    /// The index already records For initialisers as Initialiser writes on the loop statement.
    /// Ordinary declarations are never loop owners; ForOf writes have a different role.
    pub fn statement_facts(&self, suspensions: bool) -> Option<StatementFacts<'p>> {
        use super::index::{Repeated, Site, WriteKind};
        let mut loop_headers = Map::new();
        if !self.events.loops.is_empty() {
            for (&binding, mentions) in &self.locals {
                for write in &mentions.writes {
                    let Site::Stmt(owner) = write.site else {
                        continue;
                    };
                    if write.kind != WriteKind::Initialiser
                        || !self.events.loops.contains_key(&owner)
                    {
                        continue;
                    }
                    let span = self.stmt_span(owner);
                    loop_headers
                        .entry(binding)
                        .and_modify(|old| *old = None)
                        .or_insert_with(|| {
                            (!span.is_unknown()).then(|| LoopHeaderFacts {
                                span,
                                mentions: Box::default(),
                            })
                        });
                }
            }
            // Repeated binding identities cannot authenticate one declaration.
            for repeated in &self.repeated {
                if let Repeated::Binding(binding) = repeated {
                    loop_headers.insert(*binding, None);
                }
            }
        }
        for (&binding, header) in &mut loop_headers {
            if let Some(header) = header
                && let Some(numbers) = self.spans.mentions.get(&binding)
            {
                header.mentions = numbers.as_slice().into();
            }
        }
        if !suspensions && loop_headers.is_empty() {
            return None;
        }
        let mut known: Vec<_> = self
            .spans
            .stmts
            .iter()
            .filter(|&(&_, &span)| !span.is_unknown())
            .map(|(&id, &span)| (id, span, suspensions && self.suspends_in(span)))
            .collect();
        known.sort_unstable_by_key(|(id, _, _)| *id);
        Some(StatementFacts {
            program: self.program(),
            known,
            suspensions,
            loop_headers,
        })
    }

    /// Whether a node of the kind lies inside the span.
    pub fn contains(&self, kind: Kind, span: Span) -> bool {
        span.is_unknown() || within(&self.spans.kinds[kind as usize], span)
    }

    /// Whether an `await` or a `then` lies inside the span.
    pub fn suspends_in(&self, span: Span) -> bool {
        self.contains(Kind::Await, span) || self.contains(Kind::PromiseThen, span)
    }

    /// Whether a call of the function may wait before it returns: it is sliced, so it yields at
    /// a budget guard.
    pub fn callee_waits(&self, callee: FunctionId) -> bool {
        self.program().sliced_callees.contains(&callee)
    }

    /// Whether the job may wait somewhere inside the span: at an `await`, or in a call.
    /// Why not a `then`: it registers a handler and the job goes on.
    pub fn waits_in(&self, span: Span) -> bool {
        self.contains(Kind::Await, span)
            || self
                .callees_in(span)
                .any(|callee| self.callee_waits(callee))
    }

    /// Whether a loop statement lies inside the span, the statement itself included.
    pub fn loops_in(&self, span: Span) -> bool {
        span.is_unknown() || within(&self.spans.loops, span)
    }
}
