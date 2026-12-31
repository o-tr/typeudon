use super::calls::Components;
use super::events::Events;
use crate::*;
use std::sync::{Arc, OnceLock};

/// A body that runs as one piece: a function, a promise handler, or a group of initialisers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UnitId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitKind {
    /// Field initialisers, parameter defaults and the body, in the order `visit::function` gives.
    Function(FunctionId),
    /// The body of the handler of `then`; it runs later as a reaction, not where it is written.
    Handler { then: ExprId, rejected: bool },
    /// The initialisers of `Program::modules`.
    ModuleInitialisers,
    /// The runtime initialisers of `Program::fields` and of the persistent objects.
    FieldInitialisers,
    /// The initialisers of the ready objects held in the fields of ready shapes.
    ReadyInitialisers,
}

#[derive(Clone, Copy, Debug)]
pub struct Unit {
    pub kind: UnitKind,
    /// The function the unit belongs to; a handler belongs to the function it is written in.
    pub function: Option<FunctionId>,
}

/// Where a write happens. A declaration and a `for-of` binding have no expression of their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Site {
    Expr(ExprId),
    Stmt(StmtId),
    /// A binding that a parameter, a declaration or a `for-of` declares a second time.
    Binding(BindingId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteKind {
    /// The initialiser of a `let` or `const`, including the one in a `for` header.
    Initialiser,
    /// The binding of a `for-of`, written on every element.
    ForOf,
    /// `=` and the compound operators, whose logical forms write conditionally. A compound
    /// operator reads its target first.
    Assign(AssignmentOperator),
    Update(UpdateOperator),
}

/// How the value named at a mention is used by the node around it. The roles that let the value
/// be reached by another name (`aliases`) say which node does it; whether that matters is for the
/// ownership analysis.
#[derive(Clone, Copy, Debug)]
pub enum Role<'p> {
    /// Any other use: an operand, a condition, a field read, the receiver of a field store.
    Value,
    /// `x[index]` read.
    Indexed {
        index: &'p Expr,
    },
    /// `x[index]` as the target of an assignment or update.
    IndexedStore {
        index: &'p Expr,
        kind: WriteKind,
    },
    /// `x.length` of an array.
    Length,
    /// The receiver of call or `new` `call`.
    Receiver {
        call: ExprId,
    },
    /// Argument `position` of call or `new` `call`.
    Argument {
        call: ExprId,
        position: usize,
    },
    /// The value of an assignment or of a declaration initialiser.
    Stored,
    /// An item of an array literal or the value of a field of a record literal.
    Element,
    Returned,
    /// The iterable of a `for-of`.
    Iterated,
    /// Named by the capture list of the promise handler of the `then` that is the mention's node.
    Captured,
}

impl Role<'_> {
    /// Whether the value can be reached by another name after this use.
    pub fn aliases(self) -> bool {
        matches!(
            self,
            Self::Argument { .. }
                | Self::Receiver { .. }
                | Self::Stored
                | Self::Element
                | Self::Returned
                | Self::Captured
        )
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Read<'p> {
    /// The `Local` expression, or for a capture the `PromiseThen`.
    pub expr: ExprId,
    pub unit: UnitId,
    pub role: Role<'p>,
}

#[derive(Clone, Copy, Debug)]
pub struct Write {
    pub site: Site,
    pub unit: UnitId,
    pub kind: WriteKind,
}

#[derive(Debug, Default)]
pub struct Mentions<'p> {
    pub reads: Vec<Read<'p>>,
    pub writes: Vec<Write>,
}

/// The complete same-unit observations of a local with an inert absent entry.
/// The explicit and implicit reads require independent evaluated presence facts.
#[derive(Debug)]
pub struct LocalObservations {
    pub reads: Vec<ExprId>,
    pub compound_targets: Vec<ExprId>,
}

/// A place that holds a value for the whole program or for every instance: a module variable, a
/// field of the behaviour, or a field of an object shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldKey {
    Module(BindingId),
    Behavior(FieldId),
    Object(ShapeId, FieldId),
}

/// What a field access names as the object it reads or writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receiver {
    /// The access has no receiver: the enclosing instance, or a module variable.
    Implicit,
    This,
    Other,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldRead<'p> {
    pub expression: &'p Expr,
    pub expr: ExprId,
    pub unit: UnitId,
    pub receiver: Receiver,
    /// How the node around the read uses its value.
    pub role: Role<'p>,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldWrite<'p> {
    /// The assignment or update.
    pub expr: ExprId,
    pub unit: UnitId,
    pub kind: WriteKind,
    pub receiver: Receiver,
    /// The exact receiver evaluated by this write in the indexed Program.
    pub receiver_expr: Option<&'p Expr>,
    /// The value that a plain `=` stores.
    pub value: Option<&'p Expr>,
}

#[derive(Debug, Default)]
pub struct FieldSites<'p> {
    pub reads: Vec<FieldRead<'p>>,
    pub writes: Vec<FieldWrite<'p>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallKind {
    Call,
    /// `new` of a constructor, or of a shape whose constructor `Objects::constructors` names.
    New,
}

#[derive(Clone, Copy, Debug)]
pub struct CallSite {
    pub expr: ExprId,
    pub unit: UnitId,
    pub callee: FunctionId,
    pub kind: CallKind,
}

/// An identity that two nodes of the program carry. HIR passes make fresh identities; a repeat
/// means one of them copied a node without renaming it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repeated {
    Expr(ExprId),
    Stmt(StmtId),
    /// A binding that a parameter, a declaration or a `for-of` declares a second time.
    Binding(BindingId),
}

/// The promise reactions written in function bodies.
#[derive(Debug, Default)]
pub struct HandlerJobs {
    /// The functions that a reaction calls, the constructors it runs with `new` among them.
    pub calls: HashSet<FunctionId>,
}

/// The operation after its operands. Positions from different regions are incomparable.
pub(super) struct Occurrence {
    pub unit: UnitId,
    pub region: u32,
    pub position: u32,
}

/// What is where in a program, from one walk. The index is syntax: it holds no lattice and no
/// meaning of operations, and it is rebuilt after a pass changes the program.
pub struct Index<'p> {
    pub(super) program: &'p Program,
    pub(super) answers: super::Answers<'p>,
    pub(super) project_call_graph: OnceLock<Arc<call_graph::Analysis>>,
    pub(super) units: Vec<Unit>,
    pub(super) function_units: HashMap<FunctionId, UnitId>,
    pub(super) occurrences: HashMap<ExprId, Occurrence>,
    pub(super) actions: Vec<&'p Expr>,
    pub(super) stmt_units: HashMap<StmtId, UnitId>,
    pub(super) repeated: Vec<Repeated>,
    pub(super) declared: HashSet<BindingId>,
    pub(super) locals: HashMap<BindingId, Mentions<'p>>,
    pub(super) absent_initializers: HashMap<BindingId, ExprId>,
    pub(super) text_initializers: HashMap<BindingId, &'p Declaration>,
    /// Actual RHS nodes of ordinary local declaration and replacement stores.
    pub(super) local_store_values: HashMap<ExprId, &'p Expr>,
    pub(super) index_text_operands: Vec<&'p Expr>,
    pub(super) calls: HashMap<FunctionId, Vec<CallSite>>,
    pub(super) behaviour_sites: HashMap<ExprId, &'p Expr>,
    pub(super) direct_calls: HashMap<ExprId, &'p Expr>,
    pub(super) module_calls: Vec<CallSite>,
    pub(super) initialiser_calls: Vec<CallSite>,
    pub(super) ready_calls: Vec<CallSite>,
    pub(super) callees: HashMap<FunctionId, Vec<FunctionId>>,
    pub(super) components: Components,
    pub(super) events: Events,
    pub(super) fields: Vec<(FieldKey, FieldSites<'p>)>,
    pub(super) field_positions: HashMap<FieldKey, usize>,
    pub(super) records: HashMap<ExprId, (ShapeId, &'p [RecordItem])>,
    pub(super) record_deletes: HashMap<ExprId, super::deletes::OwnedRecordDelete<'p>>,
    pub(super) spans: super::spans::Spans,
    pub(super) handler_jobs: HandlerJobs,
    pub(super) promise_starts: Vec<&'p Expr>,
    pub(super) promise_reactions: Vec<&'p Expr>,
    pub(super) pending_executor: bool,
    pub(super) reads_reason_box: bool,
    pub(super) held_combinator: bool,
    pub(super) rejected_cells: bool,
}

static NO_CALLS: Vec<CallSite> = Vec::new();

/// Demand the exact local source selected at an actual read. Each binding's
/// structured body proof is computed once for this Index/consumer, not once
/// per call or candidate store. The pooled origins remain the fallback.
pub struct LocalValues<'i, 'p> {
    index: &'i Index<'p>,
    values: std::cell::RefCell<HashMap<BindingId, Option<HashMap<ExprId, ExprId>>>>,
}

impl<'i, 'p> LocalValues<'i, 'p> {
    pub fn new(index: &'i Index<'p>) -> Self {
        Self {
            index,
            values: Default::default(),
        }
    }

    pub fn index(&self) -> &'i Index<'p> {
        self.index
    }

    pub fn at_read(&self, function: FunctionId, read: &Expr) -> Option<&'p Expr> {
        let binding = read.direct_local()?;
        let unit = self.index.function_unit(function)?;
        if self.index.expr_unit(read.id) != Some(unit) {
            return None;
        }
        let mentions = self.index.mentions(binding);
        if !mentions
            .reads
            .iter()
            .any(|r| r.expr == read.id && r.unit == unit)
        {
            return None;
        }
        let mut values = self.values.borrow_mut();
        let sources = values
            .entry(binding)
            .or_insert_with(|| {
                let body = self.index.program.functions.get(&function)?;
                if body.is_async
                    || !self.index.repeated().is_empty()
                    || mentions
                        .reads
                        .iter()
                        .any(|r| r.unit != unit || matches!(r.role, Role::Captured))
                    || mentions.writes.iter().any(|w| {
                        w.unit != unit
                            || !matches!(
                                w.kind,
                                WriteKind::Initialiser
                                    | WriteKind::Assign(AssignmentOperator::Assign)
                            )
                    })
                    || mentions
                        .writes
                        .iter()
                        .filter(|w| matches!(w.kind, WriteKind::Initialiser))
                        .count()
                        != 1
                {
                    return None;
                }
                super::entry_value::local_read_values(
                    super::entry_value::EntryBody::Statements(&body.body.statements),
                    binding,
                )
            })
            .as_ref()?;
        let value = *sources.get(&read.id)?;
        let value = *self.index.local_store_values.get(&value)?;
        (self.index.expr_unit(value.id) == Some(unit)
            && !matches!(value.kind, ExprKind::Literal(Literal::Unset(_))))
        .then_some(value)
    }
}

impl<'p> Index<'p> {
    pub fn build(program: &'p Program) -> Self {
        super::build::build(program)
    }

    /// The immutable HIR generation that this index describes.
    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// What whole-program analyses answered about the program of this index.
    pub fn answers(&self) -> &super::Answers<'p> {
        &self.answers
    }

    /// The ordinary project-call/SCC view, shared by analyses of this index.
    /// Consumers with other call semantics (for example constructor argument analysis)
    /// still use the corresponding indexed call kinds.
    pub fn project_call_graph(&self) -> Arc<call_graph::Analysis> {
        Arc::clone(
            self.project_call_graph
                .get_or_init(|| Arc::new(call_graph::view(self.program, self))),
        )
    }

    pub fn units(&self) -> &[Unit] {
        &self.units
    }

    pub fn unit(&self, id: UnitId) -> &Unit {
        &self.units[id.0 as usize]
    }

    /// The unit of a function, which does not include its promise handlers.
    pub fn function_unit(&self, function: FunctionId) -> Option<UnitId> {
        self.function_units.get(&function).copied()
    }

    /// The record construction at this unique occurrence.
    pub fn record(&self, id: ExprId) -> Option<(ShapeId, &'p [RecordItem])> {
        self.records.get(&id).copied()
    }

    pub fn expr_unit(&self, expr: ExprId) -> Option<UnitId> {
        self.occurrences.get(&expr).map(|site| site.unit)
    }

    fn occurrence(&self, function: FunctionId, id: ExprId) -> Option<&Occurrence> {
        let site = self.occurrences.get(&id)?;
        (site.unit == self.function_unit(function)?
            && site.region != 0
            && !self
                .repeated()
                .iter()
                .any(|repeat| matches!(repeat, Repeated::Expr(other) if *other == id)))
        .then_some(site)
    }

    /// Order distinct actions only when they share one evaluation region. Every
    /// intervening choice rejoins on normal execution. This does not establish
    /// that an action cannot fault, so moving a load still needs a point proof.
    pub fn order_evaluations<T>(
        &self,
        function: FunctionId,
        values: &mut [T],
        id: impl Fn(&T) -> ExprId,
    ) -> Option<()> {
        let region = self.occurrence(function, id(values.first()?))?.region;
        for item in values.iter() {
            if self.occurrence(function, id(item))?.region != region {
                return None;
            }
        }
        values.sort_unstable_by_key(|value| self.occurrences[&id(value)].position);
        // An operand and its parent are ordered actions but not disjoint evaluations.
        values
            .windows(2)
            .all(|pair| {
                !self
                    .expr_span(id(&pair[1]))
                    .encloses(self.expr_span(id(&pair[0])))
            })
            .then_some(())
    }

    /// All possibly executed actions strictly between two ordered occurrences,
    /// including effects in either arm of any intervening choice.
    pub fn actions_between(
        &self,
        function: FunctionId,
        first: ExprId,
        second: ExprId,
    ) -> Option<&[&'p Expr]> {
        let first = self.occurrence(function, first)?;
        let second = self.occurrence(function, second)?;
        if first.region != second.region || first.position >= second.position {
            return None;
        }
        Some(&self.actions[first.position as usize + 1..second.position as usize])
    }

    pub fn stmt_unit(&self, stmt: StmtId) -> Option<UnitId> {
        self.stmt_units.get(&stmt).copied()
    }

    /// Loop identities and their actual containing unit, including loops with no mention events.
    pub fn loop_units(&self) -> impl Iterator<Item = (StmtId, UnitId)> + '_ {
        self.events
            .loops
            .keys()
            .filter_map(|&stmt| self.stmt_unit(stmt).map(|unit| (stmt, unit)))
    }

    /// Known direct call edges between execution units, excluding positively dead sites.
    fn direct_unit_edges(&self, unreachable: &impl Fn(ExprId) -> bool) -> Vec<Vec<UnitId>> {
        let mut edges = vec![Vec::new(); self.units().len()];
        for call in self.project_calls() {
            if !unreachable(call.expr)
                && let Some(to) = self.function_unit(call.callee)
            {
                edges[call.unit.0 as usize].push(to);
            }
        }
        edges
    }

    /// The live synchronous part, before any later reaction is connected.
    pub fn synchronous_work_edges(
        &self,
        unreachable: impl Fn(ExprId) -> bool,
        implicit: &HashSet<(UnitId, FunctionId)>,
    ) -> Vec<Vec<UnitId>> {
        let mut edges = self.direct_unit_edges(&unreachable);
        for &(from, function) in implicit {
            if let Some(to) = self.function_unit(function) {
                edges[from.0 as usize].push(to);
            }
        }
        edges
    }

    /// The frame graph omits implicit calls and charges reactions to their owner.
    /// Use the synchronous edges of the diagnostic graph before adding reaction edges.
    fn recursive_units(
        &self,
        edges: &[Vec<UnitId>],
        include: impl Fn(UnitId) -> bool,
        has_implicit: bool,
    ) -> HashSet<UnitId> {
        // Removing dead edges can only shrink the indexed cycles. Adding an
        // implicit edge can create a cycle outside those candidates.
        let mut units: Vec<_> = self
            .units()
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| {
                let UnitKind::Function(id) = unit.kind else {
                    return None;
                };
                let unit = UnitId(i as u32);
                ((has_implicit || self.components.recursive.contains(&id)) && include(unit))
                    .then_some((id, unit))
            })
            .collect();
        units.sort_unstable_by_key(|&(id, _)| id);
        let ids: Vec<_> = units.iter().map(|&(id, _)| id).collect();
        let positions: HashMap<_, _> = units.iter().map(|&(_, unit)| unit).zip(0..).collect();
        let graph: Vec<_> = units
            .iter()
            .map(|&(_, unit)| {
                edges[unit.0 as usize]
                    .iter()
                    .filter_map(|to| positions.get(to).copied())
                    .collect()
            })
            .collect();
        super::calls::components(&ids, &graph)
            .recursive
            .into_iter()
            .filter_map(|id| self.function_unit(id))
            .collect()
    }

    /// Whether module evaluation reaches a reaction or starts an async call
    /// before the behaviour has entered its peer queue.
    pub fn module_starts_jobs(&self, unreachable: impl Fn(ExprId) -> bool) -> bool {
        let edges = self.direct_unit_edges(&unreachable);
        let mut pending: Vec<_> = self
            .units()
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| {
                (unit.kind == UnitKind::ModuleInitialisers).then_some(UnitId(i as u32))
            })
            .collect();
        let mut reached = HashSet::default();
        while let Some(id) = pending.pop() {
            if reached.insert(id) {
                if let UnitKind::Function(f) = self.unit(id).kind
                    && self.program().functions[&f].is_async
                {
                    return true;
                }
                pending.extend(edges[id.0 as usize].iter().copied());
            }
        }
        self.promise_reactions()
            .iter()
            .chain(self.promise_starts())
            .any(|expr| {
                !unreachable(expr.id)
                    && self
                        .expr_unit(expr.id)
                        .is_some_and(|unit| reached.contains(&unit))
            })
    }

    /// Source-level Promise reactions, including ones in a handler's separate unit.
    pub fn promise_reactions(&self) -> &[&'p Expr] {
        &self.promise_reactions
    }

    /// Returns units on async routes from entries or module initialization, and
    /// units on synchronous cycles among the selected functions. Both use the
    /// same live calls, including implicit dispatch resolved by the emitter.
    /// A call retains its caller's job. Entering an async function or a registered
    /// reaction starts one. A shared helper can be reached in either context.
    pub fn async_work_units(
        &self,
        include: impl Fn(UnitId) -> bool,
        unreachable: impl Fn(ExprId) -> bool,
        implicit: &HashSet<(UnitId, FunctionId)>,
    ) -> (HashSet<UnitId>, HashSet<UnitId>) {
        if !self.repeated().is_empty() {
            return Default::default();
        }
        let mut edges = self.synchronous_work_edges(&unreachable, implicit);
        let recursive = self.recursive_units(&edges, include, !implicit.is_empty());
        for (position, unit) in self.units().iter().enumerate() {
            if let UnitKind::Handler { then, .. } = unit.kind
                && !unreachable(then)
                && let Some(from) = self.expr_unit(then)
            {
                edges[from.0 as usize].push(UnitId(position as u32));
            }
        }
        let mut pending: Vec<_> = self
            .program()
            .entry_ids()
            .filter_map(|id| self.function_unit(id))
            .map(|unit| (unit, false))
            .collect();
        // An emitted entry runs module initialization before its body. The initialization
        // itself is synchronous; only following a known async-function or handler edge
        // starts a job.
        if !pending.is_empty() {
            pending.extend(
                self.units()
                    .iter()
                    .enumerate()
                    .filter_map(|(position, unit)| {
                        (unit.kind == UnitKind::ModuleInitialisers)
                            .then_some((UnitId(position as u32), false))
                    }),
            );
        }
        let mut seen = vec![[false; 2]; self.units().len()];
        let mut async_units = HashSet::default();
        while let Some((id, inherited)) = pending.pop() {
            let in_job = inherited
                || match self.unit(id).kind {
                    UnitKind::Handler { .. } => true,
                    UnitKind::Function(function) => self.program().functions[&function].is_async,
                    _ => false,
                };
            let at = id.0 as usize;
            if std::mem::replace(&mut seen[at][usize::from(in_job)], true) {
                continue;
            }
            if in_job {
                async_units.insert(id);
            }
            pending.extend(edges[at].iter().map(|&next| (next, in_job)));
        }
        (async_units, recursive)
    }

    /// The identities that more than one node or declaration carries, in the order the walk met the second.
    pub fn repeated(&self) -> &[Repeated] {
        &self.repeated
    }

    /// Every mention of a local or parameter. Binding identities are unique in the program, so a
    /// local has one entry whichever function copy names it.
    pub fn mentions(&self, binding: BindingId) -> &Mentions<'p> {
        static NONE: Mentions<'static> = Mentions {
            reads: Vec::new(),
            writes: Vec::new(),
        };
        self.locals.get(&binding).unwrap_or(&NONE)
    }

    /// The single indexed initialization of a local, with every mention in the
    /// same ordinary function unit. Why no repeated ids: a duplicated node may
    /// name different runtime storage, and a capture is not a local read in that unit.
    pub fn sole_local_initialization(
        &self,
        binding: BindingId,
        initializer: ExprId,
        function: FunctionId,
    ) -> Option<UnitId> {
        let unit = self.expr_unit(initializer)?;
        let owner = self.mentions(binding);
        let [write] = owner.writes.as_slice() else {
            return None;
        };
        let Site::Stmt(statement) = write.site else {
            return None;
        };
        (self.unit(unit).kind == UnitKind::Function(function)
            && write.kind == WriteKind::Initialiser
            && write.unit == unit
            && self.stmt_unit(statement) == Some(unit)
            && owner
                .reads
                .iter()
                .all(|read| read.unit == unit && !matches!(read.role, Role::Captured))
            && !self.repeated().iter().any(|repeat| match *repeat {
                Repeated::Binding(id) => id == binding,
                Repeated::Stmt(id) => id == statement,
                Repeated::Expr(id) => id == initializer,
            }))
        .then_some(unit)
    }

    /// The index operands that can read a known String initializer or a direct Number text.
    pub fn index_text_operands(&self) -> &[&'p Expr] {
        &self.index_text_operands
    }

    /// A checked String local's written initializer. The sole-initialization
    /// query separately authenticates its storage, unit and absence of later writes.
    pub fn text_initializer(&self, binding: BindingId) -> Option<&'p Declaration> {
        self.text_initializers.get(&binding).copied()
    }

    /// Whether an assignment or update writes the local. An initialiser and a `for-of` binding
    /// are its declaration, not a write after it.
    pub fn written_after_declaration(&self, binding: BindingId) -> bool {
        self.mentions(binding)
            .writes
            .iter()
            .any(|write| matches!(write.kind, WriteKind::Assign(_) | WriteKind::Update(_)))
    }

    /// Complete explicit and implicit read census for an inert undefined local entry.
    /// Repeated or cross-unit identities cannot establish its absence is unobservable.
    pub fn absent_local_observations(&self) -> HashMap<BindingId, LocalObservations> {
        if !self.repeated().is_empty() {
            return HashMap::default();
        }
        self.absent_initializers
            .iter()
            .filter_map(|(&binding, &start)| {
                let unit = self.expr_unit(start)?;
                let UnitKind::Function(function) = self.unit(unit).kind else {
                    return None;
                };
                if self.program.functions.get(&function)?.is_async {
                    return None;
                }
                let mentions = self.mentions(binding);
                if mentions.reads.is_empty()
                    || mentions
                        .reads
                        .iter()
                        .any(|r| r.unit != unit || matches!(r.role, Role::Captured))
                {
                    return None;
                }
                let mut entries = 0;
                let mut targets = Vec::new();
                for write in &mentions.writes {
                    if write.unit != unit {
                        return None;
                    }
                    match (write.kind, write.site) {
                        (WriteKind::Initialiser, Site::Stmt(_)) => entries += 1,
                        (WriteKind::Assign(AssignmentOperator::Assign), Site::Expr(_)) => {}
                        (WriteKind::Assign(_) | WriteKind::Update(_), Site::Expr(id)) => {
                            targets.push(id)
                        }
                        _ => return None,
                    }
                }
                (entries == 1 && mentions.writes.len() > 1).then(|| {
                    (
                        binding,
                        LocalObservations {
                            reads: mentions.reads.iter().map(|r| r.expr).collect(),
                            compound_targets: targets,
                        },
                    )
                })
            })
            .collect()
    }

    /// Every local that `written_after_declaration` holds for.
    pub fn locals_written_after_declaration(&self) -> impl Iterator<Item = BindingId> + '_ {
        self.locals
            .keys()
            .copied()
            .filter(|binding| self.written_after_declaration(*binding))
    }

    /// Every read, assignment and update of a module variable, behaviour field or object field.
    pub fn field(&self, key: FieldKey) -> &FieldSites<'p> {
        static NONE: FieldSites<'static> = FieldSites {
            reads: Vec::new(),
            writes: Vec::new(),
        };
        self.field_positions
            .get(&key)
            .map_or(&NONE, |position| &self.fields[*position].1)
    }

    /// The places that are read or written, in the order the walk first met them.
    pub fn fields(&self) -> impl Iterator<Item = (FieldKey, &FieldSites<'p>)> {
        self.fields.iter().map(|(key, sites)| (*key, sites))
    }

    /// Retains the ordered field sites but drops the rest of this generation's index.
    /// The answers are kept beside them, for a consumer that outlives the index.
    pub fn into_fields(self) -> (Vec<(FieldKey, FieldSites<'p>)>, super::Answers<'p>) {
        (self.fields, self.answers)
    }

    /// The writes and captures in walk order, with the stretch of each loop. Clone it to keep it
    /// while the program is rewritten.
    pub fn events(&self) -> &Events {
        &self.events
    }

    /// Whether some rejection handler takes the reason, or some `catch` asks for the kind of
    /// its value: both read it as an `unknown` value, which every packet then has to hold.
    pub fn reads_reason_box(&self) -> bool {
        self.reads_reason_box
    }

    /// Whether a Promise executor can leave its cell unsettled.
    pub fn pending_executor(&self) -> bool {
        self.pending_executor
    }

    /// Whether `Promise.all` or `Promise.race` over an array value occurs.
    pub fn held_combinator(&self) -> bool {
        self.held_combinator
    }

    /// `Promise.reject` or an executor's `reject` occurs.
    pub fn rejected_cells(&self) -> bool {
        self.rejected_cells
    }

    /// The calls that start a Promise where it is stored, in walk order. The initialisers of ready
    /// objects are left out.
    pub fn promise_starts(&self) -> &[&'p Expr] {
        &self.promise_starts
    }

    /// What the reactions in function bodies call and whether they nest.
    pub fn handler_jobs(&self) -> &HandlerJobs {
        &self.handler_jobs
    }

    /// The call sites in a function, its promise handlers included.
    pub fn calls(&self, function: FunctionId) -> &[CallSite] {
        self.calls.get(&function).unwrap_or(&NO_CALLS)
    }

    /// The ordered storage roots belonging to this HIR generation. Unlike the call-site lists,
    /// this also describes expressions with no calls and persistent implicit Ready allocations.
    pub fn entry_initializers(&self) -> impl Iterator<Item = visit::EntryInitializer<'p>> {
        visit::entry_initializers(self.program)
    }

    /// Only live, unique sites whose original checked helper and operands still agree.
    pub fn behaviour_site(&self, id: ExprId) -> Option<&'p Expr> {
        self.behaviour_sites.get(&id).copied()
    }

    /// The actual checked direct call in this program, not a caller-supplied expression with an
    /// equal numeric id. An id shared by more than one node has no witness.
    pub fn checked_direct_project_call(&self, id: ExprId) -> Option<&'p Expr> {
        let expr = self.direct_calls.get(&id).copied()?;
        let call = crate::actions::project_invocation(expr)?;
        self.program
            .checked_direct_calls
            .matches_invocation(
                id,
                call.kind,
                call.function,
                call.shape,
                call.receiver.map(|r| r.id),
            )
            .then_some(expr)
    }

    /// The checked direct call evaluated in an ordinary function body. The
    /// same function unit can also contain parameter initializers; only the
    /// body's evaluated actions have a nonzero region. Handler units and
    /// repeated identities are not body call evidence.
    pub fn checked_body_project_call(&self, caller: FunctionId, id: ExprId) -> Option<&'p Expr> {
        let expression = self.checked_direct_project_call(id)?;
        let occurrence = self.occurrences.get(&id)?;
        (occurrence.unit == self.function_unit(caller)? && occurrence.region != 0)
            .then_some(expression)
    }

    /// The exact object body named by a resolved call and its supplied operands. This is
    /// not a census of all entrances or an authored source argument receipt: lowered
    /// accessors and their generated forwarding calls also have ordinary bodies here.
    pub fn lowered_object_call(&self, id: ExprId) -> Option<crate::actions::ProjectInvocation<'p>> {
        self.fixed_lowered_project_call(id)
            .filter(|call| call.kind == CallableKind::ObjectMethod)
    }

    /// The actual unique, fixed synchronous lowered invocation and its exact
    /// declared body. This is not an authored entrance witness or evidence
    /// that all entrances are closed; callers proving that use the call graph.
    pub fn fixed_lowered_project_call(
        &self,
        id: ExprId,
    ) -> Option<crate::actions::ProjectInvocation<'p>> {
        let expr = self.direct_calls.get(&id).copied()?;
        let call = crate::actions::project_invocation(expr)?;
        let body = self.program.functions.get(&call.function)?;
        let fixed = match call.kind {
            CallableKind::FreeFunction => call.receiver.is_none() && call.shape.is_none(),
            CallableKind::ObjectMethod => call.receiver.is_some() && call.shape.is_some(),
            _ => false,
        };
        (fixed
            && !body.is_async
            && body.kind == call.kind
            && body.object_shape == call.shape
            && body.object_fields.is_none()
            && body.default_locals.is_empty()
            && body.parameters.len() == call.arguments.len()
            && body
                .parameters
                .iter()
                .all(|p| matches!(p.initialization, ParameterInit::Required)))
        .then_some(call)
    }

    // Share the existing checked direct-call projection; consumers decide which callable
    // kind and fixed-argument receipt they require without matching the HIR call again.
    fn checked_direct_project_parts(
        &self,
        id: ExprId,
    ) -> Option<(&'p Expr, FunctionId, CallableKind, &'p [Expr])> {
        let expression = self.checked_direct_project_call(id)?;
        let call = crate::actions::project_invocation(expression)?;
        Some((expression, call.function, call.kind, call.arguments))
    }

    /// Actual fixed arguments of the unique checked direct call to this exact declaration.
    /// Rest packs, spreads, replaced operands, changed targets and missing arguments have no
    /// witness here.
    pub fn checked_fixed_project_arguments(
        &self,
        id: ExprId,
        callee: FunctionId,
        kind: CallableKind,
        arity: usize,
    ) -> Option<&'p [Expr]> {
        self.checked_supplied_arguments(id, callee, kind)
            .filter(|arguments| arguments.len() == arity)
    }

    /// The authenticated operands before parameter initialization. Only a trailing
    /// run of defaults may have no corresponding operand.
    pub(crate) fn checked_method_arguments(
        &self,
        id: ExprId,
        function: &Function,
    ) -> Option<&'p [Expr]> {
        let arguments = self.checked_supplied_arguments(id, function.id, function.kind)?;
        let omitted = function.parameters.get(arguments.len()..)?;
        omitted
            .iter()
            .all(|p| matches!(p.initialization, ParameterInit::Default(_)))
            .then_some(arguments)
    }

    fn checked_supplied_arguments(
        &self,
        id: ExprId,
        callee: FunctionId,
        kind: CallableKind,
    ) -> Option<&'p [Expr]> {
        let (_, actual_callee, actual_kind, arguments) = self.checked_direct_project_parts(id)?;
        if actual_callee != callee || actual_kind != kind {
            return None;
        }
        self.program
            .checked_direct_calls
            .fixed_arguments_match(id, kind, callee, arguments)
            .then_some(arguments)
    }

    /// The free-function subset for consumers that prove facts about all ordinary entrances.
    pub fn ordinary_project_call(&self, id: ExprId) -> Option<&'p Expr> {
        let (expression, _, kind, _) = self.checked_direct_project_parts(id)?;
        (kind == CallableKind::FreeFunction).then_some(expression)
    }

    /// All indexed routes to project code. Consumers that require a normal call must still
    /// check its kind and unit, and exclude entries the call graph reports as open.
    pub fn project_calls(&self) -> impl Iterator<Item = &CallSite> {
        self.calls
            .values()
            .flatten()
            .chain(&self.module_calls)
            .chain(&self.initialiser_calls)
            .chain(&self.ready_calls)
    }

    /// The call sites in the module initialisers.
    pub fn module_calls(&self) -> &[CallSite] {
        &self.module_calls
    }

    /// The call sites in the initialisers of behaviour fields and persistent objects, which run
    /// outside any function.
    pub fn initialiser_calls(&self) -> &[CallSite] {
        &self.initialiser_calls
    }

    /// The call sites in the initialisers of ready objects, which the other lists leave out.
    pub fn ready_calls(&self) -> &[CallSite] {
        &self.ready_calls
    }

    /// The functions `function` enters directly, ascending and without repeats. Dead edges count.
    pub fn callees(&self, function: FunctionId) -> &[FunctionId] {
        self.callees.get(&function).map_or(&[], Vec::as_slice)
    }

    /// The strongly connected component of `function`, numbered by the position in ascending
    /// function identity of the node the search entered it from.
    pub fn component(&self, function: FunctionId) -> usize {
        self.components.of[&function]
    }

    /// Every function, callees before callers. The members of a cycle sit together.
    pub fn callee_first(&self) -> impl Iterator<Item = FunctionId> + '_ {
        self.components.caller_first.iter().rev().copied()
    }

    /// Whether `function` is in a cycle of calls, a call of itself included.
    pub fn recursive(&self, function: FunctionId) -> bool {
        self.components.recursive.contains(&function)
    }
}
