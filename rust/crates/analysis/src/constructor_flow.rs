//! Which fields of the object under construction are assigned at each point of a constructor
//! body, and whether the object may have been handed out by then: a forward analysis over the
//! HIR control flow. The emitter reads the answer at every statement and expression, so it keeps
//! no joins of its own.
//!
//! "Assigned" is a fact on every path to a point, "published" and "held" on some path.
//!
//! The same walk says which fields some code assigns before anything can read them
//! (`assigned_before_reading`), following the methods the code calls on the object.
use crate::constructor_effects::{
    direct_receiver, field_reach_of_expression, holds_receiver, only_stores, receiver_independent,
    without_upcasts,
};
use crate::effects::{Action, action};
use crate::hir::{HashMap, HashSet, flow::CallKind, *};
use std::rc::Rc;

#[derive(Clone, PartialEq)]
pub struct State {
    pub assigned: HashSet<FieldId>,
    pub published: bool,
    /// Whether a value that holds the object was stored. From then on code can read a field
    /// through that value without naming `this`.
    pub held: bool,
    /// In receiver-initialization proof mode, which of the two states may reach this point.
    pub receiver_phase: ReceiverPhase,
}

#[derive(Clone, Default, PartialEq)]
pub struct ReceiverPhase {
    /// A slot remains pending if any incoming path has yet to store it.
    pending: HashSet<u8>,
    before: bool,
    after: bool,
}

/// `None` is a point no path reaches.
type Reach = Option<State>;

fn join(left: Reach, right: Reach) -> Reach {
    match (left, right) {
        (Some(mut left), Some(right)) => {
            left.assigned.retain(|field| right.assigned.contains(field));
            left.published |= right.published;
            left.held |= right.held;
            left.receiver_phase
                .pending
                .extend(right.receiver_phase.pending);
            left.receiver_phase.before |= right.receiver_phase.before;
            left.receiver_phase.after |= right.receiver_phase.after;
            Some(left)
        }
        (state, None) | (None, state) => state,
    }
}

/// The states around one statement or expression, each joined over every visit of it.
struct Points<K> {
    before: HashMap<K, Reach>,
    after: HashMap<K, Reach>,
}

impl<K> Default for Points<K> {
    fn default() -> Self {
        Self {
            before: HashMap::default(),
            after: HashMap::default(),
        }
    }
}

fn record<K: std::hash::Hash + Eq>(map: &mut HashMap<K, Reach>, key: K, state: &Reach) {
    let entry = map.entry(key).or_default();
    *entry = join(entry.take(), state.clone());
}

/// The states of one constructor body. A statement or expression the body does not hold has no
/// entry, which is how code the emitter synthesizes keeps the state around it.
pub struct ConstructorFlow {
    statements: Points<StmtId>,
    expressions: Points<ExprId>,
}

impl ConstructorFlow {
    pub fn before_statement(&self, id: StmtId) -> Option<Option<&State>> {
        self.statements.before.get(&id).map(Option::as_ref)
    }
    pub fn after_statement(&self, id: StmtId) -> Option<Option<&State>> {
        self.statements.after.get(&id).map(Option::as_ref)
    }
    pub fn before_expression(&self, id: ExprId) -> Option<Option<&State>> {
        self.expressions.before.get(&id).map(Option::as_ref)
    }
    pub fn after_expression(&self, id: ExprId) -> Option<Option<&State>> {
        self.expressions.after.get(&id).map(Option::as_ref)
    }
}

/// Whether nothing that a call of `callee` on the object under construction runs before the
/// callee's body can read the object. Why only such a call assigns fields for its caller: the
/// arguments and defaults run after the publication and could read a field that is still pending.
pub fn independent_call(callee: &Function, arguments: &[Expr]) -> bool {
    !callee.is_async && independent_defaults(callee) && arguments.iter().all(receiver_independent)
}

/// Whether no parameter default of `callee`, which runs after the object was handed over, can
/// read the object.
fn independent_defaults(callee: &Function) -> bool {
    callee
        .parameters
        .iter()
        .all(|parameter| match &parameter.initialization {
            ParameterInit::Default(default) => receiver_independent(default),
            ParameterInit::Required | ParameterInit::Optional => true,
        })
}

/// What running some code from an entry with no field assigned does to the object.
#[derive(Default)]
struct Summary {
    /// Assigned wherever the code completes.
    assigned: HashSet<FieldId>,
    /// Read at a point where the code had not assigned them.
    read: HashSet<FieldId>,
    /// Set where code that can read any field runs: the fields assigned at every such point.
    limit: Option<HashSet<FieldId>>,
    /// Whether the code may store a value that holds the object.
    holds: bool,
}

impl Summary {
    /// The fields the code assigns before anything can read them.
    fn answer(&self) -> impl Iterator<Item = FieldId> + '_ {
        self.assigned.iter().copied().filter(|field| {
            !self.read.contains(field)
                && self
                    .limit
                    .as_ref()
                    .is_none_or(|limit| limit.contains(field))
        })
    }
}

/// The deepest chain of methods of the object that one walk follows into the callee's body.
/// Why a limit: each level is a recursion of the walk. A call below it is summarized by a walk of
/// its own first ([`Memo::settle`]), so it bounds the stack and not what is proven. A recursive
/// call counts as reading everything the callee can reach.
const MAX_CALL_DEPTH: usize = 64;

/// The summaries of the methods followed so far.
#[derive(Default)]
struct Memo {
    done: HashMap<FunctionId, Rc<Summary>>,
    active: HashSet<FunctionId>,
    /// The methods the walk under way reached below [`MAX_CALL_DEPTH`].
    deferred: Vec<FunctionId>,
    /// The summaries that lack what a deferred method does.
    lacking: HashSet<FunctionId>,
    /// How often a summary was made without what a deferred method does.
    lacks: usize,
    /// The methods of a recursion longer than one walk follows.
    recursive: HashSet<FunctionId>,
}

impl Memo {
    /// Summarizes the deferred methods, the deeper ones first.
    fn settle(&mut self, functions: &HashMap<FunctionId, Function>) {
        let mut pending = std::mem::take(&mut self.deferred);
        // The methods on the way down to the one being summarized: one deferred again recurs.
        let mut waiting = HashSet::default();
        self.forget_lacking();
        while let Some(&function) = pending.last() {
            Walk::new(functions, &[], self).follow(function);
            if self.deferred.is_empty() {
                pending.pop();
                waiting.remove(&function);
                continue;
            }
            waiting.insert(function);
            self.forget_lacking();
            for deeper in std::mem::take(&mut self.deferred) {
                if waiting.contains(&deeper) {
                    self.recursive.insert(deeper);
                } else {
                    pending.push(deeper);
                }
            }
        }
    }

    fn forget_lacking(&mut self) {
        for function in self.lacking.drain() {
            self.done.remove(&function);
        }
    }
}

/// What `walk` answers once no method it follows lacks a summary.
fn settled<T>(
    functions: &HashMap<FunctionId, Function>,
    mut walk: impl FnMut(&mut Memo) -> T,
) -> T {
    let mut memo = Memo::default();
    loop {
        let answer = walk(&mut memo);
        if memo.deferred.is_empty() {
            return answer;
        }
        memo.settle(functions);
    }
}

/// The fields of the object that `bodies`, run in this order, assign wherever they complete and
/// before anything can read them.
///
/// This is the HIR counterpart of the definite-assignment proof on the source
/// (`frontend-support::definite_assignment`): a private method that this holds for may be called
/// from a constructor before the other fields have a value.
pub fn assigned_before_reading(
    functions: &HashMap<FunctionId, Function>,
    bodies: &[&[Stmt]],
) -> HashSet<FieldId> {
    settled(functions, |memo| summarize(functions, memo, bodies))
        .answer()
        .collect()
}

fn summarize(
    functions: &HashMap<FunctionId, Function>,
    memo: &mut Memo,
    bodies: &[&[Stmt]],
) -> Summary {
    let mut walk = Walk::new(functions, &[], memo);
    let mut state = Some(State {
        assigned: HashSet::default(),
        published: false,
        held: false,
        receiver_phase: ReceiverPhase::default(),
    });
    for body in bodies {
        let end = walk.statements(body, state);
        // A `return` completes the body, and `break` or `continue` leave a part of a loop.
        let exits = std::mem::take(&mut walk.exits);
        state = join(
            join(end, exits.returns),
            join(exits.breaks, exits.continues),
        );
    }
    Summary {
        assigned: state.map(|state| state.assigned).unwrap_or_default(),
        read: walk.read,
        limit: walk.limit,
        holds: walk.holds,
    }
}

/// The states of `body`, the body of a constructor of an object with `fields`, entered at `entry`.
/// Returns them with the state where the body runs off its end.
pub fn constructor_flow(
    functions: &HashMap<FunctionId, Function>,
    fields: &[ObjectField],
    body: &Block,
    entry: State,
) -> (ConstructorFlow, Option<State>) {
    settled(functions, |memo| {
        let mut walk = Walk::new(functions, fields, memo);
        let end = walk.statements(&body.statements, Some(entry.clone()));
        (walk.flow, end)
    })
}

fn verify_receiver_initialization_receipt(
    function: &Function,
    receipt: &ReceiverInitializations,
    functions: &HashMap<FunctionId, Function>,
    empty_events: &mut HashSet<StmtId>,
    seen_events: &mut HashSet<StmtId>,
) -> anyhow::Result<()> {
    typeudon_hir::ensure_supported!(
        function.kind == CallableKind::FreeFunction
            && function
                .parameters
                .first()
                .is_some_and(|parameter| parameter.binding == receipt.receiver),
        "a checked constructor requires its actual receiver binding"
    );
    for (&statement, &operation) in &receipt.statements {
        typeudon_hir::ensure_supported!(
            seen_events.insert(statement),
            "a checked super operation requires its unique constructor identity"
        );
        if let ReceiverInitializationOperation::ProjectBase(base) = operation {
            typeudon_hir::ensure_supported!(
                functions
                    .get(&base)
                    .is_some_and(|callee| callee.kind == CallableKind::FreeFunction),
                "a checked super call requires its selected base function"
            );
        } else if operation == ReceiverInitializationOperation::Empty {
            empty_events.insert(statement);
        }
    }
    let sites = &receipt.statements;
    // Prove all event identities belong uniquely to this body, independently of reachability.
    struct Inventory<'a> {
        wanted: &'a HashMap<StmtId, ReceiverInitializationOperation>,
        found: HashSet<StmtId>,
        duplicate: bool,
        expression_depth: usize,
        nested_event: bool,
    }
    impl visit::Visit for Inventory<'_> {
        fn expr(&mut self, expression: &Expr) {
            self.expression_depth += 1;
            visit::walk_expr(self, expression);
            self.expression_depth -= 1;
        }
        fn stmt(&mut self, statement: &Stmt) {
            if self.wanted.contains_key(&statement.id) {
                self.duplicate |= !self.found.insert(statement.id);
                self.nested_event |= self.expression_depth != 0;
            }
            visit::walk_stmt(self, statement);
        }
    }
    let mut inventory = Inventory {
        wanted: sites,
        found: HashSet::default(),
        duplicate: false,
        expression_depth: 0,
        nested_event: false,
    };
    for statement in &function.body.statements {
        visit::Visit::stmt(&mut inventory, statement);
    }
    typeudon_hir::ensure_supported!(
        !inventory.duplicate && !inventory.nested_event && inventory.found.len() == sites.len(),
        "the checked super calls require unique constructor body identities"
    );
    Ok(())
}

/// Verify the exact receiver-initialization events transferred by checked lowering.
/// The same structured state walk owns branch, loop, return and finally composition.
/// The events are remapped through preparation and consumed before optimizing HIR.
pub fn verify_receiver_initializers(
    program: &mut Program,
    initializers: HashMap<FunctionId, ReceiverInitializations>,
) -> anyhow::Result<()> {
    if initializers.is_empty() {
        return Ok(());
    }
    let raising = crate::exception_flow::analyze_unproven(program);
    let mut empty_events = HashSet::default();
    let mut seen_events = HashSet::default();
    let mut ordered: Vec<_> = initializers.into_iter().collect();
    ordered.sort_unstable_by_key(|(id, _)| *id);
    for (id, receipt) in ordered {
        let function = program.functions.get(&id).ok_or_else(|| {
            Unsupported::reject(
                "a checked constructor requires its lowered receiver initialization",
            )
        })?;
        typeudon_hir::ensure_supported!(
            function.id == id,
            "a checked constructor requires its exact function identity"
        );
        verify_receiver_initialization_receipt(
            function,
            &receipt,
            &program.functions,
            &mut empty_events,
            &mut seen_events,
        )?;
        let sites = &receipt.statements;
        let mut memo = Memo::default();
        let mut walk = Walk::new(&program.functions, &[], &mut memo);
        walk.receiver_initializers = Some(sites);
        walk.cell = Some(receipt.receiver);
        walk.receiver_raising = Some(&raising);
        let entry = Some(State {
            assigned: HashSet::default(),
            published: false,
            held: false,
            receiver_phase: ReceiverPhase {
                pending: receipt.pending_fields.iter().copied().collect(),
                before: true,
                after: false,
            },
        });
        // A default may capture the cell in a closure that the body later invokes.
        // Each default can be skipped and none can initialize a field before super.
        for parameter in &function.parameters {
            if let ParameterInit::Default(default) = &parameter.initialization {
                walk.expression(default, entry.clone());
            }
        }
        let end = walk.statements(&function.body.statements, entry);
        if let Some(origin) = walk.repeated_initializer {
            return Err(Unsupported::reject_at(
                origin,
                "a constructor may call super more than once",
            ));
        }
        let completed = join(end, walk.exits.returns);
        typeudon_hir::ensure_supported!(
            !completed
                .as_ref()
                .is_some_and(|state| state.receiver_phase.before),
            "a constructor may complete without a successful super call"
        );
        if let Some(origin) = walk.early_observation {
            return Err(Unsupported::reject_at(
                origin,
                "an Error constructor may expose an unassigned field before its first store",
            ));
        }
        typeudon_hir::ensure_supported!(
            !completed.is_some_and(|state| !state.receiver_phase.pending.is_empty()),
            "an Error constructor may complete with an unassigned field"
        );
    }

    // A no-argument super was kept as an empty statement only for this proof.
    // Remove precisely these markers from lists, as ordinary lowering removes empties.
    struct Consume<'a>(&'a HashSet<StmtId>);
    impl visit_mut::VisitMut for Consume<'_> {
        fn statements(&mut self, statements: &mut Vec<Stmt>) {
            statements.retain(|statement| !self.0.contains(&statement.id));
            visit_mut::walk_statements(self, statements);
        }
    }
    visit_mut::program(&mut Consume(&empty_events), program);
    Ok(())
}

type Exits = crate::completion_flow::AbruptStates<State>;

#[derive(Clone, Copy, PartialEq)]
enum Loop {
    /// `while` and `for`.
    Tested,
    Do,
    Of,
}

struct Walk<'p> {
    functions: &'p HashMap<FunctionId, Function>,
    fields: &'p [ObjectField],
    memo: &'p mut Memo,
    flow: ConstructorFlow,
    exits: Exits,
    read: HashSet<FieldId>,
    limit: Option<HashSet<FieldId>>,
    holds: bool,
    /// Set while the `this` being walked is only the receiver of an access or a call, or goes
    /// into the value that a store makes hold the object. Neither hands it to code that reads.
    keeps: bool,
    receiver_initializers: Option<&'p HashMap<StmtId, ReceiverInitializationOperation>>,
    receiver_raising: Option<&'p crate::exception_flow::Analysis>,
    receiver_expression_depth: usize,
    repeated_initializer: Option<Origin>,
    cell: Option<BindingId>,
    project_base: bool,
    early_observation: Option<Origin>,
}

/// A `switch` whose comparisons say nothing about the receiver.
struct Cases<'w, 'p, 'c> {
    walk: &'w mut Walk<'p>,
    cases: &'c [SwitchCase],
}

impl crate::completion_flow::SwitchWalk for Cases<'_, '_, '_> {
    type State = State;

    fn cases(&self) -> &[SwitchCase] {
        self.cases
    }

    fn test(&mut self, case: usize, state: Reach) -> Reach {
        self.walk.test(self.cases[case].test.as_ref(), state)
    }

    fn body(&mut self, case: usize, state: Reach) -> Reach {
        self.walk.statements(&self.cases[case].body, state)
    }

    fn join(&self, left: Reach, right: Reach) -> Reach {
        join(left, right)
    }
}

impl<'p> Walk<'p> {
    fn new(
        functions: &'p HashMap<FunctionId, Function>,
        fields: &'p [ObjectField],
        memo: &'p mut Memo,
    ) -> Self {
        Self {
            functions,
            fields,
            memo,
            flow: ConstructorFlow {
                statements: Points::default(),
                expressions: Points::default(),
            },
            exits: Exits::default(),
            read: HashSet::default(),
            limit: None,
            holds: false,
            keeps: false,
            receiver_initializers: None,
            receiver_raising: None,
            receiver_expression_depth: 0,
            repeated_initializer: None,
            cell: None,
            project_base: false,
            early_observation: None,
        }
    }

    fn hold(&mut self, state: &mut State) {
        self.holds = true;
        if !state.held {
            state.held = true;
            self.changed(state);
        }
    }

    /// Code that can read any field of the object runs at this point.
    fn observe_all(&mut self, state: &Reach) {
        let Some(state) = state else { return };
        match &mut self.limit {
            Some(limit) => limit.retain(|field| state.assigned.contains(field)),
            None => self.limit = Some(state.assigned.clone()),
        }
    }

    fn observe(&mut self, field: FieldId, state: &Reach) {
        if let Some(state) = state
            && !state.assigned.contains(&field)
        {
            self.read.insert(field);
        }
    }

    /// The read of `target` by `access`. A field of another object counts where the receiver can
    /// be the object under construction under another name.
    fn observe_read(
        &mut self,
        access: &Expr,
        target: &FieldTarget,
        receiver: &Option<Box<Expr>>,
        state: &Reach,
    ) {
        let field = match target {
            FieldTarget::Object { field, .. }
            | FieldTarget::ObjectPresence { field, .. }
            | FieldTarget::Behavior(field) => *field,
            FieldTarget::Builtin(BuiltinMember::ErrorField(slot, _)) => {
                if self.cell_receiver(receiver)
                    && state
                        .as_ref()
                        .is_some_and(|s| s.receiver_phase.pending.contains(slot))
                {
                    self.early_observation.get_or_insert(access.origin);
                }
                return;
            }
            FieldTarget::Builtin(_)
            | FieldTarget::MapSize(_)
            | FieldTarget::Native(_)
            | FieldTarget::ArrayLength
            | FieldTarget::StringLength => return,
        };
        if direct_receiver(receiver)
            || state.as_ref().is_some_and(|state| state.held)
            || !receiver_independent(access)
        {
            self.observe(field, state);
        }
    }

    /// What `code`, a call or a construction that is not walked into, can read.
    fn observe_reach(&mut self, code: &Expr, state: &Reach) {
        if self.keeps || receiver_independent(code) {
            return;
        }
        match field_reach_of_expression(self.functions, code) {
            Some(reach) => {
                for field in reach.reads {
                    self.observe(field, state);
                }
            }
            None => self.observe_all(state),
        }
    }

    /// The summary of a method called on the object, or `None` for one that is not followed.
    fn follow(&mut self, function: FunctionId) -> Option<Rc<Summary>> {
        if let Some(summary) = self.memo.done.get(&function) {
            if self.memo.lacking.contains(&function) {
                self.memo.lacks += 1;
            }
            return Some(summary.clone());
        }
        let functions = self.functions;
        let callee = functions.get(&function)?;
        if callee.is_async
            || !independent_defaults(callee)
            || self.memo.recursive.contains(&function)
            || self.memo.active.contains(&function)
        {
            return None;
        }
        if self.memo.active.len() >= MAX_CALL_DEPTH {
            self.memo.deferred.push(function);
            self.memo.lacks += 1;
            return None;
        }
        self.memo.active.insert(function);
        let lacks = self.memo.lacks;
        let summary = Rc::new(summarize(functions, self.memo, &[&callee.body.statements]));
        self.memo.active.remove(&function);
        self.memo.done.insert(function, summary.clone());
        if self.memo.lacks != lacks {
            self.memo.lacking.insert(function);
        }
        Some(summary)
    }

    /// The state after the method that `summary` describes has run on the object.
    fn called(&mut self, summary: &Summary, state: Reach) -> Reach {
        let mut state = state?;
        for &field in &summary.read {
            if !state.assigned.contains(&field) {
                self.read.insert(field);
            }
        }
        if let Some(limit) = &summary.limit {
            let mut limit = limit.clone();
            limit.extend(state.assigned.iter().copied());
            self.observe_all(&Some(State {
                assigned: limit,
                ..state.clone()
            }));
        }
        state.assigned.extend(summary.answer());
        if summary.holds {
            self.hold(&mut state);
        }
        Some(state)
    }

    fn cell_receiver(&self, receiver: &Option<Box<Expr>>) -> bool {
        self.cell.is_some_and(|binding| {
            receiver.as_deref().and_then(Expr::direct_local) == Some(binding)
        })
    }

    /// Reading a field does not publish the cell. Its slot is observed by
    /// observe_read, including for the read half of a compound write.
    fn field_receiver(&mut self, receiver: &Option<Box<Expr>>, state: Reach) -> Reach {
        if self.cell_receiver(receiver) {
            state
        } else {
            self.receiver(receiver, state)
        }
    }

    /// Walks `receiver` of an access or a call, where `this` is not handed to anything.
    fn receiver(&mut self, receiver: &Option<Box<Expr>>, state: Reach) -> Reach {
        let Some(expression) = receiver else {
            return state;
        };
        let outer = std::mem::replace(&mut self.keeps, direct_receiver(receiver));
        let state = self.expression(expression, state);
        self.keeps = outer;
        state
    }

    fn complete(&self, state: &State) -> bool {
        self.fields
            .iter()
            .all(|field| state.assigned.contains(&field.identity))
    }

    /// Records a change that an exception thrown afterwards would carry to its handler.
    fn changed(&mut self, state: &State) {
        if self.receiver_initializers.is_none() {
            self.exits.throws = join(self.exits.throws.take(), Some(state.clone()));
        }
    }

    fn publish(&mut self, state: &mut State) {
        if !state.published {
            state.published = true;
            self.changed(state);
        }
    }

    /// Whether `value` is a placeholder that the initialized type of `field` excludes.
    fn leaves_unassigned(&self, field: FieldId, value: &Expr) -> bool {
        let ty = match &without_upcasts(value).kind {
            ExprKind::Literal(literal @ Literal::Unset(_)) => literal.value_type(),
            _ => return false,
        };
        self.fields
            .iter()
            .any(|one| one.identity == field && !one.ty.accepts(ty))
    }

    fn statements(&mut self, statements: &[Stmt], mut state: Reach) -> Reach {
        for statement in statements {
            state = self.statement(statement, state);
        }
        state
    }

    fn statement(&mut self, statement: &Stmt, state: Reach) -> Reach {
        record(&mut self.flow.statements.before, statement.id, &state);
        let operation = self
            .receiver_initializers
            .and_then(|sites| sites.get(&statement.id));
        let initializes = operation.is_some();
        if initializes
            && state
                .as_ref()
                .is_some_and(|state| state.receiver_phase.after)
        {
            self.repeated_initializer.get_or_insert(statement.origin);
        }
        let outer = std::mem::replace(
            &mut self.project_base,
            matches!(
                operation,
                Some(ReceiverInitializationOperation::ProjectBase(_))
            ),
        );
        let mut after = self.statement_kind(&statement.kind, state);
        self.project_base = outer;
        if initializes && let Some(after) = &mut after {
            // An operand or the called base may throw while still uninitialized.
            // Only the normal completion of the authenticated statement binds the receiver.
            after.receiver_phase.before = false;
            after.receiver_phase.after = true;
        }
        record(&mut self.flow.statements.after, statement.id, &after);
        after
    }

    fn statement_kind(&mut self, kind: &StmtKind, state: Reach) -> Reach {
        match kind {
            StmtKind::Block(block) => self.statements(&block.statements, state),
            StmtKind::Declare(declarations) => declarations
                .iter()
                .fold(state, |state, one| self.expression(&one.initializer, state)),
            StmtKind::Eval(expression) => self.expression(expression, state),
            StmtKind::Empty => state,
            StmtKind::If { test, yes, no } => {
                let tested = self.expression(test, state);
                if self.receiver_initializers.is_some() {
                    match crate::hir::completion_flow::normal_boolean_literal(test) {
                        Some(true) => return self.statement(yes, tested),
                        Some(false) => {
                            return match no {
                                Some(no) => self.statement(no, tested),
                                None => tested,
                            };
                        }
                        None => {}
                    }
                }
                let yes = self.statement(yes, tested.clone());
                let no = match no {
                    Some(no) => self.statement(no, tested),
                    None => tested,
                };
                join(yes, no)
            }
            StmtKind::While { test, body } => {
                self.loop_(state, Some(test), None, body, Loop::Tested)
            }
            StmtKind::DoWhile { body, test } => self.loop_(state, Some(test), None, body, Loop::Do),
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                let state = match init {
                    Some(ForInit::Declarations(declarations)) => declarations
                        .iter()
                        .fold(state, |state, one| self.expression(&one.initializer, state)),
                    Some(ForInit::Expression(expression)) => self.expression(expression, state),
                    None => state,
                };
                self.loop_(state, test.as_ref(), update.as_ref(), body, Loop::Tested)
            }
            StmtKind::ForOf {
                binding: _,
                iterable,
                body,
            } => {
                let state = self.expression(iterable, state);
                self.loop_(state, None, None, body, Loop::Of)
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => self.switch(discriminant, cases, state),
            StmtKind::Break => {
                self.exits.breaks = join(self.exits.breaks.take(), state);
                None
            }
            StmtKind::Continue => {
                self.exits.continues = join(self.exits.continues.take(), state);
                None
            }
            StmtKind::Return(value) => {
                let state = match value {
                    Some(value) => self.expression(value, state),
                    None => state,
                };
                self.exits.returns = join(self.exits.returns.take(), state);
                None
            }
            StmtKind::Throw(value) => {
                let state = self.expression(value, state);
                // What holds the object outlives the constructor that the throw ends.
                if state.as_ref().is_some_and(|state| state.held) {
                    self.observe_all(&state);
                }
                self.exits.throws = join(self.exits.throws.take(), state);
                None
            }
            StmtKind::Try {
                body,
                catch,
                catch_binding: _,
                finalizer,
            } => self.attempt(body, catch.as_ref(), finalizer.as_ref(), state),
        }
    }

    fn loop_(
        &mut self,
        entry: Reach,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
        kind: Loop,
    ) -> Reach {
        let outer_breaks = self.exits.breaks.take();
        let outer_continues = self.exits.continues.take();
        let exits_on_test = self.receiver_initializers.is_some()
            && test.and_then(crate::hir::completion_flow::normal_boolean_literal) == Some(false);
        let exit = crate::completion_flow::loop_fixed_point(
            entry,
            |head| {
                self.exits.breaks = None;
                self.exits.continues = None;
                let (ended, back) = if kind == Loop::Do {
                    let end = self.statement(body, head);
                    let at_test = join(end, self.exits.continues.take());
                    let tested = self.test(test, at_test);
                    let back = if exits_on_test { None } else { tested.clone() };
                    (tested, back)
                } else {
                    let tested = self.test(test, head);
                    if exits_on_test {
                        return crate::completion_flow::LoopIteration {
                            test_exit: tested,
                            backedge: None,
                            breaks: None,
                        };
                    }
                    let end = self.statement(body, tested.clone());
                    let next = join(end, self.exits.continues.take());
                    let next = match update {
                        Some(update) => self.expression(update, next),
                        None => next,
                    };
                    (tested, next)
                };
                // A literal true (or absent ordinary for test) ends no run; for-of can exhaust.
                let endless = match test {
                    Some(test) => literal_true(test),
                    None => kind != Loop::Of,
                };
                crate::completion_flow::LoopIteration {
                    test_exit: if endless { None } else { ended },
                    backedge: back,
                    breaks: self.exits.breaks.take(),
                }
            },
            join,
        );
        self.exits.breaks = outer_breaks;
        self.exits.continues = outer_continues;
        exit
    }

    fn test(&mut self, test: Option<&Expr>, state: Reach) -> Reach {
        match test {
            Some(test) => self.expression(test, state),
            None => state,
        }
    }

    fn switch(&mut self, discriminant: &Expr, cases: &[SwitchCase], state: Reach) -> Reach {
        let entry = self.expression(discriminant, state);
        crate::completion_flow::switch_exit(&mut Cases { walk: self, cases }, entry, |switch| {
            &mut switch.walk.exits.breaks
        })
    }

    fn attempt(
        &mut self,
        body: &Block,
        catch: Option<&Block>,
        finalizer: Option<&Block>,
        state: Reach,
    ) -> Reach {
        let outer = std::mem::take(&mut self.exits);
        self.exits.throws = if self.receiver_initializers.is_some() {
            None
        } else {
            state.clone()
        };
        let mut normal = self.statements(&body.statements, state);
        if let Some(catch) = catch {
            // What the handler itself throws leaves this statement, and like the body it can
            // throw at any point, so its entry state is already one of those.
            let caught = self.exits.throws.take();
            self.exits.throws = if self.receiver_initializers.is_some() {
                None
            } else {
                caught.clone()
            };
            normal = join(normal, self.statements(&catch.statements, caught));
        }
        let inner = std::mem::replace(&mut self.exits, outer);
        let Some(finalizer) = finalizer else {
            self.leave(inner);
            return normal;
        };
        // The finalizer runs on the way out of each completion, which goes on only where the
        // finalizer itself completes.
        let through = |walk: &mut Self, state| walk.statements(&finalizer.statements, Some(state));
        let leaving = inner.through_finalizer(|state| through(self, state));
        self.leave(leaving);
        normal.and_then(|state| through(self, state))
    }

    fn leave(&mut self, inner: Exits) {
        self.exits.merge_with(inner, join);
    }

    fn expression(&mut self, expression: &Expr, state: Reach) -> Reach {
        record(&mut self.flow.expressions.before, expression.id, &state);
        // Once the object is held, whatever code runs can read it.
        if state.as_ref().is_some_and(|state| state.held) && !self.runs_nothing(expression) {
            self.observe_all(&state);
        }
        // The lexical super receipt cannot occur inside an expression. Its before/after
        // phase is unchanged while operands evaluate, so ask the shared raising analysis
        // once for the outer expression, not recursively for every subtree.
        if self.receiver_expression_depth == 0
            && self
                .receiver_raising
                .is_some_and(|raising| raising.expression(expression))
        {
            self.exits.throws = join(self.exits.throws.take(), state.clone());
        }
        let proving_receiver = self.receiver_raising.is_some();
        self.receiver_expression_depth += usize::from(proving_receiver);
        let after = self.expression_kind(expression, state);
        self.receiver_expression_depth -= usize::from(proving_receiver);
        record(&mut self.flow.expressions.after, expression.id, &after);
        after
    }

    /// Whether this node itself runs no code of the program. Its operands are judged when they
    /// are walked.
    fn runs_nothing(&self, expression: &Expr) -> bool {
        match action(expression) {
            Action::Nothing | Action::Write(_) => true,
            Action::Enter(function, CallKind::New) => only_stores(self.functions, function),
            Action::Enter(_, CallKind::Call)
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => false,
        }
    }

    fn expression_kind(&mut self, expression: &Expr, state: Reach) -> Reach {
        match &expression.kind {
            ExprKind::This => {
                if !self.keeps {
                    self.observe_all(&state);
                }
                state.map(|mut state| {
                    // A finished object taken as a value is published.
                    if self.complete(&state) {
                        self.publish(&mut state);
                    }
                    state
                })
            }
            ExprKind::Local(binding) => {
                if self.cell == Some(*binding)
                    && state
                        .as_ref()
                        .is_some_and(|s| !s.receiver_phase.pending.is_empty())
                {
                    self.early_observation.get_or_insert(expression.origin);
                }
                state
            }
            ExprKind::Logical { left, right, .. } => {
                let left = self.expression(left, state);
                let right = self.expression(right, left.clone());
                join(left, right)
            }
            ExprKind::Conditional { test, yes, no } => {
                let tested = self.expression(test, state);
                let yes = self.expression(yes, tested.clone());
                let no = self.expression(no, tested);
                join(yes, no)
            }
            ExprKind::Array { items, .. } => {
                let mut state = state;
                for item in items {
                    match item {
                        ArrayItem::Element(value) | ArrayItem::Spread(value) => {
                            state = self.expression(value, state);
                        }
                        ArrayItem::Guarded {
                            test, when, value, ..
                        } => {
                            let tested = self.expression(test, state);
                            let taken = self.expression(value, tested.clone());
                            state = if *when {
                                join(taken, tested)
                            } else {
                                join(tested, taken)
                            };
                        }
                    }
                }
                state
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                let state = self.place(target, state);
                if *operator != AssignmentOperator::Assign {
                    self.observe_target(expression, target, &state);
                }
                if operator.to_logical_operator().is_some() {
                    let value = self.expression(value, state.clone());
                    let stored = self.store(target, None, value);
                    return join(state, stored);
                }
                let holds = *operator == AssignmentOperator::Assign
                    && self.receiver_field(target)
                    && holds_receiver(self.functions, value);
                let outer = std::mem::replace(&mut self.keeps, holds);
                let state = self.expression(value, state);
                self.keeps = outer;
                self.store(target, Some(value), state)
            }
            ExprKind::Update { target, .. } => {
                let state = self.place(target, state);
                self.observe_target(expression, target, &state);
                state
            }
            ExprKind::Get { target, receiver } => {
                let state = self.field_receiver(receiver, state);
                self.observe_read(expression, target, receiver, &state);
                state
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call(expression, target, receiver, arguments, state),
            // A handler runs after the constructor has returned.
            ExprKind::PromiseThen { promise, .. } => {
                if !receiver_independent(expression) {
                    self.observe_all(&state);
                }
                self.expression(promise, state)
            }
            ExprKind::New { .. } => {
                self.observe_reach(expression, &state);
                self.children(expression, state)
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
            | ExprKind::Module(_)
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Template { .. } => self.children(expression, state),
        }
    }

    fn children(&mut self, expression: &Expr, mut state: Reach) -> Reach {
        visit::for_each_expr_child(expression, |child| {
            let entry = state.take();
            state = match child {
                visit::Child::Expr(child) => self.expression(child, entry),
                visit::Child::Place(place) => self.place(place, entry),
                visit::Child::Stmt(statement) => self.statement(statement, entry),
            };
        });
        state
    }

    fn call(
        &mut self,
        expression: &Expr,
        target: &CallTarget,
        receiver: &Option<Box<Expr>>,
        arguments: &[Expr],
        state: Reach,
    ) -> Reach {
        let method = match target {
            CallTarget::Project { function, kind, .. } => {
                let on_object = match kind {
                    CallableKind::InstanceMethod | CallableKind::ObjectMethod => true,
                    CallableKind::StaticMethod
                    | CallableKind::FreeFunction
                    | CallableKind::Constructor => receiver.is_some(),
                };
                let published = match kind {
                    CallableKind::ObjectMethod => receiver.is_some(),
                    CallableKind::InstanceMethod
                    | CallableKind::StaticMethod
                    | CallableKind::FreeFunction
                    | CallableKind::Constructor => false,
                };
                (on_object && direct_receiver(receiver)).then_some((*function, published))
            }
            CallTarget::Host(_) => None,
        };
        let Some((function, published)) = method else {
            self.observe_reach(expression, &state);
            let state = self.receiver(receiver, state);
            // Only the authenticated base call takes the cell as its first
            // argument. The checker requires every base to keep the receiver
            // when a derived class adds fields. Walk all user operands.
            let base = self.project_base && self.receiver_expression_depth == 1;
            return arguments
                .iter()
                .skip(usize::from(base))
                .fold(state, |state, argument| self.expression(argument, state));
        };
        let summary = self.follow(function);
        if summary.is_none() {
            self.observe_reach(expression, &state);
        }
        let state = if published {
            state.map(|mut state| {
                self.publish(&mut state);
                state
            })
        } else {
            self.receiver(receiver, state)
        };
        let state = arguments
            .iter()
            .fold(state, |state, argument| self.expression(argument, state));
        match summary {
            Some(summary) => self.called(&summary, state),
            None => state,
        }
    }

    /// Whether `place` is a field of the object under construction.
    fn receiver_field(&self, place: &Place) -> bool {
        match place {
            Place::Field { target, receiver } => match target {
                FieldTarget::Object { .. } | FieldTarget::Behavior(_) => direct_receiver(receiver),
                FieldTarget::ObjectPresence { .. }
                | FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => false,
            },
            Place::Local(_) | Place::Module(_) | Place::Index { .. } => false,
        }
    }

    /// The read that a compound store or a step makes of its target.
    fn observe_target(&mut self, access: &Expr, place: &Place, state: &Reach) {
        match place {
            Place::Field { target, receiver } => {
                self.observe_read(access, target, receiver, state);
            }
            Place::Local(_) | Place::Module(_) | Place::Index { .. } => {}
        }
    }

    fn place(&mut self, place: &Place, state: Reach) -> Reach {
        match place {
            Place::Local(_) | Place::Module(_) => state,
            Place::Field { receiver, .. } => self.field_receiver(receiver, state),
            Place::Index { array, index } => {
                let state = self.expression(array, state);
                self.expression(index, state)
            }
        }
    }

    /// The state after `value` is stored in `target`. `value` is `None` where what is stored is
    /// not the whole of an expression.
    fn store(&mut self, target: &Place, value: Option<&Expr>, state: Reach) -> Reach {
        let mut state = state?;
        let (field, receiver) = match target {
            Place::Field { target, receiver } => match target {
                FieldTarget::Object { field, .. } | FieldTarget::Behavior(field) => {
                    (field, receiver)
                }
                FieldTarget::Builtin(BuiltinMember::ErrorField(slot, _)) => {
                    if self.cell_receiver(receiver) && !state.receiver_phase.before {
                        state.receiver_phase.pending.remove(slot);
                    }
                    return Some(state);
                }
                FieldTarget::ObjectPresence { .. }
                | FieldTarget::Builtin(_)
                | FieldTarget::MapSize(_)
                | FieldTarget::Native(_)
                | FieldTarget::ArrayLength
                | FieldTarget::StringLength => return Some(state),
            },
            Place::Local(_) | Place::Module(_) | Place::Index { .. } => return Some(state),
        };
        if !direct_receiver(receiver) {
            return Some(state);
        }
        if value.is_some_and(|value| self.leaves_unassigned(*field, value)) {
            if state.assigned.remove(field) {
                self.changed(&state);
            }
        } else {
            state.assigned.insert(*field);
        }
        // A value that holds the receiver publishes it once it is stored.
        if value.is_some_and(|value| holds_receiver(self.functions, value)) {
            self.publish(&mut state);
            self.hold(&mut state);
        }
        Some(state)
    }
}

fn literal_true(expression: &Expr) -> bool {
    typeudon_hir::completion_flow::normal_boolean_literal(expression) == Some(true)
}
