//! What may change behind the checker's back, and the narrowed reads that stay although they
//! may hold another kind than their type says, which are refused.
//!
//! The checker does follow the direct assignments of a function, so only a write it cannot see
//! makes a narrowing stale: one by a function that is called, by a suspension or host code, or
//! a store that names the place otherwise than the read does (another reference, a callback).
//! Why by the reference of the checker and not by the lowered place: the HIR no longer tells an
//! alias from the name it copies, nor a callback from the function it is lowered into. Each
//! counts from where it runs until a test or an assignment narrows the place again (`flow`).
mod destroyed;
mod flow;
mod method_presence;
mod stops;

use self::destroyed::Unity;
use self::flow::{Reading, Walk};
use self::method_presence::Methods;
pub(super) use self::method_presence::partial;
use self::stops::Stops;
use super::{Facts, Widener};
use crate::effects::{Action, Analysis, Effects, Kinds, Reads as Storage, Reference, action};
use crate::hir::{
    visit_mut::{self, VisitMut},
    *,
};
use crate::object_writes::{self, ObjectWrites};
use typeudon_hir::actions::waits;
use typeudon_hir::completion_flow::jumps_out;
use typeudon_hir::{HashMap, HashSet, Unsupported};

/// The reads of a program whose value may have changed since the test or assignment that
/// narrowed it.
pub(super) struct Changes {
    stale: HashSet<ExprId>,
    methods: Methods,
    /// The reads that rely on a Unity object which may have been destroyed during an `await`.
    destroyed: HashSet<ExprId>,
    /// The narrowed reads of an element or a field that give the union they are declared as.
    pub(super) unwrapped: HashSet<ExprId>,
}

/// The functions of `program`, each after those that make the functions it captures from
/// (`Program::capture_parameters`).
fn makers_first(program: &mut Program) -> Vec<FunctionId> {
    struct Made<'a>(
        &'a HashMap<ExprId, u32>,
        FunctionId,
        HashMap<u32, Vec<FunctionId>>,
    );
    impl VisitMut for Made<'_> {
        fn expr(&mut self, expr: &mut Expr) {
            if let Some(&created) = self.0.get(&expr.id) {
                self.2.entry(created).or_default().push(self.1);
            }
            visit_mut::walk_expr(self, expr);
        }
    }
    let ids: Vec<_> = program.functions.keys().copied().collect();
    if program.capture_creations.is_empty() {
        return ids;
    }
    let mut made = Made(
        &program.capture_creations,
        FunctionId(0),
        HashMap::default(),
    );
    for function in program.functions.values_mut() {
        made.1 = function.id;
        for value in function.parameter_defaults_mut() {
            made.expr(value);
        }
        for statement in &mut function.body.statements {
            made.stmt(statement);
        }
    }
    let makers = made.2;
    let mut order = Vec::new();
    let mut seen = HashSet::default();
    let mut pending: Vec<(FunctionId, bool)> = ids.iter().map(|&id| (id, false)).collect();
    while let Some((id, ready)) = pending.pop() {
        if ready {
            order.push(id);
            continue;
        }
        if !seen.insert(id) {
            continue;
        }
        pending.push((id, true));
        for parameter in program
            .functions
            .get(&id)
            .iter()
            .flat_map(|f| &f.parameters)
        {
            if let Some(CaptureEntry::Snapshot(created)) =
                program.capture_parameters.get(&parameter.binding)
            {
                pending.extend(
                    makers
                        .get(created)
                        .into_iter()
                        .flatten()
                        .map(|&maker| (maker, false)),
                );
            }
        }
    }
    order
}

/// Invocation proposals only become proof at exact current ordinary HIR entrances.
fn invocation_entries(program: &Program, facts: &Facts) -> HashSet<BindingId> {
    if !program
        .capture_parameters
        .values()
        .any(|entry| *entry == CaptureEntry::Invocation)
    {
        return HashSet::default();
    }
    let index = typeudon_hir::flow::Index::build(program);
    let entries = typeudon_hir::call_graph::CaptureEntries::from_index(&index);
    let graph = index.project_call_graph();
    let definitions = typeudon_hir::definitions::Definitions::of(program);
    program
        .capture_parameters
        .iter()
        .filter_map(|(&binding, entry)| {
            if *entry != CaptureEntry::Invocation || definitions.assigned(binding).is_some() {
                return None;
            }
            let expected = *facts.bindings.get(&binding)?;
            if !matches!(
                expected.payload,
                Some(PayloadKind::Scalar(
                    ScalarKind::Number
                        | ScalarKind::String
                        | ScalarKind::Boolean
                        | ScalarKind::BigInt
                ))
            ) || expected.null
                || expected.undefined
            {
                return None;
            }
            let (owner, mut arguments) = entries.arguments(binding)?;
            if graph.recursive(owner) || facts.declared_in.get(&binding) != Some(&Some(owner)) {
                return None;
            }
            let mut seen = false;
            arguments
                .all(|argument| {
                    seen = true;
                    argument.is_some_and(|argument| invocation_argument(argument, expected, facts))
                })
                .then_some(binding)
                .filter(|_| seen)
        })
        .collect()
}

/// A narrowed operand still has to survive the ordinary stale-read walk at its
/// caller. Only the exact physical destination domain is established here.
fn invocation_argument(argument: &Expr, expected: ValueType, facts: &Facts) -> bool {
    use typeudon_hir::actions::direct_binding_read;
    match &argument.kind {
        ExprKind::MixedNarrow { value, to } => {
            *to == expected
                && direct_binding_read(value)
                    .and_then(|binding| facts.bindings.get(&binding))
                    .is_some_and(|declared| declared.accepts(expected))
        }
        ExprKind::Literal(literal) => literal.value_type() == expected,
        _ => {
            direct_binding_read(argument).and_then(|binding| facts.bindings.get(&binding))
                == Some(&expected)
        }
    }
}

impl Changes {
    pub(super) fn of(
        program: &mut Program,
        writes: &Analysis,
        facts: &Facts,
        signatures: &HashMap<FunctionId, Vec<ValueType>>,
    ) -> Self {
        // Why in this order: what a function captured is judged where it was made.
        let order = makers_first(program);
        let references = program.read_references.clone();
        let stops = stops::written_across(program, writes, &references);
        let built_late = built_late(program, writes, &stops, &references);
        let refined = crate::refine::analyze(program);
        let (object_writes, evaluated) = {
            let index = typeudon_hir::flow::Index::build(program);
            let escape = crate::escape::Escape::whole_program(program);
            let evaluated = crate::read_domains::selected(
                &index,
                &escape,
                writes,
                &refined,
                &program.literals.relying,
                |id, origin| {
                    program.literals.claimed.get(&id).is_some_and(|claim| {
                        claim.origin == (origin.start, origin.end)
                            && !claim.admits.is_empty()
                            && claim.admits.iter().all(|value| {
                                !matches!(value, Admitted::AnyNumber | Admitted::AnyString)
                            })
                    })
                },
            )
            .into_iter()
            .filter_map(|(id, domain)| {
                let claim = program.literals.claimed.get(&id)?;
                (claim.origin == domain.origin
                    && domain.kinds.within(writes.claimed_kinds(&claim.admits)))
                .then_some(id)
            })
            .collect();
            (
                ObjectWrites::new(program, &index, writes, escape),
                evaluated,
            )
        };
        let tested = &program.tested_types;
        let invocations = invocation_entries(program, facts);
        let raises = facts
            .has_catch
            .then(|| crate::exception_flow::analyze_unproven(program));
        let reads = Reading {
            raises: raises.as_ref(),
            object_writes: &object_writes,
            tested,
            references: &program.read_references,
            call_stores: &program.literals.call_stores,
            captured: &program.captured_narrowed_reads,
            creations: &program.capture_creations,
            captures: &program.capture_parameters,
            invocations: &invocations,
            source_parameters: &program.source_parameters,
            written_calls: &program.written_calls,
            literal_reads: &program.literals.relying,
            evaluated: &evaluated,
            fresh_record_members: &program.literals.fresh_record_members,
            claimed: &program.literals.claimed,
            narrowed_presence: &program.literals.narrowed_presence,
            predicate_values: &program.literals.predicate_values,
            tests: &program.literals.tests,
            narrowed_tests: &program.literals.narrowed_tests,
            whole_kind_tests: &program.literals.whole_kind_tests,
            unnarrowed: &program.literals.unnarrowed,
            stops: &stops,
            resumed: &program.resumed_functions,
        };
        let unity = Unity::new(
            &program.unity_reads,
            &program.captured_unity_reads,
            signatures,
        );
        let present = refined.present_values();
        let methods = Methods::new(partial(program));
        let mut walk = Walk::new(writes, facts, &built_late, reads, unity, present, methods);
        walk.module(&mut program.modules);
        for function in program.functions.values_mut() {
            walk.note_nulled(function);
        }
        for id in order {
            if let Some(function) = program.functions.get_mut(&id) {
                walk.function(function, false);
            }
        }
        // Again for each function called after a suspension, and what those call in turn.
        let mut late = HashSet::default();
        loop {
            let next: Vec<_> = walk.unity.called_late.difference(&late).copied().collect();
            if next.is_empty() {
                break;
            }
            for id in next {
                late.insert(id);
                if let Some(function) = program.functions.get_mut(&id) {
                    walk.function(function, true);
                }
            }
        }
        let replaced = std::mem::take(&mut walk.replaced);
        let methods = walk.methods;
        let (stale, destroyed) = (walk.stale, walk.unity.destroyed);
        for test in walk.whole_tests {
            program.literals.relying.remove(&test);
            program.literals.claimed.remove(&test);
        }
        let fields = unwrap(program, &replaced);
        let mut unwrapped = replaced;
        unwrapped.extend(fields.into_iter().filter(|read| stale.contains(read)));
        Self {
            stale,
            methods,
            destroyed,
            unwrapped,
        }
    }

    /// What `read` in `function` is called, when its value may have changed behind a narrowing.
    pub(super) fn changed(&self, read: &Expr) -> Option<&'static str> {
        let what = match &read.kind {
            ExprKind::Local(_) => "a variable",
            ExprKind::Module(_) => "a module variable",
            ExprKind::Get {
                target: FieldTarget::Object { .. } | FieldTarget::Behavior(_),
                ..
            } => "a field",
            ExprKind::Index(_) => "an element",
            _ => "a value",
        };
        self.stale.contains(&read.id).then_some(what)
    }
}

/// Reads each of the `replaced` elements as the union it is, and each of
/// `narrowed_field_reads` as the union it is wherever it is: the walk only judges whether what
/// such a read gives may be of another kind. Returns those field reads.
fn unwrap(program: &mut Program, replaced: &HashSet<ExprId>) -> Vec<ExprId> {
    let mut unwrap = Unwrap {
        replaced,
        narrowed_fields: &program.narrowed_field_reads.clone(),
        renamed: Vec::new(),
    };
    visit_mut::program(&mut unwrap, program);
    let mut fields = Vec::new();
    // Why renamed: what the lowering records of the read may name the node taken off.
    for &(old, new) in &unwrap.renamed {
        if unwrap.narrowed_fields.contains(&new) {
            fields.push(new);
        }
        for set in [&mut program.present_exprs, &mut program.absent_exprs] {
            if set.remove(&old) {
                set.insert(new);
            }
        }
    }
    fields
}

struct Unwrap<'a> {
    replaced: &'a HashSet<ExprId>,
    narrowed_fields: &'a HashSet<ExprId>,
    renamed: Vec<(ExprId, ExprId)>,
}

impl VisitMut for Unwrap<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        visit_mut::walk_expr(self, expr);
        if let ExprKind::MixedNarrow { value, .. } = &mut expr.kind
            && (self.replaced.contains(&value.id) || self.narrowed_fields.contains(&value.id))
        {
            let inner = std::mem::replace(&mut value.kind, ExprKind::This);
            self.renamed.push((expr.id, value.id));
            expr.id = value.id;
            expr.kind = inner;
        }
    }
}

/// The fields a constructor that calls something writes on its object: it runs on after an
/// async function it called suspends, so an `await` there lets these writes in.
fn built_late(
    program: &mut Program,
    writes: &Analysis,
    stops: &Stops,
    references: &HashMap<ExprId, u64>,
) -> HashSet<FieldId> {
    let mut built_late = HashSet::default();
    for function in program.functions.values_mut() {
        if function.kind != CallableKind::Constructor {
            continue;
        }
        let mut collect = Collect::new(writes, stops, references);
        // Why the field initialisers: a constructor runs them too.
        for field in function.object_fields.iter_mut().flatten() {
            if let Some(value) = &mut field.initializer {
                collect.expr(value);
            }
        }
        for value in function.parameter_defaults_mut() {
            collect.expr(value);
        }
        for statement in &mut function.body.statements {
            collect.stmt(statement);
        }
        if collect.calls.runs_code
            && let Some(effects) = writes.get(function.id)
        {
            built_late.extend(effects.own.iter().copied());
        }
    }
    built_late
}

pub(super) fn refuse(program: &mut Program, widener: &Widener<'_>) -> Result<(), Unsupported> {
    widener.changes.methods.refuse(program)?;
    let mut destroyed = destroyed::First {
        reads: &widener.changes.destroyed,
        found: None,
    };
    let mut reads = Reads {
        literal_reads: &program.literals.relying,
        predicate_values: &program.literals.predicate_values,
        widener,
        found: None,
        outdated: Vec::new(),
        unfollowed: Vec::new(),
    };
    for declaration in &mut program.modules {
        reads.expr(&mut declaration.initializer);
    }
    for function in program.functions.values_mut() {
        if reads.found.is_none() {
            for value in function.parameter_defaults_mut() {
                destroyed.expr(value);
            }
            for statement in &mut function.body.statements {
                destroyed.stmt(statement);
            }
            if let Some(origin) = destroyed.found {
                return Err(destroyed::refusal(origin));
            }
        }
        for value in function.parameter_defaults_mut() {
            reads.expr(value);
        }
        for statement in &mut function.body.statements {
            reads.stmt(statement);
        }
    }
    let Reads {
        found,
        outdated,
        unfollowed,
        ..
    } = reads;
    // Why alone: reading a host member may run any code of the program as far as the walk knows,
    // and a compound assignment that relies on one is lowered with a read of its own. Without that
    // reliance the reads after it may be current.
    program.literals.outdated = if unfollowed.is_empty() {
        outdated
    } else {
        unfollowed
    };
    found.map_or(Ok(()), |found| Err(found.refusal()))
}

/// A read whose narrowing may no longer hold, and what takes it.
enum Outdated {
    /// What a type predicate compares with.
    Predicate(Origin),
    /// A read used at the type it was narrowed to. `literals`: it is typed by the literals left.
    Read {
        origin: Origin,
        what: &'static str,
        literals: bool,
    },
}

impl Outdated {
    fn refusal(self) -> Unsupported {
        match self {
            Self::Predicate(origin) => Unsupported {
                shapes: Vec::new(),
                reason:
                    "TypeScript infers a type predicate from a comparison with this value, but it \
                         may have changed since a test or an assignment narrowed \
                         it, so the predicate may not hold: compare with a `const` copy made \
                         after the change"
                        .to_string(),
                ask: None,
                origin,
            },
            Self::Read {
                origin,
                what,
                literals,
            } => {
                // Why another remedy for literals: a `const` copy keeps the narrowed literals.
                let remedy = if literals {
                    "test it again after the change, or read it into a `const` before the change and use the `const`"
                } else {
                    "copy it into a `const` and test and use the `const`"
                };
                Unsupported {
                    shapes: Vec::new(),
                    reason: format!(
                        "{what} is used at the type a test or an assignment narrowed it to, but it \
                         may have changed since: {remedy}"
                    ),
                    ask: None,
                    origin,
                }
            }
        }
    }
}

/// What a stretch of code may change that the checker does not see.
#[derive(Clone, Default, PartialEq)]
struct Calls {
    hidden: Effects,
    /// Keep the callee and call site of every remaining hidden field write. A join with
    /// even one unproved writer must still invalidate a narrowed receiver.
    writers: HashSet<(FieldId, FunctionId, ExprId)>,
    /// Whether it calls, constructs or waits, which may run a closure that assigns a local.
    runs_code: bool,
    /// Whether it waits, which lets the rest of its caller run.
    suspends: bool,
    /// What it changes by itself. Why apart from `hidden`: the checker follows the stores of
    /// a place, so only what reads storage, and what moves or replaces elements, takes these in.
    direct: Effects,
    /// The fields and variables it stores into, each with the reference of the checker the
    /// store was written as and, for a plain object-field store through a local, that receiver.
    stores: HashSet<Stored>,
}

/// A direct store: what it writes, the checker's reference for it, the kinds stored, and the
/// local receiver of a plain object-field store when the shared write proof can inspect it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Stored {
    written: Written,
    reference: Option<u64>,
    kinds: Kinds,
    receiver: Option<BindingId>,
    /// Whether the checker leaves the store out of the flow of all that runs after it.
    unfollowed: bool,
}

/// What a store writes, whatever object it is of.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Written {
    Field(FieldId),
    Local(BindingId),
    Module(BindingId),
}

impl Written {
    fn by(place: &Place) -> Option<Self> {
        match place {
            Place::Local(binding) => Some(Self::Local(*binding)),
            Place::Module(binding) => Some(Self::Module(*binding)),
            Place::Field {
                target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                ..
            } => Some(Self::Field(*field)),
            Place::Field { .. } | Place::Index { .. } => None,
        }
    }
}

impl Calls {
    /// Whether it may have written something that outlives an activation.
    fn wrote(&self) -> bool {
        self.hidden.writes_storage() || self.direct.writes_storage()
    }

    /// Whether it may have run code whose writes are not known.
    fn unnamed(&self) -> bool {
        [&self.hidden, &self.direct]
            .iter()
            .any(|effects| effects.unnamed || effects.unknown)
    }

    /// Whether it may have run, written or waited at all.
    fn any(&self) -> bool {
        self.runs_code || self.suspends || self.wrote() || !self.stores.is_empty()
    }

    /// Whether it may itself have put another element in place or moved the elements, which the
    /// checker does not follow through another name.
    fn moved_elements(&self) -> bool {
        self.direct.arrays || self.direct.resizes.any()
    }

    /// Whether an element of `array` may be of another kind than `keeps`, or gone.
    fn replaced_element(
        &self,
        array: &Expr,
        index: Option<u64>,
        keeps: Kinds,
        present: bool,
    ) -> bool {
        let array = Reference::array(array);
        let effects = [&self.hidden, &self.direct];
        let shrunk = self.hidden.shrinks || self.direct.shrinks;
        effects.iter().any(|effects| {
            effects.elements.may_replace(array.as_ref(), index, keeps, present)
                // Why not every resize: a store that grows an array takes no element away.
                || shrunk
                    && array
                        .as_ref()
                        .map_or(effects.resizes.any(), |array| effects.resizes.may(array))
        })
    }

    /// Whether it may have changed an answer that rests on `reads`.
    fn may_change(&self, writes: &Analysis, reads: &Storage) -> bool {
        if reads.unknown {
            return self.wrote();
        }
        writes.may_change(&self.hidden, reads) || writes.may_change(&self.direct, reads)
    }

    /// What a stretch of other code may have changed while a generator was stopped.
    fn others_ran() -> Self {
        let mut calls = Self {
            runs_code: true,
            suspends: true,
            ..Self::default()
        };
        calls.hidden.unnamed = true;
        calls.direct.arrays = true;
        calls.direct.elements.any = true;
        calls
    }

    fn join(&mut self, other: &Self) {
        self.hidden.union(&other.hidden);
        self.writers.extend(&other.writers);
        self.runs_code |= other.runs_code;
        self.suspends |= other.suspends;
        self.direct.union(&other.direct);
        self.stores.extend(&other.stores);
    }

    /// The same, where the checker drops every narrowing made here once it is over.
    fn unfollowed(mut self) -> Self {
        self.stores = self
            .stores
            .into_iter()
            .map(|store| Stored {
                unfollowed: true,
                ..store
            })
            .collect();
        self
    }

    /// Whether it stores `written` by another reference than `reference`, which the checker
    /// therefore does not follow, or where it follows no store. Without a `reference` any store of it counts. Why not a store
    /// of a local that no reference names: the lowering makes those of its own temporaries (the
    /// object an optional chain reads through), and no other name reaches a local. A store of
    /// a value of `keeps` leaves what a narrowing to them says.
    fn overwrote_with(
        &self,
        written: Written,
        reference: Option<u64>,
        keeps: Kinds,
        mut misses: impl FnMut(Option<BindingId>) -> bool,
    ) -> bool {
        self.stores.iter().any(|store| {
            !misses(store.receiver)
                && store.written == written
                && !store.kinds.within(keeps)
                && (store.unfollowed
                    || (reference.is_none() || store.reference != reference)
                        && !(store.reference.is_none() && matches!(written, Written::Local(_))))
        })
    }

    fn overwrote(&self, written: Written, reference: Option<u64>, keeps: Kinds) -> bool {
        self.overwrote_with(written, reference, keeps, |_| false)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Transfer {
    Normal,
    /// Cleanup may run on a return or jump as well as a throw.
    Abrupt,
    /// Only language exceptions reach a catch.
    Exceptional,
}

struct Collect<'a> {
    writes: &'a Analysis,
    raises: Option<&'a crate::exception_flow::Analysis>,
    stops: &'a Stops,
    references: &'a HashMap<ExprId, u64>,
    object_writes: Option<&'a ObjectWrites>,
    calls: Calls,
    transfer: Transfer,
}

impl VisitMut for Collect<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        self.node(expr);
        visit_mut::walk_expr(self, expr);
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant);
                for case in cases {
                    if let Some(test) = &mut case.test {
                        let changed = self.case_test(test);
                        self.calls.join(&changed);
                    }
                    for statement in &mut case.body {
                        self.stmt(statement);
                    }
                }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => self.try_statement(body, catch.as_mut(), finalizer.as_mut()),
            StmtKind::Block(_)
            | StmtKind::Declare(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Return(_)
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Throw(_) => visit_mut::walk_stmt(self, stmt),
        }
    }
}

impl<'a> Collect<'a> {
    fn new(writes: &'a Analysis, stops: &'a Stops, references: &'a HashMap<ExprId, u64>) -> Self {
        Self {
            writes,
            raises: None,
            stops,
            references,
            object_writes: None,
            calls: Calls::default(),
            transfer: Transfer::Normal,
        }
    }

    fn with_raises(mut self, raises: Option<&'a crate::exception_flow::Analysis>) -> Self {
        self.raises = raises;
        self
    }

    fn may_raise(&self, block: &Block) -> bool {
        self.raises.is_none_or(|raises| raises.block(block))
    }

    fn with_object_writes(mut self, object_writes: &'a ObjectWrites) -> Self {
        self.object_writes = Some(object_writes);
        self
    }

    /// What evaluating the `case` test `test` may change. Why unfollowed: the checker enters
    /// every test and every body from before the first test.
    fn case_test(&self, test: &mut Expr) -> Calls {
        self.unfollowed(|collect| collect.expr(test))
    }

    /// What `block` may change where the checker follows no store in it to where control goes.
    fn unfollowed_block(&self, block: &mut Block) -> Calls {
        self.unfollowed(|collect| collect.block(block))
    }

    fn unfollowed(&self, walk: impl FnOnce(&mut Self)) -> Calls {
        self.apart(self.transfer, walk).unfollowed()
    }

    /// What `block` may have changed before a throw, return or jump runs cleanup.
    fn abrupt_from(&self, block: &mut Block) -> Calls {
        self.apart(Transfer::Abrupt, |collect| collect.block(block))
    }

    fn exceptional_from(&self, block: &mut Block) -> Calls {
        self.apart(Transfer::Exceptional, |collect| collect.block(block))
    }

    fn apart(&self, transfer: Transfer, walk: impl FnOnce(&mut Self)) -> Calls {
        let mut collect = Self {
            calls: Calls::default(),
            transfer,
            ..*self
        };
        walk(&mut collect);
        collect.calls
    }

    fn block(&mut self, block: &mut Block) {
        self.statements(&mut block.statements);
    }

    fn statements(&mut self, statements: &mut [Stmt]) {
        for statement in statements {
            self.stmt(statement);
        }
    }

    /// Takes a `try` on every way out of it. The checker follows its stores but on two of them:
    /// a `break` or `continue` goes straight to where it leads, past the `finally` it runs, and
    /// a throw may lose the stores of the body and the `catch`. Why also past a `finally`: the
    /// checker takes them out of it from its end and its assignments, not from where it throws.
    fn try_statement(
        &mut self,
        body: &mut Block,
        catch: Option<&mut Block>,
        finalizer: Option<&mut Block>,
    ) {
        let caught = catch.is_some();
        let mut parts: Vec<_> = std::iter::once(body).chain(catch).collect();
        let jumped = parts.iter().any(|part| jumps_out(&part.statements));
        // A quiet cleanup cannot originate a throw that leaves the preceding assignments out
        // of the checker's flow. Keep the existing conservative treatment of a caught route,
        // of cleanup that can itself raise, and of the other abrupt routes into a finalizer.
        let follows = self.transfer == Transfer::Exceptional
            && !caught
            && !jumped
            && finalizer.as_ref().is_some_and(|cleanup| {
                !self.may_raise(cleanup)
                    && typeudon_hir::completion_flow::sequence(&cleanup.statements)
                        == typeudon_hir::completion_flow::NORMAL
            });
        for (at, part) in parts.iter_mut().enumerate() {
            if self.transfer != Transfer::Normal && !follows {
                let changed = self.unfollowed_block(part);
                self.calls.join(&changed);
                continue;
            }
            // A throw out of the body enters the `catch`, and any the `finally`.
            if self.transfer == Transfer::Normal && (finalizer.is_some() || caught && at == 0) {
                let changed = self.abrupt_from(part);
                self.calls.join(&changed);
            }
            self.block(part);
        }
        match finalizer {
            Some(finalizer) if jumped => {
                let changed = self.unfollowed_block(finalizer);
                self.calls.join(&changed);
            }
            Some(finalizer) => self.block(finalizer),
            None => {}
        }
    }

    /// Adds what evaluating `expr` itself, apart from its operands, may change, as `effects`
    /// answers it, with what only this walk keeps: the reference a store was written as.
    fn node(&mut self, expr: &Expr) {
        if let Some(written) = self.stops.get(&expr.id) {
            self.calls.join(written);
        }
        self.calls.suspends |= waits(expr);
        // Why with the constructors: a `new` of an object laid out from literals runs no code.
        if let Action::Enter(function, edge) = self.writes.action(expr) {
            self.calls.runs_code = true;
            let mut body = Effects::default();
            self.writes.enter(&mut body, function, edge);
            if let Some(fresh) = self
                .object_writes
                .and_then(|object_writes| object_writes.fresh_fields(function))
            {
                body.fields.retain(|field| !fresh.contains(field));
            }
            // These complete replacements retain their supplied value domain.
            if let Some(object_writes) = self.object_writes {
                for &field in &body.fields {
                    if let Some(argument) = object_writes.stored_argument(expr, field) {
                        let actual = self.writes.kinds(argument);
                        if let Some(stored) =
                            body.stored.get_mut(&crate::effects::Slot::Field(field))
                            && actual.within(*stored)
                        {
                            *stored = actual;
                        }
                    }
                }
            }
            self.calls
                .writers
                .extend(body.fields.iter().map(|&field| (field, function, expr.id)));
            self.calls.hidden.union(&body);
            return;
        }
        let own = self.writes.node(expr);
        if own.unknown || own.unnamed {
            self.calls.runs_code = true;
            self.calls.hidden.unnamed = true;
        }
        self.calls.direct.union(&own);
        if let Action::Write(target) = action(expr)
            && let Some(written) = Written::by(target)
        {
            let by = self.references.get(&expr.id).copied();
            let kinds = self.writes.stored_kinds(expr);
            let receiver = match &expr.kind {
                ExprKind::Assign {
                    operator,
                    target,
                    value,
                } => object_writes::direct_write_receiver(*operator, target, value),
                _ => None,
            };
            self.calls.stores.insert(Stored {
                written,
                reference: by,
                kinds,
                receiver,
                unfollowed: false,
            });
        }
    }
}

struct Reads<'a, 'w> {
    literal_reads: &'a HashSet<ExprId>,
    predicate_values: &'a HashSet<ExprId>,
    widener: &'a Widener<'w>,
    /// The first of them.
    found: Option<Outdated>,
    /// See `LiteralReads::outdated`.
    outdated: Vec<Origin>,
    /// Those of them that read a host member, which the walk follows no narrowing of.
    unfollowed: Vec<Origin>,
}

impl Reads<'_, '_> {
    fn record(&mut self, read: Origin, found: Outdated) {
        self.outdated.push(read);
        self.found.get_or_insert(found);
    }
}

impl VisitMut for Reads<'_, '_> {
    fn expr(&mut self, expr: &mut Expr) {
        let origin = expr.origin;
        if self.predicate_values.contains(&expr.id) && self.widener.changes.changed(expr).is_some()
        {
            self.record(origin, Outdated::Predicate(origin));
        }
        if self.literal_reads.contains(&expr.id)
            && let Some(what) = self.widener.changes.changed(expr)
        {
            if matches!(
                expr.kind,
                ExprKind::Get {
                    target: FieldTarget::Native(NativeMember::External(_)),
                    ..
                }
            ) {
                self.unfollowed.push(origin);
            }
            let literals = true;
            self.record(
                origin,
                Outdated::Read {
                    origin,
                    what,
                    literals,
                },
            );
        }
        if let Some(value) = expr.narrowed_value()
            && let Some(what) = self.widener.changes.changed(value)
        {
            let read = value.origin;
            let literals = false;
            self.record(
                read,
                Outdated::Read {
                    origin,
                    what,
                    literals,
                },
            );
        }
        visit_mut::walk_expr(self, expr);
    }
}
