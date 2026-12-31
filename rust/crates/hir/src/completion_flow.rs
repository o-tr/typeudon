//! Completion-set algebra over statements: how control can leave a sequence.
use crate::constant::{literal_equals_nothing, number_key};
use crate::*;
use std::cell::RefCell;

mod domains;
use domains::Domains;
pub use domains::ascii::ascii_strings;
pub use domains::{
    Elements, ReturnSources, ValueSources, direct_parameter_sources, direct_return_sources,
    direct_return_sources_matching,
};

// Completion sets establish absence of normal fallthrough, not termination.
// Loops consume their own break/continue completions. An unconditional backedge
// has no normal exit, but does not claim termination or a returned value.
pub const NORMAL: u8 = 1;
const RETURN: u8 = 2;
const THROW: u8 = 4;
const BREAK: u8 = 8;
const CONTINUE: u8 = 16;

/// An abrupt finalizer replaces the pending completion. Only its normal paths
/// let a pending completion resume; its own abrupt outcomes always escape.
pub fn through_finally<T>(
    pending: T,
    abrupt_cleanup: T,
    cleanup_falls_through: bool,
    join: impl FnOnce(T, T) -> T,
) -> T {
    if cleanup_falls_through {
        join(pending, abrupt_cleanup)
    } else {
        abrupt_cleanup
    }
}

/// State carried by each kind of abrupt completion. A finalizer runs separately on the
/// paths pending at its entry. Its normal outcome resumes that same completion; its
/// abrupt outcomes belong to the enclosing walk, not to the pending completion.
#[derive(Clone)]
pub struct AbruptStates<T> {
    pub breaks: Option<T>,
    pub continues: Option<T>,
    pub returns: Option<T>,
    pub throws: Option<T>,
}
impl<T> Default for AbruptStates<T> {
    fn default() -> Self {
        Self {
            breaks: None,
            continues: None,
            returns: None,
            throws: None,
        }
    }
}
impl<T> AbruptStates<T> {
    /// Join pending completions by their own target, never into a normal path.
    pub fn merge_with(&mut self, other: Self, join: impl Fn(Option<T>, Option<T>) -> Option<T>) {
        self.breaks = join(self.breaks.take(), other.breaks);
        self.continues = join(self.continues.take(), other.continues);
        self.returns = join(self.returns.take(), other.returns);
        self.throws = join(self.throws.take(), other.throws);
    }

    /// A conservative common entrance for cleanup that may be reached from any completion.
    pub fn joined_with(
        &self,
        normal: Option<T>,
        join: impl Fn(Option<T>, Option<T>) -> Option<T>,
    ) -> Option<T>
    where
        T: Clone,
    {
        [
            self.breaks.clone(),
            self.continues.clone(),
            self.returns.clone(),
            self.throws.clone(),
        ]
        .into_iter()
        .fold(normal, join)
    }

    pub fn through_finalizer(self, mut normal: impl FnMut(T) -> Option<T>) -> Self {
        Self {
            breaks: self.breaks.and_then(&mut normal),
            continues: self.continues.and_then(&mut normal),
            returns: self.returns.and_then(&mut normal),
            throws: self.throws.and_then(normal),
        }
    }
}

/// The actual exits and backedge of one abstract loop iteration. The consumer owns
/// its state and the ordered test/body/update; this algebra owns convergence and
/// the fact that the first entrance is always among the possible loop heads.
pub struct LoopIteration<T> {
    pub test_exit: Option<T>,
    pub backedge: Option<T>,
    pub breaks: Option<T>,
}

/// What one abstract walk of a `switch` says of its states. The walk owns the state and what a
/// comparison tells it; `switch_paths` and `switch_exit` own which states reach which body.
pub trait SwitchWalk {
    type State: Clone;

    fn cases(&self) -> &[SwitchCase];

    /// The state after the test of `case` ran.
    fn test(&mut self, case: usize, state: Option<Self::State>) -> Option<Self::State>;

    /// Narrows, once every test was walked, the state at each test to what holds where that test
    /// matched, and `missed` to what holds where none did. `matched` has nothing at the `default`.
    fn select(&mut self, _matched: &mut [Option<Self::State>], _missed: &mut Option<Self::State>) {}

    /// The state at the end of the body of `case`.
    fn body(&mut self, case: usize, state: Option<Self::State>) -> Option<Self::State>;

    fn join(&self, left: Option<Self::State>, right: Option<Self::State>) -> Option<Self::State>;
}

/// Walks every body of a `switch` from the states that reach it, and answers the state that runs
/// off the end of the last one or matches no case. The tests run in order up to the first that
/// matches, so a case is entered from the tests before it and its own, or by falling through;
/// `default` from all of them, wherever it is written. A `break` is the business of `switch_exit`.
pub fn switch_paths<W: SwitchWalk>(walk: &mut W, entry: Option<W::State>) -> Option<W::State> {
    let count = walk.cases().len();
    let default = walk.cases().iter().position(|case| case.test.is_none());
    let mut missed = entry;
    let mut entries = Vec::with_capacity(count);
    for case in 0..count {
        entries.push(if Some(case) == default {
            None
        } else {
            missed = walk.test(case, missed);
            missed.clone()
        });
    }
    walk.select(&mut entries, &mut missed);
    if let Some(default) = default {
        entries[default] = missed.take();
    }
    let mut fallen = None;
    for (case, entry) in entries.into_iter().enumerate() {
        let entry = walk.join(entry, fallen);
        fallen = walk.body(case, entry);
    }
    walk.join(fallen, missed)
}

/// The state after a `switch`: `switch_paths` and every `break` of its bodies, which `breaks`
/// collects. A `continue` belongs to the loop around it, and a `return` or `throw` to the walk
/// outside it.
pub fn switch_exit<W: SwitchWalk>(
    walk: &mut W,
    entry: Option<W::State>,
    breaks: fn(&mut W) -> &mut Option<W::State>,
) -> Option<W::State> {
    let outer = breaks(walk).take();
    let end = switch_paths(walk, entry);
    let left = std::mem::replace(breaks(walk), outer);
    walk.join(end, left)
}

pub fn loop_fixed_point<T: Clone + PartialEq>(
    entry: Option<T>,
    mut iteration: impl FnMut(Option<T>) -> LoopIteration<T>,
    join: impl Fn(Option<T>, Option<T>) -> Option<T>,
) -> Option<T> {
    let mut head = entry.clone();
    loop {
        let edges = iteration(head.clone());
        let lowered = join(entry.clone(), edges.backedge);
        if lowered == head {
            return join(edges.test_exit, edges.breaks);
        }
        head = lowered;
    }
}

pub fn sequence(statements: &[Stmt]) -> u8 {
    Flow {
        nonreturning: &HashSet::default(),
        assumed_ends: &HashSet::default(),
        dead_ends: None,
        domains: &Domains::default(),
        passes: None,
    }
    .sequence(statements)
}

/// Whether the sequence leaves by `throw` or not at all: no path falls through, returns or jumps.
pub fn only_throws(statements: &[Stmt]) -> bool {
    sequence(statements) & !THROW == 0
}

/// The same completion algebra, optionally using established call completions.
/// An assumed end inserted by the frontend is not evidence of its own premise.
struct Flow<'a> {
    nonreturning: &'a HashSet<FunctionId>,
    assumed_ends: &'a HashSet<StmtId>,
    dead_ends: Option<DeadStatements<'a>>,
    domains: &'a Domains,
    // A premise of `may_end_without`: a path ends where it evaluates such an expression.
    passes: Option<&'a dyn Fn(&Expr) -> bool>,
}
#[derive(Clone, Copy)]
enum DeadStatements<'a> {
    All(&'a RefCell<HashSet<StmtId>>),
    ProvenIfArms(&'a RefCell<HashSet<StmtId>>),
}

/// Whether a value of the discriminant may match no case, given the cases `switch_entries` found
/// it can enter.
fn may_miss(cases: &[SwitchCase], entries: Option<&HashSet<usize>>) -> bool {
    entries.map_or_else(
        || cases.iter().all(|case| case.test.is_some()),
        |entries| entries.contains(&cases.len()),
    )
}

/// The `switch` statements that have no `default` and still enter a case for every value the
/// program's writes can give the discriminant, and whether some other has none. Without
/// `sources`, a field, a module binding or an array element can hold anything. Why not the checked type: a write through a call
/// or an alias can leave a narrowing stale.
pub fn exhaustive_switches<'p>(
    program: &'p Program,
    sources: Option<&dyn ValueSources<'p>>,
) -> (HashSet<StmtId>, bool) {
    struct Exhaustive<'p, 's> {
        program: &'p Program,
        sources: Option<&'s dyn ValueSources<'p>>,
        // Solved for the first `switch` that needs it.
        domains: Option<Domains>,
        found: HashSet<StmtId>,
        unproved: bool,
    }
    impl visit::Visit for Exhaustive<'_, '_> {
        fn stmt(&mut self, statement: &Stmt) {
            if let StmtKind::Switch {
                discriminant,
                cases,
            } = &statement.kind
                && cases.iter().all(|case| case.test.is_some())
            {
                let domains = self
                    .domains
                    .get_or_insert_with(|| domains::solve(self.program, self.sources));
                let entries = switch_entries(discriminant, cases, domains);
                if may_miss(cases, entries.as_ref()) {
                    self.unproved = true;
                } else {
                    self.found.insert(statement.id);
                }
            }
            visit::walk_stmt(self, statement);
        }
    }
    let mut exhaustive = Exhaustive {
        program,
        sources,
        domains: None,
        found: HashSet::default(),
        unproved: false,
    };
    for function in program.functions.values() {
        visit::function(&mut exhaustive, function);
    }
    (exhaustive.found, exhaustive.unproved)
}

/// The exact normal value of an evaluated HIR Boolean literal, not of its source type.
pub fn normal_boolean_literal(expression: &Expr) -> Option<bool> {
    match &expression.kind {
        ExprKind::Literal(Literal::Boolean(value)) => Some(*value),
        _ => None,
    }
}

impl Flow<'_> {
    fn sequence(&self, statements: &[Stmt]) -> u8 {
        let mut exits = NORMAL;
        for statement in statements {
            if exits & NORMAL != 0 {
                exits = (exits & !NORMAL) | self.completion(statement);
            } else {
                self.mark_dead(statement);
            }
        }
        exits
    }
    fn mark_dead(&self, statement: &Stmt) {
        self.record_dead(statement, false);
    }

    fn record_dead(&self, statement: &Stmt, literal_if_arm: bool) {
        let dead = match self.dead_ends {
            Some(DeadStatements::All(dead)) => dead,
            Some(DeadStatements::ProvenIfArms(dead)) if literal_if_arm => dead,
            _ => return,
        };
        struct Ends<'a> {
            dead: &'a mut HashSet<StmtId>,
        }
        impl visit::Visit for Ends<'_> {
            fn stmt(&mut self, statement: &Stmt) {
                self.dead.insert(statement.id);
                visit::walk_stmt(self, statement);
            }
        }
        let mut dead = dead.borrow_mut();
        let mut ends = Ends { dead: &mut dead };
        visit::Visit::stmt(&mut ends, statement);
    }

    fn diverges(&self, expression: &Expr) -> bool {
        self.passes.is_some_and(|passes| passes(expression))
            || calls_one_of(expression, |function| self.nonreturning.contains(&function))
    }
    fn completion(&self, statement: &Stmt) -> u8 {
        if self.assumed_ends.contains(&statement.id) {
            // The original code may complete in any way, not just fall through.
            return NORMAL | RETURN | THROW | BREAK | CONTINUE;
        }
        match &statement.kind {
            StmtKind::Eval(expression) if self.diverges(expression) => THROW,
            StmtKind::Return(Some(expression)) if self.diverges(expression) => THROW,
            StmtKind::Return(_) => RETURN,
            StmtKind::Throw(_) => THROW,
            StmtKind::Break => BREAK,
            StmtKind::Continue => CONTINUE,
            StmtKind::Block(block) => self.sequence(&block.statements),
            StmtKind::While { test, body } => self.loop_completion(body, Some(test), false),
            StmtKind::DoWhile { body, test } => self.loop_completion(body, Some(test), true),
            StmtKind::For { test, body, .. } => self.loop_completion(body, test.as_ref(), false),
            StmtKind::ForOf { body, .. } => NORMAL | (self.completion(body) & (RETURN | THROW)),
            StmtKind::If { test, yes, no } => {
                if self.diverges(test) {
                    self.mark_dead(yes);
                    if let Some(no) = no {
                        self.mark_dead(no);
                    }
                    return THROW;
                }
                match normal_boolean_literal(test) {
                    Some(true) => {
                        if let Some(no) = no {
                            self.record_dead(no, true);
                        }
                        self.completion(yes)
                    }
                    Some(false) => {
                        self.record_dead(yes, true);
                        no.as_ref().map_or(NORMAL, |no| self.completion(no))
                    }
                    None => {
                        self.completion(yes) | no.as_ref().map_or(NORMAL, |no| self.completion(no))
                    }
                }
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                let entries = switch_entries(discriminant, cases, self.domains);
                let unmatched = may_miss(cases, entries.as_ref());
                let mut exits = if unmatched { NORMAL } else { 0 };
                let mut fallthrough = false;
                for (index, case) in cases.iter().enumerate() {
                    if fallthrough
                        || entries
                            .as_ref()
                            .is_none_or(|entries| entries.contains(&index))
                    {
                        let own = self.sequence(&case.body);
                        exits |= own & !NORMAL;
                        fallthrough = own & NORMAL != 0;
                    } else {
                        for statement in &case.body {
                            self.mark_dead(statement);
                        }
                    }
                }
                if fallthrough {
                    exits |= NORMAL;
                }
                (exits & !BREAK) | if exits & BREAK != 0 { NORMAL } else { 0 }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                let mut exits = self.sequence(&body.statements);
                if let Some(catch) = catch {
                    // An expression may throw through a project call, even when no
                    // explicit Throw appears in the body. Include catch conservatively.
                    exits = (exits & !THROW) | self.sequence(&catch.statements);
                }
                if let Some(finalizer) = finalizer {
                    let cleanup = self.sequence(&finalizer.statements);
                    exits = through_finally(
                        exits,
                        cleanup & !NORMAL,
                        cleanup & NORMAL != 0,
                        |pending, abrupt| pending | abrupt,
                    );
                }
                exits
            }
            _ => NORMAL,
        }
    }
    fn loop_completion(&self, body: &Stmt, test: Option<&Expr>, enters_once: bool) -> u8 {
        let constant = match test.map(|test| &test.kind) {
            None => Some(true),
            Some(ExprKind::Literal(Literal::Boolean(value))) => Some(*value),
            _ => None,
        };
        if !enters_once && constant == Some(false) {
            self.mark_dead(body);
            return NORMAL;
        }
        let exits = self.completion(body);
        let normal = exits & BREAK != 0
            || (constant != Some(true) && (!enters_once || exits & (NORMAL | CONTINUE) != 0));
        (exits & (RETURN | THROW)) | if normal { NORMAL } else { 0 }
    }
}

/// Finite normal results of a runtime expression, independent of any source type.
fn finite_values(expression: &Expr, values: &mut Vec<Literal>, domains: &Domains) -> Option<()> {
    let start = values.len();
    every_value(expression, values, domains)?;
    // Why not left to the writes: a set holds what its node holds anywhere, and a test in front
    // of this expression may rule `null` or `undefined` out.
    let not_undefined = domains.not_undefined.contains(&expression.id);
    let not_null = domains.not_null.contains(&expression.id);
    if not_undefined || not_null {
        let found = values.split_off(start);
        values.extend(found.into_iter().filter(|value| match value {
            Literal::Undefined => !not_undefined,
            Literal::Null => !not_null,
            _ => true,
        }));
    }
    Some(())
}

fn every_value(expression: &Expr, values: &mut Vec<Literal>, domains: &Domains) -> Option<()> {
    match &expression.kind {
        ExprKind::Literal(literal) => values.push(literal.clone()),
        ExprKind::ViewIs { .. }
        | ExprKind::Unary {
            operator: UnaryOperator::LogicalNot,
            ..
        }
        | ExprKind::Binary {
            operator:
                BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::Equality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictEquality
                | BinaryOperator::StrictInequality,
            ..
        } => {
            values.extend([Literal::Boolean(false), Literal::Boolean(true)]);
        }
        ExprKind::Conditional { yes, no, .. } => {
            finite_values(yes, values, domains)?;
            finite_values(no, values, domains)?;
        }
        // Either side is the value, whatever the operator tests.
        ExprKind::Logical {
            operator: LogicalOperator::Coalesce,
            left,
            right,
        } => {
            let first = values.len();
            finite_values(left, values, domains)?;
            let mut kept = values.split_off(first);
            kept.retain(|value| !matches!(value, Literal::Null | Literal::Undefined));
            values.append(&mut kept);
            finite_values(right, values, domains)?;
        }
        ExprKind::Logical { left, right, .. } => {
            finite_values(left, values, domains)?;
            finite_values(right, values, domains)?;
        }
        ExprKind::Local(binding) => values.extend(domains.bindings.get(binding)?.iter().cloned()),
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => values.extend(domains.returns.get(function)?.iter().cloned()),
        ExprKind::Module(binding) => values.extend(domains.modules.get(binding)?.iter().cloned()),
        ExprKind::Get {
            target: FieldTarget::Behavior(field) | FieldTarget::Object { field, .. },
            ..
        } => values.extend(domains.fields.get(field)?.iter().cloned()),
        // A read past the end answers `undefined`.
        ExprKind::Index(crate::IndexRead { array, .. }) => {
            values.extend(domains.elements.get(&array.id)?.iter().cloned());
            values.push(Literal::Undefined);
        }
        _ => return None,
    }
    Some(())
}

/// A literal as a set key: two literals of one kind are equal under `===` exactly where their
/// keys are, except that `NaN` equals nothing. Literals of different kinds, and the kinds without a
/// key, are not compared here.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum LiteralKey<'a> {
    String(&'a str),
    LoneSurrogate(&'a [u16]),
    Number(u64),
    Boolean(bool),
    Null,
    Undefined,
}

impl<'a> LiteralKey<'a> {
    pub fn of(literal: &'a Literal) -> Option<Self> {
        match literal {
            Literal::String(value) => Some(Self::String(value)),
            Literal::LoneSurrogateString(value) => Some(Self::LoneSurrogate(value)),
            Literal::Number(value) => Some(Self::Number(number_key(*value))),
            Literal::Boolean(value) => Some(Self::Boolean(*value)),
            Literal::Null => Some(Self::Null),
            Literal::Undefined => Some(Self::Undefined),
            _ => None,
        }
    }
}

fn switch_entries(
    discriminant: &Expr,
    cases: &[SwitchCase],
    domains: &Domains,
) -> Option<HashSet<usize>> {
    let mut values = Vec::new();
    finite_values(discriminant, &mut values, domains)?;
    // The first case of each label, and the first cases of the first two kinds of label: a value
    // is only compared with labels of its own kind, so these answer each value without a scan of
    // the labels.
    let mut first_case = HashMap::default();
    let mut first_kind = None;
    let mut second_kind_case = None;
    let mut default = cases.len();
    for (index, case) in cases.iter().enumerate() {
        let Some(test) = &case.test else {
            default = index;
            continue;
        };
        let ExprKind::Literal(label) = &test.kind else {
            return None;
        };
        let kind = std::mem::discriminant(label);
        match first_kind {
            None => first_kind = Some((kind, index)),
            Some((first, _)) if first != kind => {
                second_kind_case.get_or_insert(index);
            }
            Some(_) => {}
        }
        if let Some(key) = LiteralKey::of(label)
            && !literal_equals_nothing(label)
        {
            first_case.entry(key).or_insert(index);
        }
    }
    let mut entries = HashSet::default();
    for value in &values {
        let Some((first, first_index)) = first_kind else {
            entries.insert(default);
            continue;
        };
        let key = LiteralKey::of(value)?;
        let matched = first_case.get(&key).copied();
        // Why a label of another kind reached before the match gives up the whole switch
        // certificate: an unfamiliar comparison is never assumed to be unequal.
        let unfamiliar = if first == std::mem::discriminant(value) {
            second_kind_case
        } else {
            Some(first_index)
        };
        if unfamiliar.is_some_and(|other| matched.is_none_or(|matched| other < matched)) {
            return None;
        }
        entries.insert(matched.unwrap_or(default));
    }
    Some(entries)
}

/// Certify only statements skipped by structured runtime paths. Unvisited
/// contexts and unproved artificial ends remain obligations.
pub fn unreachable_statements(
    program: &Program,
    nonreturning: &HashSet<FunctionId>,
    assumed_ends: &HashSet<StmtId>,
    use_parameter_origins: bool,
) -> HashSet<StmtId> {
    let dead = RefCell::new(HashSet::default());
    let domains = if use_parameter_origins {
        domains::solve(program, None)
    } else {
        Domains::default()
    };
    let flow = Flow {
        nonreturning,
        assumed_ends,
        dead_ends: Some(DeadStatements::All(&dead)),
        domains: &domains,
        passes: None,
    };
    for function in program.functions.values() {
        flow.sequence(&function.body.statements);
    }
    dead.into_inner()
}

/// The `assumed_ends` no runtime path reaches once a `switch` over a field, a module binding or
/// an array element is read with the values `sources` and the program's stores give it. Why only
/// the ends: these values certify a path the checker already declares dead, and prune nothing else.
pub fn certified_ends<'p>(
    program: &'p Program,
    nonreturning: &HashSet<FunctionId>,
    assumed_ends: &HashSet<StmtId>,
    sources: &dyn ValueSources<'p>,
) -> HashSet<StmtId> {
    let dead = RefCell::new(HashSet::default());
    let domains = domains::solve(program, Some(sources));
    let flow = Flow {
        nonreturning,
        assumed_ends,
        dead_ends: Some(DeadStatements::All(&dead)),
        domains: &domains,
        passes: None,
    };
    for function in program.functions.values() {
        flow.sequence(&function.body.statements);
    }
    let mut dead = dead.into_inner();
    dead.retain(|statement| assumed_ends.contains(statement));
    dead
}

/// Normal completion and untaken if arms justified by a literal value in the prepared HIR.
/// These facts belong to the exact immutable snapshot, after checking statement identity and
/// ownership. Facts under an argument premise also belong only to that isolated invocation.
#[derive(Default)]
pub struct LiteralIfCompletion {
    dead: HashMap<FunctionId, HashSet<StmtId>>,
    no_fallthrough: HashSet<FunctionId>,
}

impl LiteralIfCompletion {
    pub fn has_dead_statements(&self) -> bool {
        !self.dead.is_empty()
    }

    pub fn has_dead_in(&self, function: FunctionId) -> bool {
        self.dead.contains_key(&function)
    }

    /// Keep only statements the consumer can identify unambiguously in this HIR.
    pub fn retain_dead_statements(&mut self, is_unique: impl Fn(FunctionId, StmtId) -> bool) {
        self.dead.retain(|&function, statements| {
            statements.retain(|&statement| is_unique(function, statement));
            !statements.is_empty()
        });
    }

    pub fn is_dead(&self, function: FunctionId, statement: &Stmt) -> bool {
        self.dead
            .get(&function)
            .is_some_and(|statements| statements.contains(&statement.id))
    }

    pub fn no_fallthrough(&self, function: FunctionId) -> bool {
        self.no_fallthrough.contains(&function)
    }
}

/// The ownership check precedes verified call completions. Keep their premises out of this
/// analysis: a checker-derived ending must not make an otherwise possible return disappear.
pub fn literal_if_completion(
    program: &Program,
    assumed_ends: &HashSet<StmtId>,
) -> LiteralIfCompletion {
    let mut result = LiteralIfCompletion::default();
    for (&function, declaration) in &program.functions {
        record_if_completion(
            &mut result,
            function,
            &declaration.body.statements,
            assumed_ends,
        );
    }
    result
}

fn record_if_completion(
    result: &mut LiteralIfCompletion,
    function: FunctionId,
    statements: &[Stmt],
    assumed_ends: &HashSet<StmtId>,
) {
    let dead = RefCell::new(HashSet::default());
    let flow = Flow {
        nonreturning: &HashSet::default(),
        assumed_ends,
        dead_ends: Some(DeadStatements::ProvenIfArms(&dead)),
        domains: &Domains::default(),
        passes: None,
    };
    if flow.sequence(statements) & (NORMAL | BREAK | CONTINUE) == 0 {
        result.no_fallthrough.insert(function);
    }
    let dead = dead.into_inner();
    if !dead.is_empty() {
        result.dead.insert(function, dead);
    }
}

/// Prove the non-returning subset of the requested synchronous project functions.
/// Start with no call summaries, so a cycle of annotations cannot prove itself.
/// The caller supplies any synthetic path ends whose premises are still unproven.
pub fn proven_nonreturning(
    program: &Program,
    candidates: &HashSet<FunctionId>,
    assumed_ends: &HashSet<StmtId>,
) -> HashSet<FunctionId> {
    let mut proven = HashSet::default();
    loop {
        let flow = Flow {
            nonreturning: &proven,
            assumed_ends,
            dead_ends: None,
            domains: &Domains::default(),
            passes: None,
        };
        let next: Vec<_> = candidates
            .iter()
            .copied()
            .filter(|id| {
                !proven.contains(id)
                    && program.functions.get(id).is_some_and(|function| {
                        !function.is_async
                            && flow.sequence(&function.body.statements)
                                & (NORMAL | RETURN | BREAK | CONTINUE)
                                == 0
                    })
            })
            .collect();
        if next.is_empty() {
            return proven;
        }
        proven.extend(next);
    }
}

/// Whether a path ends the sequence, by its end, a `return` or a jump, having evaluated no
/// expression that `passes` holds for, as the statement it decides how to go on from. A `throw`
/// is no such end.
pub fn may_end_without(statements: &[Stmt], passes: impl Fn(&Expr) -> bool) -> bool {
    Flow {
        nonreturning: &HashSet::default(),
        assumed_ends: &HashSet::default(),
        dead_ends: None,
        domains: &Domains::default(),
        passes: Some(&passes),
    }
    .sequence(statements)
        & (NORMAL | RETURN | BREAK | CONTINUE)
        != 0
}

pub fn no_fallthrough(statements: &[Stmt]) -> bool {
    sequence(statements) & (NORMAL | BREAK | CONTINUE) == 0
}

/// Whether a path reaches the end of the sequence, so that what follows it can run.
pub fn falls_through(statements: &[Stmt]) -> bool {
    sequence(statements) & NORMAL != 0
}

/// Whether a path through the body of a loop leaves that loop by `break`. A `break` of a nested
/// loop or `switch` leaves that statement instead.
pub fn breaks_out(body: &Stmt) -> bool {
    sequence(std::slice::from_ref(body)) & BREAK != 0
}

/// Whether a path through the body of a loop leaves by `return` or `throw`, so that what follows
/// the loop does not run. What a call in the body raises is not asked here.
pub fn leaves_past_loop(body: &Stmt) -> bool {
    sequence(std::slice::from_ref(body)) & (RETURN | THROW) != 0
}

/// Whether a path through the sequence leaves it by a `break` or `continue` of a statement around
/// it.
pub fn jumps_out(statements: &[Stmt]) -> bool {
    sequence(statements) & (BREAK | CONTINUE) != 0
}

/// Whether `expression` is a call of a function declared to return `never`: it does not come back,
/// so it can stand where a value is read without giving one.
pub fn calls_never(program: &Program, expression: &Expr) -> bool {
    calls_one_of(expression, |function| {
        program
            .functions
            .get(&function)
            .is_some_and(|function| function.never)
    })
}

fn calls_one_of(expression: &Expr, never: impl FnOnce(FunctionId) -> bool) -> bool {
    matches!(&expression.kind, ExprKind::Call { target: CallTarget::Project { function, .. }, .. }
        if never(*function))
}
