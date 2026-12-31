//! Conditional domains for dormant internal bodies, never facts about actual arguments.
use super::{array_mutation, call_graph};
use crate::hir::flow::{Index, Role, WriteKind};
use crate::hir::literals::{NegativeZero, int32_value};
use crate::hir::visit::{Child, for_each_expr_child, for_each_place_child};
use crate::hir::*;
use crate::refine::LeftUndefined;
use typeudon_hir::{HashMap, HashSet};

/// The required minimum length of each reference-array parameter: `None` when the body accepts a
/// missing element there, `Some(minimum)` when it requires that many present positions.
pub type Requirements = HashMap<FunctionId, Vec<Option<usize>>>;

pub fn analyze(
    program: &Program,
    index_of: &Index<'_>,
    graph: &call_graph::Analysis,
    mutations: &array_mutation::Analysis,
) -> Requirements {
    let mut result = HashMap::default();
    for function in program.functions.values() {
        if graph.recursive(function.id)
            || function.kind == CallableKind::Constructor
            || !mutations.function_stable(function.id)
        {
            continue;
        }
        let mut requirements = vec![None; function.parameters.len()];
        for (position, parameter) in function.parameters.iter().enumerate() {
            if !parameter.stable_reference
                || parameter.ty.nullable()
                || !matches!(parameter.initialization, ParameterInit::Required)
                || !matches!(parameter.ty.payload, Some(PayloadKind::Array(element)) if element.is_reference())
            {
                continue;
            }
            let last = function.body.statements.last();
            // Why the final `return parameter` is exempt: it hands the array back to the caller
            // that passed it, so it names no other reference.
            let exempt = match last.map(|statement| &statement.kind) {
                Some(StmtKind::Return(Some(value))) if own(value, parameter.binding) => {
                    Some(value.id)
                }
                _ => None,
            };
            if !valid(index_of, parameter.binding, exempt) {
                continue;
            }
            // Do not infer obligations from guarded accesses or conditional expressions.
            // Whole-expression direct reads are deliberately narrower than expression traversal.
            let mut minimum = 0;
            'prefix: for statement in &function.body.statements {
                match &statement.kind {
                    StmtKind::Declare(declarations) => {
                        for declaration in declarations {
                            if !prefix_expression(parameter.binding, &declaration.initializer) {
                                break 'prefix;
                            }
                            let read = direct_read(parameter.binding, &declaration.initializer);
                            if read > 0 && !read_accepts_missing(function, declaration.binding.id) {
                                minimum = minimum.max(read);
                            }
                        }
                    }
                    StmtKind::Eval(value) => {
                        if !prefix_expression(parameter.binding, value) {
                            break;
                        }
                        // The value of an evaluation statement is discarded, so its read takes
                        // no required element.
                    }
                    StmtKind::Return(value) => {
                        if let Some(value) = value {
                            let read = direct_read(parameter.binding, value);
                            if read > 0 && !return_accepts_missing(function) {
                                minimum = minimum.max(read);
                            }
                        }
                        break;
                    }
                    StmtKind::Empty => {}
                    _ => break,
                }
            }
            if minimum > 0 {
                requirements[position] = Some(minimum);
            }
        }
        if requirements.iter().any(Option::is_some) {
            result.insert(function.id, requirements);
        }
    }
    result
}

fn return_accepts_missing(function: &Function) -> bool {
    match function.return_kind {
        ReturnKind::Void => true,
        ReturnKind::Value(ty) => ty.undefined,
    }
}

/// Whether uses of the local initialized from a direct reference-array read accept a missing
/// element. A guard that handles absence on a normal path (`head ? head : null`, `if (head !==
/// undefined) { ... }`, `head ?? fallback`) accepts it; an unguarded use or a guard whose
/// absent path only throws does not.
fn read_accepts_missing(function: &Function, binding: BindingId) -> bool {
    let mut flow = ReadFlow {
        binding,
        aliases: HashSet::default(),
        returns_undefined: return_accepts_missing(function),
        allow_absent: false,
        required: false,
        accepts: false,
    };
    let start = State { present: true };
    if let Some(end) = flow.block(&function.body.statements, start)
        && !end.present
    {
        flow.accepts = true;
    }
    flow.accepts && !flow.required
}

#[derive(Clone, Copy)]
struct State {
    present: bool,
}

fn join(left: State, right: State) -> State {
    State {
        present: left.present && right.present,
    }
}

fn merge_exits(left: Option<State>, right: Option<State>) -> Option<State> {
    match (left, right) {
        (Some(left), Some(right)) => Some(join(left, right)),
        (Some(state), None) | (None, Some(state)) => Some(state),
        (None, None) => None,
    }
}

/// Tracks one local initialized from a direct read through the function's statements. It is not
/// a general dataflow: it only decides whether that value's absence is handled normally before
/// any use that needs the reference to be present.
struct ReadFlow {
    binding: BindingId,
    aliases: HashSet<BindingId>,
    returns_undefined: bool,
    allow_absent: bool,
    required: bool,
    accepts: bool,
}

enum Shape<'a> {
    Local(BindingId),
    Not(&'a Expr),
    Binary(BinaryOperator, &'a Expr, &'a Expr),
    Logical(LogicalOperator, &'a Expr, &'a Expr),
    Conditional(&'a Expr, &'a Expr, &'a Expr),
    AssignLocal(BindingId, &'a Expr),
    Other,
}

fn shape(expr: &Expr) -> Shape<'_> {
    use ExprKind::*;
    match &expr.kind {
        Local(binding) => Shape::Local(*binding),
        Unary {
            operator: UnaryOperator::LogicalNot,
            argument,
        } => Shape::Not(argument),
        Binary {
            operator,
            left,
            right,
        } => Shape::Binary(*operator, left, right),
        Logical {
            operator,
            left,
            right,
        } => Shape::Logical(*operator, left, right),
        Conditional { test, yes, no } => Shape::Conditional(test, yes, no),
        Assign {
            operator: AssignmentOperator::Assign,
            target: Place::Local(binding),
            value,
        } => Shape::AssignLocal(*binding, value),
        Await(_)
        | PromiseThen { .. }
        | Caught(_)
        | CaughtIsError(_)
        | SetCaughtScalar { .. }
        | ViewUpcast { .. }
        | ViewDowncast { .. }
        | ViewIs { .. }
        | MixedNarrow { .. }
        | NumberText { .. }
        | Literal(_)
        | Module(_)
        | This
        | Unary { .. }
        | Assign { .. }
        | Update { .. }
        | Call { .. }
        | New { .. }
        | Get { .. }
        | Index(_)
        | Record { .. }
        | Array { .. }
        | Template { .. } => Shape::Other,
    }
}

impl ReadFlow {
    fn block(&mut self, statements: &[Stmt], state: State) -> Option<State> {
        let mut current = state;
        for statement in statements {
            current = self.stmt(statement, current)?;
        }
        Some(current)
    }

    fn stmt(&mut self, statement: &Stmt, state: State) -> Option<State> {
        use StmtKind::*;
        match &statement.kind {
            Block(block) => self.block(&block.statements, state),
            Declare(declarations) => {
                let mut current = state;
                for declaration in declarations {
                    if declaration.binding.id == self.binding {
                        current.present = false;
                    } else if let Some(source) = declaration.initializer.direct_local()
                        && (source == self.binding || self.aliases.contains(&source))
                    {
                        self.aliases.insert(declaration.binding.id);
                    } else {
                        self.expr(&declaration.initializer, current);
                    }
                }
                Some(current)
            }
            Eval(value) => {
                self.expr(value, state);
                Some(state)
            }
            Empty => Some(state),
            If { test, yes, no } => {
                let (yes_state, no_state) = self.test(test, state);
                let yes_exit = self.stmt(yes, yes_state);
                let no_exit = match no {
                    Some(no) => self.stmt(no, no_state),
                    None => Some(no_state),
                };
                merge_exits(yes_exit, no_exit)
            }
            While { test, body } => {
                let (body_state, _) = self.test(test, state);
                let _ = self.stmt(body, body_state);
                Some(state)
            }
            DoWhile { body, test } => {
                let after = self.stmt(body, state)?;
                let _ = self.test(test, after);
                Some(after)
            }
            For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(init) = init {
                    match init {
                        ForInit::Declarations(declarations) => {
                            for declaration in declarations {
                                self.expr(&declaration.initializer, state);
                            }
                        }
                        ForInit::Expression(value) => self.expr(value, state),
                    }
                }
                let body_state = match test {
                    Some(test) => self.test(test, state).0,
                    None => state,
                };
                if let Some(update) = update {
                    self.expr(update, body_state);
                }
                let _ = self.stmt(body, body_state);
                Some(state)
            }
            ForOf { iterable, body, .. } => {
                self.expr(iterable, state);
                let _ = self.stmt(body, state);
                Some(state)
            }
            Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant, state);
                for case in cases {
                    if let Some(test) = &case.test {
                        self.expr(test, state);
                    }
                    let _ = self.block(&case.body, state);
                }
                Some(state)
            }
            Break | Continue => Some(state),
            Return(value) => {
                if let Some(value) = value {
                    let allow = self.allow_absent;
                    self.allow_absent = self.returns_undefined;
                    self.expr(value, state);
                    self.allow_absent = allow;
                }
                if !state.present {
                    self.accepts = true;
                }
                None
            }
            Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                let mut normal = self.block(&body.statements, state);
                if let Some(catch) = catch {
                    let caught = self.block(&catch.statements, state);
                    normal = merge_exits(normal, caught);
                }
                if let Some(finalizer) = finalizer
                    && self.block(&finalizer.statements, state).is_none()
                {
                    normal = None;
                }
                normal
            }
            Throw(value) => {
                self.expr(value, state);
                None
            }
        }
    }

    fn tracks(&self, binding: BindingId) -> bool {
        binding == self.binding || self.aliases.contains(&binding)
    }

    fn observe(&mut self, expr: &Expr, state: State) {
        if expr
            .direct_local()
            .is_some_and(|binding| self.tracks(binding))
        {
            return;
        }
        self.expr(expr, state);
    }

    fn alias_assignment(&mut self, expr: &Expr) -> bool {
        if let Shape::AssignLocal(target, value) = shape(expr)
            && value
                .direct_local()
                .is_some_and(|source| self.tracks(source))
        {
            self.aliases.insert(target);
            return true;
        }
        false
    }

    fn expr(&mut self, expr: &Expr, state: State) {
        match shape(expr) {
            Shape::Local(binding) => {
                if self.tracks(binding) && !state.present {
                    if self.allow_absent {
                        self.accepts = true;
                    } else {
                        self.required = true;
                    }
                }
            }
            Shape::Not(inner) => {
                let _ = self.test(inner, state);
            }
            Shape::Binary(operator, left, right) => {
                if operator.is_equality() {
                    self.observe(left, state);
                    self.observe(right, state);
                } else {
                    let allow = self.allow_absent;
                    self.allow_absent = false;
                    self.expr(left, state);
                    self.expr(right, state);
                    self.allow_absent = allow;
                }
            }
            Shape::Logical(operator, left, right) => {
                let (yes, no) = self.test(left, state);
                match operator {
                    LogicalOperator::And => self.expr(right, yes),
                    LogicalOperator::Or | LogicalOperator::Coalesce => self.expr(right, no),
                }
            }
            Shape::Conditional(test, yes, no) => {
                let (yes_state, no_state) = self.test(test, state);
                self.expr(yes, yes_state);
                self.expr(no, no_state);
            }
            Shape::AssignLocal(target, value) => {
                if self.alias_assignment(expr) {
                    return;
                }
                if self.tracks(target) {
                    self.aliases.remove(&target);
                }
                self.expr(value, state);
            }
            Shape::Other => {
                let allow = self.allow_absent;
                self.allow_absent = false;
                for_each_expr_child(expr, |child| match child {
                    Child::Expr(child) => self.expr(child, state),
                    Child::Stmt(stmt) => {
                        let _ = self.stmt(stmt, state);
                    }
                    Child::Place(place) => self.place(place, state),
                });
                self.allow_absent = allow;
            }
        }
    }

    fn place(&mut self, place: &Place, state: State) {
        for_each_place_child(place, |child| match child {
            Child::Expr(child) => self.expr(child, state),
            Child::Stmt(stmt) => {
                let _ = self.stmt(stmt, state);
            }
            Child::Place(child) => self.place(child, state),
        });
    }

    fn test(&mut self, expr: &Expr, state: State) -> (State, State) {
        match shape(expr) {
            Shape::Local(binding) if self.tracks(binding) => {
                (State { present: true }, State { present: false })
            }
            Shape::Local(_) => (state, state),
            Shape::Not(inner) => {
                let (yes, no) = self.test(inner, state);
                (no, yes)
            }
            Shape::Binary(operator, left, right) => {
                let _ = self.alias_assignment(left) || self.alias_assignment(right);
                if let Some((binding, branches)) =
                    crate::refine::undefined_test(left, operator, right)
                    && self.tracks(binding)
                {
                    let branch = |branch| match branch {
                        LeftUndefined::Never => State { present: true },
                        LeftUndefined::Always => State { present: false },
                        LeftUndefined::Maybe => state,
                    };
                    return (branch(branches[0]), branch(branches[1]));
                }
                if operator.is_equality() {
                    self.observe(left, state);
                    self.observe(right, state);
                    if literal_equality(left, right, |binding| self.tracks(binding)) {
                        let present = State { present: true };
                        return match operator {
                            BinaryOperator::Equality | BinaryOperator::StrictEquality => {
                                (present, state)
                            }
                            BinaryOperator::Inequality | BinaryOperator::StrictInequality => {
                                (state, present)
                            }
                            _ => (state, state),
                        };
                    }
                    (state, state)
                } else {
                    self.expr(left, state);
                    self.expr(right, state);
                    (state, state)
                }
            }
            Shape::Logical(operator, left, right) => match operator {
                LogicalOperator::And => {
                    let (left_yes, left_no) = self.test(left, state);
                    let (right_yes, right_no) = self.test(right, left_yes);
                    (right_yes, join(left_no, right_no))
                }
                LogicalOperator::Or | LogicalOperator::Coalesce => {
                    let (left_yes, left_no) = self.test(left, state);
                    let (right_yes, right_no) = self.test(right, left_no);
                    (join(left_yes, right_yes), right_no)
                }
            },
            Shape::Conditional(..) | Shape::AssignLocal(..) => {
                self.expr(expr, state);
                (state, state)
            }
            Shape::Other => {
                self.expr(expr, state);
                (state, state)
            }
        }
    }
}

/// Whether one side is the read local and the other a non-nullish literal: equality then proves
/// the local present on its true branch. Null and undefined comparisons belong to `undefined_test`.
fn literal_equality(left: &Expr, right: &Expr, tracks: impl Fn(BindingId) -> bool) -> bool {
    let other = if left.direct_local().is_some_and(&tracks) {
        right
    } else if right.direct_local().is_some_and(&tracks) {
        left
    } else {
        return false;
    };
    other
        .direct_literal()
        .is_some_and(|literal| !matches!(literal, Literal::Null | Literal::Undefined))
}

fn index(expr: &Expr) -> Option<usize> {
    match expr.kind {
        ExprKind::Literal(Literal::Number(value)) => int32_value(value, NegativeZero::Zero)
            .filter(|value| (0..i32::MAX).contains(value))
            .map(|value| value as usize),
        _ => None,
    }
}
fn own(expr: &Expr, binding: BindingId) -> bool {
    matches!(expr.kind, ExprKind::Local(local) if local == binding)
}

fn prefix_expression(binding: BindingId, expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Literal(_) | ExprKind::Local(_)) || direct_read(binding, expr) > 0
}

fn direct_read(binding: BindingId, expr: &Expr) -> usize {
    match &expr.kind {
        ExprKind::Index(typeudon_hir::IndexRead {
            array, index: key, ..
        }) if own(array, binding) => index(key).map_or(0, |i| i + 1),
        _ => 0,
    }
}

/// Whether every mention of the parameter is `parameter[literal]` read or stored with `=`, or
/// `parameter.length`, except the `exempt` return. Any write of the parameter, any other use and
/// any capture by a promise handler disqualifies it.
fn valid(index_of: &Index<'_>, binding: BindingId, exempt: Option<ExprId>) -> bool {
    let mentions = index_of.mentions(binding);
    mentions.writes.is_empty()
        && mentions.reads.iter().all(|read| match read.role {
            Role::Length => true,
            Role::Indexed { index: key } => index(key).is_some(),
            Role::IndexedStore {
                index: key,
                kind: WriteKind::Assign(AssignmentOperator::Assign),
            } => index(key).is_some(),
            Role::Returned => Some(read.expr) == exempt,
            _ => false,
        })
}
