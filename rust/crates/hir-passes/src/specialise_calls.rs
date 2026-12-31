//! Give each call that passes literals to a project function a copy of that function in which the
//! literals are written into the body.
//!
//! The range analyses give a parameter one range for the whole program, the join of what every
//! call site passes. A helper called eight times with the unit steps `(-1, 0)`, `(0, 1)` and so on
//! therefore sees a step in `[-1, 1]` however exact each call is, and cannot tell that the loop it
//! runs only ever moves one way. A copy per distinct tuple of literals restores the exact range of
//! every parameter, and the copy's body then folds like any other code that adds a constant.
//!
//! Only a parameter that the callee reads inside a loop is substituted: the range of a value read
//! elsewhere is already exact where one call decides it, and a copy that no loop bound depends on
//! costs code for nothing. Why not a callee that writes the parameter: the substituted literal
//! would stand where a place is needed. The original stays for the calls that pass something else.
use super::split_entries::{Next, copy_function};
use anyhow::Result;
use std::cmp::Reverse;
use typeudon_hir::completion_flow::{falls_through, no_fallthrough};
use typeudon_hir::definitions::Definitions;
use typeudon_hir::write::Operand;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// The most nodes (statements and expressions) of a function that is copied.
const MAX_NODES: usize = 400;
/// The most copies of one function.
/// Why not fewer: a function that takes a function value written as a tag is called with one literal
/// per function of its signature, and every tag left uncopied walks the switch (a signature of 29
/// functions made its calls 8x slower at 8).
const MAX_VARIANTS: usize = 32;
/// The most nodes all copies of a program may have together.
const MAX_TOTAL_NODES: usize = 40000;
/// A copy's own calls may pass literals in turn: a function taking a function value that calls
/// another one with a function value passes its literal on one round later.
const MAX_ROUNDS: usize = 6;

/// A literal argument, compared by its exact bits so that `0` and `-0` are different values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Constant {
    Number(u64),
    Int32(i32),
    Boolean(bool),
    /// A module `const` table of number rows.
    Table(BindingId),
    /// A fresh instance of a class without fields, read as a view: the value of a function
    /// written as a class instance (a capture-free arrow).
    Instance {
        shape: ShapeId,
        view: ViewId,
    },
}

impl Constant {
    fn of(literal: &Literal) -> Option<Self> {
        match literal {
            Literal::Number(value) => Some(Self::Number(value.to_bits())),
            Literal::Int32(value) => Some(Self::Int32(*value)),
            Literal::Boolean(value) => Some(Self::Boolean(*value)),
            _ => None,
        }
    }
    fn kind(self, next: &mut Next) -> Result<ExprKind> {
        Ok(ExprKind::Literal(match self {
            Self::Number(bits) => Literal::Number(f64::from_bits(bits)),
            Self::Int32(value) => Literal::Int32(value),
            Self::Boolean(value) => Literal::Boolean(value),
            Self::Table(table) => return Ok(ExprKind::Module(table)),
            Self::Instance { shape, view } => {
                return Ok(ExprKind::ViewUpcast {
                    value: Box::new(Expr {
                        id: next.expression()?,
                        origin: Origin::default(),
                        kind: instance(shape),
                    }),
                    view,
                    narrowing: false,
                });
            }
        }))
    }
}

fn instance(shape: ShapeId) -> ExprKind {
    ExprKind::New {
        target: NewTarget::Ready(shape),
        arguments: Vec::new(),
    }
}

/// The classes without fields, whose instances are all alike.
fn fieldless(program: &Program) -> HashSet<ShapeId> {
    program
        .objects
        .shapes
        .iter()
        // Why not a class with a constructor: the copy writes the instance where the parameter
        // was read, and the constructor's effects would run there instead of at the call.
        .filter(|(shape, fields)| {
            fields.is_empty() && !program.objects.constructors.contains_key(shape)
        })
        .map(|(shape, _)| *shape)
        .collect()
}

/// The constant an expression always evaluates to: a literal, or a local declared once as `const`
/// with a literal.
fn constant(
    expr: &Expr,
    locals: &HashMap<BindingId, Constant>,
    fieldless: &HashSet<ShapeId>,
) -> Option<Constant> {
    match &expr.kind {
        ExprKind::Literal(literal) => Constant::of(literal),
        ExprKind::Local(id) | ExprKind::Module(id) => locals.get(id).copied(),
        ExprKind::ViewUpcast {
            value,
            view,
            narrowing: false,
        } => match &value.kind {
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
            } if arguments.is_empty() && fieldless.contains(shape) => Some(Constant::Instance {
                shape: *shape,
                view: *view,
            }),
            _ => None,
        },
        _ => literal_constant(expr),
    }
}

/// The constant a declaration's literal is, also written `-1`: a negated Number literal.
fn literal_constant(expr: &Expr) -> Option<Constant> {
    match &expr.kind {
        ExprKind::Literal(literal) => Constant::of(literal),
        ExprKind::Unary { .. } => {
            let value = typeudon_hir::constant::closed(expr)?.number()?;
            Some(Constant::Number(value.to_bits()))
        }
        _ => None,
    }
}

/// The constants an argument may be: unchanged locals of a literal and module `const` tables.
fn constants(program: &Program) -> HashMap<BindingId, Constant> {
    let mut constants = Definitions::of(program)
        .derive(|declaration, _| literal_constant(&declaration.initializer));
    constants.extend(
        super::unroll_loops::tables(program)
            .into_keys()
            .map(|table| (table, Constant::Table(table))),
    );
    constants
}

/// What a callee does with its parameters, and how large it is.
#[derive(Default)]
pub(super) struct Body {
    pub(super) nodes: usize,
    depth: usize,
    pub(super) written: HashSet<BindingId>,
    read_in_loop: HashSet<BindingId>,
    /// The parameters a loop adds to or subtracts from a local, so that its literal is the step.
    stepped: HashSet<BindingId>,
    reads: HashMap<BindingId, usize>,
    /// Reads of a local that are an operand of an equality test against a literal, which is the
    /// test of an `if` whose branch leaves the function.
    tested: HashMap<BindingId, usize>,
    /// Reads of a local that are an argument of a call of a project function, by the callee and
    /// the position.
    passed: HashMap<BindingId, Vec<(FunctionId, usize)>>,
    /// Reads of a local that are the iterable of a `for...of`.
    iterated: HashMap<BindingId, usize>,
    /// Reads of a local that are the value of a view test or a downcast, which a known instance
    /// answers.
    viewed: HashMap<BindingId, usize>,
    pub(super) calls_itself: bool,
    /// An await, a promise handler or a caught-error binding, which a copy cannot take.
    pub(super) uncopyable: bool,
    pub(super) callee: Option<FunctionId>,
}

impl Body {
    pub(super) fn of(function: &Function, callee: Option<FunctionId>) -> Self {
        let mut body = Self {
            callee,
            ..Self::default()
        };
        visit::function(&mut body, function);
        body
    }
}

impl Visit for Body {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        if let ExprKind::Local(id) = &expr.kind {
            *self.reads.entry(*id).or_default() += 1;
        }
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
        {
            for (position, argument) in arguments.iter().enumerate() {
                if let ExprKind::Local(id) = &argument.kind {
                    self.passed
                        .entry(*id)
                        .or_default()
                        .push((*function, position));
                }
            }
        }
        if let ExprKind::ViewIs { value, .. } | ExprKind::ViewDowncast { value, .. } = &expr.kind
            && let ExprKind::Local(id) = &value.kind
        {
            *self.viewed.entry(*id).or_default() += 1;
        }
        match &expr.kind {
            ExprKind::Local(id) if self.depth > 0 => {
                self.read_in_loop.insert(*id);
            }
            ExprKind::Assign { .. } if self.depth > 0 => {
                if let Some(write) = expr.write()
                    && let Place::Local(_) = write.target
                    && let Some((
                        BinaryOperator::Addition | BinaryOperator::Subtraction,
                        Operand::Value(value),
                    )) = write.combined()
                    && let ExprKind::Local(step) = &value.kind
                {
                    self.stepped.insert(*step);
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } if Some(*function) == self.callee => self.calls_itself = true,
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. } => self.uncopyable = true,
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Local(id) = place {
            self.written.insert(*id);
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        self.nodes += 1;
        if let StmtKind::If { test, yes, .. } = &stmt.kind
            && let ExprKind::Binary {
                operator:
                    BinaryOperator::StrictEquality
                    | BinaryOperator::StrictInequality
                    | BinaryOperator::Equality
                    | BinaryOperator::Inequality,
                left,
                right,
            } = &test.kind
            && let (ExprKind::Local(id), ExprKind::Literal(_))
            | (ExprKind::Literal(_), ExprKind::Local(id)) = (&left.kind, &right.kind)
            && no_fallthrough(std::slice::from_ref(yes))
        {
            *self.tested.entry(*id).or_default() += 1;
        }
        let is_loop = matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        self.uncopyable |= matches!(
            stmt.kind,
            StmtKind::Try {
                catch_binding: Some(_),
                ..
            }
        );
        if let StmtKind::ForOf { iterable, .. } = &stmt.kind
            && let ExprKind::Local(id) = &iterable.kind
        {
            *self.iterated.entry(*id).or_default() += 1;
        }
        self.depth += usize::from(is_loop);
        visit::walk_stmt(self, stmt);
        self.depth -= usize::from(is_loop);
    }
}

/// The functions whose identity something outside a call expression relies on, and the compiler's
/// own helpers, which the author's literals say nothing about.
pub(super) fn pinned(program: &Program, helpers: &HashSet<FunctionId>) -> HashSet<FunctionId> {
    let mut pinned = typeudon_hir::call_graph::entered_without_call(program);
    // A published result receipt authenticates the exact wrapper-to-handler
    // edge. Specializing the handler per field would silently invalidate it.
    if let Some(exports) = &program.behaviour_export_abi {
        pinned.extend(exports.methods.iter().filter_map(|method| {
            method
                .scalar_array_result
                .as_ref()
                .map(|receipt| receipt.handler)
        }));
    }
    // Generated object methods share the normal call-site specialization rules. They are
    // marked as compiler-owned so unused bodies can be removed, not to disable their proofs.
    pinned.extend(helpers.iter().copied().filter(|id| {
        program
            .functions
            .get(id)
            .is_some_and(|function| function.kind == CallableKind::FreeFunction)
    }));
    pinned
}

/// A call site: the arguments that are constants, by parameter.
type Key = Vec<Option<Constant>>;

#[derive(Default)]
struct Sites {
    locals: HashMap<BindingId, Constant>,
    fieldless: HashSet<ShapeId>,
    /// Every call of a candidate: its key, by callee.
    calls: HashMap<FunctionId, Vec<Key>>,
    candidates: HashSet<FunctionId>,
}

impl Visit for Sites {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &expr.kind
            && self.candidates.contains(function)
        {
            let key = arguments
                .iter()
                .map(|argument| constant(argument, &self.locals, &self.fieldless))
                .collect();
            self.calls.entry(*function).or_default().push(key);
        }
        visit::walk_expr(self, expr);
    }
}

/// The parameters that a literal argument settles: the callee reads one only to choose by it which
/// branch leaves the function (the switch of a function value written as a tag), or to pass it on to a parameter of another function that is such a one. A copy that
/// has the literal written in folds the tests, and the call it passes the literal to is a call
/// with a literal in turn. This is how a function value written as a tag reaches the function
/// that switches on it.
///
/// Why a greatest fixed point: a parameter passed on to a function that is not a candidate, or
/// to a parameter that is read otherwise, is read otherwise itself.
fn selectors(
    program: &Program,
    bodies: &HashMap<FunctionId, Body>,
) -> HashMap<FunctionId, Vec<bool>> {
    let mut selectors: HashMap<FunctionId, Vec<bool>> = bodies
        .iter()
        .map(|(id, body)| {
            let flags = program.functions[id]
                .parameters
                .iter()
                .map(|parameter| {
                    let reads = body.reads.get(&parameter.binding).copied().unwrap_or(0);
                    let tested = body.tested.get(&parameter.binding).copied().unwrap_or(0);
                    let passed = body.passed.get(&parameter.binding).map_or(0, Vec::len);
                    let viewed = body.viewed.get(&parameter.binding).copied().unwrap_or(0);
                    reads > 0
                        && reads == tested + passed + viewed
                        && !body.written.contains(&parameter.binding)
                })
                .collect();
            (*id, flags)
        })
        .collect();
    loop {
        let mut changed = false;
        for (id, body) in bodies {
            for (position, parameter) in program.functions[id].parameters.iter().enumerate() {
                if !selectors[id][position] {
                    continue;
                }
                let onward = body.passed.get(&parameter.binding).into_iter().flatten();
                let settled = onward.into_iter().all(|(callee, at)| {
                    selectors
                        .get(callee)
                        .is_some_and(|flags| flags.get(*at).copied().unwrap_or(false))
                });
                if !settled {
                    selectors.get_mut(id).expect("every body has flags")[position] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return selectors;
        }
    }
}

/// The copy to make: the callee, and the key of the calls it replaces.
struct Plan {
    callee: FunctionId,
    key: Key,
}

fn plan(program: &Program, helpers: &HashSet<FunctionId>, budget: &mut usize) -> Vec<Plan> {
    let pinned = pinned(program, helpers);
    let locals = constants(program);
    let mut sites = Sites {
        locals,
        fieldless: fieldless(program),
        ..Sites::default()
    };
    // Parameters of each candidate that a copy may fix to a literal.
    let mut fixable: HashMap<FunctionId, Vec<bool>> = HashMap::default();
    let mut iterated: HashMap<FunctionId, Vec<bool>> = HashMap::default();
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    let mut bodies: HashMap<FunctionId, Body> = HashMap::default();
    for id in &ids {
        let function = &program.functions[id];
        if !matches!(
            function.kind,
            CallableKind::FreeFunction | CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) || function.is_async
            || (function.kind == CallableKind::FreeFunction && function.object_shape.is_some())
            || function.object_fields.is_some()
            || pinned.contains(id)
            || function.parameters.is_empty()
            // Why not a callee with a default: a copy takes every argument as given, so its
            // unfixed parameters would lose the default that a call with `undefined` relies on.
            || function
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.initialization, ParameterInit::Default(_)))
        {
            continue;
        }
        let mut body = Body {
            callee: Some(*id),
            ..Body::default()
        };
        visit::function(&mut body, function);
        // A self-recursive callee is copied for the parameters it only selects by (a function value
        // written as a tag), not for the literals of a loop: the original stays alive through the
        // copy's own call, and a loop bound that depends on a store in such a body is then settled
        // with arguments of unknown length, which refuses what the plain program compiles.
        if body.nodes > MAX_NODES || body.uncopyable {
            continue;
        }
        bodies.insert(*id, body);
    }
    let selectors = selectors(program, &bodies);
    for id in &ids {
        let Some(body) = bodies.get(id) else {
            continue;
        };
        let function = &program.functions[id];
        // Why a table only for a parameter that the callee does nothing but walk: the copy exists
        // so that the walk is written out, and any other read of the table keeps it.
        let walked: Vec<bool> = function
            .parameters
            .iter()
            .map(|parameter| {
                let reads = body.reads.get(&parameter.binding).copied().unwrap_or(0);
                reads > 0 && body.iterated.get(&parameter.binding) == Some(&reads)
            })
            .collect();
        // Why a method is copied for its tables and its loop steps only: a method has the receiver
        // to depend on, and a literal bound that is no step gives it nothing the copy's cost buys.
        let methods = function.kind != CallableKind::FreeFunction;
        let flags: Vec<bool> = function
            .parameters
            .iter()
            .zip(&walked)
            .zip(&selectors[id])
            .map(|((parameter, walked), selector)| {
                *selector
                    || !body.calls_itself
                        && body.read_in_loop.contains(&parameter.binding)
                        && !body.written.contains(&parameter.binding)
                        && (*walked || !methods || body.stepped.contains(&parameter.binding))
            })
            .collect();
        if flags.contains(&true) {
            fixable.insert(*id, flags);
            iterated.insert(*id, walked);
            sites.candidates.insert(*id);
        }
    }
    visit::program(&mut sites, program);
    let mut plans = Vec::new();
    for id in &ids {
        let (Some(flags), Some(calls), Some(walked)) =
            (fixable.get(id), sites.calls.get(id), iterated.get(id))
        else {
            continue;
        };
        // Only the parameters a copy fixes distinguish two calls.
        let keys: Vec<Key> = calls
            .iter()
            .map(|key| {
                // Why a call with fewer arguments than parameters is no match: the copy would take
                // the missing ones as given.
                if key.len() != flags.len() {
                    return vec![None; flags.len()];
                }
                key.iter()
                    .zip(flags.iter().zip(walked))
                    .zip(&selectors[id])
                    .map(|((constant, (fixable, walked)), selector)| {
                        constant.filter(|constant| {
                            *fixable
                                && match constant {
                                    Constant::Table(_) => *walked,
                                    // Why only a selector: any other read of the parameter may
                                    // observe the identity of the instance, which a copy that
                                    // writes the instance at each read would change.
                                    Constant::Instance { .. } => *selector,
                                    _ => true,
                                }
                        })
                    })
                    .collect()
            })
            .collect();
        let mut distinct: Vec<&Key> = Vec::new();
        for key in &keys {
            if key.iter().any(Option::is_some) && !distinct.contains(&key) {
                distinct.push(key);
            }
        }
        // Why not when one literal tuple is all the callee is ever called with: the analysis
        // already has that tuple as the exact range of each parameter.
        // A table is no such range: the walk over it stays until the copy names it. Nor is an
        // instance: no analysis tracks which class a view holds.
        let tables = distinct.iter().any(|key| {
            key.iter().any(|constant| {
                matches!(
                    constant,
                    Some(Constant::Table(_) | Constant::Instance { .. })
                )
            })
        });
        if distinct.is_empty()
            || (!tables && distinct.len() == 1 && keys.iter().all(|key| key == distinct[0]))
        {
            continue;
        }
        let mut nodes = Body::default();
        visit::function(&mut nodes, &program.functions[id]);
        let cost = nodes.nodes * distinct.len();
        if distinct.len() > MAX_VARIANTS || cost > *budget {
            continue;
        }
        *budget -= cost;
        plans.extend(distinct.into_iter().map(|key| Plan {
            callee: *id,
            key: key.clone(),
        }));
    }
    plans
}

/// Replaces each read of the fixed parameters by its literal.
struct Fix<'a> {
    values: HashMap<BindingId, Constant>,
    next: &'a mut Next,
    objects: &'a Objects,
    failed: bool,
}

impl Fix<'_> {
    /// The instance a local is fixed to.
    fn instance_of(&self, expr: &Expr) -> Option<ShapeId> {
        let ExprKind::Local(id) = expr.kind else {
            return None;
        };
        match self.values.get(&id) {
            Some(Constant::Instance { shape, .. }) => Some(*shape),
            _ => None,
        }
    }
}

impl VisitMut for Fix<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        // Why the answers of a known instance are written here and not left to the folding after
        // this pass: a test of the header is no constant to the passes that follow, and the copy
        // exists so that the dispatch of a function value is gone.
        match &expr.kind {
            ExprKind::ViewIs { value, headers, .. } => {
                if let Some(shape) = self.instance_of(value) {
                    let own = self.objects.layout_headers(shape);
                    expr.kind = ExprKind::Literal(Literal::Boolean(
                        headers.iter().any(|header| own.contains(header)),
                    ));
                    return;
                }
            }
            ExprKind::ViewDowncast { value, shape } if self.instance_of(value) == Some(*shape) => {
                expr.kind = instance(*shape);
                return;
            }
            _ => {}
        }
        if let ExprKind::Local(id) = expr.kind
            && let Some(value) = self.values.get(&id)
        {
            match value.kind(self.next) {
                Ok(kind) => expr.kind = kind,
                Err(_) => self.failed = true,
            }
            return;
        }
        visit_mut::walk_expr(self, expr);
    }
}

/// Removes what a literal test leaves unreachable in a copy: the branch an `if` on a literal does
/// not take, and the statements of a block after one that no path falls through.
///
/// Why: a call left in such dead code keeps the copy of its own callee alive, and a body that no
/// live call reaches is settled with arguments of unknown length, which refuses a store that the
/// live callers prove inside the array.
struct Prune;

fn truncate(statements: &mut Vec<Stmt>) {
    if let Some(position) = statements
        .iter()
        .position(|statement| !falls_through(std::slice::from_ref(statement)))
    {
        statements.truncate(position + 1);
    }
}

impl VisitMut for Prune {
    fn stmt(&mut self, stmt: &mut Stmt) {
        visit_mut::walk_stmt(self, stmt);
        if let StmtKind::If { test, yes, no } = &mut stmt.kind
            && let ExprKind::Literal(Literal::Boolean(taken)) = test.kind
        {
            let branch = if taken { Some(yes) } else { no.as_mut() };
            let kind = branch.map_or(StmtKind::Empty, |branch| {
                std::mem::replace(&mut branch.kind, StmtKind::Empty)
            });
            stmt.kind = kind;
        }
        if let StmtKind::Block(block) = &mut stmt.kind {
            truncate(&mut block.statements);
        }
    }
}

/// Points each call at its copy and drops the arguments the copy has written in.
struct Redirect<'a> {
    locals: &'a HashMap<BindingId, Constant>,
    fieldless: &'a HashSet<ShapeId>,
    copies: &'a HashMap<(FunctionId, Key), (FunctionId, Vec<bool>)>,
    candidates: &'a HashSet<FunctionId>,
}

impl VisitMut for Redirect<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        // The arguments are literals and constant locals, so there is nothing inside them to
        // redirect; the rest of the call is walked first so that nested calls are.
        visit_mut::walk_expr(self, expr);
        let ExprKind::Call {
            target: CallTarget::Project { function, .. },
            arguments,
            ..
        } = &mut expr.kind
        else {
            return;
        };
        if !self.candidates.contains(function) {
            return;
        }
        let key_of = |keys: &[Option<Constant>], fixed: &[bool]| -> Key {
            keys.iter()
                .zip(fixed)
                .map(|(constant, fixed)| constant.filter(|_| *fixed))
                .collect()
        };
        let all: Vec<Option<Constant>> = arguments
            .iter()
            .map(|argument| constant(argument, self.locals, self.fieldless))
            .collect();
        // The copy is found by the fixed parameters of the call: try every copy of the callee.
        // Why the copy that fixes the most parameters, and the lowest identity among those: a call
        // whose literals a copy of every one of them matches would otherwise go to whichever copy
        // the map yielded first, and leave the exact copy that no call reaches.
        let found = self
            .copies
            .iter()
            .filter(|((callee, key), (_, fixed))| callee == function && key_of(&all, fixed) == *key)
            .max_by_key(|(_, (copy, fixed))| {
                (
                    fixed.iter().filter(|fixed| **fixed).count(),
                    Reverse(copy.0),
                )
            });
        if let Some((_, (copy, fixed))) = found
            && fixed.len() == arguments.len()
        {
            *function = *copy;
            let mut index = 0;
            arguments.retain(|_| {
                index += 1;
                !fixed[index - 1]
            });
        }
    }
}

pub fn specialise(program: &mut Program, helpers: &HashSet<FunctionId>) -> Result<()> {
    let mut budget = MAX_TOTAL_NODES;
    let mut made = HashSet::default();
    for _ in 0..MAX_ROUNDS {
        let plans = plan(program, helpers, &mut budget);
        if plans.is_empty() {
            return Ok(());
        }
        let mut next = Next::after(program);
        let locals = constants(program);
        let mut copies = HashMap::default();
        let mut candidates = HashSet::default();
        for plan in plans {
            candidates.insert(plan.callee);
            let Ok(mut copy) = copy_function(program, &mut next, plan.callee) else {
                continue;
            };
            let mut values = HashMap::default();
            let mut fixed = Vec::new();
            for (parameter, value) in copy.parameters.iter().zip(&plan.key) {
                fixed.push(value.is_some());
                if let Some(value) = value {
                    values.insert(parameter.binding, *value);
                }
            }
            let mut fix = Fix {
                values,
                next: &mut next,
                objects: &program.objects,
                failed: false,
            };
            for statement in &mut copy.body.statements {
                fix.stmt(statement);
            }
            if !fix.values.is_empty() {
                for statement in &mut copy.body.statements {
                    Prune.stmt(statement);
                }
                truncate(&mut copy.body.statements);
            }
            if fix.failed {
                continue;
            }
            let mut index = 0;
            copy.parameters.retain(|_| {
                index += 1;
                !fixed[index - 1]
            });
            copies.insert((plan.callee, plan.key), (copy.id, fixed));
            program.functions.insert(copy.id, copy);
        }
        let mut redirect = Redirect {
            locals: &locals,
            fieldless: &fieldless(program),
            copies: &copies,
            candidates: &candidates,
        };
        visit_mut::program(&mut redirect, program);
        made.extend(copies.values().map(|(copy, _)| *copy));
        made.extend(&candidates);
        drop_uncalled(program, &mut made);
    }
    Ok(())
}

/// Removes the functions in `made` (the copies, and the callees they were made of) that no call
/// reaches, and those only they called. Every function in `made` was called before the pass, so
/// none of them is a body the author left unused.
///
/// Why they are removed and not left as unused bodies: the frontend drops an unused body, and the
/// backend settles the ones it is given with arguments of unknown length, which refuses a store
/// that the body's callers prove inside the array.
pub(super) fn drop_uncalled(
    program: &mut Program,
    made: &mut HashSet<FunctionId>,
) -> Vec<Function> {
    let mut dropped = Vec::new();
    loop {
        let mut called = HashSet::default();
        visit::program(&mut visit::ExplicitProjectCalls(&mut called), program);
        let dead: Vec<FunctionId> = made
            .iter()
            .copied()
            .filter(|copy| !called.contains(copy))
            .collect();
        if dead.is_empty() {
            return dropped;
        }
        for copy in dead {
            made.remove(&copy);
            dropped.extend(program.functions.remove(&copy));
        }
    }
}
