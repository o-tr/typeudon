//! Write a small method that a loop calls into the loop body.
//!
//! The backend expands calls while it emits code, so every pass that runs on the IR sees a loop
//! that calls `this.next()` as a loop with a call in it: the counter that `next` decrements, the
//! window it shifts and the test that refills them are fields of another function. A copy of the
//! method's statements in front of the statement that holds the call shows them as the loop's
//! own, to the range, field and loop passes after this one.
//!
//! Only calls of a method on the caller's own `this` (or of a function that has no `this`) are
//! expanded, from a function that is not async, of a callee that is not recursive, has no loop,
//! no `try`, no `switch` fall through, no `return` but its last statement (a trailing
//! `if (t) return a; return b` is first written as one `return t ? a : b`), and few nodes. The
//! call has to be in a loop body: a call outside a loop runs once and the backend's own
//! expansion decides about it.
//!
//! Why a call is hoisted in front of its statement and not written in the expression: the
//! callee's statements have to run where the call ran, and everything the statement evaluates
//! before the call has to be unaffected by moving them, so only a call that is the first thing
//! the statement evaluates, or follows nothing but reads of locals, literals and operators over
//! them that neither halt nor throw (`typeudon_hir::operators`), is expanded (and then only when its arguments write no local, which the earlier read
//! could have seen). A call under `&&`, `||`, `??` or `?:`, or in a loop's test or update, runs
//! a different number of times than its statement and stays a call.
use super::inline_guards::readers;
use super::specialise_calls::{drop_uncalled, pinned};
use super::split_entries::{Next, copy_function};
use anyhow::Result;
use typeudon_hir::actions::{AssignedLocals, assigned_local};
use typeudon_hir::operators::{Declared, total_value};
use typeudon_hir::visit::{self, Visit};
use typeudon_hir::*;
use typeudon_hir::{HashMap, HashSet};

/// The most nodes a callee may have, as the backend's own expansion limit.
const MAX_CALLEE_NODES: usize = 128;
/// The most nodes that the copies of callees may add to one program.
const MAX_EXPANSION_NODES: usize = 4096;
/// How many expansions may nest: a callee's copy may itself call a callee that is expanded.
const MAX_DEPTH: usize = 3;

#[derive(Default)]
struct Shape {
    nodes: usize,
    ineligible: bool,
    returns: usize,
    written_locals: HashSet<BindingId>,
}

impl Visit for Shape {
    fn expr(&mut self, expr: &Expr) {
        self.nodes += 1;
        if let Some(id) = assigned_local(expr) {
            self.written_locals.insert(id);
        }
        match &expr.kind {
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. } => self.ineligible = true,
            // Why only the errors that a `throw` makes: the proofs of how much a loop writes
            // summarise a call but not a construction in the loop body.
            ExprKind::New { target, .. } if !matches!(target, NewTarget::Builtin(..)) => {
                self.ineligible = true;
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        self.nodes += 1;
        match &stmt.kind {
            StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Try { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue => self.ineligible = true,
            StmtKind::Return(_) => self.returns += 1,
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// What an expansion of a function needs to know, from its body as the program holds it.
struct Callee {
    returns_value: bool,
    mutable_parameters: HashSet<BindingId>,
}

/// The value a statement returns when it is only `return e` or `{ return e; }`.
fn returned(stmt: &Stmt) -> Option<&Expr> {
    match &stmt.kind {
        StmtKind::Return(Some(value)) => Some(value),
        StmtKind::Block(block) if block.statements.len() == 1 => returned(&block.statements[0]),
        _ => None,
    }
}

/// Whether `expr` is only reads, literals, operators and `BigInt` of them: it makes no object.
/// Why any operator: an arm runs only when it is chosen, as the `return` it was does, so whether
/// it can halt does not matter.
fn scalar_arm(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Local(_) | ExprKind::Literal(_) | ExprKind::This => true,
        ExprKind::Unary { argument, .. } => scalar_arm(argument),
        ExprKind::Binary { left, right, .. } => scalar_arm(left) && scalar_arm(right),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::BigInt(_)),
            receiver: None,
            arguments,
        } => arguments.iter().all(scalar_arm),
        _ => false,
    }
}

/// The parts of a body ending in `if (t) return a; return b` with scalar arms.
///
/// Why only scalar arms: joining `return new Box(filled)` with `return new Box(holey)` made
/// `[...values]` see a holey argument.
fn trailing_returns(statements: &[Stmt]) -> Option<(&Expr, &Expr, &Expr)> {
    let [.., guard, last] = statements else {
        return None;
    };
    let StmtKind::Return(Some(no)) = &last.kind else {
        return None;
    };
    let StmtKind::If {
        test,
        yes,
        no: None,
    } = &guard.kind
    else {
        return None;
    };
    let yes = returned(yes)?;
    (scalar_arm(yes) && scalar_arm(no)).then_some((test, yes, no))
}

/// `if (t) return a; return b` as `return t ? a : b`, so a loop can expand a method that Node
/// writes with an early return. Why not a jump out of the copy: the expander has no label.
///
/// Why only on the copy that is expanded: the method that stays a call keeps its two returns,
/// which the proofs of its callers (defined reads, finite return sets) read.
fn merge_trailing_returns(statements: &mut Vec<Stmt>, next: &mut Next) -> Result<()> {
    let Some((test, yes, no)) = trailing_returns(statements) else {
        return Ok(());
    };
    let (test, yes, no) = (test.clone(), yes.clone(), no.clone());
    let origin = statements[statements.len() - 1].origin;
    statements.truncate(statements.len() - 2);
    statements.push(Stmt {
        id: next.statement_id()?,
        origin,
        kind: StmtKind::Return(Some(Expr {
            id: next.expression()?,
            origin,
            kind: ExprKind::Conditional {
                test: Box::new(test),
                yes: Box::new(yes),
                no: Box::new(no),
            },
        })),
    });
    Ok(())
}

fn candidate(function: &Function, shape: &Shape) -> Option<Callee> {
    if function.is_async
        || function.never
        || function.object_fields.is_some()
        || !function.default_locals.is_empty()
        || !matches!(
            function.kind,
            CallableKind::InstanceMethod
                | CallableKind::ObjectMethod
                | CallableKind::StaticMethod
                | CallableKind::FreeFunction
        )
        || function.parameters.iter().any(|parameter| {
            !matches!(parameter.initialization, ParameterInit::Required)
                || parameter.stable_reference
        })
        || shape.ineligible
        || shape.nodes > MAX_CALLEE_NODES
    {
        return None;
    }
    let last = function.body.statements.last();
    let ends_in_return = matches!(
        last,
        Some(Stmt {
            kind: StmtKind::Return(_),
            ..
        })
    );
    // Why the one return must be the last statement: the copy has no label to leave to.
    let early = usize::from(trailing_returns(&function.body.statements).is_some());
    if shape.returns != usize::from(ends_in_return) + early {
        return None;
    }
    let returns_value = match function.return_kind {
        ReturnKind::Void => {
            if matches!(
                last,
                Some(Stmt {
                    kind: StmtKind::Return(Some(_)),
                    ..
                })
            ) {
                return None;
            }
            false
        }
        ReturnKind::Value(_) => {
            if !matches!(
                last,
                Some(Stmt {
                    kind: StmtKind::Return(Some(_)),
                    ..
                })
            ) {
                return None;
            }
            true
        }
    };
    Some(Callee {
        returns_value,
        mutable_parameters: function
            .parameters
            .iter()
            .map(|parameter| parameter.binding)
            .filter(|binding| shape.written_locals.contains(binding))
            .collect(),
    })
}

/// What the statement evaluated, in order, before the position that is being looked at.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Before {
    /// Nothing.
    Nothing,
    /// Reads of locals, literals and `this`, and operators over them that cannot halt or throw.
    Trivial,
    /// Anything that writes, reads the heap or may run code.
    Effects,
}

/// What an expression costs where an inlined body can go, asked of the declared types.
trait Movable {
    fn trivial(&self, expr: &Expr) -> bool;
    fn argument(&self, expr: &Expr) -> bool;
    fn value(&self, expr: &Expr) -> Option<ValueType>;
}

impl Movable for Declared {
    /// Whether `expr` is only reads of locals, literals and `this` and operators over them that
    /// `operators` says can neither halt nor throw.
    fn trivial(&self, expr: &Expr) -> bool {
        matches!(expr.kind, ExprKind::This) || self.value(expr).is_some()
    }

    /// Whether `expr` may be written as a parameter's initializer: trivial, or `BigInt` of a
    /// trivial value. Why the conversion, which can throw, is admitted here only: it stays in the
    /// argument's place, ahead of the callee's statements. A call never moves in front of it.
    fn argument(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Host(HostCall::BigInt(_)),
                receiver: None,
                arguments,
            } => arguments.iter().all(|argument| self.trivial(argument)),
            _ => self.trivial(expr),
        }
    }

    fn value(&self, expr: &Expr) -> Option<ValueType> {
        total_value(expr, &|leaf| match &leaf.kind {
            ExprKind::Local(id) => self.get(*id),
            _ => None,
        })
    }
}

struct Expansion<'a> {
    program: &'a mut Program,
    next: &'a mut Next,
    callees: &'a HashMap<FunctionId, Callee>,
    budget: usize,
    used: HashSet<FunctionId>,
    declared: Declared,
    failed: bool,
    /// The shape of the function whose body is being expanded.
    caller_shape: Option<ShapeId>,
}

/// The statements that expanding the calls of one statement put in front of it.
struct Hoist {
    statements: Vec<Stmt>,
    bindings: Vec<Binding>,
}

struct Site<'a, 'b> {
    expansion: &'a mut Expansion<'b>,
    hoist: Hoist,
    state: Before,
    /// The expression that is the whole of an expression statement, whose value nothing reads.
    discarded: Option<ExprId>,
    consumed: bool,
}

impl Site<'_, '_> {
    fn effects(&mut self) {
        self.state = Before::Effects;
    }
    fn is_trivial(&self, expr: &Expr) -> bool {
        self.expansion.declared.trivial(expr)
    }
    fn trivial(&mut self) {
        self.state = self.state.max(Before::Trivial);
    }
    /// An operand that is not evaluated every time: it may stay an expression only when it is
    /// trivial, because a call in it would run a different number of times than the statement.
    fn opaque(&mut self, expr: &Expr) {
        if self.is_trivial(expr) {
            self.trivial();
        } else {
            self.effects();
        }
    }
    fn place(&mut self, place: &mut Place, plain: bool) {
        match place {
            Place::Local(_) => self.trivial(),
            Place::Field { receiver: None, .. } if plain => self.trivial(),
            Place::Field {
                receiver: Some(receiver),
                ..
            } if plain && self.is_trivial(receiver) => self.trivial(),
            _ => self.effects(),
        }
    }
    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Local(_) | ExprKind::Literal(_) | ExprKind::This => self.trivial(),
            ExprKind::Unary { argument, .. } => {
                self.expr(argument);
                if !self.is_trivial(expr) {
                    self.effects();
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
                // Why after the operands: a call among them is a local by now.
                if !self.is_trivial(expr) {
                    self.effects();
                }
            }
            ExprKind::Logical { left, right, .. } => {
                self.expr(left);
                self.opaque(right);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test);
                self.opaque(yes);
                self.opaque(no);
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                let plain = *operator == AssignmentOperator::Assign;
                let local = matches!(target, Place::Local(_));
                let short_circuit = matches!(
                    operator,
                    AssignmentOperator::LogicalAnd
                        | AssignmentOperator::LogicalOr
                        | AssignmentOperator::LogicalNullish
                );
                if short_circuit {
                    self.opaque(value);
                    self.effects();
                } else if local || plain {
                    self.place(target, true);
                    self.expr(value);
                    // The write is an effect for the operands after it: a call there reads it.
                    self.effects();
                } else {
                    self.effects();
                    self.opaque(value);
                }
            }
            ExprKind::Update {
                target: Place::Local(_),
                ..
            } => self.effects(),
            ExprKind::Call { .. } => {
                if let Some((function, before)) = self.project_call(expr) {
                    if self.expand(expr, function).is_some() {
                        self.state = before;
                    } else {
                        self.effects();
                    }
                } else {
                    self.effects();
                }
            }
            _ => {
                self.effects();
            }
        }
    }
    /// Walks the operands of a call and says whether the call may move in front of the statement.
    fn project_call(&mut self, expr: &mut Expr) -> Option<(FunctionId, Before)> {
        let ExprKind::Call {
            target:
                CallTarget::Project {
                    function,
                    kind,
                    shape,
                },
            receiver,
            arguments,
        } = &mut expr.kind
        else {
            return None;
        };
        let (function, kind, shape) = (*function, *kind, *shape);
        let before = self.state;
        let own_receiver = receiver
            .as_deref()
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
        let receiver_none = receiver.is_none();
        // The receiver is evaluated before the arguments, so a call in them cannot pass it.
        if let Some(receiver) = receiver {
            self.opaque(receiver);
        }
        for argument in arguments.iter_mut() {
            self.expr(argument);
        }
        // An argument that writes a local cannot move past a read of it.
        let mut writes = AssignedLocals::default();
        for argument in arguments.iter() {
            writes.expr(argument);
        }
        // Why only arguments that read nothing but locals and literals: the argument becomes the
        // initializer of the parameter's local, which does not refuse a value that may be absent
        // (an element the compiler cannot place in bounds) where the call refused it.
        let plain = arguments
            .iter()
            .all(|argument| self.expansion.declared.argument(argument));
        let ordered = plain
            && (before == Before::Nothing || (before == Before::Trivial && writes.0.is_empty()));
        // Why the shapes must agree: the copy reads `this` as the callee's shape.
        let method = matches!(
            kind,
            CallableKind::InstanceMethod | CallableKind::ObjectMethod
        ) && self
            .expansion
            .program
            .functions
            .get(&function)
            .is_some_and(|callee| {
                callee.object_shape == self.expansion.caller_shape && shape == callee.object_shape
            });
        let this_free = matches!(
            kind,
            CallableKind::StaticMethod | CallableKind::FreeFunction
        ) && receiver_none
            && shape.is_none();
        (ordered
            && own_receiver
            && (method || this_free)
            && self.expansion.callees.contains_key(&function))
        .then_some((function, before))
    }
    /// Replaces the call by what reads its result, after putting the copy of the callee in front
    /// of the statement.
    fn expand(&mut self, expr: &mut Expr, function: FunctionId) -> Option<()> {
        let callee = &self.expansion.callees[&function];
        let discarded = self.discarded == Some(expr.id);
        if !callee.returns_value && !discarded {
            return None;
        }
        let nodes = {
            let mut shape = Shape::default();
            for statement in &self
                .expansion
                .program
                .functions
                .get(&function)?
                .body
                .statements
            {
                shape.stmt(statement);
            }
            shape.nodes
        };
        if nodes > MAX_CALLEE_NODES || nodes > self.expansion.budget {
            return None;
        }
        let ExprKind::Call { arguments, .. } = &mut expr.kind else {
            return None;
        };
        if arguments.len() != self.expansion.program.functions[&function].parameters.len() {
            return None;
        }
        let Ok(mut copy) = copy_function(self.expansion.program, self.expansion.next, function)
        else {
            self.expansion.failed = true;
            return None;
        };
        self.expansion.budget -= nodes;
        self.expansion.used.insert(function);
        let callee = &self.expansion.callees[&function];
        let arguments = std::mem::take(arguments);
        let mutable: Vec<bool> = self.expansion.program.functions[&function]
            .parameters
            .iter()
            .map(|parameter| callee.mutable_parameters.contains(&parameter.binding))
            .collect();
        let origin = expr.origin;
        for ((parameter, argument), mutable) in copy.parameters.iter().zip(arguments).zip(mutable) {
            let binding = Binding {
                id: parameter.binding,
                name: parameter.name.clone(),
                declared: parameter.ty,
                mutable,
                generated: false,
                label_jump_flag: false,
            };
            self.hoist.bindings.push(binding.clone());
            self.expansion.declared.binding(&binding);
            let id = self.expansion.next.statement_id().ok()?;
            self.hoist.statements.push(Stmt {
                id,
                origin,
                kind: StmtKind::Declare(vec![Declaration {
                    binding,
                    initializer: argument,
                }]),
            });
        }
        for binding in &copy.body.bindings {
            self.expansion.declared.binding(binding);
        }
        for statement in &copy.body.statements {
            self.expansion.declared.stmt(statement);
        }
        self.hoist.bindings.append(&mut copy.body.bindings);
        let mut statements = std::mem::take(&mut copy.body.statements);
        if merge_trailing_returns(&mut statements, self.expansion.next).is_err() {
            self.expansion.failed = true;
            return None;
        }
        let last = statements.pop();
        self.hoist.statements.append(&mut statements);
        match last {
            Some(Stmt {
                kind: StmtKind::Return(value),
                id,
                origin: last_origin,
            }) => match value {
                Some(value) if discarded => {
                    if !matches!(value.kind, ExprKind::Literal(_)) {
                        self.hoist.statements.push(Stmt {
                            id,
                            origin: last_origin,
                            kind: StmtKind::Eval(value),
                        });
                    }
                }
                Some(value) => {
                    let ReturnKind::Value(ty) = copy.return_kind else {
                        return None;
                    };
                    let temporary = BindingId(self.expansion.next.binding_id().ok()?);
                    let binding = Binding {
                        id: temporary,
                        name: "inlined".to_string(),
                        declared: ty,
                        mutable: false,
                        generated: false,
                        label_jump_flag: false,
                    };
                    self.hoist.bindings.push(binding.clone());
                    self.expansion.declared.binding(&binding);
                    self.hoist.statements.push(Stmt {
                        id,
                        origin: last_origin,
                        kind: StmtKind::Declare(vec![Declaration {
                            binding,
                            initializer: value,
                        }]),
                    });
                    expr.kind = ExprKind::Local(temporary);
                }
                None => {}
            },
            Some(other) => self.hoist.statements.push(other),
            None => {}
        }
        if discarded {
            self.consumed = true;
        }
        Some(())
    }
}

impl Expansion<'_> {
    fn list(
        &mut self,
        statements: &mut Vec<Stmt>,
        bindings: &mut Vec<Binding>,
        loops: usize,
        depth: usize,
    ) {
        for statement in std::mem::take(statements) {
            let mut statement = statement;
            self.nested(&mut statement, loops, depth);
            if loops == 0 || depth >= MAX_DEPTH {
                statements.push(statement);
                continue;
            }
            let mut site = Site {
                expansion: self,
                hoist: Hoist {
                    statements: Vec::new(),
                    bindings: Vec::new(),
                },
                state: Before::Nothing,
                discarded: None,
                consumed: false,
            };
            match &mut statement.kind {
                StmtKind::Eval(expr) => {
                    site.discarded = Some(expr.id);
                    site.expr(expr);
                }
                StmtKind::Return(Some(expr))
                | StmtKind::Throw(expr)
                | StmtKind::If { test: expr, .. }
                | StmtKind::Switch {
                    discriminant: expr, ..
                }
                | StmtKind::ForOf { iterable: expr, .. }
                | StmtKind::For {
                    init: Some(ForInit::Expression(expr)),
                    ..
                } => site.expr(expr),
                StmtKind::Declare(declarations)
                | StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } => {
                    for declaration in declarations {
                        site.expr(&mut declaration.initializer);
                        // Why: a later initializer may read the local this one declares, which
                        // a copy hoisted in front of the statement would run before.
                        site.effects();
                    }
                }
                _ => {}
            }
            let consumed = site.consumed;
            let Hoist {
                statements: mut hoisted,
                bindings: made,
            } = site.hoist;
            bindings.extend(made);
            self.list(&mut hoisted, bindings, loops, depth + 1);
            statements.append(&mut hoisted);
            if !consumed {
                statements.push(statement);
            }
        }
    }

    fn child(&mut self, statement: &mut Stmt, loops: usize, depth: usize) {
        let placeholder = Stmt {
            id: statement.id,
            origin: statement.origin,
            kind: StmtKind::Empty,
        };
        let taken = std::mem::replace(statement, placeholder);
        let (id, origin) = (taken.id, taken.origin);
        let mut list = vec![taken];
        let mut bindings = Vec::new();
        self.list(&mut list, &mut bindings, loops, depth);
        if list.len() == 1 && bindings.is_empty() {
            *statement = list.pop().expect("one statement");
        } else {
            let wrapper = match self.next.statement_id() {
                Ok(id) => id,
                Err(_) => {
                    self.failed = true;
                    id
                }
            };
            *statement = Stmt {
                id: wrapper,
                origin,
                kind: StmtKind::Block(Block {
                    bindings,
                    statements: list,
                }),
            };
        }
    }

    fn nested(&mut self, statement: &mut Stmt, loops: usize, depth: usize) {
        match &mut statement.kind {
            StmtKind::Block(block) => {
                self.list(&mut block.statements, &mut block.bindings, loops, depth);
            }
            StmtKind::If { yes, no, .. } => {
                self.child(yes, loops, depth);
                if let Some(no) = no {
                    self.child(no, loops, depth);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::DoWhile { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::ForOf { body, .. } => self.child(body, loops + 1, depth),
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    let mut bindings = Vec::new();
                    // A case body declares nothing itself (lexical declarations there are refused),
                    // so a block around it hides nothing from a later case.
                    self.list(&mut case.body, &mut bindings, loops, depth);
                    if !bindings.is_empty() {
                        // A case body has no block of its own to declare in.
                        let wrapper = match self.next.statement_id() {
                            Ok(id) => id,
                            Err(_) => {
                                self.failed = true;
                                continue;
                            }
                        };
                        let body = std::mem::take(&mut case.body);
                        case.body = vec![Stmt {
                            id: wrapper,
                            origin: Origin::default(),
                            kind: StmtKind::Block(Block {
                                bindings,
                                statements: body,
                            }),
                        }];
                    }
                }
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body)
                    .chain(catch.iter_mut())
                    .chain(finalizer)
                {
                    self.list(&mut block.statements, &mut block.bindings, loops, depth);
                }
            }
            _ => {}
        }
    }
}

pub fn inline_methods(program: &mut Program, helpers: &HashSet<FunctionId>) -> Result<()> {
    let mut next = Next::after(program);
    let pinned = pinned(program, helpers);
    let recursion = typeudon_hir::call_graph::analyze(program);
    // Why a reader stays a call: the proofs that follow a read test (`at(i) === default`) are
    // stated over the call.
    let readers = readers(program, &pinned);
    let declared = Declared::of(program);
    let mut callees = HashMap::default();
    for (id, function) in &program.functions {
        if pinned.contains(id) || recursion.recursive(*id) || readers.contains_key(id) {
            continue;
        }
        let mut shape = Shape::default();
        for statement in &function.body.statements {
            shape.stmt(statement);
        }
        if let Some(callee) = candidate(function, &shape) {
            callees.insert(*id, callee);
        }
    }
    if callees.is_empty() {
        return Ok(());
    }
    let mut ids: Vec<_> = program.functions.keys().copied().collect();
    ids.sort_unstable();
    let mut expansion = Expansion {
        program,
        next: &mut next,
        callees: &callees,
        budget: MAX_EXPANSION_NODES,
        used: HashSet::default(),
        declared,
        failed: false,
        caller_shape: None,
    };
    for id in ids {
        let Some(mut function) = expansion.program.functions.remove(&id) else {
            continue;
        };
        if !function.is_async && function.object_fields.is_none() {
            expansion.caller_shape = function.object_shape;
            let mut body = std::mem::replace(
                &mut function.body,
                Block {
                    bindings: Vec::new(),
                    statements: Vec::new(),
                },
            );
            expansion.list(&mut body.statements, &mut body.bindings, 0, 0);
            function.body = body;
        }
        expansion.program.functions.insert(id, function);
    }
    anyhow::ensure!(!expansion.failed, "method expansion ran out of identities");
    let mut made: HashSet<FunctionId> = expansion
        .used
        .iter()
        .copied()
        .filter(|id| !pinned.contains(id))
        .collect();
    drop_uncalled(program, &mut made);
    Ok(())
}
