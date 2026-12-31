//! A loop that reads and writes scalar fields of one fixed-cell receiver keeps them in locals:
//! `while (this.left > 0) { this.left--; this.bits >>= 1; }` becomes
//! `{ let left = this.left; let bits = this.bits; while (left > 0) { left--; bits >>= 1; }
//! this.left = left; this.bits = bits; }`.
//!
//! Why: the loop then shows its counters as locals, which the range and loop proofs follow, and a
//! field that the rest of the program writes anywhere stays out of their reach.
//!
//! Why only a receiver in `fixed` (`receiver_objects`): nothing but the receiver names such an
//! instance, so no code that is not in the loop reads or writes its fields while the loop runs.
//! Why a loop with no call, `await` or handler: that code could read the field, or suspend with
//! the field out of date. The one call allowed is the `new` of the error a `throw` raises, whose
//! constructor `Callers::touches` must clear for every promoted field.
//! Why every access that `Callers::may_alias` cannot tell apart from a promoted field must go
//! through one receiver expression and one shape: another may name the same instance. Why the receiver is `this` or a local that the loop
//! never writes and no handler captures, and never used as a value in the loop: it then names the
//! same instance for the whole loop and nothing in the loop can pass it on.
//!
//! The exits: the loop's own end and its `break` reach the write-back after the loop, and a
//! `return` or `throw` inside it writes back first. A `return` or `throw` operand that writes a
//! promoted field is refused, because the write-back would precede it. An expression that can raise
//! without a `throw` also leaves the loop, from its middle, where nothing is written back, so a loop
//! with one that `Callers::raises` names is left alone. A run-time fault (a null
//! receiver, an index outside an array) is no exit: the compiler admits only what it proves not to
//! fault, and a fault ends the program. Only a field the loop
//! writes is promoted: a field that is only read gains nothing.
use super::split_entries::Next;
use anyhow::Result;
use typeudon_hir::flow::{self, Event};
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Receiver {
    This,
    Local(BindingId),
}
impl Receiver {
    fn of(expr: &Expr) -> Option<Self> {
        match expr.kind {
            ExprKind::This => Some(Self::This),
            ExprKind::Local(id) => Some(Self::Local(id)),
            _ => None,
        }
    }
}

type Key = (ShapeId, FieldId);

/// The answers of the program analyses the pass rests on, which live above this crate.
pub struct Callers<'a> {
    /// Whether constructing with this function may read or write the field.
    pub touches: &'a dyn Fn(FunctionId, FieldId) -> bool,
    /// Whether two places may name one cell.
    pub may_alias: &'a dyn Fn(&Place, &Place) -> bool,
    /// Whether evaluating the expression may raise to a handler.
    pub raises: &'a dyn Fn(&Expr) -> bool,
}

/// The field of `key` as a place, without its receiver.
fn place_of((shape, field): Key) -> Place {
    Place::Field {
        target: FieldTarget::Object { shape, field },
        receiver: None,
    }
}

#[derive(Default)]
struct Access {
    receivers: HashSet<Receiver>,
    writes: u32,
}

/// What a loop does with fields, gathered in one walk.
struct Scan<'a> {
    raises: &'a dyn Fn(&Expr) -> bool,
    /// Whether the walk is inside an expression `raises` has answered for.
    asked: bool,
    accesses: HashMap<Key, Access>,
    spoiled: HashSet<Key>,
    /// Receivers named other than as the receiver of a field.
    values: HashSet<Receiver>,
    /// Constructors of the errors the loop throws.
    throws: Vec<FunctionId>,
    refused: bool,
    leaving: bool,
}
impl<'a> Scan<'a> {
    fn new(raises: &'a dyn Fn(&Expr) -> bool) -> Self {
        Self {
            raises,
            asked: false,
            accesses: HashMap::default(),
            spoiled: HashSet::default(),
            values: HashSet::default(),
            throws: Vec::new(),
            refused: false,
            leaving: false,
        }
    }
    /// Whether the access was recorded, so that its receiver is not a value use.
    fn access(&mut self, target: FieldTarget, receiver: Option<&Expr>, write: bool) -> bool {
        match target {
            FieldTarget::ObjectPresence { shape, field, .. } => {
                self.spoiled.insert((shape, field));
                false
            }
            FieldTarget::Object { shape, field } => {
                let key = (shape, field);
                // No receiver expression names `this`.
                let named = match receiver {
                    None => Some(Receiver::This),
                    Some(receiver) => Receiver::of(receiver),
                };
                let Some(receiver) = named else {
                    self.spoiled.insert(key);
                    return false;
                };
                let access = self.accesses.entry(key).or_default();
                access.receivers.insert(receiver);
                if write {
                    access.writes += 1;
                    if self.leaving {
                        self.spoiled.insert(key);
                    }
                }
                true
            }
            _ => false,
        }
    }
}
impl Visit for Scan<'_> {
    fn expr(&mut self, expr: &Expr) {
        // Why only the outermost expression is asked about: the answer covers its operands.
        if !self.asked {
            self.refused |= (self.raises)(expr);
            self.asked = true;
            self.expr(expr);
            self.asked = false;
            return;
        }
        match &expr.kind {
            ExprKind::Get { target, receiver } => {
                if self.access(*target, receiver.as_deref(), false) {
                    return;
                }
            }
            ExprKind::This => {
                self.values.insert(Receiver::This);
            }
            ExprKind::Local(id) => {
                self.values.insert(Receiver::Local(*id));
            }
            ExprKind::Literal(_)
            | ExprKind::Module(_)
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Index(_) => {}
            _ => self.refused = true,
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Field { target, receiver } = place
            && self.access(*target, receiver.as_deref(), true)
        {
            return;
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Try { .. } | StmtKind::ForOf { .. } => self.refused = true,
            StmtKind::Return(value) => {
                self.leaving = true;
                if let Some(value) = value {
                    self.expr(value);
                }
                self.leaving = false;
                return;
            }
            StmtKind::Throw(value) => {
                self.leaving = true;
                if let ExprKind::New { target, arguments } = &value.kind {
                    match target {
                        NewTarget::Builtin(..) => {}
                        NewTarget::Constructor { function, .. } => self.throws.push(*function),
                        _ => self.refused = true,
                    }
                    for argument in arguments {
                        self.expr(argument);
                    }
                } else {
                    self.expr(value);
                }
                self.leaving = false;
                return;
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// A promoted field: its key, receiver and type.
struct Promoted {
    key: Key,
    receiver: Receiver,
    ty: ValueType,
}

struct Context<'a> {
    program: &'a Program,
    events: &'a flow::Events,
    captured: &'a HashSet<BindingId>,
    types: HashMap<BindingId, ValueType>,
    callers: &'a Callers<'a>,
    /// The fields that count the elements a store appends to a growable array of the object.
    counted: &'a HashSet<Key>,
}

struct Types<'a>(&'a mut HashMap<BindingId, ValueType>);
impl Types<'_> {
    fn binding(&mut self, binding: &Binding) {
        self.0.insert(binding.id, binding.declared);
    }
}
impl Visit for Types<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => block.bindings.iter().for_each(|b| self.binding(b)),
            StmtKind::Declare(ds)
            | StmtKind::For {
                init: Some(ForInit::Declarations(ds)),
                ..
            } => ds.iter().for_each(|d| self.binding(&d.binding)),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

fn scalar_field(program: &Program, (shape, field): Key) -> Option<ValueType> {
    if program.objects.optional_fields.contains(&(shape, field)) {
        return None;
    }
    let ty = program
        .objects
        .shapes
        .get(&shape)?
        .iter()
        .find_map(|f| match f {
            ReadyField::Scalar(scalar) if scalar.identity == field => Some(scalar.ty),
            ReadyField::ConstructedValue { identity, ty, .. } if *identity == field => Some(*ty),
            _ => None,
        })?;
    (!ty.null && !ty.undefined && matches!(ty.payload, Some(PayloadKind::Scalar(_)))).then_some(ty)
}

impl Context<'_> {
    fn plan(&mut self, stmt: &Stmt) -> Vec<Promoted> {
        let mut scan = Scan::new(self.callers.raises);
        match &stmt.kind {
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                scan.expr(test);
                scan.stmt(body);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(ds)) => {
                        ds.iter().for_each(|d| scan.expr(&d.initializer))
                    }
                    Some(ForInit::Expression(e)) => scan.expr(e),
                    None => {}
                }
                test.iter().for_each(|e| scan.expr(e));
                update.iter().for_each(|e| scan.expr(e));
                scan.stmt(body);
            }
            _ => return Vec::new(),
        }
        if scan.refused {
            return Vec::new();
        }
        let written: HashSet<BindingId> = self
            .events
            .within(stmt.id)
            .iter()
            .filter_map(|event| match event {
                Event::Write { binding, .. } => Some(*binding),
                Event::Capture { .. } => None,
            })
            .collect();
        let mut keys: Vec<_> = scan.accesses.iter().collect();
        keys.sort_by_key(|((shape, field), _)| (shape.0, field.0));
        let mut promoted = Vec::new();
        for (key, access) in keys {
            let mut receivers = access.receivers.iter();
            let (Some(receiver), None) = (receivers.next(), receivers.next()) else {
                continue;
            };
            // Why a count stays a field: the proof that every position below it holds an element
            // reads the post-increment of the count in the store at it, which a local does not
            // show once the loop is over.
            let place = place_of(*key);
            let shared =
                scan.accesses.keys().chain(&scan.spoiled).any(|other| {
                    other != key && (self.callers.may_alias)(&place, &place_of(*other))
                });
            if access.writes == 0
                || shared
                || scan.spoiled.contains(key)
                || scan.values.contains(receiver)
                || self.counted.contains(key)
            {
                continue;
            }
            if let Receiver::Local(id) = receiver {
                let non_null = self
                    .types
                    .get(id)
                    .is_some_and(|ty| !ty.null && !ty.undefined);
                if !non_null || written.contains(id) || self.captured.contains(id) {
                    continue;
                }
            }
            let Some(ty) = scalar_field(self.program, *key) else {
                continue;
            };
            promoted.push(Promoted {
                key: *key,
                receiver: *receiver,
                ty,
            });
        }
        let touched = scan.throws.iter().any(|constructor| {
            promoted
                .iter()
                .any(|promoted| (self.callers.touches)(*constructor, promoted.key.1))
        });
        if touched {
            return Vec::new();
        }
        promoted
    }
}

/// Why not a constructor: the proofs that every field is written before it is read follow the
/// loops of a constructor as written.
fn eligible(function: &Function) -> bool {
    !function.is_async && function.kind != CallableKind::Constructor
}

fn types_of(function: &Function) -> HashMap<BindingId, ValueType> {
    let mut types = HashMap::default();
    for parameter in &function.parameters {
        types.insert(parameter.binding, parameter.ty);
    }
    for binding in &function.body.bindings {
        types.insert(binding.id, binding.declared);
    }
    for statement in &function.body.statements {
        visit::walk_stmt(&mut Types(&mut types), statement);
    }
    types
}

/// The classes whose fields some loop of the program would keep in locals if their instance were in
/// fixed cells.
pub fn shapes(program: &Program) -> HashSet<ShapeId> {
    let index = flow::Index::build(program);
    let captured: HashSet<BindingId> = index.events().captures().collect();
    // Why nothing is refused here: this only narrows the classes `promote` is told about, and
    // `promote` asks the analyses again.
    let callers = Callers {
        touches: &|_, _| false,
        may_alias: &|_, _| false,
        raises: &|_| false,
    };
    let mut found = HashSet::default();
    for function in program.functions.values().filter(|f| eligible(f)) {
        let mut context = Context {
            program,
            events: index.events(),
            captured: &captured,
            types: types_of(function),
            callers: &callers,
            counted: &HashSet::default(),
        };
        let mut collect = Loops(&mut context, &mut found);
        for statement in &function.body.statements {
            collect.stmt(statement);
        }
    }
    found
}

struct Loops<'a, 'b>(&'a mut Context<'b>, &'a mut HashSet<ShapeId>);
impl Visit for Loops<'_, '_> {
    fn stmt(&mut self, stmt: &Stmt) {
        for promoted in self.0.plan(stmt) {
            self.1.insert(promoted.key.0);
        }
        visit::walk_stmt(self, stmt);
    }
}

struct Rewrite<'a> {
    locals: &'a HashMap<Key, (BindingId, Receiver)>,
    written: &'a [Promoted],
    next: &'a mut Next,
    failed: Option<anyhow::Error>,
}
impl Rewrite<'_> {
    fn expression_id(&mut self) -> ExprId {
        self.next.expression_id().unwrap_or_else(|error| {
            self.failed.get_or_insert(error);
            ExprId(0)
        })
    }
    fn statement_id(&mut self) -> StmtId {
        self.next.statement_id().unwrap_or_else(|error| {
            self.failed.get_or_insert(error);
            StmtId(0)
        })
    }
    /// The receiver of a field access: none for `this`, as lowering writes it.
    fn receiver(&mut self, receiver: Receiver, origin: Origin) -> Option<Box<Expr>> {
        match receiver {
            Receiver::This => None,
            Receiver::Local(id) => Some(Box::new(Expr {
                id: self.expression_id(),
                origin,
                kind: ExprKind::Local(id),
            })),
        }
    }
    /// `receiver.field = local` for every promoted field.
    fn write_back(&mut self, origin: Origin) -> Vec<Stmt> {
        let mut statements = Vec::new();
        for promoted in self.written {
            let (local, receiver) = self.locals[&promoted.key];
            let target = Place::Field {
                target: FieldTarget::Object {
                    shape: promoted.key.0,
                    field: promoted.key.1,
                },
                receiver: self.receiver(receiver, origin),
            };
            let value = Expr {
                id: self.expression_id(),
                origin,
                kind: ExprKind::Local(local),
            };
            let assign = Expr {
                id: self.expression_id(),
                origin,
                kind: ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target,
                    value: Box::new(value),
                },
            };
            statements.push(Stmt {
                id: self.statement_id(),
                origin,
                kind: StmtKind::Eval(assign),
            });
        }
        statements
    }
}
impl VisitMut for Rewrite<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            ..
        } = &expr.kind
            && let Some((local, _)) = self.locals.get(&(*shape, *field))
        {
            expr.kind = ExprKind::Local(*local);
            return;
        }
        visit_mut::walk_expr(self, expr);
    }
    fn place(&mut self, place: &mut Place) {
        if let Place::Field {
            target: FieldTarget::Object { shape, field },
            ..
        } = place
            && let Some((local, _)) = self.locals.get(&(*shape, *field))
        {
            *place = Place::Local(*local);
            return;
        }
        visit_mut::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        visit_mut::walk_stmt(self, stmt);
        if matches!(stmt.kind, StmtKind::Return(_) | StmtKind::Throw(_)) {
            let mut statements = self.write_back(stmt.origin);
            let leaving = Stmt {
                id: stmt.id,
                origin: stmt.origin,
                kind: std::mem::replace(&mut stmt.kind, StmtKind::Empty),
            };
            statements.push(leaving);
            stmt.id = self.statement_id();
            stmt.kind = StmtKind::Block(Block {
                bindings: Vec::new(),
                statements,
            });
        }
    }
}

struct Pass<'a, 'b> {
    context: &'a mut Context<'b>,
    fixed: &'a HashSet<ShapeId>,
    /// The fields an enclosing loop keeps in locals: an inner loop must not load them again.
    spent: Vec<Key>,
    next: &'a mut Next,
    failed: Option<anyhow::Error>,
}
impl Pass<'_, '_> {
    fn block(&mut self, block: &mut Block) {
        let statements = std::mem::take(&mut block.statements);
        for mut statement in statements {
            let loop_statement = matches!(
                statement.kind,
                StmtKind::While { .. } | StmtKind::DoWhile { .. } | StmtKind::For { .. }
            );
            self.statement(&mut statement);
            // Why the wrapper is dissolved: the statements around a loop are what the loop
            // recognizers read (the declaration before it, what is read after it), and a block
            // between them and the loop would hide both.
            match statement.kind {
                StmtKind::Block(wrapper) if loop_statement => {
                    block.bindings.extend(wrapper.bindings);
                    block.statements.extend(wrapper.statements);
                }
                kind => {
                    statement.kind = kind;
                    block.statements.push(statement);
                }
            }
        }
    }
    fn statement(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(block);
                }
            }
            StmtKind::If { yes, no, .. } => {
                self.statement(yes);
                if let Some(no) = no {
                    self.statement(no);
                }
            }
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    for statement in &mut case.body {
                        self.statement(statement);
                    }
                }
            }
            StmtKind::While { .. } | StmtKind::DoWhile { .. } | StmtKind::For { .. } => {
                self.promote(stmt);
            }
            StmtKind::ForOf { body, .. } => self.statement(body),
            _ => {}
        }
    }
    fn promote(&mut self, stmt: &mut Stmt) {
        let plan: Vec<Promoted> = self
            .context
            .plan(stmt)
            .into_iter()
            .filter(|promoted| {
                self.fixed.contains(&promoted.key.0) && !self.spent.contains(&promoted.key)
            })
            .collect();
        let mark = self.spent.len();
        if !plan.is_empty() {
            self.spent.extend(plan.iter().map(|promoted| promoted.key));
            self.rewrite(stmt, plan);
        }
        // The promoted accesses are locals now; an inner loop may promote what this one could not.
        match &mut stmt.kind {
            StmtKind::Block(block) => {
                for statement in &mut block.statements {
                    if matches!(
                        statement.kind,
                        StmtKind::While { .. } | StmtKind::DoWhile { .. } | StmtKind::For { .. }
                    ) {
                        self.children(statement);
                    }
                }
            }
            _ => self.children(stmt),
        }
        self.spent.truncate(mark);
    }
    fn children(&mut self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::While { body, .. }
            | StmtKind::DoWhile { body, .. }
            | StmtKind::For { body, .. } => self.statement(body),
            _ => {}
        }
    }
    fn rewrite(&mut self, stmt: &mut Stmt, plan: Vec<Promoted>) {
        let origin = stmt.origin;
        let mut bindings = Vec::new();
        let mut locals = HashMap::default();
        for promoted in &plan {
            let id = match self.next.binding_id() {
                Ok(id) => BindingId(id),
                Err(error) => {
                    self.failed.get_or_insert(error);
                    return;
                }
            };
            bindings.push(Binding {
                id,
                name: format!("promoted{}", id.0),
                declared: promoted.ty,
                mutable: true,
                generated: true,
                label_jump_flag: false,
            });
            locals.insert(promoted.key, (id, promoted.receiver));
        }
        let mut rewrite = Rewrite {
            locals: &locals,
            written: &plan,
            next: self.next,
            failed: None,
        };
        let mut loads = Vec::new();
        for (promoted, binding) in plan.iter().zip(&bindings) {
            let receiver = rewrite.receiver(promoted.receiver, origin);
            let read = Expr {
                id: rewrite.expression_id(),
                origin,
                kind: ExprKind::Get {
                    target: FieldTarget::Object {
                        shape: promoted.key.0,
                        field: promoted.key.1,
                    },
                    receiver,
                },
            };
            loads.push(Stmt {
                id: rewrite.statement_id(),
                origin,
                kind: StmtKind::Declare(vec![Declaration {
                    binding: binding.clone(),
                    initializer: read,
                }]),
            });
        }
        match &mut stmt.kind {
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                rewrite.expr(test);
                rewrite.stmt(body);
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(ds)) => {
                        ds.iter_mut().for_each(|d| rewrite.expr(&mut d.initializer))
                    }
                    Some(ForInit::Expression(e)) => rewrite.expr(e),
                    None => {}
                }
                test.iter_mut().for_each(|e| rewrite.expr(e));
                update.iter_mut().for_each(|e| rewrite.expr(e));
                rewrite.stmt(body);
            }
            _ => return,
        }
        let after = rewrite.write_back(origin);
        let failed = rewrite.failed.take();
        let wrapper_id = rewrite.statement_id();
        if let Some(error) = failed {
            self.failed.get_or_insert(error);
        }
        let looped = Stmt {
            id: stmt.id,
            origin,
            kind: std::mem::replace(&mut stmt.kind, StmtKind::Empty),
        };
        let mut statements = loads;
        statements.push(looped);
        statements.extend(after);
        stmt.id = wrapper_id;
        stmt.kind = StmtKind::Block(Block {
            bindings,
            statements,
        });
    }
}

/// Keeps the scalar fields a loop writes in locals, for the receivers in `fixed`.
pub fn promote(
    program: &mut Program,
    fixed: &HashSet<ShapeId>,
    counted: &HashSet<(ShapeId, FieldId)>,
    callers: &Callers<'_>,
) -> Result<()> {
    let mut next = Next::after(program);
    // Why owned: the index borrows the program, which the pass rewrites. The rewrite only moves
    // field accesses into new locals, so the log of the unrewritten program answers for every loop.
    let events = flow::Index::build(program).events().clone();
    let captured: HashSet<BindingId> = events.captures().collect();
    let mut ids: Vec<_> = program
        .functions
        .iter()
        .filter(|(_, f)| eligible(f))
        .map(|(id, _)| *id)
        .collect();
    ids.sort_by_key(|id| id.0);
    let mut failed = None;
    for id in ids {
        // Why taken out: the function is rewritten while the plan reads the program.
        let Some(mut function) = program.functions.remove(&id) else {
            continue;
        };
        {
            let mut context = Context {
                program,
                events: &events,
                captured: &captured,
                types: types_of(&function),
                callers,
                counted,
            };
            let mut pass = Pass {
                context: &mut context,
                fixed,
                spent: Vec::new(),
                next: &mut next,
                failed: None,
            };
            pass.block(&mut function.body);
            if let Some(error) = pass.failed {
                failed.get_or_insert(error);
            }
        }
        program.functions.insert(id, function);
    }
    failed.map_or(Ok(()), Err)
}
