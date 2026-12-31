//! Keep an instance that nothing can name but one local as one local per field.
//!
//! `let p = new Point(a, b)` followed only by reads and writes of `p.x` and `p.y` needs no object:
//! each field becomes a local, and every later `p = new Point(..)` assigns those locals. The later
//! range, liveness and copy passes then see plain locals.
//!
//! A local qualifies only if every mention of it, as the shared mention index (`flow::Index`)
//! counts them, is one of: the declaration, an assignment statement that stores a new instance, or
//! a field read or field store through it. Why not the sites `analysis::escape` calls private: a
//! private object may still have a second name (`const q = p`), and replacing it is only invisible
//! when there is none.
//!
//! A class qualifies only if its constructor does nothing but store, into each field once, a value
//! computed from its parameters and literals by operators that cannot throw. A method or function
//! whose body is one returned expression is expanded where it takes, or yields, such an instance.
//! What is moved or copied is restricted as `evaluate` says, so no evaluation can fail half way
//! through, and the order of the replaced evaluations cannot be observed.
mod evaluate;

use super::specialise_calls::{drop_uncalled, pinned};
use super::split_entries::{Next, copy_expression};
use anyhow::{Result, anyhow};
use evaluate::{Classes, Evaluator, Instance, Temporaries};
use typeudon_hir::flow::{Index, LocalUseCoverage, Site, WriteKind};
use typeudon_hir::visit_mut::{self, VisitMut};
use typeudon_hir::*;
use typeudon_hir::{HashMap, HashSet};

/// A field read of a local, as `(local, shape)`.
fn field_read(expr: &Expr) -> Option<(BindingId, ShapeId, FieldId, ExprId)> {
    match &expr.kind {
        ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            receiver: Some(receiver),
        } => match receiver.kind {
            ExprKind::Local(id) => Some((id, *shape, *field, receiver.id)),
            _ => None,
        },
        _ => None,
    }
}

fn field_place(place: &Place) -> Option<(BindingId, ShapeId, FieldId, ExprId)> {
    match place {
        Place::Field {
            target: FieldTarget::Object { shape, field },
            receiver: Some(receiver),
        } => match receiver.kind {
            ExprKind::Local(id) => Some((id, *shape, *field, receiver.id)),
            _ => None,
        },
        _ => None,
    }
}

/// `p = new C(..)` as a whole statement.
fn reassignment(statement: &Stmt) -> Option<(BindingId, &Expr, ExprId)> {
    match &statement.kind {
        StmtKind::Eval(Expr {
            id: assignment,
            kind:
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target: Place::Local(id),
                    value,
                },
            ..
        }) => Some((*id, value, *assignment)),
        _ => None,
    }
}

/// The locals that a `let` or `const` initialises with a new qualifying instance.
fn declared(statement: &Stmt, classes: &Classes, found: &mut HashMap<BindingId, FunctionId>) {
    if let StmtKind::Declare(declarations) = &statement.kind {
        for declaration in declarations {
            if let Some(class) = classes.class_of(&declaration.initializer) {
                found.insert(declaration.binding.id, class);
            }
        }
    }
    for child in visit::child_statements(statement) {
        declared(child, classes, found);
    }
}

/// The declared type of every local that a declaration, a parameter or a `for-of` introduces.
#[derive(Default)]
struct Declared(HashMap<BindingId, ValueType>);
impl visit::Visit for Declared {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.0.extend(
                declarations
                    .iter()
                    .map(|declaration| (declaration.binding.id, declaration.binding.declared)),
            ),
            StmtKind::ForOf { binding, .. } => {
                self.0.insert(binding.id, binding.declared);
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

/// Whether fresh expressions made by replacement still name any candidate.
fn replacement_mentions(
    expr: &Expr,
    candidates: &HashMap<BindingId, FunctionId>,
) -> HashMap<BindingId, usize> {
    let mut reads = LocalReads::default();
    visit::Visit::expr(&mut reads, expr);
    reads.0.retain(|id, _| candidates.contains_key(id));
    reads.0
}

/// Which original indexed sites are proved rewritable.
struct Uses<'a, 'p> {
    classes: &'a Classes,
    locals: &'a HashMap<BindingId, ValueType>,
    candidates: &'a HashMap<BindingId, FunctionId>,
    next: &'a mut Next,
    coverage: LocalUseCoverage<'a, 'p>,
    rejected: HashSet<BindingId>,
}

impl Uses<'_, '_> {
    fn field(
        &mut self,
        (id, shape, field, receiver): (BindingId, ShapeId, FieldId, ExprId),
    ) -> bool {
        let Some(class) = self.candidates.get(&id) else {
            return false;
        };
        let constructor = &self.classes.constructors[class];
        let own = constructor.shape == shape && constructor.types.contains_key(&field);
        if own {
            self.coverage.cover_expression(receiver);
        }
        own
    }
    /// The value stored into the local `id`.
    fn stored(&mut self, id: BindingId, value: &Expr) -> bool {
        if let Some(&class) = self.candidates.get(&id) {
            let mut evaluator = Evaluator {
                classes: self.classes,
                locals: self.locals,
                candidates: self.candidates,
                temporaries: Some(Temporaries {
                    next: self.next,
                    declarations: Vec::new(),
                }),
                expanded: Vec::new(),
                steps: evaluate::STEPS,
            };
            if evaluator
                .built(value)
                .is_some_and(|instance| instance.class == class)
            {
                self.coverage.cover_expression(value.id);
                return true;
            }
            self.rejected.insert(id);
        }
        visit::Visit::expr(self, value);
        false
    }
    /// Whether `expr` is a call on replaced instances that the replacement expands.
    fn expands(&mut self, expr: &Expr) -> bool {
        if !matches!(expr.kind, ExprKind::Call { .. }) || !self.coverage.has_read_in(expr.id) {
            return false;
        }
        let mut evaluator = Evaluator {
            classes: self.classes,
            locals: self.locals,
            candidates: self.candidates,
            temporaries: None,
            expanded: Vec::new(),
            steps: evaluate::STEPS,
        };
        evaluator.called(expr).is_some()
    }
}

impl visit::Visit for Uses<'_, '_> {
    fn expr(&mut self, expr: &Expr) {
        if field_read(expr).is_some_and(|read| self.field(read)) {
            return;
        }
        if self.expands(expr) {
            self.coverage.cover_expression(expr.id);
            return;
        }
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        // Why keep the instance: a store to a readonly field is refused where the object is
        // stored into, and a local that replaced the field would accept it.
        if let Some((id, _, field, _)) = field_place(place)
            && self
                .candidates
                .get(&id)
                .is_some_and(|class| self.classes.constructors[class].readonly.contains(&field))
        {
            self.rejected.insert(id);
        }
        if field_place(place).is_some_and(|store| self.field(store)) {
            return;
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        if let Some((id, value, assignment)) = reassignment(stmt)
            && self.candidates.contains_key(&id)
        {
            if self.stored(id, value) {
                self.coverage.cover_write(
                    id,
                    Site::Expr(assignment),
                    WriteKind::Assign(AssignmentOperator::Assign),
                );
            }
            return;
        }
        if let StmtKind::Declare(declarations) = &stmt.kind {
            for declaration in declarations {
                if self.stored(declaration.binding.id, &declaration.initializer) {
                    self.coverage.cover_write(
                        declaration.binding.id,
                        Site::Stmt(stmt.id),
                        WriteKind::Initialiser,
                    );
                }
            }
            return;
        }
        visit::walk_stmt(self, stmt);
    }
}

struct Replacement<'a> {
    program: &'a mut Program,
    next: &'a mut Next,
    classes: &'a Classes,
    locals: &'a HashMap<BindingId, ValueType>,
    candidates: &'a HashMap<BindingId, FunctionId>,
    /// The field locals of each replaced local.
    fields: &'a HashMap<BindingId, HashMap<FieldId, BindingId>>,
    /// What each replaced local's entry in its block's bindings becomes.
    declared: HashMap<BindingId, Vec<Binding>>,
    /// The methods whose calls were expanded.
    expanded: HashSet<FunctionId>,
    failed: Option<anyhow::Error>,
}

impl Replacement<'_> {
    /// A copy of a value the evaluation made, with identities of its own and the field reads of
    /// replaced instances turned into reads of their locals.
    fn placed(&mut self, value: &Expr) -> Result<Expr> {
        let mut copy = copy_expression(self.program, self.next, value)?;
        VisitMut::expr(self, &mut copy);
        Ok(copy)
    }

    /// The temporaries and field values of `value`, stored into the replaced local `id`.
    fn built(&mut self, value: &Expr) -> Result<(Vec<Declaration>, Instance)> {
        let mut evaluator = Evaluator {
            classes: self.classes,
            locals: self.locals,
            candidates: self.candidates,
            temporaries: Some(Temporaries {
                next: self.next,
                declarations: Vec::new(),
            }),
            expanded: Vec::new(),
            steps: evaluate::STEPS,
        };
        let instance = evaluator
            .built(value)
            .ok_or_else(|| anyhow!("a replaced instance is stored from an unknown value"))?;
        let temporaries = evaluator
            .temporaries
            .take()
            .map(|temporaries| temporaries.declarations)
            .unwrap_or_default();
        self.expanded.extend(evaluator.expanded);
        let mut declarations = Vec::new();
        for declaration in temporaries {
            declarations.push(Declaration {
                binding: declaration.binding,
                initializer: self.placed(&declaration.initializer)?,
            });
        }
        let mut fields = Vec::new();
        for (field, value) in &instance.fields {
            fields.push((*field, self.placed(value)?));
        }
        Ok((
            declarations,
            Instance {
                class: instance.class,
                fields,
            },
        ))
    }

    fn temporary(&mut self, ty: ValueType, initializer: Expr) -> Result<(Declaration, Expr)> {
        let binding = Binding {
            id: BindingId(self.next.binding_id()?),
            name: "field".to_string(),
            declared: ty,
            mutable: false,
            generated: false,
            label_jump_flag: false,
        };
        let read = Expr {
            id: self.next.expression()?,
            origin: initializer.origin,
            kind: ExprKind::Local(binding.id),
        };
        Ok((
            Declaration {
                binding,
                initializer,
            },
            read,
        ))
    }

    fn declaration(
        &mut self,
        mut declaration: Declaration,
        out: &mut Vec<Declaration>,
    ) -> Result<()> {
        let id = declaration.binding.id;
        if !self.candidates.contains_key(&id) {
            VisitMut::expr(self, &mut declaration.initializer);
            out.push(declaration);
            return Ok(());
        }
        let (temporaries, instance) = self.built(&declaration.initializer)?;
        let mut bindings: Vec<Binding> = temporaries.iter().map(|d| d.binding.clone()).collect();
        out.extend(temporaries);
        let constructor = &self.classes.constructors[&instance.class];
        for (field, initializer) in instance.fields {
            let binding = Binding {
                id: self.fields[&id][&field],
                name: declaration.binding.name.clone(),
                declared: constructor.types[&field],
                mutable: true,
                generated: false,
                label_jump_flag: false,
            };
            bindings.push(binding.clone());
            out.push(Declaration {
                binding,
                initializer,
            });
        }
        self.declared.insert(id, bindings);
        Ok(())
    }

    /// `p = new C(..)` as the stores into the field locals.
    fn reassigned(&mut self, statement: &mut Stmt, id: BindingId) -> Result<()> {
        let placeholder = StmtKind::Empty;
        let StmtKind::Eval(assignment) = std::mem::replace(&mut statement.kind, placeholder) else {
            anyhow::bail!("a replaced instance is stored by something that is no statement");
        };
        let ExprKind::Assign { value, .. } = assignment.kind else {
            anyhow::bail!("a replaced instance is stored by something that is no assignment");
        };
        let (mut temporaries, mut instance) = self.built(&value)?;
        // Why all values first: one of them may read a field an earlier store has replaced.
        let mut stored = HashSet::default();
        let mut stale = false;
        for (field, value) in &instance.fields {
            let mut reads = LocalReads::default();
            visit::Visit::expr(&mut reads, value);
            stale |= reads.0.keys().any(|local| stored.contains(local));
            stored.insert(self.fields[&id][field]);
        }
        if stale {
            let constructor = &self.classes.constructors[&instance.class];
            for (field, value) in &mut instance.fields {
                let taken = value.clone();
                let (declaration, read) = self.temporary(constructor.types[field], taken)?;
                temporaries.push(declaration);
                *value = read;
            }
        }
        let bindings = temporaries.iter().map(|d| d.binding.clone()).collect();
        let mut statements = Vec::new();
        if !temporaries.is_empty() {
            statements.push(Stmt {
                id: self.next.statement_id()?,
                origin: statement.origin,
                kind: StmtKind::Declare(temporaries),
            });
        }
        for (field, value) in instance.fields {
            let target = Place::Local(self.fields[&id][&field]);
            statements.push(Stmt {
                id: self.next.statement_id()?,
                origin: statement.origin,
                kind: StmtKind::Eval(Expr {
                    id: self.next.expression()?,
                    origin: assignment.origin,
                    kind: ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target,
                        value: Box::new(value),
                    },
                }),
            });
        }
        statement.kind = StmtKind::Block(Block {
            bindings,
            statements,
        });
        Ok(())
    }

    fn statement(&mut self, statement: &mut Stmt) -> Result<()> {
        if let Some((id, _, _)) = reassignment(statement)
            && self.candidates.contains_key(&id)
        {
            return self.reassigned(statement, id);
        }
        if let StmtKind::Declare(declarations) = &mut statement.kind {
            for declaration in std::mem::take(declarations) {
                self.declaration(declaration, declarations)?;
            }
            return Ok(());
        }
        visit_mut::walk_stmt(self, statement);
        match &mut statement.kind {
            StmtKind::Block(block) => self.bindings(&mut block.bindings),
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
                    self.bindings(&mut block.bindings);
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn bindings(&mut self, bindings: &mut Vec<Binding>) {
        for binding in std::mem::take(bindings) {
            match self.declared.remove(&binding.id) {
                Some(replaced) => bindings.extend(replaced),
                None => bindings.push(binding),
            }
        }
    }

    /// The expansion of a call on replaced instances.
    fn called(&mut self, expr: &Expr) -> Option<Expr> {
        if !matches!(expr.kind, ExprKind::Call { .. })
            || replacement_mentions(expr, self.candidates).is_empty()
        {
            return None;
        }
        let mut evaluator = Evaluator {
            classes: self.classes,
            locals: self.locals,
            candidates: self.candidates,
            temporaries: None,
            expanded: Vec::new(),
            steps: evaluate::STEPS,
        };
        let value = evaluator.called(expr)?;
        self.expanded.extend(evaluator.expanded);
        Some(value)
    }
}

impl VisitMut for Replacement<'_> {
    fn stmt(&mut self, stmt: &mut Stmt) {
        if self.failed.is_none()
            && let Err(error) = self.statement(stmt)
        {
            self.failed = Some(error);
        }
    }
    fn expr(&mut self, expr: &mut Expr) {
        if let Some((id, _, field, _)) = field_read(expr)
            && let Some(fields) = self.fields.get(&id)
        {
            expr.kind = ExprKind::Local(fields[&field]);
            return;
        }
        if let Some(value) = self.called(expr) {
            match self.placed(&value) {
                Ok(value) => *expr = value,
                Err(error) => self.failed = Some(error),
            }
            return;
        }
        visit_mut::walk_expr(self, expr);
    }
    fn place(&mut self, place: &mut Place) {
        if let Some((id, _, field, _)) = field_place(place)
            && let Some(fields) = self.fields.get(&id)
        {
            *place = Place::Local(fields[&field]);
            return;
        }
        visit_mut::walk_place(self, place);
    }
}

#[derive(Default)]
struct LocalReads(HashMap<BindingId, usize>);
impl visit::Visit for LocalReads {
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::Local(id) = expr.kind {
            *self.0.entry(id).or_default() += 1;
        }
        visit::walk_expr(self, expr);
    }
}
/// Replaces every local that holds the only name of its instances by one local per field.
pub fn replace(program: &mut Program, helpers: &HashSet<FunctionId>) -> Result<()> {
    let classes = Classes::of(program);
    if classes.constructors.is_empty() {
        return Ok(());
    }
    let mut candidates = HashMap::default();
    for function in program.functions.values() {
        for statement in &function.body.statements {
            declared(statement, &classes, &mut candidates);
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let mut locals = Declared::default();
    visit::program(&mut locals, program);
    for function in program.functions.values() {
        locals
            .0
            .extend(function.parameters.iter().map(|p| (p.binding, p.ty)));
    }
    let index = Index::build(program);
    let mut scratch = Next::after(program);
    // Why a loop: an instance whose arguments read another one that stays allocated stays too.
    loop {
        let mut uses = Uses {
            classes: &classes,
            locals: &locals.0,
            candidates: &candidates,
            next: &mut scratch,
            coverage: LocalUseCoverage::new(&index, candidates.keys().copied()),
            rejected: HashSet::default(),
        };
        visit::program(&mut uses, program);
        let mut rejected = uses.rejected;
        rejected.extend(
            candidates
                .keys()
                .copied()
                .filter(|id| !uses.coverage.covers_local(*id)),
        );
        if rejected.is_empty() {
            break;
        }
        candidates.retain(|id, _| !rejected.contains(id));
    }
    drop(index);
    if candidates.is_empty() {
        return Ok(());
    }
    let mut next = Next::after(program);
    let mut fields = HashMap::default();
    let mut ids: Vec<BindingId> = candidates.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    for id in ids {
        let constructor = &classes.constructors[&candidates[&id]];
        let mut field_locals = HashMap::default();
        for (field, _) in &constructor.stores {
            let local = BindingId(next.binding_id()?);
            field_locals.insert(*field, local);
            locals.0.insert(local, constructor.types[field]);
        }
        fields.insert(id, field_locals);
    }
    let mut functions: Vec<FunctionId> = program.functions.keys().copied().collect();
    functions.sort_by_key(|id| id.0);
    let mut expanded = HashSet::default();
    for id in functions {
        let Some(mut function) = program.functions.remove(&id) else {
            continue;
        };
        let mut replacement = Replacement {
            program,
            next: &mut next,
            classes: &classes,
            candidates: &candidates,
            locals: &locals.0,
            fields: &fields,
            declared: HashMap::default(),
            expanded: HashSet::default(),
            failed: None,
        };
        for statement in &mut function.body.statements {
            replacement.stmt(statement);
        }
        replacement.bindings(&mut function.body.bindings);
        let failed = replacement.failed;
        expanded.extend(replacement.expanded);
        program.functions.insert(id, function);
        if let Some(error) = failed {
            return Err(error);
        }
    }
    let pinned = pinned(program, helpers);
    expanded.retain(|function| !pinned.contains(function));
    drop_uncalled(program, &mut expanded);
    Ok(())
}
