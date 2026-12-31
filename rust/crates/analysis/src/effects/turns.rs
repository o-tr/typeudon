//! Which behaviour fields and module bindings stay as they are while sliced async work is cut.
//!
//! The scheduler keeps a job that ran out of its slice at the head of the queue, so no other job
//! runs before that turn ends, however many are pending. What can still run at a cut is an event,
//! and the rest of the code that started a job: the part of an async function before its first
//! suspension runs inside its caller, so a cut there lets the caller and other jobs carry on. The
//! state is safe when that code and the writes of the program cannot see each other: it writes
//! none of it, and it reads none that anything writes.
use super::*;
use crate::escape::{
    ArrayMembers, Config, Escape,
    cut::{CutIsolation, CutObservations},
};
use typeudon_hir::{
    Block,
    actions::action_with,
    call_graph,
    visit::{self, Visit},
};

/// Behaviour fields and module bindings by identity.
#[derive(Default)]
struct Storage {
    fields: HashSet<FieldId>,
    modules: HashSet<BindingId>,
}

#[derive(Default)]
struct Accesses {
    reads: Storage,
    writes: Storage,
    /// The functions the walked code calls or constructs.
    calls: Vec<FunctionId>,
    references: CutObservations,
}

struct Walk<'a> {
    program: &'a Program,
    accesses: &'a mut Accesses,
    function: FunctionId,
    escape: Option<&'a Escape>,
    selected_reads: Option<&'a mut Storage>,
}

impl Visit for Walk<'_> {
    fn expr(&mut self, expr: &Expr) {
        if let Some(escape) = self.escape {
            escape.observe_cut(&mut self.accesses.references, self.function, expr);
        }
        let mut reads = Reads::default();
        reads.leaf(expr);
        if let Some(selected) = &mut self.selected_reads {
            selected.fields.extend(reads.fields.iter().copied());
            selected.modules.extend(reads.modules.iter().copied());
        }
        self.accesses.reads.fields.extend(reads.fields);
        self.accesses.reads.modules.extend(reads.modules);
        match action_with(expr, &self.program.objects.constructors) {
            Action::Write(place) => {
                let mut written = Reads::default();
                written.place(place);
                self.accesses.writes.fields.extend(written.fields);
                self.accesses.writes.modules.extend(written.modules);
            }
            Action::Enter(function, _) => self.accesses.calls.push(function),
            Action::Nothing
            | Action::Host(_)
            | Action::Construct(_)
            | Action::NativeRead(_)
            | Action::Wait
            | Action::Register
            | Action::ReplaceCaught(_) => {}
        }
        visit::walk_expr(self, expr);
    }
}

impl Walk<'_> {
    fn waits(&self, expr: &Expr) -> bool {
        matches!(
            action_with(expr, &self.program.objects.constructors),
            Action::Wait
        )
    }

    /// Whether `expr` is an await, or stores one with `=`.
    fn suspends(&self, expr: &Expr) -> bool {
        self.waits(expr)
            || expr
                .write()
                .and_then(|write| write.stored)
                .is_some_and(|value| self.waits(value))
    }

    /// Walks what of `block` can run before the first suspension. Whether every way past the
    /// block has suspended.
    fn block(&mut self, block: &Block) -> bool {
        let mut jumps = false;
        for stmt in &block.statements {
            if self.before_suspension(stmt) {
                return !jumps;
            }
            jumps |= has_jump(stmt);
        }
        false
    }

    /// `block` for one statement. Why most kinds answer `false` after walking everything: a
    /// refusal of code that in fact runs after a suspension is all that costs.
    fn before_suspension(&mut self, stmt: &Stmt) -> bool {
        match &stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Eval(expr) => {
                self.expr(expr);
                self.suspends(expr)
            }
            StmtKind::Declare(declarations) => {
                let mut suspended = false;
                for declaration in declarations {
                    if !suspended {
                        self.expr(&declaration.initializer);
                        suspended = self.suspends(&declaration.initializer);
                    }
                }
                suspended
            }
            StmtKind::If { test, yes, no } => {
                self.expr(test);
                let yes = self.before_suspension(yes);
                let no = no.as_ref().is_some_and(|no| self.before_suspension(no));
                yes && no
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                self.expr(test);
                self.before_suspension(body);
                false
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                match init {
                    Some(ForInit::Declarations(declarations)) => {
                        for declaration in declarations {
                            self.expr(&declaration.initializer);
                        }
                    }
                    Some(ForInit::Expression(expr)) => self.expr(expr),
                    None => {}
                }
                test.iter().chain(update).for_each(|expr| self.expr(expr));
                self.before_suspension(body);
                false
            }
            StmtKind::ForOf { iterable, body, .. } => {
                self.expr(iterable);
                self.before_suspension(body);
                false
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(block);
                }
                false
            }
            StmtKind::Switch { .. }
            | StmtKind::Empty
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_) => {
                self.stmt(stmt);
                false
            }
        }
    }
}

/// Whether a `break` or `continue` anywhere in `stmt` could leave the block around it.
fn has_jump(stmt: &Stmt) -> bool {
    struct Jumps(bool);
    impl Visit for Jumps {
        fn stmt(&mut self, stmt: &Stmt) {
            match stmt.kind {
                StmtKind::Break | StmtKind::Continue => self.0 = true,
                StmtKind::Block(_)
                | StmtKind::Declare(_)
                | StmtKind::Eval(_)
                | StmtKind::Empty
                | StmtKind::If { .. }
                | StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
                | StmtKind::Switch { .. }
                | StmtKind::Return(_)
                | StmtKind::Try { .. }
                | StmtKind::Throw(_) => visit::walk_stmt(self, stmt),
            }
        }
    }
    let mut jumps = Jumps(false);
    jumps.stmt(stmt);
    jumps.0
}

/// The answer of `CutStable::of`.
pub struct CutStable {
    outside: Accesses,
    written: Storage,
    references: Option<CutIsolation>,
}

impl CutStable {
    pub fn of(
        program: &Program,
        calls: &call_graph::Analysis,
        shapes: &HashSet<ShapeId>,
        sliced: &HashSet<FunctionId>,
        fields: &[(FieldId, ValueType)],
        modules: &[(BindingId, ValueType)],
    ) -> Self {
        // Every write but those of the initialisers, which run before any job starts.
        let mut all = Accesses::default();
        let mut selected_reads = Storage::default();
        for function in program.functions.values() {
            visit::function(
                &mut Walk {
                    program,
                    accesses: &mut all,
                    function: function.id,
                    escape: None,
                    selected_reads: sliced.contains(&function.id).then_some(&mut selected_reads),
                },
                function,
            );
        }
        // Only roots actually read by the sliced closure and not rebound
        // need the additional whole-program allocation answer.
        let fields: Vec<_> = fields
            .iter()
            .copied()
            .filter(|(id, _)| selected_reads.fields.contains(id) && !all.writes.fields.contains(id))
            .collect();
        let modules: Vec<_> = modules
            .iter()
            .copied()
            .filter(|(id, _)| {
                selected_reads.modules.contains(id) && !all.writes.modules.contains(id)
            })
            .collect();
        // The reference query follows every body and the actual retained
        // initializers. The existing invocation-private solve does not see
        // all aliases that an unrelated event could read.
        let escape = (!fields.is_empty() || !modules.is_empty()).then(|| {
            Escape::analyze(
                program,
                &Config {
                    reachable: &program.functions.keys().copied().collect(),
                    shapes,
                    external: &call_graph::open_functions_following_new(program),
                    unknown_inputs: None,
                    handed: &HashSet::default(),
                    aliasing: true,
                    array_members: ArrayMembers::Private,
                    private_statics: true,
                },
            )
        });
        let mut outside = Accesses::default();
        // A constructor is entered through its actual New edge; an
        // initializer that ran before any job does not run at a cut.
        let mut pending: Vec<FunctionId> = call_graph::open_functions_following_new(program)
            .into_iter()
            .chain(
                program
                    .functions
                    .values()
                    .filter(|function| function.is_async)
                    .map(|function| function.id),
            )
            .collect();
        let mut seen = HashSet::default();
        while let Some(id) = pending.pop() {
            let Some(function) = program.functions.get(&id) else {
                continue;
            };
            if !seen.insert(id) {
                continue;
            }
            let mut walk = Walk {
                program,
                accesses: &mut outside,
                function: id,
                escape: escape.as_ref(),
                selected_reads: None,
            };
            if function.is_async {
                for initializer in visit::function_initializers(function) {
                    walk.expr(initializer);
                }
                walk.block(&function.body);
                pending.append(&mut outside.calls);
            } else {
                visit::function(&mut walk, function);
                pending.append(&mut outside.calls);
                pending.extend(calls.callees(id).iter().copied());
            }
        }
        // A reference root keeps its entrance binding throughout execution.
        // A content store is not a binding write; its observation is decided
        // by the same whole-tree allocation proof.
        let references = escape.map(|escape| {
            CutIsolation::new(
                escape,
                &outside.references,
                fields.into_iter(),
                modules.into_iter(),
            )
        });
        Self {
            outside,
            written: all.writes,
            references,
        }
    }

    pub fn reference_field(&self, field: FieldId) -> bool {
        self.references.as_ref().is_some_and(|r| r.field(field))
    }

    pub fn reference_module(&self, binding: BindingId) -> bool {
        self.references.as_ref().is_some_and(|r| r.module(binding))
    }

    /// None leaves invocation-private ownership to its existing proof. A known
    /// persistent origin requires a complete cut-stability proof.
    pub fn reference_expr(&self, function: FunctionId, expr: &Expr) -> Option<bool> {
        self.references
            .as_ref()
            .and_then(|r| r.expr(function, expr))
    }

    pub fn reference_receiver(&self, function: FunctionId) -> Option<bool> {
        self.references.as_ref().and_then(|r| r.receiver(function))
    }

    pub fn field(&self, field: FieldId) -> bool {
        !self.outside.writes.fields.contains(&field)
            && !(self.outside.reads.fields.contains(&field) && self.written.fields.contains(&field))
    }

    pub fn module(&self, binding: BindingId) -> bool {
        !self.outside.writes.modules.contains(&binding)
            && !(self.outside.reads.modules.contains(&binding)
                && self.written.modules.contains(&binding))
    }
}
