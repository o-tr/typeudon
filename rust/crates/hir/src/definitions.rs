//! What a name that never changes was declared with. The passes and analyses that look through a
//! local to the value it was declared with ask this instead of collecting declarations of their
//! own.
//!
//! A local never changes when no assignment or update writes it after its declaration, whatever
//! keyword declared it. A module variable never changes only when it is a `const`: a write to a
//! `let` may sit in another behaviour entry that this program does not hold. Parameters, `for...of`
//! elements and caught values have no declaring expression, so none of them has a definition.
//!
//! That the *name* keeps its value says nothing about what the value refers to: the elements of an
//! array or the fields of an object a definition made may still be written. Nor does it say that
//! evaluating the definition again where the name is read would give the same value: its operands
//! may have changed since. A caller that needs either asks `actions` or the effects analysis.
use crate::actions::assigned_local;
use crate::visit;
use crate::*;

#[derive(Default)]
pub struct Definitions<'p> {
    declarations: Vec<&'p Declaration>,
    positions: HashMap<BindingId, usize>,
    assigned: HashMap<BindingId, Assigned<'p>>,
}

/// What a local that is written holds: for a proof that must hold of every value of the name,
/// whenever it is read.
#[derive(Default)]
pub struct Assigned<'p> {
    /// A declaration gives it its first value, which `values` includes. Without one (a
    /// parameter, a `for...of` element), the value before the first write is not listed.
    pub declared: bool,
    /// Everything the declaration and the writes store. `None` when a write stores something
    /// that is no expression of its own (`+=`, `++`).
    pub values: Option<Vec<&'p Expr>>,
}

/// The expression whose value a write stores, when it is one: a logical assignment stores it or
/// keeps what was there.
fn stored(write: &Expr) -> Option<&Expr> {
    match &write.kind {
        ExprKind::Assign {
            operator:
                AssignmentOperator::Assign
                | AssignmentOperator::LogicalAnd
                | AssignmentOperator::LogicalOr
                | AssignmentOperator::LogicalNullish,
            value,
            ..
        } => Some(value),
        _ => None,
    }
}

#[derive(Default)]
struct Collect<'p> {
    declarations: Vec<&'p Declaration>,
    /// What the writes of each written local store.
    written: HashMap<BindingId, Option<Vec<&'p Expr>>>,
}

impl<'p> Collect<'p> {
    fn stmt(&mut self, stmt: &'p Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declarations.extend(declarations),
            StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Block(_)
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_)
            | StmtKind::Try { .. } => {}
        }
        visit::for_each_stmt_child(stmt, |child| self.child(child));
    }

    fn child(&mut self, child: visit::Child<'p>) {
        match child {
            visit::Child::Stmt(stmt) => self.stmt(stmt),
            visit::Child::Expr(expr) => {
                if let Some(binding) = assigned_local(expr) {
                    let values = self
                        .written
                        .entry(binding)
                        .or_insert_with(|| Some(Vec::new()));
                    match (stored(expr), values.as_mut()) {
                        (Some(value), Some(values)) => values.push(value),
                        _ => *values = None,
                    }
                }
                visit::for_each_expr_child(expr, |child| self.child(child));
            }
            visit::Child::Place(place) => {
                visit::for_each_place_child(place, |child| self.child(child));
            }
        }
    }
}

impl<'p> Definitions<'p> {
    /// The definitions of every module constant and every local of every function.
    pub fn of(program: &'p Program) -> Self {
        let mut found = Collect::default();
        for declaration in &program.modules {
            found.child(visit::Child::Expr(&declaration.initializer));
        }
        let modules = program
            .modules
            .iter()
            .filter(|declaration| !declaration.binding.mutable);
        for function in program.functions.values() {
            found.function(function);
        }
        let mut definitions = Self::default();
        for declaration in modules {
            definitions.add(declaration);
        }
        definitions.add_unwritten(found);
        definitions
    }

    /// The actual immutable definitions of a single function, including its own callbacks.
    pub fn of_function(function: &'p Function) -> Self {
        let mut found = Collect::default();
        found.function(function);
        let mut definitions = Self::default();
        definitions.add_unwritten(found);
        definitions
    }

    /// The definitions of the locals one statement declares, itself or inside.
    pub fn of_statement(statement: &'p Stmt) -> Self {
        let mut found = Collect::default();
        found.stmt(statement);
        let mut definitions = Self::default();
        definitions.add_unwritten(found);
        definitions
    }

    /// Definitions of the actual locals of one callback body. A deferred callback's
    /// writes are still writes, so an escaping mutable alias cannot seed a definition.
    pub fn of_handler(body: &'p PromiseHandlerBody) -> Self {
        let mut found = Collect::default();
        match body {
            PromiseHandlerBody::Expression(value) => found.child(visit::Child::Expr(value)),
            PromiseHandlerBody::Block(block) => {
                for statement in &block.statements {
                    found.stmt(statement);
                }
            }
        }
        let mut definitions = Self::default();
        definitions.add_unwritten(found);
        definitions
    }

    fn add_unwritten(&mut self, found: Collect<'p>) {
        let mut written = found.written;
        self.assigned = written
            .drain()
            .map(|(binding, values)| {
                let declared = false;
                (binding, Assigned { declared, values })
            })
            .collect();
        for declaration in found.declarations {
            match self.assigned.get_mut(&declaration.binding.id) {
                Some(assigned) => {
                    assigned.declared = true;
                    if let Some(values) = &mut assigned.values {
                        values.push(&declaration.initializer);
                    }
                }
                None => self.add(declaration),
            }
        }
    }

    /// The values of a local that is written; `None` for every other name.
    pub fn assigned(&self, binding: BindingId) -> Option<&Assigned<'p>> {
        self.assigned.get(&binding)
    }

    fn add(&mut self, declaration: &'p Declaration) {
        self.positions
            .insert(declaration.binding.id, self.declarations.len());
        self.declarations.push(declaration);
    }

    /// The declaration of a name that never changes.
    pub fn declaration(&self, binding: BindingId) -> Option<&'p Declaration> {
        self.positions
            .get(&binding)
            .map(|&position| self.declarations[position])
    }

    /// Every name that never changes with its declaration: module constants first, then each
    /// function's locals in the order they are declared, so a name comes after those its
    /// definition reads.
    pub fn iter(&self) -> impl Iterator<Item = &'p Declaration> + '_ {
        self.declarations.iter().copied()
    }

    /// The declaration that a copy of names that never change started from: itself when its
    /// definition is no such name. A copy is followed only between names of one declared type,
    /// since a copy that narrows or widens is a conversion.
    pub fn root(&self, mut declaration: &'p Declaration) -> &'p Declaration {
        // A chain of names ends because a definition reads names declared before its own; the
        // bound keeps a program that reads one before its declaration from going round.
        for _ in 0..self.declarations.len() {
            let (ExprKind::Local(source) | ExprKind::Module(source)) = declaration.initializer.kind
            else {
                break;
            };
            match self.declaration(source) {
                Some(source) if source.binding.declared == declaration.binding.declared => {
                    declaration = source;
                }
                _ => break,
            }
        }
        declaration
    }

    /// The expression `expr` stands for: what the root of a name that never changes was declared
    /// with, and otherwise `expr` itself.
    pub fn resolve(&self, expr: &'p Expr) -> &'p Expr {
        let (ExprKind::Local(binding) | ExprKind::Module(binding)) = expr.kind else {
            return expr;
        };
        self.declaration(binding)
            .map_or(expr, |declaration| &self.root(declaration).initializer)
    }

    /// The values `value` derives from the declarations that have one, in declaration order, so
    /// that `value` may look up the names a definition reads.
    pub fn derive<T>(
        &self,
        mut value: impl FnMut(&'p Declaration, &HashMap<BindingId, T>) -> Option<T>,
    ) -> HashMap<BindingId, T> {
        let mut derived = HashMap::default();
        for declaration in self.iter() {
            if let Some(found) = value(declaration, &derived) {
                derived.insert(declaration.binding.id, found);
            }
        }
        derived
    }
}

impl<'p> Collect<'p> {
    fn function(&mut self, function: &'p Function) {
        for value in visit::function_initializers(function) {
            self.child(visit::Child::Expr(value));
        }
        for statement in &function.body.statements {
            self.stmt(statement);
        }
    }
}
