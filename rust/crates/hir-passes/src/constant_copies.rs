//! A constant that copies another is that other.
//!
//! `const b = a` names the value `a` names, so reads of `b` read `a` and the declaration of `b`
//! goes: the analyses that read what a constant is initialized with, and the ones that follow where
//! a value can escape to, then see one name. This holds for two locals nothing writes, for a local
//! copy of a module constant and for a module constant that copies one declared above it. Why only
//! the same declared type: a copy that narrows or widens the type is a conversion. Why not a
//! nullable value or a view: those are read through their own tests and dispatch, whose proofs are
//! not stated for a forwarded name. An object copy is one name for the
//! object, so a relation over the fields of the copy (`alias.cells`) is one over the fields of the
//! source. Why not a copy of a read that relies on a narrowing: the copy's declared type says what
//! the narrowing said, and `analysis::stale_narrowings` judges that read, which would go with the
//! declaration. Why not a name a promise handler captures: its capture list would have to follow the
//! rename.
use typeudon_hir::flow::Index;
use typeudon_hir::{HashMap, HashSet};
use typeudon_hir::{
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
    *,
};

/// What a name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Name {
    Local(BindingId),
    Module(BindingId),
}

fn source(initializer: &Expr) -> Option<Name> {
    match initializer.kind {
        ExprKind::Local(binding) => Some(Name::Local(binding)),
        ExprKind::Module(binding) => Some(Name::Module(binding)),
        _ => None,
    }
}

fn forwards(ty: ValueType) -> bool {
    !ty.null
        && !ty.undefined
        && !matches!(
            ty.payload,
            None | Some(
                PayloadKind::Unknown | PayloadKind::OpaqueNonThenable | PayloadKind::View(_)
            )
        )
}

/// Collects the facts that decide which copies are forwarded.
#[derive(Default)]
struct Copies {
    /// The reads that rely on a narrowing.
    relying: HashSet<ExprId>,
    types: HashMap<BindingId, ValueType>,
    mutable: HashSet<BindingId>,
    copies: Vec<(BindingId, Name)>,
    captured: HashSet<BindingId>,
}
impl Copies {
    fn declarations(&mut self, declarations: &[Declaration]) {
        for declaration in declarations {
            self.types
                .insert(declaration.binding.id, declaration.binding.declared);
            if declaration.binding.mutable {
                self.mutable.insert(declaration.binding.id);
            }
            if !self.relying.contains(&declaration.initializer.id)
                && let Some(source) = source(&declaration.initializer)
            {
                self.copies.push((declaration.binding.id, source));
            }
        }
    }
}
impl Visit for Copies {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declarations(declarations),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &expr.kind
        {
            for handler in fulfilled.iter().chain(rejected) {
                self.captured.extend(handler.captures.iter().copied());
            }
        }
        visit::walk_expr(self, expr);
    }
}

struct Forward {
    /// The first name of the chain each copy belongs to.
    roots: HashMap<Name, Name>,
    /// Whether the declaration of a copy goes with its reads.
    remove: bool,
    starts: HashMap<BindingId, ExprId>,
}
impl Forward {
    // Move an initializer only across the single read that stores it. Neither
    // the evaluation point nor the mutable destination's identity changes.
    fn join_starts(&self, block: &mut Block) {
        let mut removed = HashSet::default();
        for i in 1..block.statements.len() {
            let (previous, rest) = block.statements.split_at_mut(i);
            let [start] = previous[i - 1].direct_declarations() else {
                continue;
            };
            let [dest] = rest[0].direct_declarations() else {
                continue;
            };
            if self.starts.get(&start.binding.id) != Some(&dest.initializer.id)
                || !dest.binding.mutable
                || dest.binding.generated
                || dest.binding.declared != start.binding.declared
                || dest.initializer.direct_local() != Some(start.binding.id)
            {
                continue;
            }
            removed.insert(start.binding.id);
            rest[0].kind = StmtKind::Declare(vec![Declaration {
                binding: dest.binding.clone(),
                initializer: start.initializer.clone(),
            }]);
        }
        if !removed.is_empty() {
            block.bindings.retain(|b| !removed.contains(&b.id));
            block.statements.retain(|s| {
                !s.direct_declarations()
                    .iter()
                    .any(|d| removed.contains(&d.binding.id))
            });
        }
    }

    fn declarations(&self, declarations: &mut Vec<Declaration>) {
        if !self.remove {
            return;
        }
        declarations.retain(|declaration| {
            !self
                .roots
                .contains_key(&Name::Local(declaration.binding.id))
        });
    }
    fn block(&self, block: &mut Block) {
        if !self.starts.is_empty() {
            self.join_starts(block);
        }
        if !self.remove {
            return;
        }
        block
            .bindings
            .retain(|binding| !self.roots.contains_key(&Name::Local(binding.id)));
        // Why removed and not left empty: passes read what stands next to a statement.
        block.statements.retain(|statement| {
            !matches!(&statement.kind, StmtKind::Declare(declarations) if declarations.is_empty())
        });
    }
}
impl VisitMut for Forward {
    fn expr(&mut self, expr: &mut Expr) {
        if !self.starts.is_empty() {
            // The sole initialization proof excludes handler and captured reads.
            visit_mut::walk_expr(self, expr);
            return;
        }
        if let Some(name) = source(expr)
            && let Some(&root) = self.roots.get(&name)
        {
            expr.kind = match root {
                Name::Local(binding) => ExprKind::Local(binding),
                Name::Module(binding) => ExprKind::Module(binding),
            };
        }
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &mut expr.kind
        {
            for handler in fulfilled.iter_mut().chain(rejected.iter_mut()) {
                if let PromiseHandlerBody::Block(block) = &mut handler.body {
                    for statement in &mut block.statements {
                        self.stmt(statement);
                    }
                    self.block(block);
                }
            }
        }
        visit_mut::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &mut Stmt) {
        visit_mut::walk_stmt(self, stmt);
        match &mut stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declarations(declarations),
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
            _ => {}
        }
    }
}

/// Makes every read of a copy of a constant a read of that constant. A constant is a `const`
/// declaration; `unwritten_lets` passes `lets` to count an unwritten `let` as one, which it may
/// only do before code generation: the proofs before that are stated for the declarations as
/// written.
pub fn resolve(program: &mut Program, lets: bool) {
    let index = Index::build(program);
    let written: HashSet<BindingId> = index.locals_written_after_declaration().collect();
    let delete_captures: HashSet<BindingId> = index.checked_record_delete_captures().collect();
    let mut found = Copies {
        relying: program
            .literals
            .relying
            .union(&program.unity_reads)
            .copied()
            .collect(),
        ..Copies::default()
    };
    for function in program.functions.values() {
        for parameter in &function.parameters {
            found.types.insert(parameter.binding, parameter.ty);
            // A parameter is a `let`.
            found.mutable.insert(parameter.binding);
        }
        for statement in &function.body.statements {
            found.stmt(statement);
        }
    }
    let modules: HashMap<BindingId, (usize, Binding)> = program
        .modules
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.binding.id, (index, declaration.binding.clone())))
        .collect();
    let constant =
        |binding: &BindingId| modules.get(binding).filter(|(_, binding)| !binding.mutable);
    let mut roots: HashMap<Name, Name> = HashMap::default();
    for &(copy, source) in &found.copies {
        let source_type = match source {
            Name::Local(source) => (!written.contains(&source))
                .then(|| found.types.get(&source).copied())
                .flatten(),
            Name::Module(source) => constant(&source).map(|(_, binding)| binding.declared),
        };
        if let Some(&ty) = found.types.get(&copy)
            && source_type == Some(ty)
            && forwards(ty)
            && !written.contains(&copy)
            && (lets || !found.mutable.contains(&copy))
            && (lets || !matches!(source, Name::Local(source) if found.mutable.contains(&source)))
            && !found.captured.contains(&copy)
            && !delete_captures.contains(&copy)
            && source != Name::Local(copy)
        {
            roots.insert(Name::Local(copy), source);
        }
    }
    for declaration in &program.modules {
        let copy = &declaration.binding;
        if let Some(Name::Module(source)) = source(&declaration.initializer)
            && let Some((above, binding)) = constant(&source)
            && let Some((index, _)) = constant(&copy.id)
            && above < index
            && binding.declared == copy.declared
            && forwards(copy.declared)
        {
            roots.insert(Name::Module(copy.id), Name::Module(source));
        }
    }
    if roots.is_empty() {
        return;
    }
    // A chain of copies reads the first name of it; the loop ends because a copy names a binding
    // declared before it, so no name is its own root.
    for copy in roots.keys().copied().collect::<Vec<_>>() {
        let mut root = roots[&copy];
        while let Some(next) = roots.get(&root) {
            root = *next;
        }
        roots.insert(copy, root);
    }
    // Why the declarations stay before code generation: the proofs there count the names a value
    // has, and those count the copies of a `let` as written.
    let mut pass = Forward {
        roots,
        remove: !lets,
        starts: HashMap::default(),
    };
    if pass.remove {
        program.modules.retain(|declaration| {
            !pass
                .roots
                .contains_key(&Name::Module(declaration.binding.id))
        });
    }
    visit_mut::program(&mut pass, program);
    for function in program.functions.values_mut() {
        pass.block(&mut function.body);
    }
}

/// An immutable Number used only to start the next local can give it the
/// original expression. Forwarding later reads of a written local would
/// instead discard its writes. Only run after admission, before specialization.
pub fn join_initializers(program: &mut Program) {
    let index = Index::build(program);
    let definitions = typeudon_hir::definitions::Definitions::of(program);
    let mut starts = HashMap::default();
    for d in definitions.iter() {
        let id = d.binding.id;
        if d.binding.declared != ValueType::plain(ScalarKind::Number) || d.binding.generated {
            continue;
        }
        let [read] = index.mentions(id).reads.as_slice() else {
            continue;
        };
        if let Some(owner) = index.unit(read.unit).function
            && index
                .sole_local_initialization(id, d.initializer.id, owner)
                .is_some()
            && !program.literals.relying.contains(&read.expr)
            && !program.unity_reads.contains(&read.expr)
            && !program.asserted_reads.contains(&read.expr)
        {
            starts.insert(id, read.expr);
        }
    }
    if starts.is_empty() {
        return;
    }
    let mut pass = Forward {
        roots: HashMap::default(),
        remove: false,
        starts,
    };
    visit_mut::program(&mut pass, program);
    for function in program.functions.values_mut() {
        pass.block(&mut function.body);
    }
}
