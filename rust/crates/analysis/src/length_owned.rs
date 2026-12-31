//! Local arrays whose length the emitter can keep in a typed cell instead of the descriptor.
//!
//! A descriptor is an `Object[]`, so each length stored there is a boxed `Int32`. A private array
//! (`private_arrays`) that only its own binding reads and changes, in its own function, lets the
//! typed cell stand for the descriptor's length until the function hands the array out, and a
//! `return` writes it back once.
//!
//! Why the function must be synchronous and not recursive: the typed cell is one global cell per
//! declaration and is not part of a saved frame.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::host_effect;
use typeudon_hir::{HashMap, HashSet};

pub fn analyze(program: &Program, recursive: impl Fn(FunctionId) -> bool) -> HashSet<BindingId> {
    let private = crate::private_arrays::Names::of(program).fresh_locals(program);
    let mut uses = Uses {
        private: &private,
        owner: None,
        declared: HashMap::default(),
        grows: HashSet::default(),
        rejected: HashSet::default(),
        mentions: Vec::new(),
        finalizers: 0,
        through: HashSet::default(),
    };
    for function in program.functions.values() {
        uses.owner = (!function.is_async && !recursive(function.id)).then_some(function.id);
        visit::function(&mut uses, function);
    }
    let Uses {
        declared,
        grows,
        mut rejected,
        mentions,
        ..
    } = uses;
    // A closure that names the array of an enclosing function reads it through another cell.
    rejected.extend(
        mentions
            .into_iter()
            .filter(|(binding, function)| declared.get(binding).copied() != *function)
            .map(|(binding, _)| binding),
    );
    declared
        .into_keys()
        .filter(|binding| grows.contains(binding) && !rejected.contains(binding))
        .collect()
}

struct Uses<'a> {
    private: &'a HashSet<BindingId>,
    /// The function being visited, when its arrays can qualify.
    owner: Option<FunctionId>,
    declared: HashMap<BindingId, FunctionId>,
    /// Arrays a call changes the length of: the others gain nothing.
    grows: HashSet<BindingId>,
    rejected: HashSet<BindingId>,
    mentions: Vec<(BindingId, Option<FunctionId>)>,
    /// The `try` statements with a `finally` around the current statement.
    finalizers: u32,
    /// The reads the emitter answers from the typed cell: an element access, a `length` read,
    /// the receiver of a call below and the value of a `return`. Any other reads the descriptor.
    through: HashSet<ExprId>,
}

impl Uses<'_> {
    fn declare(&mut self, declaration: &Declaration) {
        let binding = &declaration.binding;
        if let Some(owner) = self.owner
            && self.private.contains(&binding.id)
            && matches!(binding.declared.payload, Some(PayloadKind::Array(_)))
            && !binding.declared.undefined
            && !binding.declared.null
        {
            self.declared.insert(binding.id, owner);
        }
    }
}

impl Visit for Uses<'_> {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations.iter().for_each(|d| self.declare(d)),
            StmtKind::Return(Some(returned)) if self.finalizers == 0 => {
                self.through.insert(returned.id);
            }
            // The write-back happens before a `finally` could still change the array.
            StmtKind::Return(Some(Expr {
                kind: ExprKind::Local(id),
                ..
            })) if self.finalizers > 0 => {
                self.rejected.insert(*id);
            }
            StmtKind::Try {
                body,
                catch,
                finalizer: Some(finalizer),
                ..
            } => {
                self.finalizers += 1;
                for statement in std::iter::once(body)
                    .chain(catch)
                    .flat_map(|b| &b.statements)
                {
                    self.stmt(statement);
                }
                self.finalizers -= 1;
                finalizer.statements.iter().for_each(|s| self.stmt(s));
                return;
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(id) if self.private.contains(id) => {
                self.mentions.push((*id, self.owner));
                if !self.through.contains(&expr.id) {
                    self.rejected.insert(*id);
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, .. })
            | ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } => {
                self.through.insert(array.id);
            }
            ExprKind::Call {
                target: CallTarget::Host(call),
                receiver: Some(receiver),
                ..
            } if let ExprKind::Local(id) = &receiver.kind => match call {
                HostCall::ArrayPush
                | HostCall::ArrayPushHole
                | HostCall::ArrayPop
                | HostCall::ArrayShift
                | HostCall::ArrayUnshift
                | HostCall::ArraySplice => {
                    self.grows.insert(*id);
                    self.through.insert(receiver.id);
                }
                HostCall::ArrayJoin
                | HostCall::ArrayIndexOf
                | HostCall::ArrayLastIndexOf
                | HostCall::ArrayIncludes
                | HostCall::ArraySlice
                | HostCall::ArrayLengthCheck => {
                    self.through.insert(receiver.id);
                }
                _ => {
                    if host_effect(call).array_layout_requirement {
                        self.through.insert(receiver.id);
                    } else {
                        // Another call may hand the array to project code under a second name.
                        self.rejected.insert(*id);
                    }
                }
            },
            _ => {}
        }
        visit::walk_expr(self, expr);
    }

    fn place(&mut self, place: &Place) {
        match place {
            Place::Index { array, .. }
            | Place::Field {
                target: FieldTarget::ArrayLength,
                receiver: Some(array),
            } => {
                self.through.insert(array.id);
            }
            Place::Field { .. } | Place::Local(_) | Place::Module(_) => {}
        }
        visit::walk_place(self, place);
    }
}
