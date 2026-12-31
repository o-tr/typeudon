//! The locals, parameters and object fields whose array no second name reaches, so a change of
//! one leaves every other array alone.
//!
//! Whether there is a second name is `Escape::only_names`'s answer. What this module adds is what
//! a reader needs besides: that each change is made through the name, since `(c ? a : b).push(x)`
//! changes an array that only `a` holds without naming `a`.
use crate::effects::Reference;
use crate::escape::{ArraySite, Escape, Name, WriteKind, builds_unheld};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{ResultKind, host_effect};
use typeudon_externs::host_effects::builds_fresh_array;
use typeudon_hir::{HashMap, HashSet};

/// Why only a scalar or fresh result: an unknown result may be the receiver under another name.
pub(crate) fn keeps_receiver_private(call: &HostCall) -> bool {
    let effect = host_effect(call);
    // Why not a subarray: its result is a view of the receiver's memory, so a store through it
    // writes an element of the receiver under another name.
    matches!(effect.result, ResultKind::Scalar | ResultKind::Fresh)
        && !matches!(call, HostCall::TypedArraySubarray)
}

fn fresh_array(initializer: &Expr) -> bool {
    matches!(
        initializer.kind,
        ExprKind::Array { .. }
            | ExprKind::New {
                target: NewTarget::Array(_) | NewTarget::TypedArrayLiteral(_),
                ..
            }
    )
}

pub(crate) fn list_initializer(initializer: &Expr) -> bool {
    matches!(
        initializer.kind,
        ExprKind::Array { .. }
            | ExprKind::New {
                target: NewTarget::Array(_),
                ..
            }
    )
}

/// The object fields some store gives a value that may already be held, such as the same field of
/// another object. A value a store builds, `fill` answering a new array included, is not one.
pub(crate) fn fields_given_held_values(program: &Program) -> HashSet<FieldId> {
    struct Stores<'a> {
        program: &'a Program,
        held: HashSet<FieldId>,
    }
    impl Stores<'_> {
        fn built(&self, value: &Expr) -> bool {
            match &value.kind {
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::ArrayFill),
                    receiver: Some(receiver),
                    ..
                } => self.built(receiver),
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::TypedArraySubarray),
                    ..
                } => false,
                _ => builds_fresh_array(value) || builds_unheld(self.program, value),
            }
        }
        fn store(&mut self, field: FieldId, value: &Expr) {
            if !self.built(value) {
                self.held.insert(field);
            }
        }
    }
    impl visit::Visit for Stores<'_> {
        fn expr(&mut self, expr: &Expr) {
            match &expr.kind {
                // Only these store the value itself: any other operator computes a scalar.
                ExprKind::Assign {
                    operator:
                        AssignmentOperator::Assign
                        | AssignmentOperator::LogicalAnd
                        | AssignmentOperator::LogicalOr
                        | AssignmentOperator::LogicalNullish,
                    target:
                        Place::Field {
                            target: FieldTarget::Object { field, .. },
                            ..
                        },
                    value,
                } => self.store(*field, value),
                ExprKind::Record { fields, .. } => {
                    for item in fields {
                        match item {
                            RecordItem::Field(field, value) => self.store(*field, value),
                            RecordItem::Spread { fields, .. } => {
                                self.held.extend(fields.iter().map(|&(_, to)| to));
                            }
                            RecordItem::Presence(..) => {}
                        }
                    }
                }
                _ => {}
            }
            visit::walk_expr(self, expr);
        }
    }
    let mut stores = Stores {
        program,
        held: HashSet::default(),
    };
    visit::program(&mut stores, program);
    let declared = program
        .functions
        .values()
        .flat_map(|function| function.object_fields.iter().flatten())
        .map(|field| (field.identity, &field.initializer));
    let persistent = program
        .objects
        .persistent
        .iter()
        .map(|field| (field.identity, &field.initializer));
    for (field, initializer) in declared.chain(persistent) {
        if let Some(initializer) = initializer {
            stores.store(field, initializer);
        }
    }
    stores.held
}

/// The names that hold their arrays alone.
pub(crate) struct Names {
    held: HashMap<Name, Vec<ArraySite>>,
    /// The expressions that read a local or a field, and whether a field is read through the
    /// receiver.
    reads: HashMap<ExprId, (Name, bool)>,
}

impl Names {
    pub(crate) fn of(program: &Program) -> Self {
        let mut found = Found::default();
        visit::program(&mut found, program);
        for function in program.functions.values() {
            found.names.extend(
                function
                    .parameters
                    .iter()
                    .map(|parameter| Name::Local(parameter.binding)),
            );
            found.names.extend(
                function
                    .object_fields
                    .iter()
                    .flatten()
                    .map(|field| Name::ObjectField(field.identity)),
            );
        }
        Self {
            held: Escape::analyze_names(program).only_names(program, &found.names),
            reads: found.reads,
        }
    }

    /// The arrays `name` alone holds, when each change is made through a read of the name, and
    /// with `receiver` through the receiver's own field.
    fn through(&self, name: Name, receiver: bool) -> Option<&[ArraySite]> {
        let arrays = self.held.get(&name)?;
        arrays
            .iter()
            .all(|array| {
                array.writes.iter().all(|(operand, kind)| {
                    // A `fill` of the allocation itself runs before anything names the array.
                    *kind == WriteKind::Fill && *operand == array.expr
                        || self
                            .reads
                            .get(operand)
                            .is_some_and(|&(read, own)| read == name && (own || !receiver))
                })
            })
            .then_some(arrays)
    }

    /// The local or field `reference` alone holds the array `allocation` builds, and no other.
    pub(crate) fn holds_only(&self, reference: &Reference, allocation: ExprId) -> bool {
        let name = match reference {
            Reference::Local(id) => Name::Local(*id),
            Reference::Field(root, _, field) if **root == Reference::This => {
                Name::ObjectField(*field)
            }
            _ => return false,
        };
        self.through(name, true)
            .is_some_and(|arrays| matches!(arrays, [array] if array.expr == allocation))
    }

    /// The object fields whose arrays have no second name, in whichever object holds them.
    pub(crate) fn fields(&self) -> impl Iterator<Item = FieldId> + '_ {
        self.held.keys().filter_map(|&name| match name {
            Name::ObjectField(field) => self.through(name, false).map(|_| field),
            Name::BehaviorField(_) | Name::Module(_) | Name::Local(_) => None,
        })
    }

    fn local(&self, id: BindingId) -> bool {
        self.through(Name::Local(id), false).is_some()
    }

    /// The immutable locals that start as an array literal or a `new` array and hold it alone.
    pub(crate) fn fresh_locals(&self, program: &Program) -> HashSet<BindingId> {
        self.declared(program, |declaration| {
            !declaration.binding.mutable && fresh_array(&declaration.initializer)
        })
    }

    /// The `fresh_locals` that are lists: a typed array drops a store past its end, so only these
    /// grow where an element is stored at their length.
    pub(crate) fn lists(&self, program: &Program) -> HashSet<BindingId> {
        self.declared(program, |declaration| {
            !declaration.binding.mutable && list_initializer(&declaration.initializer)
        })
    }

    pub(crate) fn parameters(&self, program: &Program) -> HashSet<BindingId> {
        program
            .functions
            .values()
            .flat_map(|function| &function.parameters)
            .map(|parameter| parameter.binding)
            .filter(|binding| self.local(*binding))
            .collect()
    }

    fn declared(
        &self,
        program: &Program,
        accepts: impl Fn(&Declaration) -> bool,
    ) -> HashSet<BindingId> {
        struct Declarations<F> {
            accepts: F,
            found: HashSet<BindingId>,
        }
        impl<F: Fn(&Declaration) -> bool> Visit for Declarations<F> {
            fn stmt(&mut self, stmt: &Stmt) {
                if let StmtKind::Declare(declarations)
                | StmtKind::For {
                    init: Some(ForInit::Declarations(declarations)),
                    ..
                } = &stmt.kind
                {
                    self.found.extend(
                        declarations
                            .iter()
                            .filter(|d| (self.accepts)(d))
                            .map(|d| d.binding.id),
                    );
                }
                visit::walk_stmt(self, stmt);
            }
        }
        let mut declarations = Declarations {
            accepts,
            found: HashSet::default(),
        };
        visit::program(&mut declarations, program);
        declarations.found.retain(|binding| self.local(*binding));
        declarations.found
    }
}

pub(super) fn reference(array: &Expr) -> Option<Reference> {
    match &array.kind {
        ExprKind::Local(id) => Some(Reference::Local(*id)),
        ExprKind::Get {
            target: FieldTarget::Object { shape, field },
            receiver,
        } if receiver
            .as_deref()
            .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This)) =>
        {
            Some(Reference::Field(Box::new(Reference::This), *shape, *field))
        }
        _ => None,
    }
}

#[derive(Default)]
struct Found {
    names: HashSet<Name>,
    reads: HashMap<ExprId, (Name, bool)>,
}
impl Visit for Found {
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(id) => {
                self.reads.insert(expr.id, (Name::Local(*id), true));
            }
            ExprKind::Get {
                target: FieldTarget::Object { field, .. },
                receiver,
            } => {
                let own = receiver
                    .as_deref()
                    .is_none_or(|receiver| matches!(receiver.kind, ExprKind::This));
                self.reads.insert(expr.id, (Name::ObjectField(*field), own));
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Declare(declarations)
        | StmtKind::For {
            init: Some(ForInit::Declarations(declarations)),
            ..
        } = &stmt.kind
        {
            self.names
                .extend(declarations.iter().map(|d| Name::Local(d.binding.id)));
        }
        visit::walk_stmt(self, stmt);
    }
}
