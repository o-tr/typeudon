//! Admission of the accesses that the declarations and the shape of the access settle: a behaviour
//! field that holds a host array (`ExternalArray`) or a class instance, a `const` or read-only
//! target, and a member that cannot be assigned. The declared type, the declared mutability and the
//! position of the access decide them, so no emitted value is needed.
//!
//! Why a walk over every statement, branches included: the check used to run in the emitter, which
//! skips the statements it proves dead. The program refuses an unsupported access wherever it is
//! written, and a body is emitted whether or not a caller reaches it.
#![allow(clippy::disallowed_macros, clippy::disallowed_methods)]
use super::*;
use hir::visit::{self, Visit};

const READ_ONLY: &str = ValueType::EXTERNAL_ARRAY_READ_ONLY;

pub(super) fn check(program: &Program) -> Result<()> {
    let mut check = Check {
        external_arrays: program
            .fields
            .iter()
            .filter_map(|field| match field.ty.payload {
                Some(PayloadKind::ExternalArray(element, _)) => Some((field.identity, element)),
                _ => None,
            })
            .collect(),
        persistent: program
            .objects
            .persistent
            .iter()
            .map(|field| field.identity)
            .collect(),
        readonly_fields: program
            .fields
            .iter()
            .filter(|field| !field.mutable)
            .map(|field| field.identity)
            .collect(),
        modules: program
            .modules
            .iter()
            .map(|declaration| (declaration.binding.id, declaration.binding.mutable))
            .collect(),
        locals: HashMap::default(),
        operands: HashSet::default(),
        origin: Origin::default(),
        refusal: None,
    };
    visit::initializers(&mut check, program);
    for function in program.functions.values() {
        check.bindings(&function.body.bindings);
        check.bindings(&function.default_locals);
        visit::function(&mut check, function);
    }
    check.refusal.map_or(Ok(()), Err)
}

struct Check {
    /// The element kind of every behaviour field that holds a host array.
    external_arrays: HashMap<FieldId, InspectorElement>,
    persistent: HashSet<FieldId>,
    readonly_fields: HashSet<FieldId>,
    /// Whether each module binding may be assigned.
    modules: HashMap<BindingId, bool>,
    /// Whether each local declared so far may be assigned. A binding is declared before any
    /// statement that names it, so the walk has recorded it by the time it is assigned.
    locals: HashMap<BindingId, bool>,
    /// The field reads that sit where an array is read through: an index, `length`, a `for of`
    /// source or the receiver of a search. Only there is the carrier admitted; passing, returning,
    /// storing or comparing it is refused.
    operands: HashSet<ExprId>,
    /// The enclosing expression whose origin the emitter's diagnostic would carry.
    origin: Origin,
    refusal: Option<anyhow::Error>,
}

impl Check {
    fn refuse(&mut self, error: anyhow::Error) {
        self.refusal
            .get_or_insert_with(|| hir::in_construct(error, "expression", self.origin));
    }
    fn bindings(&mut self, bindings: &[Binding]) {
        for binding in bindings {
            self.locals.insert(binding.id, binding.mutable);
        }
    }
    fn operand(&mut self, expr: &Expr) {
        self.operands.insert(expr.id);
    }
    fn carrier(&self, expr: &Expr) -> bool {
        matches!(
            &expr.kind,
            ExprKind::Get {
                target: FieldTarget::Behavior(field),
                ..
            } if self.external_arrays.contains_key(field)
        )
    }
    /// What a host array supports of the searches: `indexOf` over strings, and nothing else.
    fn search(&mut self, host: HostCall, receiver: &Expr, arity: usize) {
        let ExprKind::Get {
            target: FieldTarget::Behavior(field),
            ..
        } = &receiver.kind
        else {
            return;
        };
        let Some(element) = self.external_arrays.get(field) else {
            return;
        };
        match host {
            HostCall::ArrayIndexOf if arity != 1 => {
                self.refuse(typeudon_hir::Unsupported::reject(
                    "inspector array indexOf takes the searched element only",
                ));
            }
            HostCall::ArrayIndexOf if element.index_of_needle_kind().is_none() => {
                self.refuse(typeudon_hir::Unsupported::reject(format!(
                    "{READ_ONLY}; indexOf searches an array of strings only"
                )));
            }
            HostCall::ArrayLastIndexOf | HostCall::ArrayJoin => {
                self.refuse(typeudon_hir::Unsupported::reject(READ_ONLY));
            }
            HostCall::ArrayIncludes => self.refuse(typeudon_hir::Unsupported::reject(
                "includes searches a JavaScript array of numbers, strings or booleans only",
            )),
            _ => {}
        }
    }
    fn write_refusal() -> anyhow::Error {
        typeudon_hir::Unsupported::reject(format!(
            "{READ_ONLY}; neither the array nor its elements can be assigned"
        ))
    }
}

impl Visit for Check {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => self.bindings(&block.bindings),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.bindings(std::slice::from_ref(&declaration.binding));
                }
            }
            StmtKind::ForOf {
                binding, iterable, ..
            } => {
                self.bindings(std::slice::from_ref(binding));
                self.operand(iterable);
            }
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.bindings(&block.bindings);
                }
            }
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &Place) {
        match place {
            Place::Local(id) if self.locals.get(id) == Some(&false) => {
                self.refuse(typeudon_hir::Unsupported::reject(
                    "cannot assign to const binding",
                ));
            }
            Place::Module(id) if self.modules.get(id) == Some(&false) => {
                self.refuse(typeudon_hir::Unsupported::reject(
                    "cannot assign to const module binding",
                ));
            }
            Place::Index { array, .. } => {
                self.operand(array);
                if self.carrier(array) {
                    self.refuse(Self::write_refusal());
                }
            }
            Place::Field {
                target: FieldTarget::Behavior(field),
                ..
            } => {
                if self.external_arrays.contains_key(field) {
                    self.refuse(Self::write_refusal());
                } else if self.readonly_fields.contains(field) {
                    self.refuse(typeudon_hir::Unsupported::reject(
                        "cannot assign to readonly field",
                    ));
                } else if self.persistent.contains(field) {
                    self.refuse(typeudon_hir::Unsupported::reject(
                        "reassigning a field that holds a class instance is not supported",
                    ));
                }
            }
            Place::Field {
                target: FieldTarget::Native(NativeMember::External(member)),
                receiver,
            } => {
                let ExternalAccess::Property { setter, .. } = &member.access else {
                    self.refuse(typeudon_hir::Unsupported::reject(
                        "internal: an assignment to an external member that has no property setter reached admission; the type check refuses a write to a read-only member",
                    ));
                    return;
                };
                if setter.is_none() {
                    self.refuse(typeudon_hir::Unsupported::reject(
                        "cannot assign to readonly external property",
                    ));
                } else if !member.is_static && receiver.is_none() {
                    self.refuse(anyhow::anyhow!("external property lacks receiver"));
                }
            }
            Place::Field {
                target: FieldTarget::Object { .. } | FieldTarget::ObjectPresence { .. },
                ..
            }
            | Place::Field {
                target: FieldTarget::Builtin(BuiltinMember::ErrorField(..)),
                receiver: Some(_),
            }
            | Place::Local(_)
            | Place::Module(_) => {}
            Place::Field { .. } => self.refuse(typeudon_hir::Unsupported::reject(
                "assignment to this member of a built-in value is unsupported",
            )),
        }
        visit::walk_place(self, place);
    }
    fn expr(&mut self, expr: &Expr) {
        let previous = self.origin;
        self.origin = expr.origin;
        match &expr.kind {
            ExprKind::PromiseThen {
                fulfilled,
                rejected,
                ..
            } => {
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    self.bindings(&handler.parameters);
                    if let PromiseHandlerBody::Block(block) = &handler.body {
                        self.bindings(&block.bindings);
                    }
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => self.operand(array),
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => self.operand(receiver),
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        host @ (HostCall::ArrayIndexOf
                        | HostCall::ArrayIncludes
                        | HostCall::ArrayLastIndexOf
                        | HostCall::ArrayJoin),
                    ),
                receiver: Some(receiver),
                arguments,
                ..
            } => {
                self.operand(receiver);
                self.search(*host, receiver, arguments.len());
            }
            _ => {}
        }
        if self.carrier(expr) && !self.operands.contains(&expr.id) {
            self.refuse(typeudon_hir::Unsupported::reject(format!(
                "{READ_ONLY}; it cannot be passed, returned, stored or compared"
            )));
        }
        visit::walk_expr(self, expr);
        self.origin = previous;
    }
}
