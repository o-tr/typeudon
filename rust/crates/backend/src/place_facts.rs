//! Typed place facts, established before emission.
//!
//! A place an assignment or update writes has three faces that must not be confused, and the
//! fact publishes each beside the others so a consumer names the one it reads:
//!
//! - the *receiver identity*: the binding, behaviour field, object shape and field, external
//!   member or indexed array the place denotes. Identity is not the physical carrier a value
//!   is held in: the same object field keeps its shape and ordinal while its cells live in a
//!   fixed object or a heap handle.
//! - the *mutability*: whether a source write to the place is admitted at all. A field of an
//!   initializing receiver is its own class: the emitter admits the write until the
//!   constructor publishes the receiver and only then applies the shape's mutability, a state
//!   decided while emitting, so no single pre-emission verdict covers it.
//! - the *admissible payload*: the type a stored value must fit, when the program facts
//!   establish it. Where they do not, the fact carries the reason instead of a silent default
//!   to the declared type.
//!
//! A carrier rule can still refuse a place this table admits: a host-array behaviour
//! field and an index through it are refused by the carrier admission, which reads the
//! receiver identity and payload recorded here. Mutability answers the declaration's
//! verdict; carrier admissibility is the receiver's payload question beside it.
//!
//! Why beside `expr_types` and not inside it: the refined expression types read a place's
//! payload to answer an assignment's result type, and a place's payload for a local reads the
//! storage type the expression types established. Building the expression types first and the
//! places second, then letting the places settle the assignment results the expression types
//! left as place residuals, keeps each table single-sourced.
//!
//! The emitter keeps one place decision this table does not take over: the publication state of
//! an initializing receiver. The guard in `places::assignment_lvalue` therefore remains, but after
//! admission it can only fire for that visit state; it stays there rather than adding a second
//! readiness walk. The payload-fits refusals of a store (an adapted value against its slot,
//! field or element type) likewise stay in the emitter: the adaptation a store applies to its
//! value is emission behaviour, and moving the refusal before it would need the adaptation
//! mirrored here first.
use super::*;
use hir::visit::{self, Visit};

/// Why an indexed place's payload is not established.
pub(super) const INDEX_PAYLOAD: &str =
    "the element payload of this indexed place is not established from the receiver type";
/// Why a shape lookup for an object place established nothing.
pub(super) const UNKNOWN_SHAPE_FIELD: &str = "the shape does not declare this field";
/// Why an initializing place's payload is not established.
pub(super) const INITIALIZING_FIELD: &str =
    "the initializing receiver's field is not declared by the constructor";
const UNRESOLVED: &str = "the binding is not declared in the walked program";
const EXTERNAL_PAYLOAD: &str = "the external member takes no property value";
const UNSUPPORTED_MEMBER: &str = "assignment to this member is unsupported";

/// Which storage a place denotes. The carrier a value is held in is a later question.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceStorageKind {
    /// A local, module or behaviour-field slot.
    Slot,
    /// One field of a project object.
    ObjectField,
    /// The own-property existence of one field of a project object (a `delete`).
    ObjectPresence,
    /// One element of an indexed container.
    ArrayElement,
    /// A host property reached through its setter.
    External,
    /// One cell of an error packet.
    ErrorField,
    /// A member no assignment reaches: admission refuses the place itself.
    Unsupported,
}

impl PlaceStorageKind {
    pub(super) fn readonly_object_rule(self) -> Option<crate::refusals::RuleId> {
        use crate::refusals::RuleId;
        match self {
            Self::ObjectField => Some(RuleId::ReadonlyObjectFieldAssignment),
            Self::ObjectPresence => Some(RuleId::ReadonlyObjectFieldDeletion),
            _ => None,
        }
    }

    /// The emitted initializing-place receipt is the only mutability decision admission cannot
    /// settle from shape facts. A constructor copy retains its existing exemption at the caller.
    pub(super) fn require_writable_object(self, writable: bool) -> Result<()> {
        let rule = self
            .readonly_object_rule()
            .context("readonly object place kind")?;
        if writable { Ok(()) } else { Err(rule.error()) }
    }
}

/// Whether a source write to the place is admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceMutability {
    /// A write is admitted.
    Writable,
    /// The declaration forbids the write (a `readonly` field, a `const` binding, an
    /// external property without a setter).
    Readonly,
    /// The place holds an object reference no write may reassign: a persistent-object
    /// behaviour field, or a nested object field of a ready layout.
    ObjectReference,
    /// The receiver is a constructor's initializing `this`: a write is admitted until the
    /// receiver is published, and the shape's mutability applies from then on, which only
    /// the emission visit knows.
    Initializing,
    /// No assignment to this member is supported at all.
    NotAssignable,
    /// The facts do not establish the mutability.
    Unknown,
}

/// The identity of a place's receiver, beside the storage it resolves to.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PlaceReceiver {
    Local(BindingId),
    Module(BindingId),
    BehaviorField(FieldId),
    Object {
        shape: ShapeId,
        field: FieldId,
    },
    External {
        member: &'static ExternalMember,
    },
    ErrorField(BuiltinMember),
    /// The array expression whose element the place denotes.
    Index {
        array: ExprId,
    },
    /// Any other member: a built-in, native or length target no assignment reaches.
    Other(FieldTarget),
}

/// What a write to the place does with its right-hand side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceWrite {
    /// `target = value`: the expression answers the value.
    Assign,
    /// `target op= value`: the expression answers the binary result on the place's read.
    Compound(BinaryOperator),
    /// `target &&= / ||= / ??= value`: the expression answers the retained read or the value.
    Logical(LogicalOperator),
    /// `target++` / `++target`: the expression answers the previous or stepped read.
    Update { prefix: bool },
}

/// What is established about one assignment target before emission. `unknown` is `Some`
/// exactly when `payload` is `None`, and names why no payload is established.
#[derive(Clone, Debug)]
pub struct PlaceFact {
    pub receiver: PlaceReceiver,
    pub mutability: PlaceMutability,
    pub storage: PlaceStorageKind,
    /// The writes the enclosing expression performs on the place.
    pub write: PlaceWrite,
    /// The right-hand expression of an assignment, whose refined type the result reads.
    /// `None` for an update, which has no right-hand side.
    pub value: Option<ExprId>,
    /// The type a stored value must fit, when the facts establish it.
    pub payload: Option<ValueType>,
    /// Why no payload is established.
    pub unknown: Option<&'static str>,
}

impl PlaceFact {
    /// The type a read of the place answers with, where the facts establish it: the payload
    /// of a slot, object field or error cell. An element read's presence and an external
    /// read's conversion are emission questions beside this table.
    fn read_type(&self) -> Option<ValueType> {
        match self.storage {
            PlaceStorageKind::Slot
            | PlaceStorageKind::ObjectField
            | PlaceStorageKind::ErrorField => self.payload,
            PlaceStorageKind::ObjectPresence
            | PlaceStorageKind::ArrayElement
            | PlaceStorageKind::External
            | PlaceStorageKind::Unsupported => None,
        }
    }
}

/// The place facts of one program, keyed by the `ExprId` of the assignment or update that
/// writes the place. Built after the refined expression types, on the program the transforms
/// left, so its ids are exactly the ids emission reads; a consumer that transforms the
/// program afterwards must not read it.
#[derive(Clone, Default)]
pub struct PlaceFacts {
    facts: HashMap<ExprId, PlaceFact>,
}

impl PlaceFacts {
    pub(super) fn build(program: &Program, semantic: &SemanticTypes) -> Self {
        // The type of every constructor-declared field, by field identity alone: field
        // identities are declared once, so an initializing place's payload is the same
        // under every shape that projects it. An identity declared with two types is
        // dropped, as in the expression types' field table.
        let mut initializing_fields: HashMap<FieldId, ValueType> = HashMap::default();
        let mut ambiguous: HashSet<FieldId> = HashSet::default();
        for function in program.functions.values() {
            if let Some(fields) = &function.object_fields {
                for field in fields {
                    match initializing_fields.get(&field.identity) {
                        Some(existing) if *existing != field.ty => {
                            ambiguous.insert(field.identity);
                        }
                        _ => {
                            initializing_fields.insert(field.identity, field.ty);
                        }
                    }
                }
            }
        }
        for field in ambiguous {
            initializing_fields.remove(&field);
        }
        let mut build = Build {
            program,
            semantic,
            facts: HashMap::default(),
            constructor: false,
            constructor_copy: false,
            mutable_locals: HashMap::default(),
            module_types: program
                .modules
                .iter()
                .map(|declaration| (declaration.binding.id, declaration.binding.declared))
                .collect(),
            module_mutable: program
                .modules
                .iter()
                .map(|declaration| (declaration.binding.id, declaration.binding.mutable))
                .collect(),
            behavior_fields: program
                .fields
                .iter()
                .map(|field| (field.identity, field))
                .collect(),
            persistent: program
                .objects
                .persistent
                .iter()
                .map(|field| (field.identity, field.shape))
                .collect(),
            initializing_fields,
        };
        visit::initializers(&mut build, program);
        let mut identities: Vec<_> = program.functions.keys().copied().collect();
        identities.sort_unstable();
        for identity in identities {
            let function = &program.functions[&identity];
            build.constructor = function.kind == CallableKind::Constructor;
            build.constructor_copy = program.objects.constructor_methods.contains(&identity);
            for parameter in &function.parameters {
                build.mutable_locals.insert(parameter.binding, true);
            }
            for local in &function.default_locals {
                build.mutable_locals.insert(local.id, local.mutable);
            }
            build.bindings(&function.body.bindings);
            visit::function(&mut build, function);
        }
        Self { facts: build.facts }
    }

    pub fn fact(&self, id: ExprId) -> Option<&PlaceFact> {
        self.facts.get(&id)
    }
    /// Every fact, for the audit that reports coverage by storage kind.
    pub fn facts(&self) -> &HashMap<ExprId, PlaceFact> {
        &self.facts
    }

    /// Settle the assignment and update results the expression types left as place
    /// residuals, from the place payloads here and the refined right-hand types beside
    /// them. A place whose mutability is the initializing class keeps its residual: the
    /// read it answers with depends on the publication state at emission.
    pub(super) fn apply_assignment_results(&self, semantic: &mut SemanticTypes) {
        for (id, fact) in &self.facts {
            if fact.mutability == PlaceMutability::Initializing || semantic.semantic(*id).is_some()
            {
                continue;
            }
            let Some(read_ty) = fact.read_type() else {
                continue;
            };
            let rhs = fact.value.and_then(|value| semantic.semantic(value));
            let settled = match fact.write {
                PlaceWrite::Assign => None,
                PlaceWrite::Compound(operator) => {
                    rhs.and_then(|rhs| operators::binary_type_of(operator, read_ty, rhs))
                }
                PlaceWrite::Logical(operator) => rhs.and_then(|rhs| {
                    if operator == LogicalOperator::Coalesce {
                        read_ty.nullish_result(rhs)
                    } else {
                        read_ty.join(rhs)
                    }
                    .ok()
                }),
                PlaceWrite::Update { .. } => {
                    if read_ty == ValueType::plain(ScalarKind::Number) {
                        Some(ValueType::plain(ScalarKind::Number))
                    } else if read_ty == ValueType::plain(ScalarKind::BigInt) {
                        Some(read_ty)
                    } else {
                        None
                    }
                }
            };
            if let Some(ty) = settled {
                semantic.set_semantic(*id, ty);
            }
        }
    }
}

struct Build<'a> {
    program: &'a Program,
    semantic: &'a SemanticTypes,
    facts: HashMap<ExprId, PlaceFact>,
    /// Whether the function being walked is a constructor.
    constructor: bool,
    /// Whether the function being walked is the copy of a built base's constructor that a class
    /// below runs as a method.
    constructor_copy: bool,
    /// Whether each local met so far may be assigned, recorded as declarations are walked.
    mutable_locals: HashMap<BindingId, bool>,
    module_types: HashMap<BindingId, ValueType>,
    module_mutable: HashMap<BindingId, bool>,
    behavior_fields: HashMap<FieldId, &'a Field>,
    persistent: HashMap<FieldId, ShapeId>,
    initializing_fields: HashMap<FieldId, ValueType>,
}

impl<'a> Build<'a> {
    fn bindings(&mut self, bindings: &[Binding]) {
        for binding in bindings {
            self.mutable_locals.insert(binding.id, binding.mutable);
        }
    }

    fn fact(&self, place: &Place, write: PlaceWrite, value: Option<ExprId>) -> PlaceFact {
        match place {
            Place::Local(id) => {
                let (payload, unknown) = self.semantic.binding_storage(*id);
                let unknown = unknown.map(crate::expr_types::UnknownReason::text);
                PlaceFact {
                    receiver: PlaceReceiver::Local(*id),
                    mutability: if self.mutable_locals.get(id) == Some(&false) {
                        PlaceMutability::Readonly
                    } else {
                        PlaceMutability::Writable
                    },
                    storage: PlaceStorageKind::Slot,
                    write,
                    value,
                    payload,
                    unknown,
                }
            }
            Place::Module(id) => {
                let payload = self.module_types.get(id).copied();
                PlaceFact {
                    receiver: PlaceReceiver::Module(*id),
                    mutability: if self.module_mutable.get(id) == Some(&false) {
                        PlaceMutability::Readonly
                    } else {
                        PlaceMutability::Writable
                    },
                    storage: PlaceStorageKind::Slot,
                    write,
                    value,
                    unknown: payload.map_or(Some(UNRESOLVED), |_| None),
                    payload,
                }
            }
            Place::Index { array, .. } => {
                let payload = self
                    .semantic
                    .semantic(array.id)
                    .and_then(|ty| match ty.payload {
                        Some(PayloadKind::Array(kind)) => Some(kind.value_type()),
                        Some(PayloadKind::NativeArray(kind)) => {
                            Some(ValueType::plain(kind.element()))
                        }
                        Some(PayloadKind::ExternalArray(element, _)) => Some(element.value_type()),
                        Some(PayloadKind::Scalar(ScalarKind::String)) => {
                            Some(ValueType::plain(ScalarKind::String))
                        }
                        _ => None,
                    });
                PlaceFact {
                    receiver: PlaceReceiver::Index { array: array.id },
                    mutability: PlaceMutability::Writable,
                    storage: PlaceStorageKind::ArrayElement,
                    write,
                    value,
                    unknown: payload.map_or(Some(INDEX_PAYLOAD), |_| None),
                    payload,
                }
            }
            Place::Field { target, receiver } => {
                self.field_fact(*target, receiver.as_deref(), write, value)
            }
        }
    }

    fn field_fact(
        &self,
        target: FieldTarget,
        receiver: Option<&Expr>,
        write: PlaceWrite,
        value: Option<ExprId>,
    ) -> PlaceFact {
        match target {
            FieldTarget::Behavior(field) => {
                if let Some(shape) = self.persistent.get(&field) {
                    return PlaceFact {
                        receiver: PlaceReceiver::BehaviorField(field),
                        mutability: PlaceMutability::ObjectReference,
                        storage: PlaceStorageKind::Slot,
                        write,
                        value,
                        payload: Some(ValueType::object(*shape)),
                        unknown: None,
                    };
                }
                let declaration = self.behavior_fields.get(&field);
                PlaceFact {
                    receiver: PlaceReceiver::BehaviorField(field),
                    mutability: match declaration {
                        Some(field) if !field.mutable => PlaceMutability::Readonly,
                        Some(_) => PlaceMutability::Writable,
                        None => PlaceMutability::Unknown,
                    },
                    storage: PlaceStorageKind::Slot,
                    write,
                    value,
                    payload: declaration.map(|field| field.ty),
                    unknown: declaration.map_or(Some(UNRESOLVED), |_| None),
                }
            }
            FieldTarget::Object { shape, field }
            | FieldTarget::ObjectPresence { shape, field, .. } => {
                let storage = if matches!(target, FieldTarget::Object { .. }) {
                    PlaceStorageKind::ObjectField
                } else {
                    PlaceStorageKind::ObjectPresence
                };
                // The initializing receiver reads its field type joined with `undefined`
                // until publication, as the emitter's pre-publication branch lowers it.
                let initializing = self.constructor
                    && matches!(
                        receiver,
                        None | Some(Expr {
                            kind: ExprKind::This,
                            ..
                        })
                    );
                if initializing {
                    let payload = self
                        .initializing_fields
                        .get(&field)
                        .and_then(|ty| ty.join(ValueType::UNDEFINED).ok());
                    return PlaceFact {
                        receiver: PlaceReceiver::Object { shape, field },
                        mutability: if payload.is_some() {
                            PlaceMutability::Initializing
                        } else {
                            PlaceMutability::Unknown
                        },
                        storage,
                        write,
                        value,
                        unknown: payload.map_or(Some(INITIALIZING_FIELD), |_| None),
                        payload,
                    };
                }
                let ready = self
                    .program
                    .objects
                    .shapes
                    .get(&shape)
                    .and_then(|fields| fields.iter().find(|ready| ready.identity() == field));
                let own_receiver = matches!(
                    receiver,
                    None | Some(Expr {
                        kind: ExprKind::This,
                        ..
                    })
                );
                let (payload, mutability) = match ready {
                    Some(ReadyField::Scalar(field)) => (
                        Some(field.ty),
                        if field.mutable || (self.constructor_copy && own_receiver) {
                            PlaceMutability::Writable
                        } else {
                            PlaceMutability::Readonly
                        },
                    ),
                    Some(ReadyField::ConstructedValue { ty, mutable, .. }) => (
                        Some(*ty),
                        if *mutable || (self.constructor_copy && own_receiver) {
                            PlaceMutability::Writable
                        } else {
                            PlaceMutability::Readonly
                        },
                    ),
                    Some(ReadyField::Object(child)) => (
                        Some(ValueType::object(child.shape)),
                        PlaceMutability::ObjectReference,
                    ),
                    None => (None, PlaceMutability::Unknown),
                };
                let unknown = payload.map_or(Some(UNKNOWN_SHAPE_FIELD), |_| None);
                PlaceFact {
                    receiver: PlaceReceiver::Object { shape, field },
                    mutability,
                    storage,
                    write,
                    value,
                    payload,
                    unknown,
                }
            }
            FieldTarget::Native(NativeMember::External(member)) => {
                let (payload, mutability) = match &member.access {
                    ExternalAccess::Property {
                        setter: Some(_),
                        value,
                        ..
                    } => (Some(*value), PlaceMutability::Writable),
                    ExternalAccess::Property { value, .. } => {
                        (Some(*value), PlaceMutability::Readonly)
                    }
                    _ => (None, PlaceMutability::NotAssignable),
                };
                let unknown = payload.map_or(Some(EXTERNAL_PAYLOAD), |_| None);
                PlaceFact {
                    receiver: PlaceReceiver::External { member },
                    mutability,
                    storage: PlaceStorageKind::External,
                    write,
                    value,
                    payload,
                    unknown,
                }
            }
            FieldTarget::Builtin(member @ BuiltinMember::ErrorField(..)) => PlaceFact {
                receiver: PlaceReceiver::ErrorField(member),
                mutability: PlaceMutability::Writable,
                storage: PlaceStorageKind::ErrorField,
                write,
                value,
                payload: Some(ValueType::plain(expr_types::builtin_member_kind(member))),
                unknown: None,
            },
            other => PlaceFact {
                receiver: PlaceReceiver::Other(other),
                mutability: PlaceMutability::NotAssignable,
                storage: PlaceStorageKind::Unsupported,
                write,
                value,
                payload: None,
                unknown: Some(UNSUPPORTED_MEMBER),
            },
        }
    }
}

impl Visit for Build<'_> {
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
            StmtKind::ForOf { binding, .. } => {
                self.bindings(std::slice::from_ref(binding));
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
            StmtKind::For {
                init: Some(ForInit::Expression(_)) | None,
                ..
            }
            | StmtKind::Eval(_)
            | StmtKind::Empty
            | StmtKind::If { .. }
            | StmtKind::While { .. }
            | StmtKind::DoWhile { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_) => {}
        }
        visit::walk_stmt(self, stmt);
    }
    fn expr(&mut self, expr: &Expr) {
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
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                let write = if *operator == AssignmentOperator::Assign {
                    Some(PlaceWrite::Assign)
                } else if let Some(logical) = operator.to_logical_operator() {
                    Some(PlaceWrite::Logical(logical))
                } else {
                    operator.to_binary_operator().map(PlaceWrite::Compound)
                };
                if let Some(write) = write {
                    let fact = self.fact(target, write, Some(value.id));
                    self.facts.insert(expr.id, fact);
                }
            }
            ExprKind::Update { target, prefix, .. } => {
                let fact = self.fact(target, PlaceWrite::Update { prefix: *prefix }, None);
                self.facts.insert(expr.id, fact);
            }
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Get { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Await(_)
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => {}
        }
        visit::walk_expr(self, expr);
    }
}
