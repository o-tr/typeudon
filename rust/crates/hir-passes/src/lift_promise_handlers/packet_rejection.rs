//! A live reason is an owned immutable exception packet. A write replaces the
//! reference, not the packet, so reads and resumed frames cannot see a stale kind.
use super::*;
use typeudon_hir::actions::{plain_local_replacement, plain_local_replacement_mut, read_member};
use typeudon_hir::flow::{checked_expression_carrier, entry_read_facts, ordinary_entry_carrier};

#[derive(Clone, Copy)]
enum Read {
    Value(ValueType),
    Packet,
    Text,
}
#[derive(Clone, Copy)]
struct Store {
    ty: ValueType,
    used: bool,
}
/// A packet with a proved actual Promise cell, with or without an ordinary alternative.
#[derive(Clone, Copy)]
pub(super) enum PacketAdoption {
    Started,
    Mixed(ValueType),
}

pub(super) struct Storage {
    binding: BindingId,
    reads: HashMap<ExprId, Read>,
    stores: HashMap<ExprId, Store>,
    replacement: Option<ValueType>,
    returns_packet: bool,
    pub(super) adoption: Option<PacketAdoption>,
}

impl Storage {
    /// Only a directly authenticated nonprimitive construction or an ordinary
    /// checked carrier may replace this packet. Unknown aliases need a proof of
    /// identity and thenable/result semantics that this entrance does not establish.
    pub(super) fn prove(
        handler: &PromiseHandler,
        binding: BindingId,
        checked: &HashMap<ExprId, ValueType>,
        program: &Program,
    ) -> Option<Self> {
        let body = &handler.body;
        let definitions = typeudon_hir::definitions::Definitions::of_handler(body);
        let mut writes = HashMap::default();
        typeudon_hir::flow::live_entry_domain(
            body.into(),
            binding,
            (),
            |value| {
                let ty = nonprimitive_origin(value, &definitions, program, &mut HashSet::default())
                    .or_else(|| {
                        checked_expression_carrier(value, checked)
                            .filter(|ty| ordinary_entry_carrier(*ty))
                    })?;
                writes.insert(value.id, ty);
                Some(())
            },
            |(), ()| Some(()),
        )?;
        Self::with_writes(handler, binding, &writes, None)
    }

    pub(super) fn with_writes(
        handler: &PromiseHandler,
        binding: BindingId,
        writes: &HashMap<ExprId, ValueType>,
        adoption: Option<PacketAdoption>,
    ) -> Option<Self> {
        let body = &handler.body;
        let mut replacement: Option<ValueType> = None;
        for &ty in writes.values() {
            if !ordinary_entry_carrier(ty) {
                replacement = None;
                break;
            }
            replacement = Some(match replacement {
                None => ty,
                Some(old) => old.join(ty).ok()?,
            });
        }
        let error = ValueType::builtin(BuiltinKind::Error);
        let facts = entry_read_facts(
            body.into(),
            binding,
            &|expr| error_discriminator(expr, binding).is_some(),
            &|value| writes.get(&value.id) == Some(&error),
        )?;
        let mut uses = Uses {
            binding,
            writes,
            adoption,
            replaced: &facts.replaced,
            guarded: &facts.guarded,
            replacement,
            thenable_free_source: handler.thenable_free_source,
            returns_packet: false,
            reads: HashMap::default(),
            stores: HashMap::default(),
            valid: true,
        };
        match body {
            PromiseHandlerBody::Block(block) => {
                for stmt in &block.statements {
                    uses.stmt(stmt);
                }
            }
            PromiseHandlerBody::Expression(value) => uses.result_expr(value),
        }
        uses.valid.then_some(Self {
            binding,
            reads: uses.reads,
            stores: uses.stores,
            replacement,
            returns_packet: uses.returns_packet,
            adoption,
        })
    }

    pub(super) fn result_carrier(&self) -> ValueType {
        if self.returns_packet {
            ValueType::OPAQUE_NON_THENABLE
        } else {
            self.replacement.unwrap_or(ValueType::UNKNOWN)
        }
    }
}

/// The existing immutable definition census is the only way to follow a
/// nonprimitive replacement alias. A source annotation or opaque copy is not
/// its actual carrier, and the object itself is never reconstructed.
fn nonprimitive_origin(
    value: &Expr,
    definitions: &typeudon_hir::definitions::Definitions<'_>,
    program: &Program,
    seen: &mut HashSet<BindingId>,
) -> Option<ValueType> {
    match &value.kind {
        ExprKind::New {
            target: NewTarget::Builtin(BuiltinKind::Error, _),
            ..
        } => Some(ValueType::builtin(BuiltinKind::Error)),
        ExprKind::Record { shape, .. } if program.is_plain_object(*shape) => Some(ValueType {
            payload: Some(PayloadKind::Object(*shape)),
            null: false,
            undefined: false,
        }),
        ExprKind::Local(binding) => {
            if !seen.insert(*binding) {
                return None;
            }
            let declaration = definitions.declaration(*binding)?;
            let source = nonprimitive_origin(&declaration.initializer, definitions, program, seen)?;
            (declaration.binding.declared == source).then_some(source)
        }
        ExprKind::Await(_)
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Get { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. }
        | ExprKind::PromiseThen { .. } => None,
    }
}

/// The lowering has authenticated this discriminator for the actual writable
/// rejection binding; neither a source assertion nor a different alias is a guard.
fn error_discriminator(expr: &Expr, binding: BindingId) -> Option<&Expr> {
    match &expr.kind {
        ExprKind::Call {
            target: CallTarget::Host(HostCall::ReasonPacketIsError),
            receiver: Some(receiver),
            arguments,
        } if receiver.direct_local() == Some(binding) && arguments.is_empty() => Some(receiver),
        ExprKind::Await(_)
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::NumberText { .. }
        | ExprKind::Literal(_)
        | ExprKind::Local(_)
        | ExprKind::Module(_)
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Logical { .. }
        | ExprKind::Conditional { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Update { .. }
        | ExprKind::Call { .. }
        | ExprKind::New { .. }
        | ExprKind::Get { .. }
        | ExprKind::Index(_)
        | ExprKind::Record { .. }
        | ExprKind::Array { .. }
        | ExprKind::Template { .. }
        | ExprKind::PromiseThen { .. } => None,
    }
}

/// A packet is not an arbitrary unknown value. Only known observations may
/// consume a live nonprimitive, and a scalar after a proved replacement may
/// escape as an ordinary value. The consumer receives the exact use receipts.
struct Uses<'a> {
    binding: BindingId,
    writes: &'a HashMap<ExprId, ValueType>,
    adoption: Option<PacketAdoption>,
    replaced: &'a HashSet<ExprId>,
    guarded: &'a HashSet<ExprId>,
    replacement: Option<ValueType>,
    thenable_free_source: bool,
    returns_packet: bool,
    reads: HashMap<ExprId, Read>,
    stores: HashMap<ExprId, Store>,
    valid: bool,
}
impl Uses<'_> {
    fn value_type(&self, read: &Expr) -> ValueType {
        if self.replaced.contains(&read.id) {
            self.replacement.unwrap_or(ValueType::UNKNOWN)
        } else {
            ValueType::UNKNOWN
        }
    }
    /// A selected normal completion may expose the actual saved value, not the packet
    /// itself. Reuse the checked whole-program thenable census and the finite original/
    /// replacement packet origins established above. No other opaque read is widened.
    fn result_expr(&mut self, expr: &Expr) {
        if expr.direct_local() == Some(self.binding) {
            if self.adoption.is_some() {
                self.read(expr, Read::Packet);
                return;
            }
            let ty = self.value_type(expr);
            if ordinary_entry_carrier(ty) {
                self.read(expr, Read::Value(ty));
            } else if self.thenable_free_source {
                self.returns_packet = true;
                self.read(expr, Read::Value(ValueType::OPAQUE_NON_THENABLE));
            } else {
                self.valid = false;
            }
        } else if let Some((test, yes, no)) = expr.conditional_parts() {
            self.expr(test);
            self.result_expr(yes);
            self.result_expr(no);
        } else {
            self.expr(expr);
        }
    }
    fn read(&mut self, read: &Expr, how: Read) {
        self.reads.insert(read.id, how);
    }
    fn store(&mut self, expr: &Expr, value: &Expr, used: bool) {
        let ty = self.writes[&value.id];
        self.valid &= !used || (self.adoption.is_none() && ordinary_entry_carrier(ty));
        self.stores.insert(expr.id, Store { ty, used });
        self.expr(value);
    }
}
impl Visit for Uses<'_> {
    fn expr(&mut self, expr: &Expr) {
        if expr.direct_local() == Some(self.binding) {
            let ty = self.value_type(expr);
            self.valid &= ordinary_entry_carrier(ty);
            self.read(expr, Read::Value(ty));
            return;
        }
        if let Some(value) = plain_local_replacement(expr, self.binding) {
            self.store(expr, value, true);
            return;
        }
        if self.adoption.is_some()
            && let Some((value, to)) = expr.narrowed_projection()
            && value.direct_local() == Some(self.binding)
            && ordinary_entry_carrier(to)
        {
            self.read(value, Read::Value(ValueType::UNKNOWN));
            return;
        }
        if let Some(receiver) = error_discriminator(expr, self.binding) {
            self.read(receiver, Read::Packet);
            return;
        }
        if let Some((target, receiver)) = read_member(&expr.kind)
            && receiver.direct_local() == Some(self.binding)
        {
            // A current Error establishes its universal members, not a
            // subclass cell merely named by an annotation.
            let supported = LiftedErrorMember::from_target(target)
                .is_some_and(|member| member.required_cell().is_none());
            self.valid &= supported && self.guarded.contains(&receiver.id);
            self.read(
                receiver,
                Read::Value(ValueType::builtin(BuiltinKind::Error)),
            );
            return;
        }
        match &expr.kind {
            ExprKind::Unary {
                operator: UnaryOperator::Typeof,
                argument,
            } if argument.direct_local() == Some(self.binding) => {
                self.read(argument, Read::Value(self.value_type(argument)))
            }
            ExprKind::Template { expressions, .. } => {
                for part in expressions {
                    if part.direct_local() == Some(self.binding) {
                        self.valid &= self.adoption.is_none();
                        self.read(part, Read::Text);
                    } else {
                        self.expr(part);
                    }
                }
            }
            ExprKind::Await(_)
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::MixedNarrow { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::PromiseThen { .. } => visit::walk_expr(self, expr),
        }
    }
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Return(Some(value)) => self.result_expr(value),
            StmtKind::Throw(value) if value.direct_local() == Some(self.binding) => {
                self.read(value, Read::Packet)
            }
            StmtKind::Eval(expr) if plain_local_replacement(expr, self.binding).is_some() => self
                .store(
                    expr,
                    plain_local_replacement(expr, self.binding).expect("actual write"),
                    false,
                ),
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
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Return(_)
            | StmtKind::Throw(_)
            | StmtKind::Try { .. } => visit::walk_stmt(self, stmt),
        }
    }
}

pub(super) fn rewrite(lifter: &mut Lifter<'_>, body: &mut PromiseHandlerBody, storage: &Storage) {
    struct Rewrite<'a, 'p> {
        lifter: &'a mut Lifter<'p>,
        storage: &'a Storage,
    }
    impl Rewrite<'_, '_> {
        fn wrap(&mut self, expr: &mut Expr, host: HostCall) {
            let inner = self.lifter.expr_of(
                std::mem::replace(&mut expr.kind, ExprKind::Literal(Literal::Undefined)),
                expr.origin,
            );
            expr.kind = ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(Box::new(inner)),
                arguments: Vec::new(),
            };
        }
        fn store(&mut self, expr: &mut Expr, store: Store) {
            let value = plain_local_replacement_mut(expr, self.storage.binding)
                .expect("proved plain replacement");
            self.expr(value);
            let origin = value.origin;
            let original = std::mem::replace(
                value,
                self.lifter
                    .expr_of(ExprKind::Literal(Literal::Undefined), origin),
            );
            value.kind = ExprKind::Call {
                target: CallTarget::Host(HostCall::ReasonPacketPack(store.ty)),
                receiver: Some(Box::new(original)),
                arguments: Vec::new(),
            };
            if store.used {
                self.wrap(expr, HostCall::ReasonPacketValue(store.ty));
            } else {
                expr.id = self
                    .lifter
                    .next
                    .expression_id()
                    .expect("packet store identity");
            }
        }
    }
    impl VisitMut for Rewrite<'_, '_> {
        fn expr(&mut self, expr: &mut Expr) {
            if let Some(&how) = self.storage.reads.get(&expr.id) {
                match how {
                    Read::Value(ty) => self.wrap(expr, HostCall::ReasonPacketValue(ty)),
                    Read::Packet => {
                        expr.id = self
                            .lifter
                            .next
                            .expression_id()
                            .expect("packet read identity")
                    }
                    Read::Text => self.wrap(expr, HostCall::ReasonPacketText),
                }
            } else if let Some(&store) = self.storage.stores.get(&expr.id) {
                self.store(expr, store);
            } else {
                visit_mut::walk_expr(self, expr);
            }
        }
    }
    let mut rewrite = Rewrite { lifter, storage };
    match body {
        PromiseHandlerBody::Block(block) => {
            for stmt in &mut block.statements {
                rewrite.stmt(stmt);
            }
        }
        PromiseHandlerBody::Expression(value) => rewrite.expr(value),
    }
}
