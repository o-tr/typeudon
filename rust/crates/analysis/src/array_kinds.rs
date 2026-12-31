//! The static kind of what a location holds: an array of an element kind, another value, or a
//! value of a kind the checker left open. Why separate from the points-to analysis: a location
//! of another kind cannot hold an array, however many arrays the analysis thinks it names.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{Length, ResultKind, host_effect};
use typeudon_hir::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Array(ArrayElementKind),
    /// A typed array: every position holds a number, and storing `undefined` stores one.
    Typed,
    Other,
    Unknown,
}
impl Kind {
    pub(crate) fn of(ty: ValueType) -> Self {
        match ty.payload {
            Some(PayloadKind::Array(kind)) => Self::Array(kind),
            Some(PayloadKind::TypedArray(_)) => Self::Typed,
            Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable) => Self::Unknown,
            _ => Self::Other,
        }
    }
    /// A view can carry the same physical array descriptor even when the
    /// authored nullable-record element domain is wider. Writes remain
    /// governed by the checked source-type contract.
    pub(crate) fn array_view_into(self, other: Self) -> bool {
        match (self, other) {
            (Self::Array(from), Self::Array(to)) => from == to || from.tagged_slot_view_into(to),
            (Self::Typed | Self::Other, Self::Typed | Self::Other) => true,
            _ => self == other,
        }
    }
    pub(crate) fn join(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            // Only an expression that is surely a typed array is one.
            (Self::Typed, Self::Other) | (Self::Other, Self::Typed) => Self::Other,
            (Self::Other | Self::Typed, k) | (k, Self::Other | Self::Typed) => k,
            _ => Self::Unknown,
        }
    }
}
#[derive(Default)]
struct Types {
    bindings: HashMap<BindingId, Kind>,
    fields: HashMap<FieldId, Kind>,
    returns: HashMap<FunctionId, Kind>,
}
impl Types {
    fn binding(&mut self, b: &Binding) {
        self.bindings.insert(b.id, Kind::of(b.declared));
    }
    fn block(&mut self, b: &Block) {
        for binding in &b.bindings {
            self.binding(binding);
        }
    }
    fn new(program: &Program) -> Self {
        let mut types = Self::default();
        for field in &program.fields {
            types.fields.insert(field.identity, Kind::of(field.ty));
        }
        for field in program.objects.shapes.values().flatten() {
            if let Ok((ty, _)) = field.writable_value() {
                types.fields.insert(field.identity(), Kind::of(ty));
            }
        }
        for module in &program.modules {
            types.binding(&module.binding);
        }
        for f in program.functions.values() {
            types.returns.insert(
                f.id,
                match f.return_kind {
                    ReturnKind::Value(ty) => Kind::of(ty),
                    ReturnKind::Void => Kind::Other,
                },
            );
            for p in &f.parameters {
                types.bindings.insert(p.binding, Kind::of(p.ty));
            }
            for field in f.object_fields.iter().flatten() {
                types.fields.insert(field.identity, Kind::of(field.ty));
            }
            for b in &f.default_locals {
                types.binding(b);
            }
            types.block(&f.body);
        }
        visit::program(&mut types, program);
        types
    }
}
impl Visit for Types {
    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Block(b) => self.block(b),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for b in std::iter::once(body).chain(catch).chain(finalizer) {
                    self.block(b);
                }
            }
            StmtKind::Declare(ds)
            | StmtKind::For {
                init: Some(ForInit::Declarations(ds)),
                ..
            } => {
                for d in ds {
                    self.binding(&d.binding);
                }
            }
            StmtKind::ForOf { binding, .. } => self.binding(binding),
            _ => {}
        }
        visit::walk_stmt(self, s);
    }
    fn expr(&mut self, e: &Expr) {
        if let ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &e.kind
        {
            for h in [fulfilled, rejected].into_iter().flatten() {
                for b in &h.parameters {
                    self.binding(b);
                }
                if let PromiseHandlerBody::Block(b) = &h.body {
                    self.block(b);
                }
            }
        }
        visit::walk_expr(self, e);
    }
}

/// The declared array kind of every binding, field, return, expression and element.
pub(crate) struct Kinds {
    types: Types,
}
impl Kinds {
    pub(crate) fn new(program: &Program) -> Self {
        Self {
            types: Types::new(program),
        }
    }
    pub(crate) fn binding(&self, id: BindingId) -> Kind {
        self.types
            .bindings
            .get(&id)
            .copied()
            .unwrap_or(Kind::Unknown)
    }
    pub(crate) fn field(&self, id: FieldId) -> Kind {
        self.types.fields.get(&id).copied().unwrap_or(Kind::Unknown)
    }
    pub(crate) fn ret(&self, id: FunctionId) -> Kind {
        self.types
            .returns
            .get(&id)
            .copied()
            .unwrap_or(Kind::Unknown)
    }
    fn place(&self, p: &Place) -> Kind {
        match p {
            Place::Local(b) | Place::Module(b) => self.binding(*b),
            Place::Field { target, .. } => {
                Self::field_id(*target).map_or(Kind::Unknown, |id| self.field(id))
            }
            Place::Index { array, .. } => match self.element(array) {
                Kind::Array(k) => Kind::Array(k),
                _ => Kind::Unknown,
            },
        }
    }
    fn field_id(target: FieldTarget) -> Option<FieldId> {
        match target {
            FieldTarget::Behavior(id) | FieldTarget::Object { field: id, .. } => Some(id),
            _ => None,
        }
    }
    fn external(member: NativeMember) -> Kind {
        if let NativeMember::External(member) = member {
            member.result().map_or(Kind::Other, Kind::of)
        } else {
            Kind::Other
        }
    }
    pub(crate) fn expr(&self, e: &Expr) -> Kind {
        match &e.kind {
            ExprKind::Local(id) | ExprKind::Module(id) => self.binding(*id),
            ExprKind::Get { target, .. } => match target {
                FieldTarget::Native(member) => Self::external(*member),
                _ => Self::field_id(*target).map_or(Kind::Other, |id| self.field(id)),
            },
            ExprKind::Array { element, .. } => Kind::Array(*element),
            ExprKind::New { target, .. } => match target {
                NewTarget::Array(k)
                | NewTarget::ArrayFromBoxedElements(k)
                | NewTarget::ArrayFromJagged(k) => Kind::Array(*k),
                NewTarget::ArrayFromNative(k) | NewTarget::ArrayFromNativeElements(k) => {
                    Kind::of(ValueType::array_from_native(*k))
                }
                NewTarget::ArrayFromNativeNulls => {
                    Kind::Array(ArrayElementKind::NullHoles(ScalarKind::String))
                }
                _ => Kind::Other,
            },
            ExprKind::Conditional { yes, no, .. } => self.expr(yes).join(self.expr(no)),
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                if *operator == LogicalOperator::And {
                    self.expr(right)
                } else {
                    self.expr(left).join(self.expr(right))
                }
            }
            ExprKind::Assign {
                operator,
                value,
                target,
            } if *operator == AssignmentOperator::Assign
                || operator.to_logical_operator().is_some() =>
            {
                if *operator == AssignmentOperator::Assign {
                    self.expr(value)
                } else {
                    self.place(target).join(self.expr(value))
                }
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => self.element(array),
            ExprKind::Await(e) => self.expr(e).join(Kind::Unknown),
            ExprKind::Caught(_) => Kind::Unknown,
            ExprKind::Call {
                target, receiver, ..
            } => {
                let recv = || receiver.as_deref().map_or(Kind::Unknown, |e| self.expr(e));
                match target {
                    CallTarget::Project { function, .. } => self.ret(*function),
                    CallTarget::Host(host) => match host {
                        HostCall::Map(k, MapMember::Get | MapMember::GetPresent) => {
                            Kind::of(k.value_type())
                        }
                        HostCall::MapFirstKey(k) => Kind::of(k.key_type()),
                        HostCall::MapToArray(k, p) => {
                            k.array_element(*p).map_or(Kind::Unknown, Kind::Array)
                        }
                        host if host_effect(host).result == ResultKind::Element
                            || host_effect(host).same_array_kind_result =>
                        {
                            if host_effect(host).same_array_kind_result {
                                recv()
                            } else {
                                receiver
                                    .as_deref()
                                    .map_or(Kind::Unknown, |e| self.element(e))
                            }
                        }
                        HostCall::StringSplit => {
                            Kind::Array(ArrayElementKind::Scalar(ScalarKind::String))
                        }
                        HostCall::PromiseCellValue(ty, _) => Kind::of(*ty),
                        HostCall::Native(member) => Self::external(*member),
                        // Why by the effect row and not `Other`: a call this match does not know
                        // can return an alias of anything it was given.
                        _ => match host_effect(host).result {
                            ResultKind::Scalar => Kind::Other,
                            _ => Kind::Unknown,
                        },
                    },
                }
            }
            _ => Kind::Other,
        }
    }
    pub(crate) fn element(&self, array: &Expr) -> Kind {
        match self.expr(array) {
            Kind::Array(k) => Kind::of(k.value_type()),
            Kind::Unknown => Kind::Unknown,
            Kind::Typed | Kind::Other => Kind::Other,
        }
    }
}

/// Whether a `concat` argument is appended as one element instead of copied as an array:
/// a literal, an argument the checker marked primitive, or a value whose static HIR kind is
/// not an array.
fn is_concat_element(kinds: &Kinds, argument: &Expr, position: usize, elements: u64) -> bool {
    matches!(argument.kind, ExprKind::Literal(_))
        || (position < 64 && (elements >> position) & 1 == 1)
        || matches!(kinds.expr(argument), Kind::Typed | Kind::Other)
}

/// What a `slice`, `concat`, `splice` or `Array.from(array)` puts into the array it answers.
pub(crate) struct CopySources<'e> {
    /// The arrays whose elements are copied, the receiver first.
    pub(crate) arrays: Vec<&'e Expr>,
    /// The operands appended as one element each.
    pub(crate) elements: Vec<&'e Expr>,
    /// The operands among `arrays` that may be no array, and are then appended themselves.
    pub(crate) undecided: Vec<&'e Expr>,
    /// Whether every position of every array is copied, so that the lengths add up.
    pub(crate) whole: bool,
}
impl<'e> CopySources<'e> {
    /// The operands the result may hold as one element.
    pub(crate) fn appended(&self) -> impl Iterator<Item = &'e Expr> + '_ {
        self.elements.iter().chain(&self.undecided).copied()
    }
}

/// Whether the call answers a new array of elements of the arrays it is given.
pub(crate) fn copies_elements(host: &HostCall) -> bool {
    let effect = host_effect(host);
    effect.result == ResultKind::Fresh && effect.same_array_kind_result
}

/// Whether the call copies every element of its receiver and nothing else. Why no kinds: without
/// operands there is nothing to append.
pub(crate) fn copies_whole(host: &HostCall, arguments: &[Expr]) -> bool {
    arguments.is_empty() && copies_elements(host) && host_effect(host).length == Length::Same
}

/// `None` for every other call, which a consumer then does not take for a copy.
pub(crate) fn copy_sources<'e>(
    kinds: &Kinds,
    host: &HostCall,
    receiver: &'e Expr,
    arguments: &'e [Expr],
) -> Option<CopySources<'e>> {
    let mut sources = CopySources {
        arrays: vec![receiver],
        elements: Vec::new(),
        undecided: Vec::new(),
        whole: true,
    };
    match host {
        HostCall::ArrayCopy => {}
        HostCall::ArraySlice => sources.whole = arguments.is_empty(),
        // Why not the operands it inserts: they go into the receiver, and the answer holds what
        // was taken out before.
        HostCall::ArraySplice => sources.whole = false,
        HostCall::ArrayConcat { elements } => {
            for (position, argument) in arguments.iter().enumerate() {
                if is_concat_element(kinds, argument, position, *elements) {
                    sources.elements.push(argument);
                } else {
                    if kinds.expr(argument) == Kind::Unknown {
                        sources.undecided.push(argument);
                    }
                    sources.arrays.push(argument);
                }
            }
        }
        _ => return None,
    }
    Some(sources)
}
