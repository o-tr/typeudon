//! Explicit language throws never use a VM exception. A native fault terminates the
//! VM, so a handler requires a closed native-fault-free contract for evaluated code.
use crate::fault_contracts::{self, Operand, Output, Receiver, Signature};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::is_valid_member;
use anyhow::Result;
use typeudon_hir::{HashMap, HashSet, operators};

#[derive(Default)]
struct Bindings {
    types: HashMap<BindingId, ValueType>,
    has_exceptions: bool,
}
impl Visit for Bindings {
    fn stmt(&mut self, statement: &Stmt) {
        self.has_exceptions |= matches!(statement.kind, StmtKind::Try { .. } | StmtKind::Throw(_));
        match &statement.kind {
            StmtKind::Declare(ds)
            | StmtKind::For {
                init: Some(ForInit::Declarations(ds)),
                ..
            } => {
                for d in ds {
                    self.types.insert(d.binding.id, d.binding.declared);
                }
            }
            StmtKind::ForOf { binding, .. } => {
                self.types.insert(binding.id, binding.declared);
            }
            _ => {}
        }
        visit::walk_stmt(self, statement);
    }
}
/// What the array analyses prove about the presence of a record read out of an array.
#[derive(Clone, Copy)]
pub struct ArrayPresence<'a> {
    /// The program and its escape answer, which the flow walk that proves reads present takes.
    pub index: &'a crate::hir::flow::Index<'a>,
    pub object_owners: &'a crate::escape::Escape,
    /// The reads that a counted loop keeps inside the array.
    pub loops: &'a crate::array_loops::Analysis,
    /// The functions that can be suspended, after which an array may have shrunk.
    pub suspending: &'a HashSet<FunctionId>,
    /// The local arrays and parameters every incoming array of which is an allocation without a
    /// hole.
    pub hole_free: &'a HashSet<BindingId>,
    /// `array_mutation::Analysis::stores_unproven_read`: an array without a hole may lack an
    /// element all the same.
    pub unproven_reads: bool,
    /// The ranges of integer expressions; `None` takes every key as within the sparse limit, for
    /// the question of which helpers a program needs.
    pub ranges: Option<&'a crate::integer_ranges::Analysis>,
}
/// The largest index a store may be known to grow an array to (about 4 million cells).
pub const SPARSE_INDEX_LIMIT: i64 = 1 << 22;

/// The first integer key that is no array index: 2^32 - 1.
const MAX_ARRAY_INDEX_LIMIT: f64 = 4_294_967_295.0;

/// The number a literal key or a negated literal key spells.
fn known_number(expr: &Expr) -> Option<f64> {
    match &expr.kind {
        ExprKind::Literal(Literal::Number(number)) => Some(*number),
        ExprKind::Unary {
            operator: UnaryOperator::UnaryNegation,
            argument,
        } => known_number(argument).map(|number| -number),
        _ => None,
    }
}
/// What is known of the receiver of a call of the contract table.
struct Facts {
    ty: ValueType,
    scalar: Option<ScalarKind>,
    element: Option<ArrayElementKind>,
    list: Option<NativeArrayKind>,
    map: Option<MapType>,
    /// The type of the element `shift` removes from an array that cannot be null of scalars,
    /// objects or views.
    shifted: Option<ValueType>,
    /// The kind of an array of scalars that may hold `null`.
    nullable: Option<ScalarKind>,
}
impl Facts {
    /// What is known of the receiver of a call that has none.
    fn absent() -> Self {
        Self {
            ty: ValueType::UNDEFINED,
            scalar: None,
            element: None,
            list: None,
            map: None,
            shifted: None,
            nullable: None,
        }
    }
}
struct Contracts<'a> {
    program: &'a Program,
    presence: ArrayPresence<'a>,
    /// What the flow walk proves present at each read: the one source of narrowing, inside a
    /// `try` as outside it.
    flow: &'a crate::refine::Analysis,
    /// The function whose body is being judged.
    current: Option<FunctionId>,
    bindings: HashMap<BindingId, ValueType>,
    fields: HashMap<FieldId, ValueType>,
    fault_free: HashSet<FunctionId>,
    receiver_shape: Option<ShapeId>,
    /// Set when a bigint operation could not be shown fault-free only because the program does not
    /// link the bigint helpers yet, anywhere in the program (a function that a `try` calls is
    /// proven before the `try` is looked at), so the rejection can ask the driver to add them.
    /// Once they are linked the flag is never set, so the second rejection is the plain one.
    wants_bigint_helpers: std::cell::Cell<bool>,
    /// The same for the Number printer, which the driver links when a conversion needs it.
    wants_number_printer: std::cell::Cell<bool>,
    /// Which of those helpers `check` treats as linked, to find out what a program asks for after
    /// them without compiling it again.
    assume: Assumed,
    /// The innermost expression or statement that failed the contract last, which is the first
    /// one a reader meets inside a `try`: a parent fails only after its children passed, and the
    /// first failure is recorded once.
    culprit: std::cell::RefCell<Option<Culprit>>,
    /// The culprit of each function the contract could not establish, so that a `try` that calls
    /// one names the operation inside it and not just the call.
    function_culprits: HashMap<FunctionId, Culprit>,
}
/// The operation that has no native-fault-free contract and where it is.
#[derive(Clone)]
struct Culprit {
    origin: Origin,
    what: String,
    /// The project function or constructor the operation is a call of, whose own culprit is
    /// named when the failure is reported: the callee is judged again in each round, so the
    /// reason is read once the rounds are over.
    callee: Option<FunctionId>,
}
/// The shape of `value` as the first words of its `Debug` text: the variant and the operator or
/// target that selects its lowering, without the operands.
fn label(value: &dyn std::fmt::Debug) -> String {
    let text = format!("{value:?}");
    let end = text
        .char_indices()
        .find(|(index, c)| *index > 0 && matches!(c, '{' | '('))
        .map_or(text.len(), |(index, _)| index);
    let head = text[..end].trim().to_string();
    match text[end..]
        .strip_prefix('(')
        .and_then(|rest| rest.split(['(', ')', '{', ',']).next())
    {
        Some(inner) if !inner.trim().is_empty() => format!("{head}({})", inner.trim()),
        _ => head,
    }
}
impl Contracts<'_> {
    fn note(&self, origin: Origin, what: String, callee: Option<FunctionId>) {
        let mut culprit = self.culprit.borrow_mut();
        if culprit.is_none() {
            *culprit = Some(Culprit {
                origin,
                what,
                callee,
            });
        }
    }
    /// The operation inside the callees, which is the one the author has to change, and the
    /// words for it. A cycle of calls has no operation to name, so the call that closes it is.
    /// Why a culprit that names an operation is kept over one that names a call: a function in a
    /// cycle is judged again after its callees, and the call to a callee that failed would
    /// replace the operation that made the callee fail, leaving a report that circles through the
    /// cycle without ever naming it.
    fn judge_for_report(&mut self, function: &Function) {
        self.receiver_shape = if matches!(
            function.kind,
            CallableKind::ObjectMethod | CallableKind::Constructor
        ) {
            function.object_shape
        } else {
            None
        };
        self.current = Some(function.id);
        self.culprit.take();
        if !self.function(function)
            && let Some(culprit) = self.culprit.take()
        {
            self.record_culprit(function.id, culprit);
        }
    }
    fn record_culprit(&mut self, function: FunctionId, culprit: Culprit) {
        let kept = self
            .function_culprits
            .get(&function)
            .is_some_and(|existing| existing.callee.is_none() && culprit.callee.is_some());
        if !kept {
            self.function_culprits.insert(function, culprit);
        }
    }
    fn resolve(&self, culprit: &Culprit) -> (Origin, String) {
        let mut current = culprit;
        let mut seen = HashSet::default();
        let mut through = false;
        while let Some(callee) = current.callee {
            let Some(inner) = self.function_culprits.get(&callee) else {
                break;
            };
            if !seen.insert(callee) {
                break;
            }
            current = inner;
            through = true;
        }
        let what = if through {
            format!("{} (reached through a call)", current.what)
        } else {
            current.what.clone()
        };
        (current.origin, what)
    }
    fn expr(&self, expr: &Expr) -> bool {
        let established = self.expr_free(expr);
        if !established && self.culprit.borrow().is_none() {
            let (what, callee) = self.describe(expr);
            self.note(expr.origin, what, callee);
        }
        established
    }
    /// What lacks the contract: the construct, and the callee when it is a call of a project
    /// function or constructor.
    fn describe(&self, expr: &Expr) -> (String, Option<FunctionId>) {
        match &expr.kind {
            // Why before the callee: a callee that has its contract fails the call only through
            // its receiver, and naming the callee would send the reader to a function that is
            // fine.
            ExprKind::Call {
                target:
                    CallTarget::Project {
                        function,
                        kind: CallableKind::ObjectMethod,
                        ..
                    },
                receiver: Some(receiver),
                ..
            } if self.fault_free.contains(function) && !matches!(receiver.kind, ExprKind::This) => {
                (
                    "a method call whose receiver is not known to be present".to_string(),
                    None,
                )
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                ..
            } => (
                "a call to a project function that has no such contract".to_string(),
                Some(*function),
            ),
            ExprKind::Call { target, .. } => (format!("a call to {}", label(target)), None),
            ExprKind::New { target, .. } => (format!("`new` of {}", label(target)), None),
            ExprKind::Binary { operator, .. } => {
                (format!("the operator {}", label(operator)), None)
            }
            other => (format!("an expression of kind {}", label(other)), None),
        }
    }
    fn stmt(&self, stmt: &Stmt) -> bool {
        // Why not judged: a statement that no visit of the range solve reached never runs, as the
        // rest of a copy specialised to a call that always throws, and it has no ranges to prove
        // its stores by.
        if self
            .presence
            .ranges
            .is_some_and(|ranges| ranges.unreachable(stmt.id))
        {
            return true;
        }
        let established = self.stmt_free(stmt);
        if !established && self.culprit.borrow().is_none() {
            self.note(
                stmt.origin,
                format!("a statement of kind {}", label(&stmt.kind)),
                None,
            );
        }
        established
    }
    // Only the small primitive domain needed by these native-fault-free operations is
    // classified here. Native values cannot acquire a primitive contract from
    // their TypeScript annotation or a host member's name.
    fn domain(&self, expr: &Expr) -> Option<ValueType> {
        match &expr.kind {
            ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::CaughtIsError(_)
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::Get { .. }
            | ExprKind::Index(_) => self.domain_reads(expr),
            ExprKind::New { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => self.domain_constructions(expr),
            ExprKind::Call { .. } | ExprKind::NumberText { .. } | ExprKind::Await(_) => {
                self.domain_calls(expr)
            }
            ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. } => self.domain_operators(expr),
            _ => None,
        }
    }
    /// `declared` without the absences the flow walk excludes at the read `id`.
    fn refined(&self, id: ExprId, declared: ValueType) -> ValueType {
        let flow = self.flow;
        flow.refined_type(id, declared)
            .or_else(|| flow.refined_target(id, declared))
            .unwrap_or(declared)
    }
    /// Part of [`Self::domain`].
    fn domain_reads(&self, expr: &Expr) -> Option<ValueType> {
        use ScalarKind as S;
        match &expr.kind {
            ExprKind::ViewUpcast { value, view, .. } => self.domain(value).map(|ty| ValueType {
                null: ty.null,
                undefined: ty.undefined,
                ..ValueType::view(*view)
            }),
            ExprKind::ViewDowncast { shape, .. } => Some(ValueType::object(*shape)),
            ExprKind::SetCaughtScalar { kind, .. } => Some(kind.value_type()),
            ExprKind::ViewIs { .. } | ExprKind::CaughtIsError(_) => {
                Some(ValueType::plain(S::Boolean))
            }
            ExprKind::Literal(literal) => Some(literal.value_type()),
            ExprKind::Local(id) | ExprKind::Module(id) => {
                Some(self.refined(expr.id, *self.bindings.get(id)?))
            }
            ExprKind::Get {
                target: FieldTarget::Behavior(id),
                receiver: None,
            } => Some(self.refined(expr.id, *self.fields.get(id)?)),
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } if self.object_receiver(receiver.as_deref(), *shape) => {
                Some(self.refined(expr.id, *self.fields.get(field)?))
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. })
                if self.plain(index, S::Number) && self.plain(array, S::String) =>
            {
                // A character of a string, or `undefined` outside it.
                Some(ValueType {
                    undefined: true,
                    ..ValueType::plain(S::String)
                })
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. })
                if self.plain(index, S::Number) =>
            {
                // A typed array answers every element with a Number, or `undefined` outside it.
                if present_typed_array(self.domain(array)).is_some() {
                    return Some(ValueType {
                        undefined: true,
                        ..ValueType::plain(S::Number)
                    });
                }
                if let Some(kind) = self.scalar_array(array) {
                    return Some(ValueType {
                        undefined: !self.scalar_element_present(expr, array, index),
                        ..ValueType::plain(kind)
                    });
                }
                if let Some(kind) = self.nullable_scalar_array(array) {
                    return Some(ValueType {
                        null: true,
                        undefined: true,
                        ..ValueType::plain(kind)
                    });
                }
                let element = self.reference_array(array)?;
                Some(ValueType {
                    null: element.null_payload(),
                    undefined: !(self.element_present(array, index)
                        // Why the solve's own proof also counts: a relation puts the index
                        // inside the length, and an array of references has no hole there.
                        || self
                            .presence
                            .ranges
                            .is_some_and(|ranges| ranges.index_inside(array.id, index.id))),
                    ..element.value_type()
                })
            }
            ExprKind::Get {
                target: FieldTarget::StringLength,
                receiver: Some(receiver),
            } if self.plain(receiver, S::String) => Some(ValueType::plain(S::Number)),
            ExprKind::Get {
                target: FieldTarget::MapSize(_),
                receiver: Some(receiver),
            } if self.map_present(receiver) => Some(ValueType::plain(S::Number)),
            ExprKind::Get {
                target: FieldTarget::Native(NativeMember::External(member)),
                receiver: Some(receiver),
            } if self.player_getter_read(member, receiver) => match &member.access {
                ExternalAccess::Property { value, .. } => Some(*value),
                _ => None,
            },
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } if present_typed_array(self.domain(receiver)).is_some()
                || self.array_present(receiver) =>
            {
                Some(ValueType::plain(S::Number))
            }
            ExprKind::Get {
                target: FieldTarget::Native(member),
                ..
            } if member.is_fault_free_getter() => member.read_type(),
            ExprKind::Get {
                target: FieldTarget::Builtin(member),
                ..
            } => Some(ValueType::plain(match member {
                BuiltinMember::ErrorClass
                | BuiltinMember::ErrorEncoding
                | BuiltinMember::ErrorArgument
                | BuiltinMember::ErrorReason => S::Number,
                BuiltinMember::ErrorField(_, kind) => *kind,
                _ => S::String,
            })),
            _ => None,
        }
    }

    /// Part of [`Self::domain`].
    fn domain_constructions(&self, expr: &Expr) -> Option<ValueType> {
        use ScalarKind as S;
        match &expr.kind {
            // A class with no constructor is allocated with the defaults of its fields.
            ExprKind::New {
                target: NewTarget::Ready(shape),
                arguments,
            } if arguments.is_empty() => Some(ValueType::object(*shape)),
            // A new empty map answers for no key and holds none.
            ExprKind::New {
                target: NewTarget::Map(kind),
                arguments,
            } if arguments.is_empty() => Some(ValueType::map(*kind)),
            ExprKind::Record { shape, .. }
            | ExprKind::New {
                target:
                    NewTarget::Constructor {
                        shape: Some(shape), ..
                    },
                ..
            } => Some(ValueType::object(*shape)),
            ExprKind::Array { element, items }
                if !element.is_reference() || self.array_literal(*element, items) =>
            {
                Some(ValueType::array(*element))
            }
            ExprKind::Template { expressions, .. } if self.template_text(expressions) => {
                Some(ValueType::plain(S::String))
            }
            ExprKind::New {
                target: NewTarget::TypedArray(kind),
                ..
            } => Some(ValueType::typed_array(*kind)),
            // A list is built empty, or sized by a length that is checked for `RangeError` first.
            ExprKind::New {
                target: target @ NewTarget::List(kind),
                arguments,
            } if arguments.iter().all(|a| self.expr(a)) && self.constructs(target, arguments) => {
                Some(ValueType::list(*kind))
            }
            ExprKind::New {
                target: NewTarget::ListOf(kind),
                arguments,
            } if arguments
                .iter()
                .all(|item| self.plain(item, kind.element())) =>
            {
                Some(ValueType::list(*kind))
            }
            // A copy has a present result only on normal return. The construction
            // contract distinguishes a matching source from a numeric length.
            ExprKind::New {
                target: target @ NewTarget::NativeArray(kind),
                arguments,
            } if self.constructs(target, arguments) => Some(ValueType::native_array(*kind)),
            ExprKind::New {
                target: target @ NewTarget::ListFromNative(kind, _),
                arguments,
            } if self.constructs(target, arguments) => Some(ValueType::list(*kind)),
            ExprKind::New {
                target: target @ NewTarget::ArrayFromNative(kind),
                arguments,
            } if self.constructs(target, arguments) => Some(ValueType::array_from_native(*kind)),
            ExprKind::New {
                target: NewTarget::Array(element),
                arguments,
            } if matches!(arguments.as_slice(), [length] if self.plain(length, S::Number)) => {
                Some(ValueType::array(*element))
            }
            ExprKind::New {
                target: NewTarget::Builtin(kind, _),
                ..
            } => Some(ValueType::builtin(*kind)),
            _ => None,
        }
    }

    /// Part of [`Self::domain`].
    fn domain_calls(&self, expr: &Expr) -> Option<ValueType> {
        use ScalarKind as S;
        match &expr.kind {
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } if self.program.number_text == Some(*function)
                && matches!(arguments.as_slice(), [number] if self.plain(number, S::Number)) =>
            {
                Some(ValueType::plain(S::String))
            }
            ExprKind::NumberText { .. } => Some(ValueType::plain(S::String)),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } if self.text_reader(*function, arguments) => Some(ValueType::plain(S::Number)),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
                receiver: None,
                arguments,
            } if is_valid_member(member)
                && matches!(arguments.as_slice(), [argument] if self.expr(argument)) =>
            {
                Some(ValueType::plain(ScalarKind::Boolean))
            }
            // The narrowing is the checker's, from a `typeof` test of an unwritten binding, so the
            // box holds the wanted kind and reading it adds no native fault.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(wanted)),
                receiver: Some(receiver),
                arguments,
            } if arguments.is_empty() && matches!(receiver.kind, ExprKind::Caught(_)) => {
                Some(ValueType::plain(*wanted))
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } if fault_contracts::signatures(*host).is_some() => {
                let (signature, facts) = self.contract(*host, receiver.as_deref(), arguments)?;
                self.contract_output(*host, signature, &facts)
            }
            ExprKind::Call {
                target: CallTarget::Host(host),
                arguments,
                ..
            } => self.conversion(*host, arguments),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => {
                if let ReturnKind::Value(ty) = self.program.functions[function].return_kind {
                    Some(ty)
                } else {
                    None
                }
            }
            // An await reads what the awaited call returns or the cell holds; any other operand keeps its own
            // domain, which for a Promise-typed value is the Promise and so promises no operator contract.
            ExprKind::Await(argument) => match &argument.kind {
                ExprKind::Call {
                    target: CallTarget::Project { function, .. },
                    ..
                } => match self.program.functions[function].return_kind {
                    ReturnKind::Value(ty) => Some(ty),
                    ReturnKind::Void => None,
                },
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseCellValue(ty, _)),
                    ..
                } => Some(*ty),
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::PromiseCombinator { .. }),
                    ..
                } => None,
                _ => self.domain(argument),
            },
            _ => None,
        }
    }

    /// Part of [`Self::domain`].
    fn domain_operators(&self, expr: &Expr) -> Option<ValueType> {
        use ScalarKind as S;
        match &expr.kind {
            ExprKind::Unary { operator, argument } => match operator {
                UnaryOperator::Void => Some(ValueType::UNDEFINED),
                UnaryOperator::Typeof => Some(ValueType::plain(S::String)),
                UnaryOperator::LogicalNot => Some(ValueType::plain(S::Boolean)),
                UnaryOperator::BitwiseNot if self.number(argument) => {
                    Some(ValueType::plain(S::Number))
                }
                UnaryOperator::BitwiseNot | UnaryOperator::UnaryNegation
                    if self.bigint_unary(*operator, argument) =>
                {
                    Some(ValueType::plain(S::BigInt))
                }
                UnaryOperator::UnaryNegation if self.plain(argument, S::UdonInt) => {
                    Some(ValueType::plain(S::UdonInt))
                }
                UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation
                    if self.number_operator_operand(argument) =>
                {
                    Some(ValueType::plain(S::Number))
                }
                _ => None,
            },
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary_domain(*operator, left, right),
            ExprKind::Conditional { yes, no, .. } => {
                let yes = self.domain(yes)?;
                let no = self.domain(no)?;
                yes.join(no).ok()
            }
            ExprKind::Logical {
                operator: LogicalOperator::Coalesce,
                left,
                right,
            } => {
                // `a ?? b` is `a` unless it is null or undefined, so it is never one of those.
                let mut kept = self.domain(left)?;
                kept.null = false;
                kept.undefined = false;
                kept.join(self.domain(right)?).ok()
            }
            ExprKind::Logical {
                operator: LogicalOperator::And,
                left,
                right,
            } => self.domain(left)?.join(self.domain(right)?).ok(),
            ExprKind::Logical {
                operator: LogicalOperator::Or,
                left,
                right,
            } => {
                // `a || b` is `a` only when it is truthy, so it is never `null` or `undefined`.
                let mut kept = self.domain(left)?;
                kept.null = false;
                kept.undefined = false;
                kept.join(self.domain(right)?).ok()
            }
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.domain(value),
            ExprKind::Assign {
                operator: AssignmentOperator::LogicalNullish,
                target,
                value,
            } => {
                // `a ??= b` answers as `a ?? b` does.
                let mut kept = self.domain(&self.scalar_place(target, expr)?)?;
                kept.null = false;
                kept.undefined = false;
                kept.join(self.domain(value)?).ok()
            }
            // `x++` and `--x` of a Number or branded integer place answer a value of the place's
            // type, the old or the new one.
            ExprKind::Update { target, .. } => {
                let current = match target {
                    Place::Index { array, .. } => ValueType::plain(self.scalar_array(array)?),
                    _ => self.domain(&self.scalar_place(target, expr)?)?,
                };
                (current == ValueType::plain(S::Number) || current.is_branded_bigint())
                    .then_some(current)
            }
            _ => None,
        }
    }
    fn suspension_may_shrink_arrays(&self) -> bool {
        self.program.arrays_may_shrink
            && self
                .current
                .is_some_and(|function| self.presence.suspending.contains(&function))
    }
    /// Whether the element of an array of records at `index` exists: the index is inside the array
    /// where a counted loop guards it. Why that suffices: an array of references is stored dense
    /// (`ArrayDensity::for_element`), so no position inside its length lacks an element.
    fn element_present(&self, array: &Expr, index: &Expr) -> bool {
        !self.suspension_may_shrink_arrays()
            && (self.presence.loops.contains(array.id, index.id)
                || self
                    .presence
                    .ranges
                    .is_some_and(|ranges| ranges.inside(array.id, index.id)))
    }
    /// Whether the element of a scalar array at `index` exists: the array has no hole and a counted
    /// loop keeps the index inside it, which is what the lowering reads as present.
    /// Whether a store at `index` cannot reach a key so far that allocating the backing array may
    /// fail natively, which no `catch` or `finally` would see.
    ///
    /// Why a hole-free local passes without a range: the array analysis puts an array in that set
    /// only when every store into it has an index it bounds.
    fn index_within_sparse_limit(&self, array: &Expr, index: &Expr) -> bool {
        self.presence.ranges.is_none_or(|ranges| {
            matches!(&array.kind, ExprKind::Local(binding) if self.presence.hole_free.contains(binding))
                // A proven overwrite needs no sparse growth. The indexed-place range
                // receipt retains room only when it survives evaluating the right side.
                || (!self.suspension_may_shrink_arrays() && ranges.inside(array.id, index.id))
                || ranges
                    .value_when_defined(index.id)
                    .is_some_and(|range| range.max <= SPARSE_INDEX_LIMIT)
                // A key that is no array index is an own property, which has no limit.
                || known_number(index).is_some_and(|number| {
                    !(number.is_finite()
                        && number.fract() == 0.0
                        && (0.0..MAX_ARRAY_INDEX_LIMIT).contains(&number))
                })
        })
    }
    fn scalar_element_present(&self, read: &Expr, array: &Expr, index: &Expr) -> bool {
        !self.presence.unproven_reads
            && matches!(&array.kind, ExprKind::Local(binding) if self.presence.hole_free.contains(binding))
            && (self.element_present(array, index)
                // Why the solve's own proof also counts: it finds an element where a relation puts
                // the index inside the length (`a[a.length - 1]` of an array that is not empty).
                || self
                    .presence
                    .ranges
                    .is_some_and(|ranges| ranges.element_present(read.id)))
    }
    /// Whether `receiver` is an instance of the project class with `shape` that cannot be null: the
    /// receiver of the method that runs, or a value whose own contract names that shape.
    fn object_receiver(&self, receiver: Option<&Expr>, shape: ShapeId) -> bool {
        match receiver {
            // The receiver of the method that runs, written without `this`.
            None => self.receiver_shape == Some(shape),
            Some(receiver) if matches!(receiver.kind, ExprKind::This) => {
                self.receiver_shape == Some(shape)
            }
            Some(receiver) => self.domain(receiver) == Some(ValueType::object(shape)),
        }
    }
    /// Whether the truth of `expr` is read without a native fault: a primitive's by its value, an
    /// array's or an object's by whether it is there at all, which is a test of its tag or of a
    /// null reference.
    fn testable(&self, expr: &Expr) -> bool {
        // A condition tests each operand of `&&` and `||` in turn (`condition` in the backend), so
        // the operands are judged one by one and need no common carrier as a value would.
        if let ExprKind::Logical {
            operator: LogicalOperator::And | LogicalOperator::Or,
            left,
            right,
        } = &expr.kind
        {
            return self.testable(left) && self.testable(right);
        }
        self.primitive(expr)
            || self.domain(expr).is_some_and(|ty| {
                matches!(
                    ty.payload,
                    Some(
                        PayloadKind::Array(_)
                            | PayloadKind::TypedArray(_)
                            | PayloadKind::NativeArray(_)
                            | PayloadKind::Object(_)
                            | PayloadKind::View(_)
                            | PayloadKind::Native(_)
                            // Presence reads only the tag. Evaluating the operand
                            // and accessing any fields still need their own contracts.
                            | PayloadKind::Builtin(BuiltinKind::Error | BuiltinKind::Promise)
                    )
                )
            })
    }
    fn primitive(&self, expr: &Expr) -> bool {
        self.domain(expr)
            .is_some_and(fault_contracts::primitive_type)
    }
    /// Whether `expr` is a `kind` that cannot be null and may be `undefined`, such as an element read
    /// from an array: storing it copies the tag with the payload, so the store needs no more than
    /// a plain value does.
    fn plain_or_undefined(&self, expr: &Expr, kind: ScalarKind) -> bool {
        self.plain(expr, kind)
            || self.domain(expr)
                == Some(ValueType {
                    undefined: true,
                    ..ValueType::plain(kind)
                })
    }
    /// Whether `key` is a Number or a Number that may be `undefined`, which stores the property
    /// `"undefined"` and never faults.
    fn number_key(&self, key: &Expr) -> bool {
        self.plain(key, ScalarKind::Number)
            || self.domain(key)
                == Some(ValueType {
                    undefined: true,
                    ..ValueType::plain(ScalarKind::Number)
                })
    }
    fn plain(&self, expr: &Expr, kind: ScalarKind) -> bool {
        self.domain(expr) == Some(ValueType::plain(kind))
    }
    /// A spread copies into fresh storage before the next operand runs. Matching element
    /// kinds select the same backing for the copy; the backend still requires hole-free
    /// storage or a layout that materializes absent elements as own undefined values.
    fn array_literal(&self, element: ArrayElementKind, items: &[ArrayItem]) -> bool {
        let spreads = items
            .iter()
            .any(|item| matches!(item, ArrayItem::Spread(_)));
        let store = |value: &Expr| {
            if !self.expr(value) {
                return false;
            }
            if element.is_reference() {
                return self.domain(value) == Some(element.value_type());
            }
            // The scalar append path can require narrowing or nullable adaptation.
            // Prove only a direct store to the matching scalar backing.
            !spreads || matches!(element, ArrayElementKind::Scalar(kind) if self.plain(value, kind))
        };
        items.iter().all(|item| match item {
            ArrayItem::Spread(source) => {
                self.expr(source) && self.domain(source) == Some(ValueType::array(element))
            }
            ArrayItem::Element(value) => store(value),
            ArrayItem::Guarded { test, value, .. } => self.expr(test) && store(value),
        })
    }
    /// The signature of the contract table that a call of `host` fits, and what is known of its
    /// receiver then: the receiver and every operand have the types the signature lists.
    fn contract(
        &self,
        host: HostCall,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Option<(&'static Signature, Facts)> {
        let ty = match receiver {
            Some(receiver) => self.domain(receiver).unwrap_or(ValueType::UNKNOWN),
            None => ValueType::UNDEFINED,
        };
        let facts = Facts {
            nullable: match ty.payload {
                Some(PayloadKind::Array(
                    ArrayElementKind::NullHoles(kind)
                    | ArrayElementKind::SparseNullableScalar(kind)
                    | ArrayElementKind::NullableScalar(kind),
                )) if !ty.null && !ty.undefined => Some(kind),
                _ => None,
            },
            ty,
            scalar: scalar_array_kind(ty),
            element: match ty.payload {
                Some(PayloadKind::Array(element)) if !ty.null && !ty.undefined => Some(element),
                _ => None,
            },
            shifted: match ty.payload {
                _ if ty.null || ty.undefined => None,
                Some(PayloadKind::Array(ArrayElementKind::Object(shape))) => {
                    Some(ValueType::object(shape))
                }
                Some(PayloadKind::Array(ArrayElementKind::View(view))) => {
                    Some(ValueType::view(view))
                }
                _ => scalar_array_kind(ty).map(ValueType::plain),
            },
            list: fault_contracts::present_list(ty),
            map: match ty.payload {
                Some(PayloadKind::Map(kind)) if !ty.null && !ty.undefined => Some(kind),
                _ => None,
            },
        };
        fault_contracts::signatures(host)?
            .iter()
            .find(|signature| {
                signature.accepts_arity(arguments.len())
                    && self.receiver_fits(host, signature.receiver, receiver.is_none(), &facts)
                    && arguments.iter().enumerate().all(|(position, argument)| {
                        self.operand_fits(signature.operand(position), argument, &facts)
                    })
            })
            .map(|signature| (signature, facts))
    }
    /// Whether the operands of a construction fit a signature of the contract table.
    fn constructs(&self, target: &NewTarget, arguments: &[Expr]) -> bool {
        let Some((signatures, list)) = fault_contracts::construction(target) else {
            return false;
        };
        let facts = Facts {
            list,
            ..Facts::absent()
        };
        signatures.iter().any(|signature| {
            signature.accepts_arity(arguments.len())
                && arguments.iter().enumerate().all(|(position, argument)| {
                    self.operand_fits(signature.operand(position), argument, &facts)
                })
        })
    }
    fn receiver_fits(
        &self,
        host: HostCall,
        receiver: Receiver,
        absent: bool,
        facts: &Facts,
    ) -> bool {
        match receiver {
            Receiver::Any => true,
            Receiver::Builtin(kind) => !absent && facts.ty == ValueType::builtin(kind),
            Receiver::MapOfScalarKeys => {
                facts.map.is_some()
                    && matches!(host, HostCall::MapFirstKey(kind) if matches!(kind.key, MapValueKind::Scalar(_)))
            }
            Receiver::None => absent,
            Receiver::NullableScalarArray { only } => facts
                .nullable
                .is_some_and(|kind| only.is_empty() || only.contains(&kind)),
            Receiver::ReferenceArray => facts.element.is_some_and(ArrayElementKind::is_reference),
            Receiver::Array => facts.element.is_some(),
            Receiver::TypedArray => present_typed_array(Some(facts.ty)).is_some(),
            Receiver::ArrayOrTypedArray => {
                facts.element.is_some() || present_typed_array(Some(facts.ty)).is_some()
            }
            Receiver::ScalarArray { only } => facts
                .scalar
                .is_some_and(|kind| only.is_empty() || only.contains(&kind)),
            Receiver::List { except } => facts
                .list
                .is_some_and(|kind| !except.contains(&kind.element())),
            Receiver::Shiftable => facts.shifted.is_some(),
            Receiver::Text => facts.ty == ValueType::plain(ScalarKind::String),
            Receiver::Map => facts.map.is_some(),
            Receiver::KeyedMap => facts.map.is_some_and(|kind| {
                matches!(kind.key, MapValueKind::Scalar(_))
                    && !kind.null_key
                    && kind.value != MapValueKind::Unknown
            }),
        }
    }
    fn operand_fits(&self, operand: Operand, argument: &Expr, facts: &Facts) -> bool {
        match operand {
            Operand::Number => self.plain(argument, ScalarKind::Number),
            Operand::NumberInInt32 => self
                .domain(argument)
                .zip(
                    self.presence
                        .ranges
                        .and_then(|ranges| ranges.get(argument.id)),
                )
                .is_some_and(|(ty, range)| range.matches_type(ty) && range.fits_int32()),
            Operand::ExactInteger
            | Operand::Bound
            | Operand::OneOf(_)
            | Operand::ListValue
            | Operand::ListSearchNeedle
            | Operand::ListOther
            | Operand::ScalarArraySource
            | Operand::NativeSource => {
                fault_contracts::typed_operand_fits(operand, facts.list, self.domain(argument))
                    == Some(true)
            }
            Operand::PresentArray => self.array_present(argument),
            Operand::Numeric => self.number(argument),
            Operand::Any => true,
            Operand::Primitive => self.primitive(argument),
            Operand::ConcatPart => facts.scalar.is_some_and(|kind| {
                self.scalar_array(argument) == Some(kind) || self.plain(argument, kind)
            }),
            Operand::NullableScalar => self.domain(argument).is_some_and(|ty| {
                !ty.undefined
                    && (Some(ValueType { null: false, ..ty })
                        == facts.nullable.map(ValueType::plain)
                        || (ty.null && ty.payload.is_none()))
            }),
            Operand::ReferenceElement => facts.element.is_some_and(|element| {
                self.domain(argument).is_some_and(|ty| {
                    !ty.undefined
                        && (element.null_payload() || !ty.null)
                        && (ValueType { null: false, ..ty } == element.value_type()
                            || (ty.null && ty.payload.is_none()))
                })
            }),
            Operand::NumberOrUndefined => {
                self.plain(argument, ScalarKind::Number)
                    || self.domain(argument) == Some(ValueType::UNDEFINED)
            }
            Operand::MaybeNumber => {
                self.plain(argument, ScalarKind::Number)
                    || self.domain(argument) == Some(ValueType::UNDEFINED)
                    || self.domain(argument)
                        == Some(ValueType {
                            undefined: true,
                            ..ValueType::plain(ScalarKind::Number)
                        })
            }
            Operand::Text => self.plain(argument, ScalarKind::String),
            Operand::Zero => matches!(
                argument.kind,
                ExprKind::Literal(Literal::Number(number)) if number == 0.0
            ),
            Operand::ScalarElement => facts.scalar.is_some_and(|kind| self.plain(argument, kind)),
            Operand::SearchNeedle => facts.scalar.or(facts.nullable).is_some_and(|element| {
                self.domain(argument).is_some_and(|ty| {
                    let nullable = facts.nullable.is_some();
                    !ty.undefined
                        && (nullable && ty.null && ty.payload.is_none()
                            || (!ty.null || nullable)
                                && matches!(
                                    ty.payload,
                                    Some(PayloadKind::Scalar(needle))
                                        if element.accepts_search_needle(needle)
                                ))
                })
            }),
            Operand::ElementType => facts
                .element
                .is_some_and(|element| self.domain(argument) == Some(element.value_type())),
            Operand::StoredElement => facts.element.is_some_and(|element| {
                let nullable = element.null_holes() || element.null_payload();
                self.domain(argument).is_some_and(|value| {
                    !value.undefined
                        && (nullable || !value.null)
                        && (ValueType {
                            null: false,
                            ..value
                        } == element.value_type()
                            || (nullable && value.null && value.payload.is_none()))
                })
            }),
            Operand::ReceiverType => self.domain(argument) == Some(facts.ty),
            Operand::MapKey => facts
                .map
                .is_some_and(|kind| self.domain(argument) == Some(kind.key_type())),
            Operand::LookupKey => facts.map.is_some_and(|kind| {
                self.domain(argument).is_some_and(|key| {
                    key == kind.key_type() || fault_contracts::lookup_may_miss(kind, key)
                })
            }),
            Operand::MapStored => facts.map.is_some_and(|kind| {
                let value_type = kind.value_type();
                self.domain(argument).is_some_and(|stored| {
                    (stored.payload == value_type.payload || stored == ValueType::NULL)
                        && !stored.undefined
                        && (!stored.null || value_type.null)
                })
            }),
        }
    }
    /// The type of the call's value.
    fn contract_output(
        &self,
        host: HostCall,
        signature: &Signature,
        facts: &Facts,
    ) -> Option<ValueType> {
        match signature.output {
            Output::HostMapFirstKey => match host {
                HostCall::MapFirstKey(kind) => Some(ValueType {
                    undefined: true,
                    ..kind.key_type()
                }),
                _ => None,
            },
            Output::HostMapItems => match host {
                HostCall::MapToArray(kind, projection) => {
                    kind.array_element(projection).map(ValueType::array)
                }
                _ => None,
            },
            Output::BigIntRepresentation => match host {
                HostCall::BigInt(representation) => Some(ValueType::plain(representation.kind())),
                _ => None,
            },
            Output::Receiver => Some(facts.ty),
            Output::Plain(kind) => Some(ValueType::plain(kind)),
            Output::Builtin(kind) => Some(ValueType::builtin(kind)),
            Output::CaughtObject => match host {
                HostCall::ReasonPacketValue(ty)
                    if !ty.nullable() && matches!(ty.payload, Some(PayloadKind::Object(_))) =>
                {
                    Some(ty)
                }
                _ => None,
            },
            Output::PlainOrUndefined(kind) => Some(ValueType {
                undefined: true,
                ..ValueType::plain(kind)
            }),
            Output::Undefined => Some(ValueType::UNDEFINED),
            Output::ScalarArrayOfReceiver => facts
                .scalar
                .map(|kind| ValueType::array(ArrayElementKind::Scalar(kind))),
            Output::ShiftedOrUndefined => facts.shifted.map(|element| ValueType {
                undefined: true,
                ..element
            }),
            Output::StringArray => Some(ValueType::array(ArrayElementKind::Scalar(
                ScalarKind::String,
            ))),
            Output::ListElement => facts.list.map(|kind| ValueType::plain(kind.element())),
            Output::List => facts.list.map(ValueType::list),
            Output::NativeArrayCopy => facts.list.map(ValueType::native_array),
            Output::MapValue => facts.map.map(MapType::value_type),
            Output::MapValueOrUndefined => facts.map.map(|kind| ValueType {
                undefined: true,
                ..kind.value_type()
            }),
            Output::Untracked => None,
        }
    }
    fn array_present(&self, expr: &Expr) -> bool {
        self.domain(expr).is_some_and(|ty| {
            matches!(ty.payload, Some(PayloadKind::Array(_))) && !ty.null && !ty.undefined
        })
    }
    /// The element kind of an array that cannot be null whose elements are references.
    fn reference_array(&self, expr: &Expr) -> Option<ArrayElementKind> {
        let ty = self.domain(expr)?;
        match ty.payload {
            Some(PayloadKind::Array(element))
                if element.is_reference() && !ty.null && !ty.undefined =>
            {
                Some(element)
            }
            _ => None,
        }
    }
    fn nullable_scalar_array(&self, expr: &Expr) -> Option<ScalarKind> {
        let ty = self.domain(expr)?;
        match ty.payload {
            Some(PayloadKind::Array(
                ArrayElementKind::NullHoles(kind)
                | ArrayElementKind::SparseNullableScalar(kind)
                | ArrayElementKind::NullableScalar(kind),
            )) if !ty.null && !ty.undefined => Some(kind),
            _ => None,
        }
    }
    fn scalar_array(&self, expr: &Expr) -> Option<ScalarKind> {
        scalar_array_kind(self.domain(expr)?)
    }
    /// Whether `expr` is a map that is neither `null` nor `undefined`.
    fn map_present(&self, expr: &Expr) -> bool {
        self.domain(expr).is_some_and(|ty| {
            !ty.null && !ty.undefined && matches!(ty.payload, Some(PayloadKind::Map(_)))
        })
    }
    /// `Number(value)`, whose contract depends on what the program links, so the table does not
    /// declare it.
    fn conversion(&self, host: HostCall, arguments: &[Expr]) -> Option<ValueType> {
        if host != HostCall::Number {
            return None;
        }
        let [argument] = arguments else { return None };
        let ty = self.domain(argument)?;
        let number = ValueType::plain(ScalarKind::Number);
        // Ordinary Number operands, including nullable storage and nullish values, follow the
        // shared operand contract: present identity, null to 0 and undefined to NaN, all without
        // a native fault. Their evaluation is checked separately before this outer contract.
        if ty.number_operand().is_some() {
            return Some(number);
        }
        match ty.payload {
            Some(PayloadKind::Scalar(ScalarKind::UdonInt | ScalarKind::Single)) | None => {}
            // A bigint is converted by the compiler-owned text reader, accepted as total
            // like `text_reader`; without it the driver is asked to link it.
            Some(PayloadKind::Scalar(
                ScalarKind::BigInt
                | ScalarKind::UdonUInt
                | ScalarKind::UdonLong
                | ScalarKind::UdonULong,
            )) => {
                if self.program.number_from_string.is_none() && !self.assume.number_printer {
                    self.wants_number_printer.set(true);
                    return None;
                }
            }
            Some(_) => return None,
        }
        Some(number)
    }
    // The unary +/- conversion has the same checked input boundary as emission. Do not
    // use it as a proof for the operand's evaluation, or for a different numeric operation.
    fn number_operator_operand(&self, expr: &Expr) -> bool {
        self.domain(expr)
            .and_then(ValueType::number_operand)
            .is_some()
    }
    fn number(&self, expr: &Expr) -> bool {
        self.domain(expr).is_some_and(|ty| {
            ty.payload.is_none() || ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
        })
    }
    /// Only the helper's native fault contract is needed here. The language exception
    /// for a zero divisor or negative exponent belongs to exception flow, which keeps
    /// those operands out of the helper by proof, an emitted guard or refusal.
    fn bigint_helper_free(&self, pick: impl Fn(&BigIntHelpers) -> Option<FunctionId>) -> bool {
        match self.program.bigint_helpers.as_ref().and_then(pick) {
            Some(function) => self.fault_free.contains(&function),
            None if self.assume.bigint_helpers => true,
            None => {
                self.wants_bigint_helpers.set(true);
                false
            }
        }
    }
    /// Why the text of a number needs no contract of its own once the printer is linked: the
    /// frontend wraps the conversion in a call to the compiler-owned printer, whose call is
    /// accepted below as total. Without the printer there is no such call, so a number reaching
    /// text asks the driver to link it. Why not prove the printer's body: it is limb arithmetic
    /// over arrays, and no contract here covers an array index.
    /// Whether `function` is the compiler-owned reader of a number from text (`Number(text)`, `+text`
    /// and `parseFloat`) called with a string that cannot be null: like the printer above, it is
    /// limb arithmetic over arrays and reads of the text by position, accepted as total for the
    /// same reason.
    fn text_reader(&self, function: FunctionId, arguments: &[Expr]) -> bool {
        (self.program.number_from_string == Some(function)
            || self.program.number_parse == Some(function))
            && matches!(arguments, [text] if self.plain(text, ScalarKind::String))
    }
    fn number_needs_printer(&self, expr: &Expr) -> bool {
        if self.program.number_text.is_none()
            && (self.plain(expr, ScalarKind::Number) || self.plain(expr, ScalarKind::Single))
        {
            if self.assume.number_printer {
                return true;
            }
            self.wants_number_printer.set(true);
        }
        false
    }
    fn template_text(&self, expressions: &[Expr]) -> bool {
        expressions.iter().all(|expr| {
            // The text of a caught value reads the cells its packet was built with and calls the
            // Number printer, which a Number operand already relies on.
            matches!(expr.kind, ExprKind::Caught(_))
                || self
                    .domain(expr)
                    .is_some_and(operators::text_conversion_fault_free)
                || self.number_needs_printer(expr)
        })
    }

    /// Why only these places: a field of another object, and a member of a Unity object, are read
    /// and written through projections and externs that each need a contract of their own.
    fn scalar_place(&self, place: &Place, like: &Expr) -> Option<Expr> {
        let kind = match place {
            Place::Local(binding) => ExprKind::Local(*binding),
            Place::Module(binding) => ExprKind::Module(*binding),
            Place::Field {
                target: FieldTarget::Behavior(field),
                receiver: None,
            } => ExprKind::Get {
                target: FieldTarget::Behavior(*field),
                receiver: None,
            },
            Place::Field {
                target: target @ FieldTarget::Object { shape, .. },
                receiver,
            } if receiver
                .as_deref()
                .is_none_or(|receiver| self.expr(receiver))
                && self.object_receiver(receiver.as_deref(), *shape) =>
            {
                ExprKind::Get {
                    target: *target,
                    receiver: receiver.clone(),
                }
            }
            Place::Field {
                target: target @ FieldTarget::Builtin(BuiltinMember::ErrorField(..)),
                receiver: Some(receiver),
            } if self.expr(receiver)
                && (matches!(receiver.kind, ExprKind::Caught(_))
                    || self.domain(receiver) == Some(ValueType::builtin(BuiltinKind::Error))) =>
            {
                ExprKind::Get {
                    target: *target,
                    receiver: Some(receiver.clone()),
                }
            }
            _ => return None,
        };
        Some(Expr {
            id: like.id,
            origin: like.origin,
            kind,
        })
    }
    /// Whether `-x` or `~x` of a bigint is fault-free: the helper that computes it is.
    fn bigint_unary(&self, operator: UnaryOperator, argument: &Expr) -> bool {
        self.plain(argument, ScalarKind::BigInt)
            && match operator {
                UnaryOperator::UnaryNegation => self.bigint_helper_free(|h| h.neg),
                UnaryOperator::BitwiseNot => self.bigint_helper_free(|h| h.not),
                _ => false,
            }
    }
    fn binary_fault_free(&self, operator: BinaryOperator, left: &Expr, right: &Expr) -> bool {
        self.binary_domain(operator, left, right).is_some()
    }
    /// The type of `left operator right` when the operation is fault-free, and `None` otherwise.
    /// Why the operand domains are taken once: judging an operand calls this for the operands
    /// below it, so asking for each operand's domain once per question made a chain of n
    /// operators cost a multiple of itself n times over.
    fn binary_domain(
        &self,
        operator: BinaryOperator,
        left: &Expr,
        right: &Expr,
    ) -> Option<ValueType> {
        operators::binary_fault_free(
            operator,
            operators::Operand {
                expr: left,
                ty: self.domain(left),
            },
            operators::Operand {
                expr: right,
                ty: self.domain(right),
            },
            &|operand| self.testable(operand),
            &|helper| self.bigint_helper_free(helper),
        )
    }
    fn expr_free(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::Index(_)
            | ExprKind::Get { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Template { .. } => self.expr_free_reads(expr),
            ExprKind::Array { .. } | ExprKind::New { .. } | ExprKind::Record { .. } => {
                self.expr_free_constructions(expr)
            }
            ExprKind::Call { .. } | ExprKind::NumberText { .. } => self.expr_free_calls(expr),
            ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Logical { .. }
            | ExprKind::Conditional { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. } => self.expr_free_operators(expr),
            _ => false,
        }
    }
    /// Part of [`Self::expr_free`].
    fn expr_free_reads(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::SetCaughtScalar { value, .. } => self.expr(value),
            ExprKind::ViewUpcast { value, .. } | ExprKind::ViewDowncast { value, .. } => {
                self.expr(value)
            }
            ExprKind::ViewIs { value, .. } => {
                self.expr(value)
                    && self.domain(value).is_some_and(|ty| {
                        !ty.nullable()
                            && matches!(
                                ty.payload,
                                Some(PayloadKind::View(_) | PayloadKind::Object(_))
                            )
                    })
            }

            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Module(_)
            | ExprKind::This
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_) => true,
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                // Scalar reads guard bounds and integral indices before loading, and
                // preserve absence. Reference arrays require a separate proof contract.
                self.expr(array)
                    && self.expr(index)
                    && self.plain(index, ScalarKind::Number)
                    && (self.scalar_array(array).is_some()
                        || present_typed_array(self.domain(array)).is_some()
                        || self.nullable_scalar_array(array).is_some()
                        || self.reference_array(array).is_some()
                        || self.plain(array, ScalarKind::String))
            }
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } => {
                receiver
                    .as_deref()
                    .is_none_or(|receiver| self.expr(receiver))
                    && self.object_receiver(receiver.as_deref(), *shape)
                    && self.fields.contains_key(field)
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } => {
                self.expr(receiver)
                    && (present_typed_array(self.domain(receiver)).is_some()
                        || self.array_present(receiver))
            }
            // The count of a map that cannot be null is the dictionary's own count.
            ExprKind::Get {
                target: FieldTarget::MapSize(_),
                receiver: Some(receiver),
            } => self.expr(receiver) && self.map_present(receiver),
            // A string that cannot be null: its length and its trimmed or case-converted copy are
            // read without a native fault (the case conversion itself needs an ASCII proof
            // elsewhere, or the program does not compile).
            ExprKind::Get {
                target: FieldTarget::StringLength,
                receiver: Some(receiver),
            } => self.expr(receiver) && self.plain(receiver, ScalarKind::String),
            ExprKind::Get {
                target: FieldTarget::Native(NativeMember::External(member)),
                receiver: Some(receiver),
            } if self.player_getter_read(member, receiver) => true,
            // IsNull, IsNumber and TokenType are treated as answering for every token type; the
            // typed getters may fault on a token of another type and stay outside the fault-free
            // contract.
            ExprKind::Get {
                target: FieldTarget::Native(member),
                receiver: Some(receiver),
            } if member.is_fault_free_getter() => self.expr(receiver),
            // The owning behaviour handle is a variable the host fills before the program runs.
            ExprKind::Get {
                target: FieldTarget::Native(member),
                receiver: None,
            } if member.is_behaviour_owner() => true,
            ExprKind::Get {
                target: FieldTarget::Builtin(_),
                receiver: Some(receiver),
            } => {
                self.expr(receiver)
                    && (matches!(receiver.kind, ExprKind::Caught(_))
                        || self.domain(receiver) == Some(ValueType::builtin(BuiltinKind::Error)))
            }
            // Why not a field with a receiver: that is a projection of another object, which is
            // read by its own lowering.
            ExprKind::Get {
                target: FieldTarget::Behavior(_),
                receiver: None,
            } => true,
            ExprKind::Await(value) => self.expr(value),
            ExprKind::PromiseThen { promise, .. } => self.expr(promise),
            ExprKind::Template { expressions, .. } => {
                expressions.iter().all(|expr| self.expr(expr)) && self.template_text(expressions)
            }
            _ => false,
        }
    }
    /// Part of [`Self::expr_free`].
    fn expr_free_constructions(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Array { element, items } => self.array_literal(*element, items),
            ExprKind::New {
                target: NewTarget::Builtin(BuiltinKind::Error, _),
                arguments,
            } => {
                let allowed = ValueType {
                    undefined: true,
                    ..ValueType::plain(ScalarKind::String)
                };
                // A project subclass adds a class tag and a name, both literals, and its parameter
                // properties, which are present primitives.
                let literal = |expr: &Expr| matches!(expr.kind, ExprKind::Literal(_));
                let message = arguments.first();
                message.is_none_or(|message| {
                    self.expr(message) && self.domain(message).is_some_and(|ty| allowed.accepts(ty))
                }) && arguments.iter().skip(1).take(2).all(literal)
                    && arguments
                        .iter()
                        .skip(3)
                        .collect::<Vec<_>>()
                        .chunks(2)
                        .all(|pair| {
                            let [slot, field] = pair else { return false };
                            literal(slot)
                                && self.expr(field)
                                && self.domain(field).is_some_and(|ty| {
                                    matches!(ty.payload, Some(PayloadKind::Scalar(_)))
                                        && !ty.null
                                        && !ty.undefined
                                })
                        })
            }
            // A record literal allocates the object and stores each field, as a class's field
            // initializers do; a spread copies the fields of another record of the shape it names,
            // which faults only where that record is null.
            ExprKind::Record { fields, .. } => fields.iter().all(|item| match item {
                RecordItem::Field(_, value) | RecordItem::Presence(_, value) => self.expr(value),
                RecordItem::Spread { value, shape, .. } => {
                    self.expr(value) && self.domain(value) == Some(ValueType::object(*shape))
                }
            }),
            // Constructions whose contract the table in `fault_contracts` declares.
            ExprKind::New { target, arguments }
                if fault_contracts::construction(target).is_some() =>
            {
                arguments.iter().all(|a| self.expr(a)) && self.constructs(target, arguments)
            }
            // A project class is allocated and its constructor, a function like any other, runs; the
            // field initializers are part of the constructor's body.
            ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                arguments,
            } => self.fault_free.contains(function) && arguments.iter().all(|a| self.expr(a)),
            _ => false,
        }
    }
    /// Part of [`Self::expr_free`].
    fn expr_free_calls(&self, expr: &Expr) -> bool {
        match &expr.kind {
            // `Utilities.IsValid` answers false for null, for a player who has left and for a
            // destroyed object, and halts nothing.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Native(NativeMember::External(member))),
                receiver: None,
                arguments,
            } if is_valid_member(member) => matches!(arguments.as_slice(), [argument]
            if self.expr(argument)
                && self.domain(argument).is_some_and(|ty| {
                    matches!(ty.payload, Some(PayloadKind::Native(_)))
                })),
            // The caught packet carries its presence and kind cells; the narrowing only reads
            // them and halts on mismatch, with the proven layout checked at emission.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::OpaqueNarrow(_)),
                receiver: Some(receiver),
                arguments,
            } if arguments.is_empty() && matches!(receiver.kind, ExprKind::Caught(_)) => {
                self.expr(receiver)
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } if self.program.number_text == Some(*function)
                && matches!(arguments.as_slice(), [number] if self.plain(number, ScalarKind::Number)) =>
            {
                self.expr(&arguments[0])
            }
            // Number-backed carriers widen exactly to Double before the existing text
            // conversion. The text of an absent operand is spelled; a present bigint
            // is already its decimal text. Evaluation of the operand still needs its contract.
            ExprKind::NumberText { value, .. }
                if self.plain(value, ScalarKind::BigInt)
                    || self.domain(value).is_some_and(|ty| {
                        ty.payload.is_none()
                            || matches!(ty.payload, Some(PayloadKind::Scalar(kind)) if kind.is_number_backed())
                    }) =>
            {
                self.expr(value)
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                receiver: None,
                arguments,
            } if self.text_reader(*function, arguments) => self.expr(&arguments[0]),
            // Operations whose fault contract the table in `fault_contracts` declares.
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver,
                arguments,
            } if fault_contracts::signatures(*host).is_some() => {
                receiver
                    .as_deref()
                    .is_none_or(|receiver| self.expr(receiver))
                    && arguments.iter().all(|argument| self.expr(argument))
                    && self
                        .contract(*host, receiver.as_deref(), arguments)
                        .is_some()
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => {
                receiver.as_ref().is_none_or(|receiver| self.expr(receiver))
                    && arguments.iter().all(|argument| self.expr(argument))
                    && match target {
                        CallTarget::Project {
                            function,
                            kind:
                                CallableKind::InstanceMethod
                                | CallableKind::StaticMethod
                                | CallableKind::FreeFunction,
                            ..
                        } => self.fault_free.contains(function),
                        CallTarget::Project {
                            function,
                            kind: CallableKind::ObjectMethod,
                            shape: Some(shape),
                        } => {
                            self.fault_free.contains(function)
                                && receiver.as_ref().is_some_and(|receiver| {
                                    if matches!(receiver.kind, ExprKind::This) {
                                        self.receiver_shape == Some(*shape)
                                    } else {
                                        self.domain(receiver) == Some(ValueType::object(*shape))
                                    }
                                })
                        }
                        CallTarget::Host(host) => self.conversion(*host, arguments).is_some(),
                        _ => false,
                    }
            }
            _ => false,
        }
    }
    /// Part of [`Self::expr_free`].
    fn expr_free_operators(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Unary { operator, argument } => {
                self.expr(argument)
                    && (operators::unary_fault_free(
                        *operator,
                        || self.domain(argument),
                        || self.testable(argument),
                    )
                    .is_some()
                        // typeof of any caught value reads only its presence/tag cells and
                        // never faults natively; the proven layout is still required at emission.
                        || (*operator == UnaryOperator::Typeof
                            && matches!(argument.kind, ExprKind::Caught(_)))
                        || self.bigint_unary(*operator, argument))
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                self.expr(left)
                    && self.expr(right)
                    && self.binary_fault_free(*operator, left, right)
            }
            ExprKind::Logical { left, right, .. } => {
                self.expr(left) && self.testable(left) && self.expr(right)
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expr(test) && self.testable(test) && self.expr(yes) && self.expr(no)
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } if self.scalar_place(target, expr).is_some() => {
                let Some(current) = self.scalar_place(target, expr) else {
                    return false;
                };
                self.expr(value)
                    && match operator.to_binary_operator() {
                        // `x += v` is `x = x + v`, which is fault-free when the operation is.
                        Some(binary) => self.binary_fault_free(binary, &current, value),
                        // A logical assignment tests the value it reads and stores as `=` does.
                        None => match operator {
                            AssignmentOperator::Assign | AssignmentOperator::LogicalNullish => true,
                            _ => self.testable(&current),
                        },
                    }
            }
            ExprKind::Update {
                operator, target, ..
            } if self.scalar_place(target, expr).is_some() => {
                let Some(current) = self.scalar_place(target, expr) else {
                    return false;
                };
                // `x++` of a bigint adds 1n through the helper of `+`, `x--` through that of `-`.
                // A branded integer steps by the wrapping .NET operator of its type, which does not throw.
                self.number(&current)
                    || self
                        .domain(&current)
                        .is_some_and(ValueType::is_branded_bigint)
                    || (self.plain(&current, ScalarKind::BigInt)
                        && match operator {
                            UpdateOperator::Increment => self.bigint_helper_free(|h| h.add),
                            UpdateOperator::Decrement => self.bigint_helper_free(|h| h.sub),
                        })
            }
            // `array[index] op= value` of an array that cannot be null of numbers or of bigints. The
            // element read is an operand like any other: a program in which it can be absent does
            // not compile, because the backend asks for the operand to be present.
            ExprKind::Assign {
                operator,
                target: Place::Index { array, index },
                value,
            } if operator.to_binary_operator().is_some() => {
                let Some(binary) = operator.to_binary_operator() else {
                    return false;
                };
                self.expr(array)
                    && self.expr(index)
                    && self.number_key(index)
                    && self.index_within_sparse_limit(array, index)
                    && self.expr(value)
                    && match self.scalar_array(array) {
                        Some(ScalarKind::BigInt) => {
                            self.plain(value, ScalarKind::BigInt)
                                && operators::bigint_helper(binary)
                                    .is_some_and(|helper| self.bigint_helper_free(helper))
                        }
                        Some(ScalarKind::Number) => {
                            self.plain(value, ScalarKind::Number)
                                && self.binary_fault_free(binary, value, value)
                        }
                        _ => false,
                    }
            }
            // `array[index]++` and `--` are `array[index] += 1` and `-= 1`, with the same operands.
            ExprKind::Update {
                operator,
                target: Place::Index { array, index },
                ..
            } => {
                self.expr(array)
                    && self.expr(index)
                    && self.number_key(index)
                    && self.index_within_sparse_limit(array, index)
                    && match self.scalar_array(array) {
                        Some(ScalarKind::Number) => true,
                        Some(kind) if ValueType::plain(kind).is_branded_bigint() => true,
                        Some(ScalarKind::BigInt) => match operator {
                            UpdateOperator::Increment => self.bigint_helper_free(|h| h.add),
                            UpdateOperator::Decrement => self.bigint_helper_free(|h| h.sub),
                        },
                        _ => false,
                    }
            }
            // A store to an element of an array that cannot be null of scalars or of references, by
            // a number index and a value of exactly the element's type: the lowering stores inside the capacity it has
            // proven or just extended, and refuses to compile a store that it can do neither for.
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                target: Place::Index { array, index },
                value,
            } => {
                self.expr(array)
                    && self.expr(index)
                    && self.number_key(index)
                    && self.expr(value)
                    && (self
                        .scalar_array(array)
                        .is_some_and(|kind| {
                            self.plain_or_undefined(value, kind) && self.index_within_sparse_limit(array, index)
                        })
                        // The lowering tests the index against the length and skips the store
                        // outside it, as ECMAScript does, and converts a Number to the element.
                        || present_typed_array(self.domain(array)).is_some()
                            && self.plain(value, ScalarKind::Number)
                        || self.reference_array(array).is_some_and(|element| {
                            self.domain(value) == Some(element.value_type())
                        }))
            }
            _ => false,
        }
    }
    fn block(&self, block: &Block) -> bool {
        self.statements(&block.statements)
    }
    fn statements(&self, statements: &[Stmt]) -> bool {
        statements.iter().all(|stmt| self.stmt(stmt))
    }
    fn validate_all(&self, statements: &[Stmt], protected: bool) -> Result<()> {
        statements
            .iter()
            .try_for_each(|stmt| self.validate(stmt, protected))
    }
    fn init(&self, init: &ForInit) -> bool {
        match init {
            ForInit::Declarations(ds) => ds.iter().all(|d| self.expr(&d.initializer)),
            ForInit::Expression(expr) => self.expr(expr),
        }
    }
    fn stmt_free(&self, stmt: &Stmt) -> bool {
        match &stmt.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Declare(ds) => ds.iter().all(|d| self.expr(&d.initializer)),
            StmtKind::Eval(expr) => self.expr(expr),
            StmtKind::Return(expr) => expr.as_ref().is_none_or(|expr| self.expr(expr)),
            StmtKind::Throw(expr) => self.expr(expr),
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                self.block(body)
                    && catch.as_ref().is_none_or(|block| self.block(block))
                    && finalizer.as_ref().is_none_or(|block| self.block(block))
            }
            StmtKind::If { test, yes, no } => {
                self.expr(test)
                    && self.testable(test)
                    && self.stmt(yes)
                    && no.as_ref().is_none_or(|no| self.stmt(no))
            }
            StmtKind::While { test, body } => {
                // The body runs where the test held.
                self.expr(test) && self.testable(test) && self.stmt(body)
            }
            StmtKind::DoWhile { test, body } => {
                self.expr(test) && self.testable(test) && self.stmt(body)
            }
            StmtKind::For {
                init,
                test,
                update,
                body,
            } => {
                init.as_ref().is_none_or(|init| self.init(init))
                    && test
                        .as_ref()
                        .is_none_or(|expr| self.expr(expr) && self.testable(expr))
                    && update.as_ref().is_none_or(|expr| self.expr(expr))
                    && self.stmt(body)
            }
            StmtKind::Switch {
                discriminant,
                cases,
            } => {
                self.expr(discriminant)
                    && self.primitive(discriminant)
                    && cases.iter().all(|case| {
                        case.test
                            .as_ref()
                            .is_none_or(|test| self.expr(test) && self.primitive(test))
                            && self.statements(&case.body)
                    })
            }
            // The loop reads one element at a time up to the length it reads again every round,
            // so an array that cannot be null of scalars (`for_of` in the backend) walks without a
            // native fault, and the body is held to the same contract. An array of records that
            // cannot be null is stored dense and every element is a reference, so its walk is the
            // same bounds-tested load. A typed array that cannot be null is walked by index below
            // its fixed length.
            // A string that cannot be null is walked below its length, and the walk of a Map that
            // cannot be null reads its own key list below its count, closing on every exit.
            StmtKind::ForOf { iterable, body, .. } => {
                let walked = match &iterable.kind {
                    ExprKind::Call {
                        target: CallTarget::Host(HostCall::MapLoop(..)),
                        receiver: Some(map),
                        ..
                    } => {
                        self.expr(map)
                            && self.domain(map).is_some_and(|ty| {
                                !ty.nullable() && matches!(ty.payload, Some(PayloadKind::Map(_)))
                            })
                    }
                    _ => {
                        self.expr(iterable)
                            && (self.scalar_array(iterable).is_some()
                                || self.reference_array(iterable).is_some()
                                || present_typed_array(self.domain(iterable)).is_some()
                                || self.plain(iterable, ScalarKind::String))
                    }
                };
                walked && self.stmt(body)
            }
            StmtKind::Empty | StmtKind::Break | StmtKind::Continue => true,
        }
    }
    fn function(&self, function: &Function) -> bool {
        function.object_fields.as_ref().is_none_or(|fields| {
            fields.iter().all(|field| {
                field
                    .initializer
                    .as_ref()
                    .is_none_or(|expr| self.expr(expr))
            })
        }) && function
            .parameters
            .iter()
            .all(|parameter| match &parameter.initialization {
                ParameterInit::Default(expr) => self.expr(expr),
                _ => true,
            })
            && self.block(&function.body)
    }
    fn validate(&self, statement: &Stmt, protected: bool) -> Result<()> {
        match &statement.kind {
            StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                let body_protected = protected || catch.is_some();
                self.culprit.take();
                let established = self.block(body)
                        // An unprotected catch has no pending cleanup or outer
                        // handler: its ordinary native operations retain their
                        // existing fatal-fault behavior.
                        && (!(protected || finalizer.is_some()) || catch
                            .as_ref()
                            .is_none_or(|block| {
                                self.block(block)
                            }))
                        && finalizer.as_ref().is_none_or(|block| {
                            self.block(block)
                        });
                if !established {
                    // Without the helpers a bigint operation has no function to be proven by;
                    // the driver adds them on this rejection and compiles again.
                    let wanted: Vec<typeudon_hir::HelperAsk> = [
                        (self.wants_bigint_helpers.get(), DYNAMIC_BIGINT_ARITHMETIC),
                        (self.wants_number_printer.get(), DYNAMIC_NUMBER_TEXT),
                    ]
                    .into_iter()
                    .filter_map(|(set, reason)| set.then_some(reason))
                    .collect();
                    if !wanted.is_empty() {
                        return Err(demands(&wanted));
                    }
                    let reason = "try/catch/finally requires established native-fault-free contracts; native VM faults cannot be caught or unwound";
                    return Err(match self.culprit.take() {
                        Some(culprit) => {
                            let (origin, what) = self.resolve(&culprit);
                            Unsupported {
                                shapes: Vec::new(),
                                ask: None,
                                reason: format!("{reason}: {what} has no such contract"),
                                origin,
                            }
                            .into()
                        }
                        None => anyhow::anyhow!(reason),
                    });
                }
                self.validate_all(&body.statements, body_protected)?;
                if let Some(block) = catch {
                    self.validate_all(&block.statements, protected)?;
                }
                if let Some(block) = finalizer {
                    self.validate_all(&block.statements, protected)?;
                }
            }
            StmtKind::Block(block) => self.validate_all(&block.statements, protected)?,
            StmtKind::If { yes, no, .. } => {
                self.validate(yes, protected)?;
                if let Some(no) = no {
                    self.validate(no, protected)?;
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::DoWhile { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::ForOf { body, .. } => self.validate(body, protected)?,
            StmtKind::Switch { cases, .. } => {
                for case in cases {
                    self.validate_all(&case.body, protected)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}
impl Contracts<'_> {
    /// Whether `receiver.getter` reads a `VRCPlayerApi` getter of a handle that a test has just
    /// excluded null from. Why the receiver must be a local under a presence fact and its
    /// declared type does not suffice: the getter halts the program on null, and a parameter
    /// annotated as present can still receive null through an erased `!` at a call, which the
    /// callee's contract does not see.
    fn player_getter_read(&self, member: &ExternalMember, receiver: &Expr) -> bool {
        let narrowed =
            matches!(receiver.kind, ExprKind::Local(_)) && self.flow.excludes_null(receiver.id);
        narrowed
            && is_player_getter(member)
            && self.domain(receiver).is_some_and(|ty| {
                !ty.nullable() && matches!(ty.payload, Some(PayloadKind::Native(_)))
            })
    }
}

/// A getter whose catalog row says it cannot fault on a present receiver, invalid handles included.
fn is_player_getter(member: &ExternalMember) -> bool {
    !member.is_static
        && matches!(
            &member.access,
            ExternalAccess::Property { getter, .. }
                if typeudon_externs::effect(getter).present_receiver_total
        )
}
/// The compiler-owned helpers a judgment takes as linked.
#[derive(Clone, Copy, Default)]
struct Assumed {
    bigint_helpers: bool,
    number_printer: bool,
}

impl Assumed {
    fn any(self) -> bool {
        self.bigint_helpers || self.number_printer
    }
    fn union(self, other: Self) -> Self {
        Self {
            bigint_helpers: self.bigint_helpers || other.bigint_helpers,
            number_printer: self.number_printer || other.number_printer,
        }
    }
    fn within(self, other: Self) -> bool {
        (!self.bigint_helpers || other.bigint_helpers)
            && (!self.number_printer || other.number_printer)
    }
}

/// The rejections that ask the driver to link helpers.
fn helper_demands(error: &anyhow::Error) -> Assumed {
    let requested = typeudon_hir::requested_helpers(error);
    Assumed {
        bigint_helpers: requested.bigint,
        number_printer: requested.number_printer,
    }
}

/// One rejection that names every reason of `reasons`, which are not empty. A single reason is
/// the plain rejection.
fn demands(reasons: &[typeudon_hir::HelperAsk]) -> anyhow::Error {
    match reasons {
        [reason] => Unsupported::ask(*reason),
        _ => anyhow::Error::new(typeudon_hir::Demands(reasons.to_vec())),
    }
}

/// Judges the `try` statements of the program. A rejection that asks for helpers is answered with
/// everything the program asks for once they are linked, so that the driver compiles again once
/// and not once for each helper (a program that passes with the bigint helpers may still ask for
/// the Number printer). Why by assuming them and judging again: a helper is not linked in the
/// program judged, and the judgment is a small part of a compilation.
pub fn check(program: &Program, presence: ArrayPresence<'_>) -> Result<()> {
    judge(program, presence)
}

fn judge(program: &Program, presence: ArrayPresence<'_>) -> Result<()> {
    let mut bindings = Bindings::default();
    visit::program(&mut bindings, program);
    if !bindings.has_exceptions {
        return Ok(());
    }
    let flow = crate::refine::analyze_for_handlers(presence.index, presence.object_owners);
    let flow = &flow;
    let start = Assumed::default();
    let first = match check_assuming(program, presence, flow, start) {
        Err(error) if helper_demands(&error).any() => error,
        result => return result,
    };
    let mut assumed = start.union(helper_demands(&first));
    loop {
        match check_assuming(program, presence, flow, assumed) {
            Err(error) if helper_demands(&error).any() => {
                let more = helper_demands(&error);
                if more.within(assumed) {
                    break;
                }
                assumed = assumed.union(more);
            }
            _ => break,
        }
    }
    let mut reasons: Vec<typeudon_hir::HelperAsk> = Vec::new();
    if assumed.bigint_helpers {
        reasons.push(DYNAMIC_BIGINT_ARITHMETIC);
    }
    if assumed.number_printer {
        reasons.push(DYNAMIC_NUMBER_TEXT);
    }
    Err(demands(&reasons))
}

fn check_assuming(
    program: &Program,
    presence: ArrayPresence<'_>,
    flow: &crate::refine::Analysis,
    assume: Assumed,
) -> Result<()> {
    let mut contracts = prove(program, presence, flow, assume);
    // The reasons recorded while the set was still growing name operations that a later round
    // proved, so they are judged again against the final set. Why twice: the first pass takes
    // every function left as fault-free, so a failure it finds is an operation of that function
    // and not a call to a function that failed, which keeps a cycle of calls from naming only
    // the calls that close it. The second pass names the call for a function whose only failure
    // is one.
    contracts.function_culprits.clear();
    let unproven: Vec<&Function> = program
        .functions
        .values()
        .filter(|function| !contracts.fault_free.contains(&function.id))
        .collect();
    let proven = contracts.fault_free.clone();
    contracts
        .fault_free
        .extend(unproven.iter().map(|function| function.id));
    for function in &unproven {
        contracts.judge_for_report(function);
    }
    contracts.fault_free = proven;
    for function in &unproven {
        if !contracts.function_culprits.contains_key(&function.id) {
            contracts.judge_for_report(function);
        }
    }
    for function in program.functions.values() {
        contracts.receiver_shape = if matches!(
            function.kind,
            CallableKind::ObjectMethod | CallableKind::Constructor
        ) {
            function.object_shape
        } else {
            None
        };
        contracts.current = Some(function.id);
        contracts.validate_all(&function.body.statements, false)?;
    }
    Ok(())
}

/// The scalar kind of the elements of an array that cannot be null.
fn scalar_array_kind(ty: ValueType) -> Option<ScalarKind> {
    match ty.payload {
        Some(PayloadKind::Array(ArrayElementKind::Scalar(kind))) if !ty.null && !ty.undefined => {
            Some(kind)
        }
        Some(PayloadKind::Array(ArrayElementKind::Int32Number)) if !ty.null && !ty.undefined => {
            Some(ScalarKind::Number)
        }
        _ => None,
    }
}

/// The class of a typed array that is present: neither `null` nor `undefined`.
fn present_typed_array(ty: Option<ValueType>) -> Option<TypedArrayKind> {
    match ty? {
        ty if ty.null || ty.undefined => None,
        ValueType {
            payload: Some(PayloadKind::TypedArray(kind)),
            ..
        } => Some(kind),
        _ => None,
    }
}

fn prove<'a>(
    program: &'a Program,
    presence: ArrayPresence<'a>,
    flow: &'a crate::refine::Analysis,
    assume: Assumed,
) -> Contracts<'a> {
    let mut bindings = Bindings::default();
    visit::program(&mut bindings, program);
    for module in &program.modules {
        bindings
            .types
            .insert(module.binding.id, module.binding.declared);
    }
    for function in program.functions.values() {
        for parameter in &function.parameters {
            bindings.types.insert(parameter.binding, parameter.ty);
        }
        for local in &function.default_locals {
            bindings.types.insert(local.id, local.declared);
        }
    }
    let mut contracts = Contracts {
        program,
        presence,
        flow,
        current: None,
        bindings: bindings.types,
        fields: program
            .fields
            .iter()
            .map(|field| (field.identity, field.ty))
            .chain(
                program
                    .functions
                    .values()
                    .filter_map(|function| function.object_fields.as_ref())
                    .flatten()
                    .map(|field| (field.identity, field.ty)),
            )
            // A persistent object is allocated before any event runs, so its field is never null.
            .chain(
                program
                    .objects
                    .persistent
                    .iter()
                    .map(|object| (object.identity, ValueType::object(object.shape))),
            )
            .chain(
                program
                    .objects
                    .shapes
                    .values()
                    .flatten()
                    .map(|field| match field {
                        ReadyField::Scalar(scalar) => (scalar.identity, scalar.ty),
                        ReadyField::Object(object) => {
                            (object.identity, ValueType::object(object.shape))
                        }
                        ReadyField::ConstructedValue { identity, ty, .. } => (*identity, *ty),
                    }),
            )
            .collect(),
        // Why not the behaviour-call helpers: the typed calls of another behaviour are refused
        // whatever their shape, so such a helper is proven from its body or refused.
        fault_free: HashSet::default(),
        receiver_shape: None,
        wants_bigint_helpers: std::cell::Cell::new(false),
        wants_number_printer: std::cell::Cell::new(false),
        assume,
        culprit: std::cell::RefCell::new(None),
        function_culprits: HashMap::default(),
    };
    loop {
        let before = contracts.fault_free.len();
        loop {
            let mut proven = Vec::new();
            let mut failed = Vec::new();
            for function in program.functions.values() {
                contracts.receiver_shape = if matches!(
                    function.kind,
                    CallableKind::ObjectMethod | CallableKind::Constructor
                ) {
                    function.object_shape
                } else {
                    None
                };
                if contracts.fault_free.contains(&function.id) {
                    continue;
                }
                contracts.current = Some(function.id);
                contracts.culprit.take();
                if contracts.function(function) {
                    proven.push(function.id);
                } else if let Some(culprit) = contracts.culprit.take() {
                    failed.push((function.id, culprit));
                }
            }
            for (function, culprit) in failed {
                contracts.record_culprit(function, culprit);
            }
            if proven.is_empty() {
                break;
            }
            contracts.fault_free.extend(proven);
        }
        // Why the rest is assumed and then checked: a function that calls itself, directly or through
        // others, is only proven once its callees are, so the walk above never reaches one. Taking
        // every function left as fault-free and removing those whose body breaks the contract under
        // that assumption leaves the largest set that is consistent. Why that is sound: the
        // assumption is only ever used for the calls the cycle makes, and a call adds no fault of
        // its own (a call stack that overflows is a host resource limit, not a contract of the
        // program, per the project decision criteria). Why a function that protects its body or
        // throws is a candidate too: the backend keeps its finalizer address, snapshot and packet
        // with the saved frame, and a call copies the callee's status out before restoring the
        // frame, so a nested activation of the same function cannot overwrite a pending completion.
        let candidates: Vec<&Function> = program
            .functions
            .values()
            .filter(|function| !contracts.fault_free.contains(&function.id))
            .collect();
        contracts
            .fault_free
            .extend(candidates.iter().map(|function| function.id));
        loop {
            let mut removed = false;
            for function in &candidates {
                if !contracts.fault_free.contains(&function.id) {
                    continue;
                }
                contracts.receiver_shape = if matches!(
                    function.kind,
                    CallableKind::ObjectMethod | CallableKind::Constructor
                ) {
                    function.object_shape
                } else {
                    None
                };
                contracts.current = Some(function.id);
                contracts.culprit.take();
                if !contracts.function(function) {
                    contracts.fault_free.remove(&function.id);
                    if let Some(culprit) = contracts.culprit.take() {
                        contracts.record_culprit(function.id, culprit);
                    }
                    removed = true;
                }
            }
            if !removed {
                break;
            }
        }
        if contracts.fault_free.len() == before {
            break;
        }
    }
    contracts
}
