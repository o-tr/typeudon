//! Payload classification grants neither presence nor any numeric value fact.
use super::*;
#[derive(Default)]
struct Bindings(HashMap<BindingId, ValueType>);
impl Bindings {
    fn block(&mut self, block: &Block) {
        self.0
            .extend(block.bindings.iter().map(|b| (b.id, b.declared)));
    }
}
impl Visit for Bindings {
    fn stmt(&mut self, statement: &Stmt) {
        match &statement.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => {
                self.0.extend(
                    declarations
                        .iter()
                        .map(|d| (d.binding.id, d.binding.declared)),
                );
            }
            StmtKind::Block(block) => self.block(block),
            StmtKind::ForOf { binding, .. } => {
                self.0.insert(binding.id, binding.declared);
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
            }
            _ => {}
        }
        visit::walk_stmt(self, statement);
    }
}
struct Payloads<'a> {
    program: &'a Program,
    bindings: Bindings,
    expressions: HashMap<ExprId, PayloadKind>,
    fields: HashMap<(ShapeId, FieldId), PayloadKind>,
    behavior_fields: HashMap<FieldId, PayloadKind>,
}
const NUMBER: PayloadKind = PayloadKind::Scalar(ScalarKind::Number);
const BIGINT: PayloadKind = PayloadKind::Scalar(ScalarKind::BigInt);
impl Payloads<'_> {
    fn payload(&self, expression: &Expr) -> Option<PayloadKind> {
        self.expressions.get(&expression.id).copied()
    }
    fn field(&self, target: FieldTarget) -> Option<PayloadKind> {
        match target {
            FieldTarget::Object { shape, field } => self.fields.get(&(shape, field)).copied(),
            FieldTarget::Behavior(field) => self.behavior_fields.get(&field).copied(),
            FieldTarget::ArrayLength | FieldTarget::StringLength | FieldTarget::MapSize(_) => {
                Some(NUMBER)
            }
            _ => None,
        }
    }
    fn place_payload(&self, target: &Place) -> Option<PayloadKind> {
        match target {
            Place::Local(binding) | Place::Module(binding) => {
                self.bindings.0.get(binding).and_then(|ty| ty.payload)
            }
            Place::Field { target, .. } => self.field(*target),
            Place::Index { array, .. } => self.element(array),
        }
    }
    fn element(&self, array: &Expr) -> Option<PayloadKind> {
        match self.payload(array)? {
            PayloadKind::Array(kind) => kind.value_type().payload,
            PayloadKind::TypedArray(_) => Some(NUMBER),
            PayloadKind::NativeArray(kind) => Some(PayloadKind::Scalar(kind.element())),
            _ => None,
        }
    }
}
impl Visit for Payloads<'_> {
    fn expr(&mut self, expression: &Expr) {
        visit::walk_expr(self, expression);
        let payload = match &expression.kind {
            ExprKind::Literal(Literal::Number(_)) => Some(NUMBER),
            ExprKind::Literal(Literal::BigInt(_)) => Some(BIGINT),
            ExprKind::Local(id) | ExprKind::Module(id) => {
                self.bindings.0.get(id).and_then(|ty| ty.payload)
            }
            ExprKind::Get { target, .. } => self.field(*target),
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => self.element(array),
            ExprKind::Array { element, .. } => Some(PayloadKind::Array(*element)),
            ExprKind::New {
                target: NewTarget::TypedArray(kind),
                ..
            } => Some(PayloadKind::TypedArray(*kind)),
            ExprKind::New {
                target: NewTarget::NativeArray(kind),
                ..
            } => Some(PayloadKind::NativeArray(*kind)),
            ExprKind::New {
                target: NewTarget::Array(kind),
                ..
            } => Some(PayloadKind::Array(*kind)),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => match self.program.functions[function].return_kind {
                ReturnKind::Value(ty) => ty.payload,
                ReturnKind::Void => None,
            },
            ExprKind::Call {
                target:
                    CallTarget::Host(
                        HostCall::Number
                        | HostCall::Math(_)
                        | HostCall::ArrayPush
                        | HostCall::ArrayPushHole
                        | HostCall::ArrayUnshift,
                    ),
                ..
            } => Some(NUMBER),
            ExprKind::Call {
                target: CallTarget::Host(HostCall::ArrayPop | HostCall::ArrayShift),
                receiver: Some(receiver),
                ..
            } => self.element(receiver),
            ExprKind::Call {
                target: CallTarget::Host(host),
                receiver: Some(receiver),
                ..
            } if crate::host_effects::host_effect(host).same_array_kind_result => self
                .payload(receiver)
                .filter(|payload| matches!(payload, PayloadKind::Array(_))),
            ExprKind::Unary {
                operator:
                    UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot,
                argument,
            } if self.payload(argument) == Some(NUMBER) => Some(NUMBER),
            ExprKind::Binary {
                operator,
                left,
                right,
            } if self.payload(left) == Some(NUMBER)
                && self.payload(right) == Some(NUMBER)
                && matches!(
                    operator,
                    BinaryOperator::Addition
                        | BinaryOperator::Subtraction
                        | BinaryOperator::Multiplication
                        | BinaryOperator::Division
                        | BinaryOperator::Remainder
                        | BinaryOperator::Exponential
                        | BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOR
                        | BinaryOperator::BitwiseXor
                        | BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight
                        | BinaryOperator::ShiftRightZeroFill
                ) =>
            {
                Some(NUMBER)
            }
            ExprKind::Binary {
                operator: BinaryOperator::BitwiseAnd | BinaryOperator::BitwiseOR,
                left,
                right,
            } if self.payload(left) == Some(BIGINT) && self.payload(right) == Some(BIGINT) => {
                Some(BIGINT)
            }
            ExprKind::Logical { left, right, .. } if self.payload(left) == self.payload(right) => {
                self.payload(left)
            }
            ExprKind::Conditional { yes, no, .. } if self.payload(yes) == self.payload(no) => {
                self.payload(yes)
            }
            ExprKind::Assign { target, value, .. }
                if self.place_payload(target) == self.payload(value) =>
            {
                self.place_payload(target)
            }
            ExprKind::Update { target, .. } => self.place_payload(target),
            // A read of a union's Number arm is a Number whatever the union holds elsewhere.
            ExprKind::MixedNarrow { to, .. } if !to.null && !to.undefined => {
                to.payload.filter(|kind| *kind == NUMBER)
            }
            _ => None,
        };
        if let Some(payload) = payload {
            self.expressions.insert(expression.id, payload);
        }
    }
}
/// The expressions whose value is a Number, and the kind of those that are a typed array.
pub(in crate::integer_ranges) struct PayloadSets {
    pub numbers: HashSet<ExprId>,
    pub bigints: HashSet<ExprId>,
    pub typed: HashMap<ExprId, TypedArrayKind>,
    /// The operands that are an array of objects or of arrays: it holds no property.
    pub references: HashSet<ExprId>,
    /// The operands that are an array with a scalar backing: never the same object as one of
    /// `references`.
    pub scalars: HashSet<ExprId>,
    /// Operands with the ordinary array representation, including scalar arrays with properties.
    pub arrays: HashSet<ExprId>,
}
pub(in crate::integer_ranges) fn number_payloads(program: &Program) -> PayloadSets {
    let mut numbers = HashSet::default();
    let mut bigints = HashSet::default();
    let mut typed = HashMap::default();
    let mut references = HashSet::default();
    let mut scalars = HashSet::default();
    let mut arrays = HashSet::default();
    for (id, kind) in expression_payloads(program) {
        if kind == NUMBER {
            numbers.insert(id);
        }
        if kind == BIGINT {
            bigints.insert(id);
        }
        if let PayloadKind::TypedArray(array) = kind {
            typed.insert(id, array);
        }
        if let PayloadKind::Array(element) = kind {
            arrays.insert(id);
            if !element.is_reference() {
                scalars.insert(id);
            }
        }
        if matches!(
            kind,
            PayloadKind::Array(ArrayElementKind::Array(_) | ArrayElementKind::Object(_))
        ) {
            references.insert(id);
        }
    }
    PayloadSets {
        numbers,
        bigints,
        typed,
        references,
        scalars,
        arrays,
    }
}
/// The payload kind of every expression whose declared types determine it.
pub(crate) fn expression_payloads(program: &Program) -> HashMap<ExprId, PayloadKind> {
    let mut bindings = Bindings::default();
    bindings.0.extend(
        program
            .modules
            .iter()
            .map(|d| (d.binding.id, d.binding.declared)),
    );
    for function in program.functions.values() {
        bindings
            .0
            .extend(function.parameters.iter().map(|p| (p.binding, p.ty)));
        bindings.block(&function.body);
    }
    visit::program(&mut bindings, program);
    let fields = program
        .objects
        .shapes
        .iter()
        .flat_map(|(shape, fields)| {
            fields.iter().filter_map(|field| match field {
                ReadyField::Scalar(field) => field
                    .ty
                    .payload
                    .map(|kind| ((*shape, field.identity), kind)),
                ReadyField::ConstructedValue { identity, ty, .. } => {
                    ty.payload.map(|kind| ((*shape, *identity), kind))
                }
                ReadyField::Object(field) => {
                    Some(((*shape, field.identity), PayloadKind::Object(field.shape)))
                }
            })
        })
        .collect();
    let mut payloads = Payloads {
        program,
        bindings,
        expressions: HashMap::default(),
        fields,
        behavior_fields: program
            .fields
            .iter()
            .filter_map(|f| f.ty.payload.map(|kind| (f.identity, kind)))
            .collect(),
    };
    visit::program(&mut payloads, program);
    payloads.expressions
}
