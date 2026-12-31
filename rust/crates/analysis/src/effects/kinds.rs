//! The kinds of the value a write puts somewhere, which tells a narrowing the write keeps from
//! one it ends.
//!
//! Why not from the checker's type of the value: a narrowing is what may be out of date. A read
//! gives what its variable, field or result is declared to hold.
use crate::hir::*;
use typeudon_hir::HashMap;

pub(super) mod actual_locals;

/// A set of runtime values: whole kinds, and single literals of the string and number kinds.
///
/// Why a bit of its own for a literal, inside those of its kind: a set that holds the kind then
/// holds the literal, and `within` asks no table.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Kinds(u64);

/// The number of literals of one kind that have a bit each.
const LITERALS: usize = 28;
const STRING_LITERALS: u64 = ((1 << LITERALS) - 1) << 8;
const NUMBER_LITERALS: u64 = STRING_LITERALS << LITERALS;

impl Kinds {
    pub const NONE: Self = Self(0);
    const NULL: Self = Self(1);
    const UNDEFINED: Self = Self(1 << 1);
    const NUMBER: Self = Self((1 << 2) | NUMBER_LITERALS);
    const STRING: Self = Self((1 << 3) | STRING_LITERALS);
    const BOOLEAN: Self = Self(1 << 4);
    const BIGINT: Self = Self(1 << 5);
    /// An object, a function, or a number of a .NET kind.
    const OTHER: Self = Self(1 << 6);
    /// Nothing is known of the value.
    pub const ANY: Self = Self(0x7f | STRING_LITERALS | NUMBER_LITERALS);
    const NUMERIC: Self = Self(Self::NUMBER.0 | Self::BIGINT.0);

    #[must_use]
    pub fn or(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub fn add(&mut self, other: Self) {
        *self = self.or(other);
    }

    /// Whether it is one kind, neither an object nor a nullish value.
    pub fn is_single_primitive(self) -> bool {
        [Self::NUMBER, Self::STRING, Self::BOOLEAN, Self::BIGINT].contains(&self)
    }

    pub fn is_single_nullish(self) -> bool {
        [Self::NULL, Self::UNDEFINED].contains(&self)
    }

    pub fn within(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }

    /// The literal at `position` among those of its kind, if there is a bit for it.
    fn literal(position: usize, string: bool) -> Option<Self> {
        let shift = 8 + position + if string { 0 } else { LITERALS };
        (position < LITERALS).then(|| Self(1 << shift))
    }

    pub fn scalar(kind: ScalarKind) -> Self {
        match kind {
            ScalarKind::Number => Self::NUMBER,
            ScalarKind::String => Self::STRING,
            ScalarKind::Boolean => Self::BOOLEAN,
            ScalarKind::BigInt => Self::BIGINT,
            ScalarKind::Single
            | ScalarKind::UdonByte
            | ScalarKind::UdonInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonUInt
            | ScalarKind::UdonULong => Self::OTHER,
        }
    }

    /// The kinds a value of the type `ty` may be of.
    pub fn of_type(ty: ValueType) -> Self {
        let payload = match ty.payload {
            Some(PayloadKind::Scalar(kind)) => Self::scalar(kind),
            Some(PayloadKind::Mixed(mixed)) => [
                ScalarKind::Number,
                ScalarKind::String,
                ScalarKind::Boolean,
                ScalarKind::BigInt,
            ]
            .into_iter()
            .filter(|&kind| mixed.contains(kind))
            .fold(Self::NONE, |kinds, kind| kinds.or(Self::scalar(kind))),
            // A type of `null` or `undefined` alone.
            None if ty.null || ty.undefined => Self::NONE,
            None
            | Some(PayloadKind::Unknown | PayloadKind::OpaqueNonThenable | PayloadKind::View(_)) => {
                return Self::ANY;
            }
            Some(_) => Self::OTHER,
        };
        let mut kinds = payload;
        if ty.null {
            kinds.add(Self::NULL);
        }
        if ty.undefined {
            kinds.add(Self::UNDEFINED);
        }
        kinds
    }
}

/// A place that outlives the function that writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Slot {
    Field(FieldId),
    Module(BindingId),
}

/// What is declared of the places a value can be read from. Why no local: one declared narrower
/// than the union it is given is only declared as the union once the narrowings are judged
/// (`stale_narrowings`).
#[derive(Default, PartialEq, Eq)]
pub struct DeclaredKinds {
    parameters: HashMap<BindingId, Kinds>,
    /// Actual immutable initialization of a demanded local, not its declared type.
    locals: HashMap<ExprId, (Kinds, Kinds)>,
    fields: HashMap<FieldId, Kinds>,
    modules: HashMap<BindingId, Kinds>,
    results: HashMap<FunctionId, Kinds>,
    /// The literals that some read is narrowed to.
    literals: HashMap<Admitted, Kinds>,
}

impl DeclaredKinds {
    pub(super) fn of(program: &Program, index: Option<&crate::hir::flow::Index<'_>>) -> Self {
        let mut declared = Self::default();
        declared.number_literals(program);
        for field in &program.fields {
            declared.field(field.identity, field.ty);
        }
        for fields in program.objects.shapes.values() {
            for field in fields {
                match field {
                    ReadyField::Scalar(field) => declared.field(field.identity, field.ty),
                    ReadyField::ConstructedValue { identity, ty, .. } => {
                        declared.field(*identity, *ty);
                    }
                    ReadyField::Object(field) => {
                        declared.fields.insert(field.identity, Kinds::ANY);
                    }
                }
            }
        }
        for declaration in &program.modules {
            let kinds = Kinds::of_type(declaration.binding.declared);
            declared.modules.insert(declaration.binding.id, kinds);
        }
        for function in program.functions.values() {
            for field in function.object_fields.iter().flatten() {
                declared.field(field.identity, field.ty);
            }
            for parameter in &function.parameters {
                let kinds = Kinds::of_type(parameter.ty);
                declared
                    .parameters
                    .entry(parameter.binding)
                    .or_default()
                    .add(kinds);
            }
            if let ReturnKind::Value(ty) = function.return_kind {
                declared.results.insert(function.id, Kinds::of_type(ty));
            }
        }
        if let Some(index) = index {
            actual_locals::collect(&mut declared, program, index);
        }
        declared
    }

    /// Why only the literals of claimed types: no other set is compared with a stored literal.
    fn number_literals(&mut self, program: &Program) {
        let claimed = &program.literals.claimed;
        let mut literals: Vec<&Admitted> = claimed
            .values()
            .flat_map(|claimed| &claimed.admits)
            .collect();
        // Why sorted: which literals get a bit must not depend on the order of the reads.
        literals.sort_unstable();
        literals.dedup();
        let (mut strings, mut numbers) = (0, 0);
        for literal in literals {
            let bit = match literal {
                Admitted::String(_) => {
                    strings += 1;
                    Kinds::literal(strings - 1, true)
                }
                Admitted::Number(_) => {
                    numbers += 1;
                    Kinds::literal(numbers - 1, false)
                }
                Admitted::AnyString | Admitted::AnyNumber => continue,
            };
            // Why none past the last bit: a store of it counts as its whole kind, and a read
            // narrowed to it is kept by no store of a literal.
            if let Some(bit) = bit {
                self.literals.insert(literal.clone(), bit);
            }
        }
    }

    /// The values a read narrowed to `admits` may give, for a write to be within. Why without
    /// `null` and booleans: `null` there stands for `undefined` too, and a boolean literal is
    /// not told apart from the other one.
    pub fn claimed(&self, admits: &[Admitted]) -> Kinds {
        admits.iter().fold(Kinds::NONE, |kinds, item| {
            kinds.or(match item {
                Admitted::AnyString => Kinds::STRING,
                Admitted::AnyNumber => Kinds::NUMBER,
                Admitted::String(_) | Admitted::Number(_) => {
                    self.literals.get(item).copied().unwrap_or(Kinds::NONE)
                }
            })
        })
    }

    fn literal_of(&self, literal: Admitted, kind: Kinds) -> Kinds {
        self.literals.get(&literal).copied().unwrap_or(kind)
    }

    fn field(&mut self, field: FieldId, ty: ValueType) {
        self.fields
            .entry(field)
            .or_default()
            .add(Kinds::of_type(ty));
    }

    /// The kinds the value of `expr` may be of.
    pub fn value(&self, expr: &Expr) -> Kinds {
        self.kinds_of(expr, false)
    }

    /// `literals` tells a literal that the value is from the rest of its kind.
    pub(super) fn kinds_of(&self, expr: &Expr, literals: bool) -> Kinds {
        self.kinds_at(expr, literals, None)
    }

    // The semantic classifier is shared by declared/store kinds and actual
    // selected-source domains. Only the selected local read table differs.
    fn kinds_at(
        &self,
        expr: &Expr,
        literals: bool,
        locals: Option<&HashMap<ExprId, (Kinds, Kinds)>>,
    ) -> Kinds {
        let known = |kinds: Option<&Kinds>| kinds.copied().unwrap_or(Kinds::ANY);
        match &expr.kind {
            ExprKind::Literal(literal) => match literal {
                Literal::Number(number) if literals => {
                    self.literal_of(Admitted::Number(number.to_bits()), Kinds::NUMBER)
                }
                Literal::String(text) if literals => self.literal_of(
                    Admitted::String(text.encode_utf16().collect()),
                    Kinds::STRING,
                ),
                Literal::Number(_) | Literal::Int32(_) => Kinds::NUMBER,
                Literal::String(_) | Literal::LoneSurrogateString(_) => Kinds::STRING,
                Literal::Boolean(_) => Kinds::BOOLEAN,
                Literal::BigInt(_) => Kinds::BIGINT,
                Literal::Null => Kinds::NULL,
                Literal::Int64(_)
                | Literal::UInt32(_)
                | Literal::Byte(_)
                | Literal::UInt64(_)
                | Literal::Unset(_) => Kinds::ANY,
                Literal::Undefined => Kinds::UNDEFINED,
            },
            ExprKind::Unary { operator, argument } => match operator {
                UnaryOperator::LogicalNot => Kinds::BOOLEAN,
                UnaryOperator::Typeof => Kinds::STRING,
                UnaryOperator::UnaryPlus => Kinds::NUMBER,
                UnaryOperator::Void => Kinds::UNDEFINED,
                UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot => {
                    self.numeric_at(&[argument], locals)
                }
            },
            ExprKind::Binary {
                operator,
                left,
                right,
            } => match operator {
                // Why from what each operand may be: the text made of a number for a string
                // that is no longer one is taken off again, and is of no known kind here.
                BinaryOperator::Addition => {
                    let (left, right) = (
                        self.kinds_at(left, false, locals),
                        self.kinds_at(right, false, locals),
                    );
                    let both = left.or(right);
                    if left == Kinds::STRING || right == Kinds::STRING {
                        Kinds::STRING
                    } else if both == Kinds::NUMBER || both == Kinds::BIGINT {
                        both
                    } else {
                        Kinds::ANY
                    }
                }
                BinaryOperator::Subtraction
                | BinaryOperator::Multiplication
                | BinaryOperator::Division
                | BinaryOperator::Remainder
                | BinaryOperator::Exponential
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOR
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => self.numeric_at(&[left, right], locals),
                BinaryOperator::ShiftRightZeroFill => Kinds::NUMBER,
                BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::Equality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictEquality
                | BinaryOperator::StrictInequality => Kinds::BOOLEAN,
            },
            ExprKind::Logical { left, right, .. } => self
                .kinds_at(left, literals, locals)
                .or(self.kinds_at(right, literals, locals)),
            ExprKind::Conditional { yes, no, .. } => self
                .kinds_at(yes, literals, locals)
                .or(self.kinds_at(no, literals, locals)),
            ExprKind::Template { .. } => Kinds::STRING,
            ExprKind::Assign {
                operator: AssignmentOperator::Assign,
                value,
                ..
            } => self.kinds_at(value, literals, locals),
            ExprKind::MixedNarrow { value, .. } => self.kinds_at(value, false, locals),
            ExprKind::Local(binding) => locals
                .and_then(|locals| locals.get(&expr.id))
                .or_else(|| self.locals.get(&expr.id))
                .map_or_else(
                    || known(self.parameters.get(binding)),
                    |&(plain, literal)| if literals { literal } else { plain },
                ),
            ExprKind::Module(binding) => known(self.modules.get(binding)),
            ExprKind::Get {
                target: FieldTarget::Object { field, .. } | FieldTarget::Behavior(field),
                ..
            } => known(self.fields.get(field)),
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => known(self.results.get(function)),
            ExprKind::Assign { .. }
            | ExprKind::Get { .. }
            | ExprKind::Call { .. }
            | ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewUpcast { .. }
            | ExprKind::ViewDowncast { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::NumberText { .. }
            | ExprKind::This
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. } => Kinds::ANY,
        }
    }

    /// What arithmetic on `operands` gives: a bigint only of bigints.
    fn numeric(&self, operands: &[&Expr]) -> Kinds {
        self.numeric_at(operands, None)
    }

    fn numeric_at(
        &self,
        operands: &[&Expr],
        locals: Option<&HashMap<ExprId, (Kinds, Kinds)>>,
    ) -> Kinds {
        let is = |kind| {
            operands
                .iter()
                .any(|operand| self.kinds_at(operand, false, locals) == kind)
        };
        if is(Kinds::NUMBER) {
            Kinds::NUMBER
        } else if is(Kinds::BIGINT) {
            Kinds::BIGINT
        } else {
            Kinds::NUMERIC
        }
    }

    /// The kinds the assignment or update `expr` puts in the place it writes, apart from what
    /// the place held before.
    pub fn stored(&self, expr: &Expr) -> Kinds {
        match &expr.kind {
            ExprKind::Assign {
                operator, value, ..
            } => match operator {
                AssignmentOperator::Assign
                | AssignmentOperator::LogicalAnd
                | AssignmentOperator::LogicalOr
                | AssignmentOperator::LogicalNullish => self.kinds_of(value, true),
                // Why a number for `+= 1`: what held a string keeps one.
                AssignmentOperator::Addition => {
                    let added = self.value(value);
                    if added == Kinds::STRING || added == Kinds::NUMBER {
                        added
                    } else {
                        Kinds::ANY
                    }
                }
                AssignmentOperator::Subtraction
                | AssignmentOperator::Multiplication
                | AssignmentOperator::Division
                | AssignmentOperator::Remainder
                | AssignmentOperator::Exponential
                | AssignmentOperator::BitwiseAnd
                | AssignmentOperator::BitwiseOR
                | AssignmentOperator::BitwiseXor
                | AssignmentOperator::ShiftLeft
                | AssignmentOperator::ShiftRight => self.numeric(&[value]),
                AssignmentOperator::ShiftRightZeroFill => Kinds::NUMBER,
            },
            ExprKind::Update { .. } => Kinds::NUMERIC,
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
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
            | ExprKind::Call { .. }
            | ExprKind::New { .. }
            | ExprKind::Get { .. }
            | ExprKind::Index(_)
            | ExprKind::Record { .. }
            | ExprKind::Array { .. }
            | ExprKind::Template { .. } => Kinds::ANY,
        }
    }
}
