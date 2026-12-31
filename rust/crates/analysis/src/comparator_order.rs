//! Whether a `sort` comparison is a consistent order, asked of what it computes and not of how it
//! is written.
//!
//! The comparison is evaluated abstractly. A *key* is any value computed from one element only,
//! and the two elements have the same keys. The sign of what the comparison returns may then
//! depend on the elements only through how each key of the first compares with the same key of
//! the second (-1, 0 or 1). The order is consistent when, for every outcome of the conditions
//! that read no element, that sign is the first of those comparisons that is not zero, in one
//! fixed sequence of keys, each ascending or descending. For any other comparison the
//! specification leaves the order to the implementation, and the sort loops and V8's TimSort
//! disagree; for a consistent one every stable sort returns the same array.
//!
//! What a key computes is not looked into, and two keys may be related: `order_only` proves that
//! the calls only compute. A key that is `NaN` makes any comparison inconsistent, which no proof
//! here shows; the specification then allows any permutation, which the loops yield.

use crate::hir::*;
use std::cell::Cell;
use typeudon_hir::constant::{OrdinaryReadValues, TruthValue};
use typeudon_hir::{HashMap, Unsupported};

// The old full table of eight three-way atoms had 3^8 rows; its repeated
// discovery could evaluate the body once per node of that complete tree.
// Bound actual attempts by that same maximum, not by the number of atoms.
const LEGACY_ROWS: usize = 3usize.pow(8);
const MAX_EVALUATIONS: usize = (3 * LEGACY_ROWS - 1) / 2;
// The previous table also scanned up to 2^8 condition groups per row and
// both directions of up to eight leading keys at each of eight eliminations.
// Charge evaluator steps, atom comparisons, path cells and sparse proof
// comparisons against one deterministic work envelope instead.
const MAX_WORK: usize = MAX_EVALUATIONS * (1 << 8) + LEGACY_ROWS * 2 * 8 * 8;

#[derive(Clone, Copy, Debug, Default)]
struct Costs {
    evaluate: usize,
    cells: usize,
    atoms: usize,
    verify: usize,
}
impl Costs {
    fn total(self) -> usize {
        self.evaluate + self.cells + self.atoms + self.verify
    }
}
#[derive(Clone, Copy)]
enum Cost {
    Evaluate,
    Cells,
    Atoms,
    Verify,
}
#[derive(Default)]
struct Work {
    evaluations: Cell<usize>,
    costs: Cell<Costs>,
}
impl Work {
    fn spend(&self, kind: Cost, amount: usize) -> Option<()> {
        let mut costs = self.costs.get();
        if amount > MAX_WORK.saturating_sub(costs.total()) {
            return None;
        }
        *match kind {
            Cost::Evaluate => &mut costs.evaluate,
            Cost::Cells => &mut costs.cells,
            Cost::Atoms => &mut costs.atoms,
            Cost::Verify => &mut costs.verify,
        } += amount;
        self.costs.set(costs);
        Some(())
    }

    fn attempt(&self, depth: usize) -> Option<()> {
        if self.evaluations.get() == MAX_EVALUATIONS {
            return None;
        }
        self.spend(Cost::Cells, depth.saturating_add(1))?;
        self.evaluations.set(self.evaluations.get() + 1);
        Some(())
    }
}
/// How many calls deep a comparison is followed into the functions it gives both elements.
const MAX_DEPTH: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Neither,
    First,
    Second,
}

impl Side {
    fn join(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Neither, side) | (side, Self::Neither) => Some(side),
            (a, b) => (a == b).then_some(a),
        }
    }
}

/// What a value is computed from, with the element it reads left unnamed.
#[derive(Clone, Debug, PartialEq)]
enum Term {
    Element,
    Literal(String),
    TemplateSegment(typeudon_hir::literals::StringLiteral),
    Local(BindingId),
    Module(BindingId),
    This,
    Node(Operation, Vec<Term>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Operation {
    Unary(UnaryOperator),
    Binary(BinaryOperator),
    Logical(LogicalOperator),
    Conditional,
    Get(FieldTarget),
    Index,
    Call(CallTarget),
    ViewUpcast(ViewId),
    ViewDowncast(ShapeId),
    MixedNarrow(ValueType),
    NumberText,
    Template,
}

#[derive(Clone, Debug)]
enum Value {
    Number(f64),
    Boolean(bool),
    Term(Term, Side),
    /// `direction` times the comparison of the key, of unknown magnitude.
    Difference {
        key: Term,
        direction: i8,
    },
    /// A number of known sign and unknown magnitude.
    Sign(i8),
}

/// A question the evaluation has no answer to yet.
#[derive(Clone, Debug, PartialEq)]
enum Atom {
    /// How the key of the first element compares with that of the second.
    Key(Term),
    /// A condition that reads no element.
    Condition(Term),
}

enum Stop {
    Ask(Atom),
    Refuse,
}

type Evaluated<T> = Result<T, Stop>;

enum Flow {
    Next,
    Break,
    Return(Value),
}

struct Evaluation<'p, 'a> {
    program: &'p Program,
    ordinary: &'a OrdinaryReadValues<'p>,
    atoms: &'a [(&'a Atom, i8)],
    work: &'a Work,
    /// The locals that the evaluated code declared, which alone it may assign.
    locals: HashMap<BindingId, Value>,
    depth: usize,
}

fn signum(number: f64) -> i8 {
    if number > 0.0 {
        1
    } else if number < 0.0 {
        -1
    } else {
        0
    }
}

fn literal(literal: &Literal) -> Value {
    match literal {
        Literal::Number(number) => Value::Number(*number),
        Literal::Boolean(boolean) => Value::Boolean(*boolean),
        Literal::String(_)
        | Literal::LoneSurrogateString(_)
        | Literal::Int32(_)
        | Literal::Int64(_)
        | Literal::UInt32(_)
        | Literal::Byte(_)
        | Literal::UInt64(_)
        | Literal::BigInt(_)
        | Literal::Null
        | Literal::Unset(_)
        | Literal::Undefined => Value::Term(Term::Literal(format!("{literal:?}")), Side::Neither),
    }
}

/// The value as a term, when it is one.
fn term(value: Value) -> Option<(Term, Side)> {
    match value {
        Value::Number(number) => Some((
            Term::Literal(format!("{:?}", Literal::Number(number))),
            Side::Neither,
        )),
        Value::Boolean(boolean) => Some((
            Term::Literal(format!("{:?}", Literal::Boolean(boolean))),
            Side::Neither,
        )),
        Value::Term(term, side) => Some((term, side)),
        Value::Difference { .. } | Value::Sign(_) => None,
    }
}

/// `operation` over `values`, computed from at most one element.
fn node(operation: Operation, values: Vec<Value>) -> Evaluated<Value> {
    let mut side = Side::Neither;
    let mut terms = Vec::with_capacity(values.len());
    for value in values {
        let (term, of) = term(value).ok_or(Stop::Refuse)?;
        side = side.join(of).ok_or(Stop::Refuse)?;
        terms.push(term);
    }
    Ok(Value::Term(Term::Node(operation, terms), side))
}

/// The written operation on a comparison's result. Division is not multiplication by a
/// rounded reciprocal.
#[derive(Clone, Copy)]
enum Scale {
    Multiply(f64),
    Divide(f64),
}

impl Scale {
    fn apply(self, number: f64) -> f64 {
        match self {
            Self::Multiply(factor) => number * factor,
            Self::Divide(divisor) => number / divisor,
        }
    }

    /// The sign multiplier when this operation preserves every nonzero binary64 magnitude.
    /// The smallest one is 2^-1074: half of it rounds to zero (ties to even), and anything
    /// strictly greater than half still rounds to a nonzero magnitude. Division has this
    /// same boundary at an absolute divisor of two. Overflow keeps the sign; a zero
    /// multiplier can turn an infinite difference into NaN, not a known zero.
    fn direction(self) -> Option<i8> {
        let factor = match self {
            Self::Multiply(factor) if factor.is_finite() => {
                // Keep the existing conservative upper limit on amplification.
                let magnitude = factor.abs();
                (magnitude > 0.5 && magnitude <= 1e6).then_some(factor)?
            }
            Self::Divide(divisor) if divisor.is_finite() => {
                let magnitude = divisor.abs();
                (1e-6..2.0).contains(&magnitude).then_some(divisor)?
            }
            Self::Multiply(_) | Self::Divide(_) => return None,
        };
        Some(signum(factor))
    }
}

fn scaled(value: &Value, scale: Scale) -> Option<Value> {
    match value {
        Value::Difference { key, direction } => Some(Value::Difference {
            key: key.clone(),
            direction: direction * scale.direction()?,
        }),
        Value::Sign(sign) => Some(Value::Sign(sign * scale.direction()?)),
        Value::Number(number) => Some(Value::Number(scale.apply(*number))),
        Value::Boolean(_) | Value::Term(..) => None,
    }
}

impl Evaluation<'_, '_> {
    fn answer(&self, atom: Atom) -> Evaluated<i8> {
        for (known, answer) in self.atoms {
            self.work.spend(Cost::Atoms, 1).ok_or(Stop::Refuse)?;
            if **known == atom {
                return Ok(*answer);
            }
        }
        Err(Stop::Ask(atom))
    }

    /// The sign of a number the comparison produced. `NaN` counts as zero, as `sort` reads it.
    fn sign(&self, value: &Value) -> Evaluated<i8> {
        match value {
            Value::Number(number) => Ok(signum(*number)),
            Value::Difference { key, direction } => {
                Ok(direction * self.answer(Atom::Key(key.clone()))?)
            }
            Value::Sign(sign) => Ok(*sign),
            Value::Boolean(_) | Value::Term(..) => Err(Stop::Refuse),
        }
    }

    fn truth(&self, value: &Value) -> Evaluated<bool> {
        match value {
            Value::Boolean(boolean) => Ok(*boolean),
            Value::Number(number) => Ok(TruthValue::Number(*number).truthy()),
            Value::Difference { .. } | Value::Sign(_) => Ok(self.sign(value)? != 0),
            Value::Term(term, Side::Neither) => {
                Ok(self.answer(Atom::Condition(term.clone()))? != 0)
            }
            Value::Term(_, Side::First | Side::Second) => Err(Stop::Refuse),
        }
    }

    fn unary(&mut self, operator: UnaryOperator, argument: Value) -> Evaluated<Value> {
        match (operator, argument) {
            (
                UnaryOperator::UnaryNegation,
                value @ (Value::Number(_) | Value::Difference { .. } | Value::Sign(_)),
            ) => scaled(&value, Scale::Multiply(-1.0)).ok_or(Stop::Refuse),
            (
                UnaryOperator::UnaryPlus,
                value @ (Value::Number(_) | Value::Difference { .. } | Value::Sign(_)),
            ) => Ok(value),
            (UnaryOperator::LogicalNot, value @ (Value::Boolean(_) | Value::Number(_))) => {
                Ok(Value::Boolean(!self.truth(&value)?))
            }
            (UnaryOperator::LogicalNot, value @ (Value::Difference { .. } | Value::Sign(_))) => {
                Ok(Value::Boolean(!self.truth(&value)?))
            }
            (operator, value) => node(Operation::Unary(operator), vec![value]),
        }
    }

    fn binary(&mut self, operator: BinaryOperator, left: Value, right: Value) -> Evaluated<Value> {
        let relation: Option<fn(i8) -> bool> = match operator {
            BinaryOperator::LessThan => Some(|sign| sign < 0),
            BinaryOperator::LessEqualThan => Some(|sign| sign <= 0),
            BinaryOperator::GreaterThan => Some(|sign| sign > 0),
            BinaryOperator::GreaterEqualThan => Some(|sign| sign >= 0),
            BinaryOperator::Equality | BinaryOperator::StrictEquality => Some(|sign| sign == 0),
            BinaryOperator::Inequality | BinaryOperator::StrictInequality => Some(|sign| sign != 0),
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
            | BinaryOperator::ShiftRightZeroFill => None,
        };
        // `undefined` elements are ordered apart and never reach the comparison.
        if let (Value::Term(Term::Element, _), Value::Term(Term::Literal(other), _)) =
            (&left, &right)
            && *other == format!("{:?}", Literal::Undefined)
        {
            match operator {
                BinaryOperator::StrictEquality => return Ok(Value::Boolean(false)),
                BinaryOperator::StrictInequality => return Ok(Value::Boolean(true)),
                _ => return Err(Stop::Refuse),
            }
        }
        // The same key of the two elements: a difference or a relation of them is the
        // comparison of that key.
        if let (Value::Term(a, x), Value::Term(b, y)) = (&left, &right)
            && x.join(*y).is_none()
        {
            if a != b {
                return Err(Stop::Refuse);
            }
            let direction = if *x == Side::First { 1 } else { -1 };
            if operator == BinaryOperator::Subtraction {
                return Ok(Value::Difference {
                    key: a.clone(),
                    direction,
                });
            }
            let relation = relation.ok_or(Stop::Refuse)?;
            let sign = direction * self.answer(Atom::Key(a.clone()))?;
            return Ok(Value::Boolean(relation(sign)));
        }
        let by_sign = |value: &Value| matches_sign(value);
        match (operator, &left, &right) {
            (BinaryOperator::Multiplication, value, Value::Number(factor))
            | (BinaryOperator::Multiplication, Value::Number(factor), value)
                if by_sign(value) =>
            {
                scaled(value, Scale::Multiply(*factor)).ok_or(Stop::Refuse)
            }
            (BinaryOperator::Division, value, Value::Number(factor))
                if by_sign(value) && *factor != 0.0 =>
            {
                scaled(value, Scale::Divide(*factor)).ok_or(Stop::Refuse)
            }
            (_, value, Value::Number(zero)) if by_sign(value) && *zero == 0.0 => {
                let relation = relation.ok_or(Stop::Refuse)?;
                Ok(Value::Boolean(relation(self.sign(value)?)))
            }
            (_, Value::Number(zero), value) if by_sign(value) && *zero == 0.0 => {
                let relation = relation.ok_or(Stop::Refuse)?;
                Ok(Value::Boolean(relation(-self.sign(value)?)))
            }
            _ => node(Operation::Binary(operator), vec![left, right]),
        }
    }

    fn expression(&mut self, expression: &Expr) -> Evaluated<Value> {
        self.work.spend(Cost::Evaluate, 1).ok_or(Stop::Refuse)?;
        match &expression.kind {
            ExprKind::Literal(value) => Ok(literal(value)),
            ExprKind::Local(id) => Ok(match self.locals.get(id) {
                Some(value) => value.clone(),
                None => self
                    .ordinary
                    .read(expression)
                    .map(|constant| literal(&constant.into_literal()))
                    .unwrap_or(Value::Term(Term::Local(*id), Side::Neither)),
            }),
            ExprKind::Module(id) => Ok(self
                .ordinary
                .read(expression)
                .map(|constant| literal(&constant.into_literal()))
                .unwrap_or(Value::Term(Term::Module(*id), Side::Neither))),
            ExprKind::This => Ok(Value::Term(Term::This, Side::Neither)),
            ExprKind::Unary { operator, argument } => {
                let argument = self.expression(argument)?;
                self.unary(*operator, argument)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let left = self.expression(left)?;
                let right = self.expression(right)?;
                self.binary(*operator, left, right)
            }
            ExprKind::Logical {
                operator,
                left,
                right,
            } => {
                let left = self.expression(left)?;
                // `a.k ?? 0` is a key.
                if matches_one_element(&left) || *operator == LogicalOperator::Coalesce {
                    let right = self.expression(right)?;
                    return node(Operation::Logical(*operator), vec![left, right]);
                }
                let truth = self.truth(&left)?;
                if truth == (*operator == LogicalOperator::Or) {
                    Ok(left)
                } else {
                    self.expression(right)
                }
            }
            ExprKind::Conditional { test, yes, no } => {
                let test = self.expression(test)?;
                if matches_one_element(&test) {
                    let yes = self.expression(yes)?;
                    let no = self.expression(no)?;
                    return node(Operation::Conditional, vec![test, yes, no]);
                }
                if self.truth(&test)? {
                    self.expression(yes)
                } else {
                    self.expression(no)
                }
            }
            ExprKind::Get { target, receiver } => {
                let receiver = match receiver {
                    Some(receiver) => vec![self.expression(receiver)?],
                    None => Vec::new(),
                };
                node(Operation::Get(*target), receiver)
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. }) => {
                let array = self.expression(array)?;
                let index = self.expression(index)?;
                node(Operation::Index, vec![array, index])
            }
            ExprKind::Call {
                target,
                receiver,
                arguments,
            } => self.call(*target, receiver.as_deref(), arguments),
            ExprKind::ViewUpcast {
                value,
                view,
                narrowing: _,
            } => {
                let value = self.expression(value)?;
                node(Operation::ViewUpcast(*view), vec![value])
            }
            ExprKind::ViewDowncast { value, shape } => {
                let value = self.expression(value)?;
                node(Operation::ViewDowncast(*shape), vec![value])
            }
            ExprKind::MixedNarrow { value, to } => {
                let value = self.expression(value)?;
                node(Operation::MixedNarrow(*to), vec![value])
            }
            ExprKind::NumberText {
                value,
                present: _,
                usage: _,
            } => {
                let value = self.expression(value)?;
                node(Operation::NumberText, vec![value])
            }
            ExprKind::Template {
                quasis,
                expressions,
            } => {
                let mut values: Vec<Value> = quasis
                    .iter()
                    .map(|quasi| Value::Term(Term::TemplateSegment(quasi.clone()), Side::Neither))
                    .collect();
                for expression in expressions {
                    values.push(self.expression(expression)?);
                }
                node(Operation::Template, values)
            }
            ExprKind::Await(_)
            | ExprKind::PromiseThen { .. }
            | ExprKind::Caught(_)
            | ExprKind::CaughtIsError(_)
            | ExprKind::SetCaughtScalar { .. }
            | ExprKind::ViewIs { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Update { .. }
            | ExprKind::New { .. }
            | ExprKind::Record { .. }
            | ExprKind::Array { .. } => Err(Stop::Refuse),
        }
    }

    fn call(
        &mut self,
        target: CallTarget,
        receiver: Option<&Expr>,
        arguments: &[Expr],
    ) -> Evaluated<Value> {
        let mut values = Vec::with_capacity(arguments.len() + 1);
        if let Some(receiver) = receiver {
            values.push(self.expression(receiver)?);
        }
        for argument in arguments {
            values.push(self.expression(argument)?);
        }
        if target == CallTarget::Host(HostCall::Math(MathIntrinsic::Sign))
            && let [value] = values.as_slice()
            && matches_sign(value)
        {
            return Ok(Value::Sign(self.sign(value)?));
        }
        let mut side = Side::Neither;
        let one_element = values.iter().all(|value| match value {
            Value::Number(_) | Value::Boolean(_) => true,
            Value::Term(_, of) => side.join(*of).map(|joined| side = joined).is_some(),
            Value::Difference { .. } | Value::Sign(_) => false,
        });
        if one_element {
            return node(Operation::Call(target), values);
        }
        // Both elements: what the function does with them is the comparison.
        let CallTarget::Project { function, .. } = target else {
            return Err(Stop::Refuse);
        };
        let function = self.program.functions.get(&function).ok_or(Stop::Refuse)?;
        // A default replaces an `undefined` argument, which the evaluation does not follow.
        let defaulted =
            function
                .parameters
                .iter()
                .any(|parameter| match parameter.initialization {
                    ParameterInit::Required => false,
                    ParameterInit::Optional | ParameterInit::Default(_) => true,
                });
        if receiver.is_some()
            || defaulted
            || self.depth == MAX_DEPTH
            || function.parameters.len() != values.len()
        {
            return Err(Stop::Refuse);
        }
        let mut inner = Evaluation {
            program: self.program,
            ordinary: self.ordinary,
            atoms: self.atoms,
            work: self.work,
            locals: function
                .parameters
                .iter()
                .map(|parameter| parameter.binding)
                .zip(values)
                .collect(),
            depth: self.depth + 1,
        };
        match inner.block(&function.body)? {
            Flow::Return(value) => Ok(value),
            Flow::Next | Flow::Break => Err(Stop::Refuse),
        }
    }

    fn block(&mut self, block: &Block) -> Evaluated<Flow> {
        for statement in &block.statements {
            match self.statement(statement)? {
                Flow::Next => {}
                left => return Ok(left),
            }
        }
        Ok(Flow::Next)
    }

    fn statement(&mut self, statement: &Stmt) -> Evaluated<Flow> {
        self.work.spend(Cost::Evaluate, 1).ok_or(Stop::Refuse)?;
        match &statement.kind {
            StmtKind::Block(block) => self.block(block),
            StmtKind::Declare(declarations) => {
                for declaration in declarations {
                    let value = self.expression(&declaration.initializer)?;
                    self.locals.insert(declaration.binding.id, value);
                }
                Ok(Flow::Next)
            }
            // Only an assignment to a local of the comparison: anything else would be seen
            // after it.
            StmtKind::Eval(expression) => match &expression.kind {
                ExprKind::Assign {
                    operator: AssignmentOperator::Assign,
                    target: Place::Local(id),
                    value,
                } if self.locals.contains_key(id) => {
                    let value = self.expression(value)?;
                    self.locals.insert(*id, value);
                    Ok(Flow::Next)
                }
                _ => Err(Stop::Refuse),
            },
            StmtKind::Empty => Ok(Flow::Next),
            StmtKind::If { test, yes, no } => {
                let test = self.expression(test)?;
                if self.truth(&test)? {
                    self.statement(yes)
                } else if let Some(no) = no {
                    self.statement(no)
                } else {
                    Ok(Flow::Next)
                }
            }
            // The loop that runs once, which a `return` leaves.
            StmtKind::DoWhile { body, test } if matches_false(test) => {
                match self.statement(body)? {
                    Flow::Next | Flow::Break => Ok(Flow::Next),
                    left @ Flow::Return(_) => Ok(left),
                }
            }
            StmtKind::Break => Ok(Flow::Break),
            StmtKind::Return(Some(value)) => Ok(Flow::Return(self.expression(value)?)),
            StmtKind::Return(None)
            | StmtKind::DoWhile { .. }
            | StmtKind::While { .. }
            | StmtKind::For { .. }
            | StmtKind::ForOf { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Continue
            | StmtKind::Try { .. }
            | StmtKind::Throw(_) => Err(Stop::Refuse),
        }
    }
}

fn matches_sign(value: &Value) -> bool {
    match value {
        Value::Difference { .. } | Value::Sign(_) => true,
        Value::Number(_) | Value::Boolean(_) | Value::Term(..) => false,
    }
}

fn matches_one_element(value: &Value) -> bool {
    match value {
        Value::Term(_, Side::First | Side::Second) => true,
        Value::Term(_, Side::Neither)
        | Value::Number(_)
        | Value::Boolean(_)
        | Value::Difference { .. }
        | Value::Sign(_) => false,
    }
}

fn matches_false(test: &Expr) -> bool {
    match &test.kind {
        ExprKind::Literal(Literal::Boolean(value)) => !value,
        _ => false,
    }
}

/// A leaf represents every assignment extending these actually demanded
/// answers. In particular, an absent key has all three possible signs.
#[derive(Clone, Debug)]
struct Row {
    answers: Vec<(usize, i8)>,
    sign: i8,
}
impl Row {
    fn answer(&self, atom: usize, work: &Work) -> Option<Option<i8>> {
        let (mut lo, mut hi) = (0, self.answers.len());
        while lo < hi {
            work.spend(Cost::Verify, 1)?;
            let middle = lo + (hi - lo) / 2;
            let (known, answer) = self.answers[middle];
            match known.cmp(&atom) {
                std::cmp::Ordering::Less => lo = middle + 1,
                std::cmp::Ordering::Greater => hi = middle,
                std::cmp::Ordering::Equal => return Some(Some(answer)),
            }
        }
        Some(None)
    }
}

/// The same atom has one index even when discovered on another branch.
/// Keeping the actual terms in one table avoids copying them in every row.
fn intern(atoms: &mut Vec<Atom>, atom: Atom, work: &Work) -> Option<usize> {
    for (index, known) in atoms.iter().enumerate() {
        work.spend(Cost::Atoms, 1)?;
        if *known == atom {
            return Some(index);
        }
    }
    work.spend(Cost::Cells, 1)?;
    let index = atoms.len();
    atoms.push(atom);
    Some(index)
}

/// Explore only the answers a run actually asks for. An iterative stack
/// bounds memory and does not recurse once per atom. A terminal sign covers
/// all unasked choices, rather than materializing their Cartesian product.
fn discover(
    work: &Work,
    mut evaluate: impl FnMut(&[(&Atom, i8)]) -> Evaluated<i8>,
) -> Option<(Vec<Atom>, Vec<Row>)> {
    let mut atoms = Vec::new();
    let mut path = Vec::<(usize, i8)>::new();
    let mut rows = Vec::new();
    loop {
        work.attempt(path.len())?;
        let sign = {
            let known: Vec<_> = path
                .iter()
                .map(|&(id, answer)| (&atoms[id], answer))
                .collect();
            evaluate(&known)
        };
        match sign {
            Ok(sign) => {
                work.spend(Cost::Cells, path.len().saturating_add(1))?;
                let mut answers = path.clone();
                // Only the indices are copied/sorted. Each atom's term is
                // owned once by the shared table.
                let mut within_budget = true;
                answers.sort_unstable_by(|(a, _), (b, _)| {
                    within_budget &= work.spend(Cost::Verify, 1).is_some();
                    a.cmp(b)
                });
                if !within_budget {
                    return None;
                }
                rows.push(Row { answers, sign });
            }
            Err(Stop::Ask(atom)) => {
                let first = match atom {
                    Atom::Key(_) => -1,
                    Atom::Condition(_) => 0,
                };
                let id = intern(&mut atoms, atom, work)?;
                // A run with this atom already known must not ask for it.
                // Keep that invariant fail-closed rather than growing a path.
                for &(known, _) in &path {
                    work.spend(Cost::Atoms, 1)?;
                    if known == id {
                        return None;
                    }
                }
                work.spend(Cost::Cells, 1)?;
                path.push((id, first));
                continue;
            }
            Err(Stop::Refuse) => return None,
        }
        loop {
            let Some((_, answer)) = path.last_mut() else {
                return Some((atoms, rows));
            };
            work.spend(Cost::Cells, 1)?;
            if *answer < 1 {
                *answer += 1;
                break;
            }
            path.pop();
        }
    }
}

/// On one condition outcome, a leading key must give the correct sign for
/// *every* nonzero choice. An unasked key cannot lead a fixed-sign leaf:
/// its two possible nonzero signs disagree. Zero leaves survive to the
/// next key, exactly as in the expanded table.
fn lexicographic(mut rows: Vec<&Row>, keys: &[usize], work: &Work) -> Option<bool> {
    work.spend(Cost::Cells, keys.len())?;
    let mut remaining = keys.to_vec();
    loop {
        work.spend(Cost::Verify, rows.len())?;
        if rows.iter().all(|row| row.sign == 0) {
            return Some(true);
        }
        let mut leading = None;
        for (at, &key) in remaining.iter().enumerate() {
            let (mut ascending, mut descending) = (true, true);
            for row in &rows {
                work.spend(Cost::Verify, 1)?;
                match row.answer(key, work)? {
                    Some(0) => {}
                    Some(sign) => {
                        ascending &= row.sign == sign;
                        descending &= row.sign == -sign;
                    }
                    None => {
                        ascending = false;
                        descending = false;
                    }
                }
                if !ascending && !descending {
                    break;
                }
            }
            if ascending || descending {
                leading = Some((at, key));
                break;
            }
        }
        let Some((at, key)) = leading else {
            return Some(false);
        };
        work.spend(Cost::Cells, remaining.len() - at)?;
        remaining.remove(at);
        // The leading-key check proves that no surviving leaf leaves this
        // key unasked. Restrict to its zero choices without expanding rows.
        let mut next = Vec::new();
        for row in rows {
            if row.answer(key, work)? == Some(0) {
                work.spend(Cost::Cells, 1)?;
                next.push(row);
            }
        }
        rows = next;
    }
}

/// Split only condition choices reached by the current leaves. A leaf
/// that did not ask a condition belongs to both choices. Once no reached
/// condition remains, all these rows describe one fixed comparison order.
fn orders(atoms: &[Atom], rows: &[Row], work: &Work) -> Option<bool> {
    work.spend(Cost::Cells, atoms.len().saturating_add(rows.len()))?;
    let (keys, conditions): (Vec<_>, Vec<_>) =
        (0..atoms.len()).partition(|&id| matches!(atoms[id], Atom::Key(_)));
    let mut pending = vec![(0, rows.iter().collect::<Vec<_>>())];
    while let Some((start, rows)) = pending.pop() {
        let mut split = false;
        for (at, &condition) in conditions.iter().enumerate().skip(start) {
            let (mut no, mut yes) = (Vec::new(), Vec::new());
            let mut asked = false;
            for &row in &rows {
                match row.answer(condition, work)? {
                    Some(0) => {
                        asked = true;
                        work.spend(Cost::Cells, 1)?;
                        no.push(row);
                    }
                    Some(1) => {
                        asked = true;
                        work.spend(Cost::Cells, 1)?;
                        yes.push(row);
                    }
                    None => {
                        work.spend(Cost::Cells, 2)?;
                        no.push(row);
                        yes.push(row);
                    }
                    Some(_) => return None,
                }
            }
            if asked {
                if !no.is_empty() {
                    pending.push((at + 1, no));
                }
                if !yes.is_empty() {
                    pending.push((at + 1, yes));
                }
                split = true;
                break;
            }
        }
        if !split && !lexicographic(rows, &keys, work)? {
            return Some(false);
        }
    }
    Some(true)
}

fn consistent<'p>(
    program: &'p Program,
    ordinary: &OrdinaryReadValues<'p>,
    block: &Block,
    order: BindingId,
) -> bool {
    let [first, second, comparison @ ..] = block.statements.as_slice() else {
        return false;
    };
    let declared = |statement: &Stmt| match &statement.kind {
        StmtKind::Declare(declarations) => declarations.first().map(|d| d.binding.id),
        _ => None,
    };
    let (Some(first), Some(second)) = (declared(first), declared(second)) else {
        return false;
    };
    let work = Work::default();
    let Some((atoms, rows)) = discover(&work, |known| {
        let mut evaluation = Evaluation {
            program,
            ordinary,
            atoms: known,
            work: &work,
            locals: [(first, Side::First), (second, Side::Second)]
                .into_iter()
                .map(|(id, side)| (id, Value::Term(Term::Element, side)))
                .chain([(order, Value::Number(0.0))])
                .collect(),
            depth: 0,
        };
        comparison
            .iter()
            .try_for_each(|statement| match evaluation.statement(statement)? {
                Flow::Next => Ok(()),
                Flow::Break | Flow::Return(_) => Err(Stop::Refuse),
            })
            .and_then(|()| {
                let value = evaluation.locals.get(&order).ok_or(Stop::Refuse)?;
                evaluation.sign(value)
            })
    }) else {
        return false;
    };
    orders(&atoms, &rows, &work) == Some(true)
}

/// The blocks of `program` that inline a comparison, each with the local its value is stored in.
fn comparisons<'p>(
    program: &'p Program,
    recorded: &[(StmtId, BindingId)],
) -> Vec<(&'p Block, BindingId)> {
    use crate::hir::visit;
    struct Find<'r, 'p> {
        recorded: &'r [(StmtId, BindingId)],
        found: Vec<(&'p Block, BindingId)>,
    }
    impl<'p> Find<'_, 'p> {
        fn find(&mut self, statement: &'p Stmt) {
            if let StmtKind::Block(block) = &statement.kind
                && let Some((_, order)) = self.recorded.iter().find(|(id, _)| *id == statement.id)
            {
                self.found.push((block, *order));
                return;
            }
            for child in visit::child_statements(statement) {
                self.find(child);
            }
        }
    }
    let mut find = Find {
        recorded,
        found: Vec::new(),
    };
    for function in program.functions.values() {
        for statement in &function.body.statements {
            find.find(statement);
        }
    }
    find.found
}

/// Refuses a `sort` comparison that is not proved to be a consistent order. `recorded` names each
/// copy of a comparison by the statement that inlines it and the local its value is stored in;
/// its two first statements declare the elements.
pub fn check(program: &Program, recorded: &[(StmtId, BindingId)]) -> anyhow::Result<()> {
    if recorded.is_empty() {
        return Ok(());
    }
    let ordinary = OrdinaryReadValues::of(program);
    if comparisons(program, recorded)
        .into_iter()
        .all(|(block, order)| consistent(program, &ordinary, block, order))
    {
        return Ok(());
    }
    Err(Unsupported::reject(
        "sort requires a comparison that orders by keys of one element each, compared key by key in one fixed sequence (`a.k - b.k`, `a < b ? -1 : a > b ? 1 : 0`, `a.x - b.x || a.y - b.y`): for another comparison V8's TimSort and this sort may return different arrays",
    ))
}
