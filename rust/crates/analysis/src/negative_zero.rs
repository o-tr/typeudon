//! Where Node can produce `-0`.
//!
//! A range never tells `+0` from `-0`, so a Number proved to be an exact Int32 may still be `-0`
//! where Node holds it. An Int32 cell has only `+0`, and the difference shows in `1 / x` and
//! `Object.is`, so a consumer that stores into one needs this answer as well.
//!
//! The answer is flow-insensitive. An expression is never `-0` by the sign rules of its operator
//! (`a + b` is `-0` only when both are, `a - b` only when `a` is, a product only when a factor is
//! negative and the other zero, a remainder takes its dividend's sign); a binding or a function
//! result is never `-0` when every value written to it is. The bindings and the functions are
//! solved together as a greatest fixpoint: each starts as never `-0`, and one with a write the
//! rules cannot show is dropped, until nothing changes. The assumption is inductive: a write
//! either is shown from the operands alone or reads only what the assumption covers.
//!
//! The program is walked once, collecting each write that depends on an assumption. A write is
//! shown again only when an assumption it read is dropped, so a chain of failures costs one
//! evaluation per link instead of one walk of the program per link.
//!
//! A binding the walk does not see every write to is never assumed: a parameter of a function that
//! something other than a direct call can enter, and the parameter of a promise reaction.
//! Why the writes are shown again and not turned into a graph of requirements: the rules are
//! disjunctive (`a + b` needs only one side), which a graph of required storage cannot say. The
//! reads of an evaluation are the only assumptions that can change its answer: the rules are
//! monotone, so dropping one it did not reach cannot turn a shown write into an unshown one.
use super::call_graph;
use super::integer_range::Range;
use super::integer_ranges;
use crate::hir::{
    visit::{self, Child, Visit},
    *,
};
use std::cell::RefCell;
use typeudon_hir::write::{Operand, Write};
use typeudon_hir::{HashMap, HashSet};

/// An object field: its shape and its identity there.
pub type FieldKey = (ShapeId, FieldId);

/// What the program says about the bindings and the functions, which no range or assumption
/// changes, so one inventory serves every solve.
pub struct Inventory {
    /// The Number bindings every write to which a pass sees.
    candidates: HashSet<BindingId>,
    /// The functions whose `return` values are what a call evaluates to.
    synchronous: HashSet<FunctionId>,
    open: HashSet<FunctionId>,
}

impl Inventory {
    pub fn collect(program: &Program) -> Self {
        let open = call_graph::open_functions(program);
        struct Declared(HashSet<BindingId>);
        impl Declared {
            fn binding(&mut self, binding: &Binding) {
                if numeric(binding.declared) {
                    self.0.insert(binding.id);
                }
            }
        }
        impl Visit for Declared {
            fn stmt(&mut self, stmt: &Stmt) {
                match &stmt.kind {
                    StmtKind::Declare(declarations)
                    | StmtKind::For {
                        init: Some(ForInit::Declarations(declarations)),
                        ..
                    } => declarations
                        .iter()
                        .for_each(|declaration| self.binding(&declaration.binding)),
                    StmtKind::ForOf { binding, .. } => self.binding(binding),
                    _ => {}
                }
                visit::walk_stmt(self, stmt);
            }
        }
        let mut declared = Declared(HashSet::default());
        visit::program(&mut declared, program);
        for declaration in &program.modules {
            declared.binding(&declaration.binding);
        }
        let mut candidates = declared.0;
        for function in program.functions.values() {
            if open.contains(&function.id) {
                continue;
            }
            candidates.extend(
                function
                    .parameters
                    .iter()
                    .filter(|parameter| numeric(parameter.ty))
                    .map(|parameter| parameter.binding),
            );
        }
        Self {
            candidates,
            synchronous: program
                .functions
                .values()
                .filter(|function| !function.is_async)
                .map(|function| function.id)
                .collect(),
            open,
        }
    }
}

fn numeric(ty: ValueType) -> bool {
    ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
}

/// The bindings and functions that never hold `-0`, with the arrays whose elements are assumed
/// not to.
#[derive(Default)]
pub struct Analysis {
    bindings: HashSet<BindingId>,
    functions: HashSet<FunctionId>,
    elements: HashSet<ExprId>,
    fields: HashSet<FieldKey>,
    /// The watched expressions the rules could not show.
    unshown: HashSet<ExprId>,
    evaluations: usize,
}

impl Analysis {
    /// Whether the rules could not show that a watched expression is never `-0`.
    pub fn unshown(&self, id: ExprId) -> bool {
        self.unshown.contains(&id)
    }
    /// How many times the solve evaluated a write, its measure of work.
    pub fn evaluations(&self) -> usize {
        self.evaluations
    }
    /// Whether every value written to the binding is never `-0`.
    pub fn binding(&self, id: BindingId) -> bool {
        self.bindings.contains(&id)
    }
    /// Whether Node never produces `-0` for the expression.
    pub fn never_negative_zero(&self, expr: &Expr, ranges: &integer_ranges::Analysis) -> bool {
        Facts {
            ranges,
            bindings: &self.bindings,
            functions: &self.functions,
            elements: &self.elements,
            fields: &self.fields,
            reads: None,
        }
        .never(expr)
    }
}

struct Facts<'a> {
    ranges: &'a integer_ranges::Analysis,
    bindings: &'a HashSet<BindingId>,
    functions: &'a HashSet<FunctionId>,
    /// The array operands whose elements an assumption says are never `-0`.
    elements: &'a HashSet<ExprId>,
    /// The object fields every write to which is never `-0`.
    fields: &'a HashSet<FieldKey>,
    /// Where the solve notes each assumption an evaluation relied on.
    reads: Option<&'a RefCell<Vec<Candidate>>>,
}

/// Something the solve assumes is never `-0` until a write shows otherwise.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Candidate {
    Binding(BindingId),
    Function(FunctionId),
    Field(FieldKey),
}

/// Unlike arithmetic, ECMAScript bitwise operations have no negative zero result.
fn bitwise_result_is_never_negative_zero(operator: BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOR
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::ShiftRightZeroFill
    )
}

impl Facts<'_> {
    /// Notes an assumption the answer rests on. Why only when it holds: one already dropped
    /// cannot be dropped again, so it cannot change the answer.
    fn relied(&self, holds: bool, candidate: Candidate) -> bool {
        if holds && let Some(reads) = self.reads {
            reads.borrow_mut().push(candidate);
        }
        holds
    }
    fn range(&self, expr: &Expr) -> Option<Range> {
        self.ranges.get(expr.id)
    }
    fn binding(&self, id: BindingId) -> bool {
        self.relied(self.bindings.contains(&id), Candidate::Binding(id))
    }
    /// A zero in a range may be `-0`, so a range alone does not make an operand non-negative for
    /// the sign rules.
    fn non_negative(&self, expr: &Expr) -> bool {
        self.range(expr).is_some_and(|range| range.min >= 0) && self.never(expr)
    }
    /// Whether the dividend is never `-0` and no multiple of the divisor below zero is in its
    /// range, for a divisor that is a positive integer.
    fn within_divisor(&self, left: &Expr, right: &Expr) -> bool {
        self.never(left)
            && self
                .range(left)
                .zip(self.range(right))
                .is_some_and(|(dividend, divisor)| divisor.min > 0 && dividend.min > -divisor.min)
    }
    /// Whether the value of a write is never `-0`.
    fn written_never(&self, write: &Write) -> bool {
        let kept = match write.target {
            Place::Local(id) | Place::Module(id) => Some(*id),
            Place::Field { .. } | Place::Index { .. } => None,
        };
        // The value of a postfix update is the old one.
        if write.yields_old {
            return kept.is_some_and(|id| self.binding(id));
        }
        if let Some(value) = write.stored {
            return self.never(value);
        }
        match write.combined() {
            Some((operator, _)) if bitwise_result_is_never_negative_zero(operator) => true,
            // `x ± 1` is `-0` for no `x`.
            Some((BinaryOperator::Addition | BinaryOperator::Subtraction, Operand::One)) => true,
            // A sum is `-0` only of two `-0`, a difference only of `-0` and `0`.
            Some((BinaryOperator::Addition, Operand::Value(value))) => {
                kept.is_some_and(|id| self.binding(id)) || self.never(value)
            }
            Some((BinaryOperator::Subtraction, _)) => kept.is_some_and(|id| self.binding(id)),
            _ => false,
        }
    }

    fn never(&self, expr: &Expr) -> bool {
        if self
            .range(expr)
            .is_some_and(|range| range.min > 0 || range.max < 0)
        {
            return true;
        }
        match &expr.kind {
            // Absence is not a negative zero. Its numeric coercion is NaN;
            // consumers still need their independent presence and range proof.
            ExprKind::Literal(Literal::Undefined) => true,
            ExprKind::Literal(Literal::Number(n)) => *n != 0.0 || n.is_sign_positive(),
            ExprKind::Literal(
                Literal::Int32(_)
                | Literal::Int64(_)
                | Literal::UInt32(_)
                | Literal::UInt64(_)
                | Literal::Byte(_),
            ) => true,
            ExprKind::Local(id) | ExprKind::Module(id) => self.binding(*id),
            ExprKind::Get {
                target: FieldTarget::ArrayLength | FieldTarget::StringLength,
                ..
            } => true,
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                ..
            } => {
                let key = (*shape, *field);
                self.relied(self.fields.contains(&key), Candidate::Field(key))
            }
            ExprKind::Index(typeudon_hir::IndexRead { array, .. }) => {
                self.elements.contains(&array.id)
            }
            ExprKind::Unary { operator, argument } => match operator {
                UnaryOperator::UnaryPlus => self.never(argument),
                UnaryOperator::BitwiseNot => true,
                // `-c` is `-0` only for `c` zero.
                UnaryOperator::UnaryNegation => matches!(
                    argument.kind,
                    ExprKind::Literal(Literal::Number(n)) if n != 0.0
                ),
                _ => false,
            },
            ExprKind::Assign { .. } | ExprKind::Update { .. } => {
                expr.write().is_some_and(|write| self.written_never(&write))
            }
            ExprKind::Conditional { yes, no, .. } => self.never(yes) && self.never(no),
            // `-0` is falsy, so `a || b` never yields it as `a`.
            ExprKind::Logical {
                operator: LogicalOperator::Or,
                right,
                ..
            } => self.never(right),
            ExprKind::Logical { left, right, .. } => self.never(left) && self.never(right),
            ExprKind::Binary {
                operator,
                left,
                right,
            } => match operator {
                operator if bitwise_result_is_never_negative_zero(*operator) => true,
                BinaryOperator::Addition => self.never(left) || self.never(right),
                BinaryOperator::Subtraction => self.never(left),
                // A positive integer factor keeps the other factor's sign and cannot underflow
                // the product to a zero. Why each operand is asked once: asking twice per node
                // doubles the work at every level of a chain of products.
                BinaryOperator::Multiplication => {
                    let positive =
                        |side: &Expr| self.range(side).is_some_and(|range| range.min > 0);
                    let at_least_zero =
                        |side: &Expr| self.range(side).is_some_and(|range| range.min >= 0);
                    ((at_least_zero(left) && at_least_zero(right))
                        || positive(left)
                        || positive(right))
                        && self.never(left)
                        && self.never(right)
                }
                // A negative dividend smaller in magnitude than the divisor is its own
                // remainder, which is not zero, so only a multiple of the divisor leaves `-0`.
                BinaryOperator::Remainder => {
                    self.non_negative(left) || self.within_divisor(left, right)
                }
                // Integers of at most 2^53 divided by a positive integer neither underflow nor
                // leave a zero that carries the divisor's sign, so the quotient is `-0` only
                // when the dividend is.
                BinaryOperator::Division => {
                    self.range(left).is_some()
                        && self.never(left)
                        && self.range(right).is_some_and(|divisor| divisor.min > 0)
                }
                _ => false,
            },
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            } => self.relied(
                self.functions.contains(function),
                Candidate::Function(*function),
            ),
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Math(
                        MathIntrinsic::Abs | MathIntrinsic::Imul | MathIntrinsic::Clz32,
                    )),
                ..
            } => true,
            // The result of a minimum or maximum is one of its arguments, or `NaN` or an infinity.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Math(MathIntrinsic::Max | MathIntrinsic::Min)),
                arguments,
                ..
            } => arguments.iter().all(|argument| self.never(argument)),
            // The floor of a number is `-0` only for `-0`: a fraction in (-1, 0) floors to -1.
            ExprKind::Call {
                target: CallTarget::Host(HostCall::Math(MathIntrinsic::Floor)),
                arguments,
                ..
            } => arguments
                .first()
                .is_some_and(|argument| self.never(argument)),
            // A whole number is its own rounding, so the result is `-0` only where the argument is;
            // a fraction in (-1, 0) would round to `-0`, which a range fact rules out.
            ExprKind::Call {
                target:
                    CallTarget::Host(HostCall::Math(
                        MathIntrinsic::Trunc | MathIntrinsic::Ceil | MathIntrinsic::Round,
                    )),
                arguments,
                ..
            } => arguments
                .first()
                .is_some_and(|argument| self.range(argument).is_some() && self.never(argument)),
            _ => false,
        }
    }
}

/// What a write must leave never `-0` for.
#[derive(Clone, Copy)]
enum Target {
    Assumption(Candidate),
    /// A watched expression, which is reported and not assumed.
    Watched(ExprId),
}

/// The one walk over every write. A write whose answer depends on the value is kept to be
/// evaluated; one no value can show drops its target at once.
struct Pass<'a, 'p> {
    program: &'p Program,
    inventory: &'a Inventory,
    facts: Facts<'a>,
    watch: &'a HashSet<ExprId>,
    writes: Vec<(Target, &'p Expr)>,
    failed: Vec<Candidate>,
    function: Option<FunctionId>,
    /// Depth inside promise reactions, whose `return` is not the function's.
    reactions: usize,
}

impl<'p> Pass<'_, 'p> {
    fn value(&mut self, id: BindingId, value: &'p Expr) {
        if self.facts.bindings.contains(&id) {
            self.writes
                .push((Target::Assumption(Candidate::Binding(id)), value));
        }
    }
    fn assign(&mut self, id: BindingId, operator: AssignmentOperator, value: &'p Expr) {
        use AssignmentOperator as Op;
        match operator {
            Op::Assign | Op::LogicalAnd | Op::LogicalOr | Op::LogicalNullish => {
                self.value(id, value)
            }
            // Assuming the binding is never `-0`, `x + v` and `x - v` are not either, and a
            // bitwise or shift result is an Int32.
            Op::Addition
            | Op::Subtraction
            | Op::BitwiseAnd
            | Op::BitwiseOR
            | Op::BitwiseXor
            | Op::ShiftLeft
            | Op::ShiftRight
            | Op::ShiftRightZeroFill => {}
            Op::Multiplication | Op::Division | Op::Remainder | Op::Exponential => {
                self.failed.push(Candidate::Binding(id))
            }
        }
    }
    /// A write to an object field the solve assumes is never `-0`.
    fn field(&mut self, key: FieldKey, value: &'p Expr) {
        if self.facts.fields.contains(&key) {
            self.writes
                .push((Target::Assumption(Candidate::Field(key)), value));
        }
    }
    /// Writes whose values the pass does not follow: every field of `shape`, or every field.
    fn unfollowed_fields(&mut self, shape: Option<ShapeId>) {
        let fields = self.facts.fields.iter();
        self.failed.extend(
            fields
                .filter(|(owner, _)| shape.is_none_or(|shape| *owner == shape))
                .map(|key| Candidate::Field(*key)),
        );
    }
    fn field_assign(&mut self, key: FieldKey, operator: AssignmentOperator, value: &'p Expr) {
        use AssignmentOperator as Op;
        match operator {
            Op::Assign | Op::LogicalAnd | Op::LogicalOr | Op::LogicalNullish => {
                self.field(key, value)
            }
            // The same induction as for a binding: the old value is never `-0`.
            Op::Addition
            | Op::Subtraction
            | Op::BitwiseAnd
            | Op::BitwiseOR
            | Op::BitwiseXor
            | Op::ShiftLeft
            | Op::ShiftRight
            | Op::ShiftRightZeroFill => {}
            Op::Multiplication | Op::Division | Op::Remainder | Op::Exponential => {
                self.failed.push(Candidate::Field(key))
            }
        }
    }
    fn declare(&mut self, declarations: &'p [Declaration]) {
        for declaration in declarations {
            self.value(declaration.binding.id, &declaration.initializer);
        }
    }
    fn walk(&mut self) {
        let program = self.program;
        for declaration in &program.modules {
            self.value(declaration.binding.id, &declaration.initializer);
            self.expr(&declaration.initializer);
        }
        for field in &program.fields {
            if let FieldInitializer::Runtime(value) = &field.initializer {
                self.expr(value);
            }
        }
        for field in &program.objects.persistent {
            if let Some(value) = &field.initializer {
                self.expr(value);
            }
        }
        for function in program.functions.values() {
            self.function = Some(function.id);
            for field in function.object_fields.iter().flatten() {
                if let Some(value) = &field.initializer {
                    match function.object_shape {
                        Some(shape) => self.field((shape, field.identity), value),
                        // Why every field: the write has no shape to be held against.
                        None => self.unfollowed_fields(None),
                    }
                    self.expr(value);
                }
            }
            for parameter in &function.parameters {
                if let ParameterInit::Default(value) = &parameter.initialization {
                    self.value(parameter.binding, value);
                    self.expr(value);
                }
            }
            for statement in &function.body.statements {
                self.stmt(statement);
            }
        }
    }
    fn child(&mut self, child: Child<'p>) {
        match child {
            Child::Expr(expr) => self.expr(expr),
            Child::Stmt(stmt) => self.stmt(stmt),
            Child::Place(place) => visit::for_each_place_child(place, |child| self.child(child)),
        }
    }
    fn stmt(&mut self, stmt: &'p Stmt) {
        match &stmt.kind {
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => self.declare(declarations),
            StmtKind::ForOf {
                binding, iterable, ..
            } => {
                if !self.facts.elements.contains(&iterable.id) {
                    self.failed.push(Candidate::Binding(binding.id));
                }
            }
            StmtKind::Return(Some(value)) if self.reactions == 0 => {
                if let Some(function) = self.function
                    && self.facts.functions.contains(&function)
                {
                    self.writes
                        .push((Target::Assumption(Candidate::Function(function)), value));
                }
            }
            _ => {}
        }
        visit::for_each_stmt_child(stmt, |child| self.child(child));
    }
    fn expr(&mut self, expr: &'p Expr) {
        if self.watch.contains(&expr.id) {
            self.writes.push((Target::Watched(expr.id), expr));
        }
        match &expr.kind {
            ExprKind::Assign {
                operator,
                target: Place::Local(id) | Place::Module(id),
                value,
            } => self.assign(*id, *operator, value),
            ExprKind::Assign {
                operator,
                target:
                    Place::Field {
                        target: FieldTarget::Object { shape, field },
                        ..
                    },
                value,
            } => self.field_assign((*shape, *field), *operator, value),
            ExprKind::Record { shape, fields } => {
                for item in fields {
                    match item {
                        RecordItem::Presence(..) => {}
                        RecordItem::Field(field, value) => self.field((*shape, *field), value),
                        // Why every field: a spread copies fields whose values this pass does not
                        // follow.
                        RecordItem::Spread { .. } => self.unfollowed_fields(Some(*shape)),
                    }
                }
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                arguments,
                ..
            } if !self.inventory.open.contains(function) => {
                let program = self.program;
                let callee = &program.functions[function];
                for (parameter, argument) in callee.parameters.iter().zip(arguments) {
                    self.value(parameter.binding, argument);
                }
            }
            ExprKind::PromiseThen {
                promise,
                fulfilled,
                rejected,
            } => {
                self.expr(promise);
                self.reactions += 1;
                for handler in [fulfilled, rejected].into_iter().flatten() {
                    match &handler.body {
                        PromiseHandlerBody::Expression(value) => self.expr(value),
                        PromiseHandlerBody::Block(block) => {
                            for statement in &block.statements {
                                self.stmt(statement);
                            }
                        }
                    }
                }
                self.reactions -= 1;
                return;
            }
            _ => {}
        }
        visit::for_each_expr_child(expr, |child| self.child(child));
    }
}

/// Solves the bindings and functions under the ranges of one solve, assuming the elements of the
/// arrays in `elements` (the array operands of the families still candidates) are never `-0`, and
/// reports which of the `watch` expressions the solution does not show.
pub fn analyze(
    program: &Program,
    inventory: &Inventory,
    ranges: &integer_ranges::Analysis,
    elements: HashSet<ExprId>,
    candidates: HashSet<FieldKey>,
    watch: &HashSet<ExprId>,
) -> Analysis {
    analyze_after(
        program, inventory, ranges, elements, candidates, watch, None,
    )
}

/// `analyze` that starts from the bindings and functions an earlier solve of the same program
/// kept. Why only those: dropping a binding is conservative (it may be `-0`), so the result is
/// sound whatever the earlier solve saw, and the failure chains the earlier solve followed are
/// not followed again. Fields are not seeded: their candidates change between solves.
pub fn analyze_after(
    program: &Program,
    inventory: &Inventory,
    ranges: &integer_ranges::Analysis,
    elements: HashSet<ExprId>,
    candidates: HashSet<FieldKey>,
    watch: &HashSet<ExprId>,
    earlier: Option<&Analysis>,
) -> Analysis {
    let mut fields = candidates;
    let mut bindings = inventory.candidates.clone();
    let mut functions = inventory.synchronous.clone();
    if let Some(earlier) = earlier {
        bindings.retain(|id| earlier.bindings.contains(id));
        functions.retain(|id| earlier.functions.contains(id));
    }
    let mut pass = Pass {
        program,
        inventory,
        facts: Facts {
            ranges,
            bindings: &bindings,
            functions: &functions,
            elements: &elements,
            fields: &fields,
            reads: None,
        },
        watch,
        writes: Vec::new(),
        failed: Vec::new(),
        function: None,
        reactions: 0,
    };
    pass.walk();
    let (writes, mut failed) = (pass.writes, pass.failed);
    let reads = RefCell::new(Vec::new());
    // The writes whose last evaluation relied on each assumption.
    let mut readers: HashMap<Candidate, Vec<usize>> = HashMap::default();
    let mut unshown = HashSet::default();
    // Why the writes are a stack with each queued once: an assumption dropped while a write
    // already waits changes nothing about when it runs.
    let mut pending: Vec<usize> = (0..writes.len()).rev().collect();
    let mut queued = vec![true; writes.len()];
    let mut evaluations = 0;
    loop {
        for candidate in failed.drain(..) {
            let dropped = match candidate {
                Candidate::Binding(id) => bindings.remove(&id),
                Candidate::Function(id) => functions.remove(&id),
                Candidate::Field(key) => fields.remove(&key),
            };
            if !dropped {
                continue;
            }
            for index in readers.remove(&candidate).into_iter().flatten() {
                if !queued[index] {
                    queued[index] = true;
                    pending.push(index);
                }
            }
        }
        let Some(index) = pending.pop() else { break };
        queued[index] = false;
        let (target, value) = writes[index];
        let settled = match target {
            Target::Assumption(Candidate::Binding(id)) => !bindings.contains(&id),
            Target::Assumption(Candidate::Function(id)) => !functions.contains(&id),
            Target::Assumption(Candidate::Field(key)) => !fields.contains(&key),
            Target::Watched(id) => unshown.contains(&id),
        };
        if settled {
            continue;
        }
        evaluations += 1;
        let shown = Facts {
            ranges,
            bindings: &bindings,
            functions: &functions,
            elements: &elements,
            fields: &fields,
            reads: Some(&reads),
        }
        .never(value);
        if shown {
            for candidate in reads.borrow_mut().drain(..) {
                let readers = readers.entry(candidate).or_default();
                if readers.last() != Some(&index) {
                    readers.push(index);
                }
            }
        } else {
            reads.borrow_mut().clear();
            match target {
                Target::Assumption(candidate) => failed.push(candidate),
                Target::Watched(id) => {
                    unshown.insert(id);
                }
            }
        }
    }
    Analysis {
        bindings,
        functions,
        elements,
        fields,
        unshown,
        evaluations,
    }
}
