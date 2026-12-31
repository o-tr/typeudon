//! The exported methods worth a guarded Int32 copy.
//!
//! Exact Number and bigint parameter values at ordinary entry are proved together by
//! `numeric_storage`. Here the guarded export copy is a separate code-growth and loop-use
//! decision.
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::HashSet;
use typeudon_hir::write::Operand;
use typeudon_hir_passes::split_entries::Split;

/// Whether the expression is built only from integral literals, locals and the operators that keep
/// an integer an integer, so that a local it starts can be an Int32 cursor.
fn integral_tree(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Local(_) => true,
        ExprKind::Literal(Literal::Number(n)) => n.fract() == 0.0,
        ExprKind::Unary {
            operator: UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot,
            argument,
        } => integral_tree(argument),
        ExprKind::Binary {
            operator:
                BinaryOperator::Addition
                | BinaryOperator::Subtraction
                | BinaryOperator::Multiplication
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOR
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::ShiftRightZeroFill,
            left,
            right,
        } => integral_tree(left) && integral_tree(right),
        _ => false,
    }
}

/// The parameters a bitwise or shift operand reads, looking through sums and differences, which the
/// operator wraps in Int32 without a range proof when both sides are exact views.
fn wrapped(operand: &Expr, into: &mut HashSet<BindingId>) {
    match &operand.kind {
        ExprKind::Local(id) => {
            into.insert(*id);
        }
        ExprKind::Binary {
            operator: BinaryOperator::Addition | BinaryOperator::Subtraction,
            left,
            right,
        } => {
            wrapped(left, into);
            wrapped(right, into);
        }
        _ => {}
    }
}

/// The locals an arithmetic tree reads: the leaves of sums, differences and products, which an
/// Int32 view of the tree needs as Int32 views when the range of the tree is inside Int32.
fn leaves(expr: &Expr, into: &mut HashSet<BindingId>) {
    match &expr.kind {
        ExprKind::Local(id) => {
            into.insert(*id);
        }
        ExprKind::Binary {
            operator:
                BinaryOperator::Addition | BinaryOperator::Subtraction | BinaryOperator::Multiplication,
            left,
            right,
        } => {
            leaves(left, into);
            leaves(right, into);
        }
        _ => {}
    }
}

/// The exported methods worth a guarded Int32 copy (see `typeudon_hir_passes::split_entries`), with the
/// indices of the Number parameters the copy takes as Int32. A method qualifies when it is
/// synchronous and one of its required plain Number parameters gains from an Int32 view (see `Shape::gains`) and is read inside a loop
/// of its own body (a use that runs once would not repay the guard, the call and the second body,
/// and a loop in a callee sees the generic body's unproved argument too) without growing
/// past `MAX_SPLIT_EXPRESSIONS`.
pub fn entry_splits(program: &Program) -> Vec<Split> {
    let mut splits = Vec::new();
    // An export with parameters or a result is entered through a wrapper that reads the host's
    // values and calls the method, so the method is the function whose parameters no argument
    // range can bound.
    let mut methods = Vec::new();
    for entry in &program.entries {
        if !matches!(entry.label, EntryLabel::Event(_)) {
            let mut calls = visit::ExplicitProjectCalls(&mut methods);
            for statement in &program.functions[&entry.method].body.statements {
                calls.stmt(statement);
            }
        }
    }
    methods.sort();
    methods.dedup();
    for method in methods {
        let function = &program.functions[&method];
        if function.is_async || function.kind != CallableKind::InstanceMethod {
            continue;
        }
        let mut shape = Shape::default();
        shape.function(function);
        if shape.unsupported || shape.expressions > MAX_SPLIT_EXPRESSIONS {
            continue;
        }
        let gains = shape.gains();
        let parameters: Vec<usize> = function
            .parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| {
                parameter.ty == ValueType::plain(ScalarKind::Number)
                    && matches!(parameter.initialization, ParameterInit::Required)
                    && gains.contains(&parameter.binding)
                    && shape.read_in_loop.contains(&parameter.binding)
            })
            .map(|(index, _)| index)
            .collect();
        if parameters.is_empty() {
            continue;
        }
        splits.push(Split {
            function: function.id,
            parameters,
        });
    }
    splits
}

const MAX_SPLIT_EXPRESSIONS: usize = 4000;

/// What `entry_splits` reads of a body.
#[derive(Default)]
struct Shape {
    expressions: usize,
    depth: usize,
    /// The locals read inside a loop statement, with its initializer, test and update.
    read_in_loop: HashSet<BindingId>,
    /// An expression or statement `split_entries` does not copy.
    unsupported: bool,
    /// The locals an index or a bitwise operator reads, looking through sums, and the locals a
    /// statement advances.
    wanted: HashSet<BindingId>,
    /// The locals some statement advances.
    moved: HashSet<BindingId>,
    /// For each `let` that starts as an integer expression, the locals of that expression.
    starts: Vec<(BindingId, HashSet<BindingId>)>,
    /// For each `cursor += step`, the cursor and the locals of the step.
    steps: Vec<(BindingId, HashSet<BindingId>)>,
    /// For each comparison with a local, that local and the locals of the other side.
    compared: Vec<(BindingId, HashSet<BindingId>)>,
}

impl Shape {
    fn function(&mut self, function: &Function) {
        for parameter in &function.parameters {
            if let ParameterInit::Default(value) = &parameter.initialization {
                self.expr(value);
            }
        }
        for statement in &function.body.statements {
            self.stmt(statement);
        }
    }

    /// The locals whose Int32 view the body would read in a loop: the operands of an index or a
    /// bitwise operator, the locals a statement advances, and the start and step of a cursor that
    /// is advanced.
    fn gains(&self) -> HashSet<BindingId> {
        let mut gains = self.wanted.clone();
        gains.extend(&self.moved);
        // A step advances an Int32 cursor only where the cursor starts as an integer expression,
        // not an accumulator that starts as `0.5` or a call and is advanced by the same `+=`.
        let cursors: HashSet<BindingId> = self.starts.iter().map(|(cursor, _)| *cursor).collect();
        for (cursor, read) in self.starts.iter().chain(&self.compared) {
            if self.moved.contains(cursor) {
                gains.extend(read);
            }
        }
        for (cursor, read) in &self.steps {
            if cursors.contains(cursor) && self.moved.contains(cursor) {
                gains.extend(read);
            }
        }
        gains
    }
}

impl Visit for Shape {
    fn expr(&mut self, expr: &Expr) {
        self.expressions += 1;
        match &expr.kind {
            ExprKind::Assign { .. } | ExprKind::Update { .. } => {
                if let Some(write) = expr.write()
                    && let Place::Local(id) = write.target
                {
                    self.moved.insert(*id);
                    if let Some((
                        BinaryOperator::Addition | BinaryOperator::Subtraction,
                        Operand::Value(value),
                    )) = write.combined()
                    {
                        let mut read = HashSet::default();
                        leaves(value, &mut read);
                        self.steps.push((*id, read));
                    }
                }
            }
            ExprKind::Binary {
                operator:
                    BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOR
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::ShiftRightZeroFill,
                left,
                right,
            } => {
                wrapped(left, &mut self.wanted);
                wrapped(right, &mut self.wanted);
            }
            ExprKind::Index(typeudon_hir::IndexRead { index, .. }) => {
                wrapped(index, &mut self.wanted)
            }
            ExprKind::Binary {
                operator:
                    BinaryOperator::Equality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictInequality
                    | BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan,
                left,
                right,
            } => {
                for (side, other) in [(left, right), (right, left)] {
                    if let ExprKind::Local(cursor) = other.kind {
                        let mut read = HashSet::default();
                        leaves(side, &mut read);
                        self.compared.push((cursor, read));
                    }
                }
            }
            _ => {}
        }
        if let ExprKind::Local(id) = expr.kind
            && self.depth > 0
        {
            self.read_in_loop.insert(id);
        }
        self.unsupported |= matches!(
            expr.kind,
            ExprKind::Await(_)
                | ExprKind::PromiseThen { .. }
                | ExprKind::Caught(_)
                | ExprKind::CaughtIsError(_)
                | ExprKind::SetCaughtScalar { .. }
        );
        visit::walk_expr(self, expr);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Index { index, .. } = place {
            wrapped(index, &mut self.wanted);
        }
        visit::walk_place(self, place);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        let looping = matches!(
            stmt.kind,
            StmtKind::While { .. }
                | StmtKind::DoWhile { .. }
                | StmtKind::For { .. }
                | StmtKind::ForOf { .. }
        );
        if let StmtKind::Declare(declarations)
        | StmtKind::For {
            init: Some(ForInit::Declarations(declarations)),
            ..
        } = &stmt.kind
        {
            for declaration in declarations {
                if declaration.binding.mutable && integral_tree(&declaration.initializer) {
                    let mut read = HashSet::default();
                    leaves(&declaration.initializer, &mut read);
                    self.starts.push((declaration.binding.id, read));
                }
            }
        }
        if let StmtKind::Try { catch_binding, .. } = &stmt.kind {
            self.unsupported |= catch_binding.is_some();
        }
        self.depth += usize::from(looping);
        visit::walk_stmt(self, stmt);
        self.depth -= usize::from(looping);
    }
}
