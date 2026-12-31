//! The one reading of what a write does to its place, whichever way it is spelled: `x += e` and
//! `x = x + e`, `x++` and `x += 1`, `x = e & x` and `x &= e` are each one change. Analyses and the
//! backend ask this instead of listing the spellings they accept.
//!
//! Why a reading and not a rewrite of the program: a compound form names a receiver and a key
//! once, and `x++` yields the value from before the step. The lowering already does both, and a
//! rewrite would need temporaries to say the same.
use crate::actions::reads_place;
use crate::{
    AssignmentOperator, BinaryOperator, Expr, ExprKind, LogicalOperator, Place, UpdateOperator,
};

/// The other operand of a change that combines it with the old value.
#[derive(Clone, Copy, Debug)]
pub enum Operand<'a> {
    Value(&'a Expr),
    /// The one of `++` and `--`, of the kind of the value stepped.
    One,
}

impl<'a> Operand<'a> {
    pub fn value(self) -> Option<&'a Expr> {
        match self {
            Operand::Value(value) => Some(value),
            Operand::One => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Change<'a> {
    /// The place takes a value that is not a change of its old one by one operator.
    Replace(&'a Expr),
    /// The place becomes `old operator operand`. The old value is read before the operand runs.
    Combine(BinaryOperator, Operand<'a>),
    /// `&&=`, `||=` or `??=`, which store the operand only where the old value asks for it.
    Logical(LogicalOperator, &'a Expr),
}

#[derive(Clone, Copy, Debug)]
pub struct Write<'a> {
    pub target: &'a Place,
    pub change: Change<'a>,
    /// The value of the whole expression is the one from before the write (`x++`).
    pub yields_old: bool,
    /// The complete new value, where the source writes it out after a plain `=`.
    pub stored: Option<&'a Expr>,
}

impl<'a> Write<'a> {
    /// The operand of `old + operand`, `++` excluded.
    pub fn added(&self) -> Option<&'a Expr> {
        match self.change {
            Change::Combine(BinaryOperator::Addition, operand) => operand.value(),
            _ => None,
        }
    }
    /// The value the write names: the new value, or the operand it combines with the old one.
    pub fn operand(&self) -> Option<&'a Expr> {
        self.stored.or(match self.change {
            Change::Replace(value) | Change::Logical(_, value) => Some(value),
            Change::Combine(_, operand) => operand.value(),
        })
    }
    /// Whether a place that holds `undefined` or nothing is written. `&&=` leaves it as it is.
    pub fn stores_into_absent(&self) -> bool {
        match self.change {
            Change::Replace(_) | Change::Combine(..) => true,
            Change::Logical(LogicalOperator::Coalesce | LogicalOperator::Or, _) => true,
            Change::Logical(LogicalOperator::And, _) => false,
        }
    }
    /// The operator and the other operand of a change of the old value.
    pub fn combined(&self) -> Option<(BinaryOperator, Operand<'a>)> {
        match self.change {
            Change::Combine(operator, operand) => Some((operator, operand)),
            Change::Replace(_) | Change::Logical(..) => None,
        }
    }
}

impl Expr {
    /// What this expression does to the place it writes, where it is an assignment or an update.
    pub fn write(&self) -> Option<Write<'_>> {
        match &self.kind {
            ExprKind::Update {
                operator,
                target,
                prefix,
            } => {
                let operator = match operator {
                    UpdateOperator::Increment => BinaryOperator::Addition,
                    UpdateOperator::Decrement => BinaryOperator::Subtraction,
                };
                Some(Write {
                    target,
                    change: Change::Combine(operator, Operand::One),
                    yields_old: !prefix,
                    stored: None,
                })
            }
            ExprKind::Assign {
                operator,
                target,
                value,
            } => {
                let stored = (*operator == AssignmentOperator::Assign).then_some(&**value);
                let change = match operator {
                    AssignmentOperator::Assign => combination(target, value)
                        .map_or(Change::Replace(value), |(operator, operand)| {
                            Change::Combine(operator, Operand::Value(operand))
                        }),
                    AssignmentOperator::LogicalAnd => Change::Logical(LogicalOperator::And, value),
                    AssignmentOperator::LogicalOr => Change::Logical(LogicalOperator::Or, value),
                    AssignmentOperator::LogicalNullish => {
                        Change::Logical(LogicalOperator::Coalesce, value)
                    }
                    AssignmentOperator::Addition
                    | AssignmentOperator::Subtraction
                    | AssignmentOperator::Multiplication
                    | AssignmentOperator::Division
                    | AssignmentOperator::Remainder
                    | AssignmentOperator::Exponential
                    | AssignmentOperator::BitwiseAnd
                    | AssignmentOperator::BitwiseOR
                    | AssignmentOperator::BitwiseXor
                    | AssignmentOperator::ShiftLeft
                    | AssignmentOperator::ShiftRight
                    | AssignmentOperator::ShiftRightZeroFill => {
                        Change::Combine(operator.to_binary_operator()?, Operand::Value(value))
                    }
                };
                Some(Write {
                    target,
                    change,
                    yields_old: false,
                    stored,
                })
            }
            _ => None,
        }
    }
}

/// `value` as `target operator operand`, where storing it is the compound form of that operator.
fn combination<'a>(target: &Place, value: &'a Expr) -> Option<(BinaryOperator, &'a Expr)> {
    let ExprKind::Binary {
        operator,
        left,
        right,
    } = &value.kind
    else {
        return None;
    };
    use BinaryOperator as B;
    let commutes = match operator {
        // `+` joins text in its written order, and nothing here knows the operands are numbers.
        B::Addition
        | B::Subtraction
        | B::Division
        | B::Remainder
        | B::Exponential
        | B::ShiftLeft
        | B::ShiftRight
        | B::ShiftRightZeroFill => false,
        B::Multiplication | B::BitwiseAnd | B::BitwiseOR | B::BitwiseXor => true,
        B::LessThan
        | B::LessEqualThan
        | B::GreaterThan
        | B::GreaterEqualThan
        | B::Equality
        | B::Inequality
        | B::StrictEquality
        | B::StrictInequality => return None,
    };
    if reads_place(target, left) {
        return Some((*operator, right));
    }
    // Why only an operand that writes nothing: it is written before the read of the target here
    // and after it in the compound form.
    let inert = matches!(
        left.kind,
        ExprKind::Literal(_) | ExprKind::Local(_) | ExprKind::Module(_)
    );
    (commutes && inert && reads_place(target, right)).then_some((*operator, left))
}
