//! Whether evaluating an operator can halt or throw, for the types of its operands.
//!
//! The one answer for the passes that move, drop or speculate an expression, and for
//! `analysis/src/exceptions.rs`, which supplies what it knows beyond the types.

use crate::visit::{self, Visit};
use crate::*;

/// What a caller knows about one operand.
#[derive(Clone, Copy)]
pub struct Operand<'a> {
    pub expr: &'a Expr,
    /// `None` where the caller knows no type.
    pub ty: Option<ValueType>,
}

fn primitive(ty: ValueType) -> bool {
    ty.payload.is_none() || matches!(ty.payload, Some(PayloadKind::Scalar(_)))
}

fn number(ty: Option<ValueType>) -> bool {
    ty.is_some_and(|ty| {
        ty.payload.is_none() || ty.payload == Some(PayloadKind::Scalar(ScalarKind::Number))
    })
}

pub type Helper = fn(&BigIntHelpers) -> Option<FunctionId>;

/// The compiler-owned function that computes `operator` on two bigints.
pub fn bigint_helper(operator: BinaryOperator) -> Option<Helper> {
    use BinaryOperator as Op;
    Some(match operator {
        Op::Addition => |h| h.add,
        Op::Subtraction => |h| h.sub,
        Op::Multiplication => |h| h.mul,
        Op::Division => |h| h.div,
        Op::Remainder => |h| h.rem,
        Op::Exponential => |h| h.pow,
        Op::ShiftLeft => |h| h.shl,
        Op::ShiftRight => |h| h.shr,
        Op::BitwiseAnd => |h| h.and,
        Op::BitwiseOR => |h| h.or,
        Op::BitwiseXor => |h| h.xor,
        Op::LessThan
        | Op::LessEqualThan
        | Op::GreaterThan
        | Op::GreaterEqualThan
        | Op::Equality
        | Op::Inequality
        | Op::StrictEquality
        | Op::StrictInequality
        | Op::ShiftRightZeroFill => return None,
    })
}

/// Only the conversion itself. Absence selects a literal by tag, strings and bigints
/// already hold text, booleans select a literal and native integers have a total
/// formatter. Number-backed values require the separate printer proof.
pub fn text_conversion_fault_free(ty: ValueType) -> bool {
    use ScalarKind as S;
    matches!(
        ty.payload,
        None | Some(PayloadKind::Scalar(
            S::String
                | S::BigInt
                | S::Boolean
                | S::UdonInt
                | S::UdonUInt
                | S::UdonLong
                | S::UdonULong
        ))
    )
}

/// The type of `left operator right` when the operation can neither halt nor throw, and `None`
/// otherwise. `testable` says whether an operand's presence is read without a fault, and
/// `bigint_free` whether a bigint helper is fault-free.
pub fn binary_fault_free(
    operator: BinaryOperator,
    left: Operand<'_>,
    right: Operand<'_>,
    testable: &dyn Fn(&Expr) -> bool,
    bigint_free: &dyn Fn(Helper) -> bool,
) -> Option<ValueType> {
    use BinaryOperator as Op;
    use ScalarKind as S;
    let (left_domain, right_domain) = (left.ty, right.ty);
    let is = |domain: Option<ValueType>, kind: ScalarKind| domain == Some(ValueType::plain(kind));
    // Do not grant a String or fault-free contract from an implicit
    // NumberText operand when the other operand was not proven a String.
    if operator == Op::Addition
        && ((left.expr.implicit_addition_number().is_some() && !is(right_domain, S::String))
            || (right.expr.implicit_addition_number().is_some() && !is(left_domain, S::String)))
    {
        return None;
    }
    if operator == Op::Addition
        && let (Some(a), Some(b)) = (left_domain, right_domain)
        && a.addition_uses_text(b)
    {
        return (text_conversion_fault_free(a) && text_conversion_fault_free(b))
            .then(|| ValueType::plain(S::String));
    }
    let both = |kind: ScalarKind| is(left_domain, kind) && is(right_domain, kind);
    // A native `Int32` operand is widened to its decimal text, so it takes part in bigint
    // arithmetic with a bigint operand.
    let integer = |domain: Option<ValueType>| is(domain, S::BigInt) || is(domain, S::UdonInt);
    if integer(left_domain)
        && integer(right_domain)
        && (is(left_domain, S::BigInt) || is(right_domain, S::BigInt))
        && let Some(helper) = bigint_helper(operator)
    {
        return bigint_free(helper).then(|| ValueType::plain(S::BigInt));
    }
    // Two `Int32` operands: addition, subtraction and multiplication wrap, and the bitwise
    // operators and the shifts (which take the count modulo 32) mask. Division and remainder
    // fault on zero and on the minimum over -1, so only a literal divisor other than those two
    // is fault-free.
    if both(S::UdonInt) {
        match operator {
            Op::Addition
            | Op::Subtraction
            | Op::Multiplication
            | Op::BitwiseAnd
            | Op::BitwiseOR
            | Op::BitwiseXor
            | Op::ShiftLeft
            | Op::ShiftRight => return Some(ValueType::plain(S::UdonInt)),
            Op::Division | Op::Remainder => {
                if let ExprKind::Literal(Literal::Int32(n)) = &right.expr.kind
                    && *n != 0
                    && *n != -1
                {
                    return Some(ValueType::plain(S::UdonInt));
                }
            }
            Op::Exponential
            | Op::LessThan
            | Op::LessEqualThan
            | Op::GreaterThan
            | Op::GreaterEqualThan
            | Op::Equality
            | Op::Inequality
            | Op::StrictEquality
            | Op::StrictInequality
            | Op::ShiftRightZeroFill => {}
        }
    }
    let native_integer =
        |domain: Option<ValueType>| is(domain, S::UdonInt) || is(domain, S::UdonLong);
    let maybe_string = |domain: Option<ValueType>| {
        domain.is_some_and(|ty| !ty.null && ty.payload == Some(PayloadKind::Scalar(S::String)))
    };
    let free = match operator {
        Op::Equality | Op::Inequality | Op::StrictEquality | Op::StrictInequality => {
            let absent = |domain: Option<ValueType>| domain.is_some_and(|ty| ty.payload.is_none());
            (left_domain.is_some_and(primitive) && right_domain.is_some_and(primitive))
                // An array or an object against `null` or `undefined` is a test of presence.
                || (absent(left_domain) && testable(right.expr))
                || (testable(left.expr) && absent(right_domain))
        }
        // IEEE double arithmetic is total, including zero division. Integer
        // division and native conversions have different fault contracts.
        Op::Addition
        | Op::Subtraction
        | Op::Multiplication
        | Op::Division
        | Op::Remainder
        | Op::Exponential => number(left_domain) && number(right_domain),
        Op::LessThan | Op::LessEqualThan | Op::GreaterThan | Op::GreaterEqualThan => {
            (number(left_domain) && number(right_domain))
                // Ordering by UTF-16 unit two strings that cannot be null.
                || both(S::String)
                // Ordering two strings that cannot be null, either of which may be
                // `undefined`: the lowering tests the tag first and answers false.
                || (maybe_string(left_domain) && maybe_string(right_domain))
                // Ordering two bigints reads the first character of their canonical text,
                // which is never empty.
                || both(S::BigInt)
                // A bigint ordered against a native integer: the lowering renders the native
                // integer as its decimal text and orders the two texts as bigints.
                || (is(left_domain, S::BigInt) && native_integer(right_domain))
                || (native_integer(left_domain) && is(right_domain, S::BigInt))
                || (is(left_domain, S::UdonInt) && is(right_domain, S::Number))
                || (is(left_domain, S::Number) && is(right_domain, S::UdonInt))
                // Two native integers of one type are ordered by the type's own comparison,
                // which holds for every pair of values. An operand that may be absent is the
                // lowering's refusal ("use ?? first"), not a fault of the program.
                || [S::UdonInt, S::UdonUInt, S::UdonLong, S::UdonULong]
                    .iter()
                    .any(|kind| {
                        let of = |domain: Option<ValueType>| {
                            domain.is_some_and(|ty| ty.payload == Some(PayloadKind::Scalar(*kind)))
                        };
                        of(left_domain) && of(right_domain)
                    })
        }
        // ToInt32 of a present Number is total (NaN and infinities become 0) and the shift
        // count is taken modulo 32, so these never fault. An operand that may be absent, such
        // as an element read of a typed array, is not admitted here by judging it present: the
        // lowering refuses to compile the operator for it ("use ?? first"), as for the
        // arithmetic operators above, so a program that compiles never reaches it absent.
        Op::BitwiseAnd
        | Op::BitwiseOR
        | Op::BitwiseXor
        | Op::ShiftLeft
        | Op::ShiftRight
        | Op::ShiftRightZeroFill => number(left_domain) && number(right_domain),
    };
    if !free {
        return None;
    }
    Some(ValueType::plain(match operator {
        Op::Equality
        | Op::Inequality
        | Op::StrictEquality
        | Op::StrictInequality
        | Op::LessThan
        | Op::LessEqualThan
        | Op::GreaterThan
        | Op::GreaterEqualThan => S::Boolean,
        Op::Addition
        | Op::Subtraction
        | Op::Multiplication
        | Op::Division
        | Op::Remainder
        | Op::Exponential
        | Op::BitwiseAnd
        | Op::BitwiseOR
        | Op::BitwiseXor
        | Op::ShiftLeft
        | Op::ShiftRight
        | Op::ShiftRightZeroFill => S::Number,
    }))
}

/// The type of `operator argument` when the operation can neither halt nor throw, for an operand
/// that is not a bigint or a caught value, and `None` otherwise. `testable` is whether the
/// operand's truth is read without a fault. Both are asked only where the operator needs them.
pub fn unary_fault_free(
    operator: UnaryOperator,
    ty: impl FnOnce() -> Option<ValueType>,
    testable: impl FnOnce() -> bool,
) -> Option<ValueType> {
    use ScalarKind as S;
    let number_operand = |ty: Option<ValueType>| ty.and_then(ValueType::number_operand).is_some();
    match operator {
        UnaryOperator::Void => Some(ValueType::UNDEFINED),
        // A scalar representation fixes its typeof spelling.
        UnaryOperator::Typeof => ty()
            .is_some_and(primitive)
            .then(|| ValueType::plain(S::String)),
        UnaryOperator::LogicalNot => testable().then(|| ValueType::plain(S::Boolean)),
        UnaryOperator::BitwiseNot => number(ty()).then(|| ValueType::plain(S::Number)),
        UnaryOperator::UnaryNegation => {
            let ty = ty();
            if ty == Some(ValueType::plain(S::UdonInt)) {
                ty
            } else {
                number_operand(ty).then(|| ValueType::plain(S::Number))
            }
        }
        UnaryOperator::UnaryPlus => number_operand(ty()).then(|| ValueType::plain(S::Number)),
    }
}

/// The type of `expr` when evaluating it, operators over operands that `operand` admits, writes
/// nothing, runs no code and can neither halt nor throw, and `None` otherwise. `operand` answers
/// for every node that is not a literal or an operator: which reads and calls a pass admits.
/// Why bigint arithmetic is refused: whether its helper faults is known to the analyses only.
pub fn total_value(expr: &Expr, operand: &dyn Fn(&Expr) -> Option<ValueType>) -> Option<ValueType> {
    let value = |expr: &Expr| total_value(expr, operand);
    let testable = |expr: &Expr| value(expr).is_some_and(primitive);
    match &expr.kind {
        ExprKind::Literal(literal) => Some(literal.value_type()),
        ExprKind::Unary { operator, argument } => {
            let ty = value(argument)?;
            unary_fault_free(*operator, || Some(ty), || primitive(ty))
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => binary_fault_free(
            *operator,
            Operand {
                expr: left,
                ty: Some(value(left)?),
            },
            Operand {
                expr: right,
                ty: Some(value(right)?),
            },
            &testable,
            &|_| false,
        ),
        ExprKind::Logical {
            operator,
            left,
            right,
        } => {
            let (mut kept, other) = (value(left)?, value(right)?);
            if !primitive(kept) {
                return None;
            }
            match operator {
                LogicalOperator::And => {}
                LogicalOperator::Or | LogicalOperator::Coalesce => {
                    kept.null = false;
                    kept.undefined = false;
                }
            }
            kept.join(other).ok()
        }
        ExprKind::Conditional { test, yes, no } => {
            if !testable(test) {
                return None;
            }
            value(yes)?.join(value(no)?).ok()
        }
        _ => operand(expr),
    }
}

/// The declared types of the locals and parameters.
#[derive(Default)]
pub struct Declared(HashMap<BindingId, ValueType>);

impl Declared {
    pub fn binding(&mut self, binding: &Binding) {
        self.0.insert(binding.id, binding.declared);
    }
}

impl Visit for Declared {
    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(block) => block.bindings.iter().for_each(|b| self.binding(b)),
            StmtKind::Declare(declarations)
            | StmtKind::For {
                init: Some(ForInit::Declarations(declarations)),
                ..
            } => declarations.iter().for_each(|d| self.binding(&d.binding)),
            StmtKind::ForOf { binding, .. } => self.binding(binding),
            _ => {}
        }
        visit::walk_stmt(self, stmt);
    }
}

impl Declared {
    pub fn of(program: &Program) -> Self {
        let mut declared = Self::default();
        for function in program.functions.values() {
            declared.function(function);
        }
        declared
    }

    pub fn function(&mut self, function: &Function) {
        visit::function(self, function);
        function.body.bindings.iter().for_each(|b| self.binding(b));
        for parameter in &function.parameters {
            self.0.insert(parameter.binding, parameter.ty);
        }
    }

    pub fn get(&self, id: BindingId) -> Option<ValueType> {
        self.0.get(&id).copied()
    }
}
