//! A write `x = ((x + a) | 0) + b - c` as the steps it takes `x` by.
//!
//! Why `| 0`, `^ 0`, `<< 0` and `>> 0` count as the identity only where the walk measured the
//! operand inside Int32: outside it they wrap, and the local moved by something else. A proposal
//! of the loop search passes every wrapper, since the check of the edges back to the head walks the
//! write again with the measured ranges.
use super::*;

/// The `(sign, amount)` steps of `value` over `local`, in the order they run, or `None` when
/// `value` is not a sum or difference over `local` and identity wrappers.
pub(super) fn steps<'e>(
    local: BindingId,
    value: &'e Expr,
    identity: &impl Fn(&Expr) -> bool,
) -> Option<Vec<(i64, &'e Expr)>> {
    // Why pure amounts once there are several: each amount is bounded in the state after the
    // whole write, so a later amount that writes a local an earlier one read would bound the
    // earlier one by the wrong value.
    steps_over(local, value, identity).filter(|taken| {
        taken.len() < 2
            || taken
                .iter()
                .all(|(_, amount)| crate::effects::reads_only(amount))
    })
}

fn steps_over<'e>(
    local: BindingId,
    value: &'e Expr,
    identity: &impl Fn(&Expr) -> bool,
) -> Option<Vec<(i64, &'e Expr)>> {
    let ExprKind::Binary {
        operator,
        left,
        right,
    } = &value.kind
    else {
        return None;
    };
    let steps = |operand: &'e Expr| match &operand.kind {
        ExprKind::Local(read) if *read == local => Some(Vec::new()),
        _ => steps_over(local, operand, identity),
    };
    match operator {
        BinaryOperator::Addition | BinaryOperator::Subtraction => {
            let mut taken = steps(left)?;
            taken.push((
                if *operator == BinaryOperator::Addition {
                    1
                } else {
                    -1
                },
                right,
            ));
            Some(taken)
        }
        BinaryOperator::BitwiseOR
        | BinaryOperator::BitwiseXor
        | BinaryOperator::ShiftLeft
        | BinaryOperator::ShiftRight
            if literal_range(right).is_some_and(|zero| zero.min == 0 && zero.max == 0)
                && identity(left) =>
        {
            steps(left).filter(|taken| !taken.is_empty())
        }
        _ => None,
    }
}
