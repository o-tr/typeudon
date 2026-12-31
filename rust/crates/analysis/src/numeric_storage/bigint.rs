//! The bigint parameters and block locals held in Int64 cells.
//!
//! A local is such a value when the range analysis keeps its start and every write within the
//! safe-integer range, so that the backend computes a write in Int64 where it can and parses the
//! decimal text of the others, and a parse cannot fail.
//!
//! The bigint parameters that hold a safe integer at every entry and that the body meets as an
//! operand of arithmetic or a comparison.
//!
//! A call site names every entry of a function that nothing else can enter (`open_functions`), so
//! a parameter is such a value when each call's argument has a published bigint range inside the
//! safe-integer range. The backend then converts the decimal text once at entry, so that each use
//! as an operand is computed in Int64.
//!
//! Why a use as an operand is required: the conversion costs one extern per call, which pays for
//! itself only where it replaces digit-wise arithmetic or comparison on text.
use super::RangeFacts;
use crate::hir::*;
use crate::integer_range::IntegerKind;
use typeudon_hir::{HashMap, HashSet};

/// The largest magnitude the range analysis keeps, far inside Int64.
use typeudon_semantics::js_value::MAX_SAFE_INTEGER_I64 as SAFE;

/// Whether `operator` is a bitwise or shift operator that Int64 computes.
pub fn bit_operator(operator: BinaryOperator) -> bool {
    matches!(
        operator,
        BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOR
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
    )
}

/// Whether `expr` has a bitwise, shift, division or remainder operator, whose text helpers cost
/// far more than the parse and print that computing it in Int64 adds.
pub fn costly_operation(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            matches!(
                operator,
                BinaryOperator::Division | BinaryOperator::Remainder
            ) || bit_operator(*operator)
                || costly_operation(left)
                || costly_operation(right)
        }
        ExprKind::Unary { argument, .. } => costly_operation(argument),
        _ => false,
    }
}

pub(super) fn safe_bigint(facts: &dyn RangeFacts, expr: &Expr) -> bool {
    facts.bigint_interval(expr).is_some_and(|range| {
        range.kind == IntegerKind::BigInt && range.min >= -SAFE && range.max <= SAFE
    })
}

/// The block locals that may take an Int64 cell, as the walk of the program meets their
/// declarations and writes.
#[derive(Default)]
pub(super) struct Locals {
    /// Each candidate, and whether its start is computed.
    candidates: HashMap<BindingId, bool>,
    written: HashSet<BindingId>,
    refused: HashSet<BindingId>,
}

impl Locals {
    /// A statement of a block, and whether the later statements can suspend.
    /// Only a viable declaration asks for the shared suffix fact.
    pub(super) fn declare(
        &mut self,
        facts: &dyn RangeFacts,
        statement: &Stmt,
        later_suspends: impl FnOnce() -> bool,
    ) {
        let StmtKind::Declare(declarations) = &statement.kind else {
            return;
        };
        let [declaration] = declarations.as_slice() else {
            return;
        };
        let binding = &declaration.binding;
        let start = &declaration.initializer;
        if binding.declared != ValueType::plain(ScalarKind::BigInt) || !safe_bigint(facts, start) {
            return;
        }
        // A suspension reads the local after the block's emission.
        let suspends = later_suspends();
        // Why a bit operation lets a local nothing writes have a cell: its helper costs far more
        // than the text each read of the cell builds.
        let computed = costly_operation(start)
            || matches!(
                start.kind,
                ExprKind::Call {
                    target: CallTarget::Host(HostCall::BigInt(_)),
                    ..
                } | ExprKind::Conditional { .. }
            );
        if !suspends && (binding.mutable || computed) {
            self.candidates.insert(binding.id, computed);
        }
    }

    /// An assignment or a step, which `simple` tells the cell can take: `=`, `++` or `--`.
    pub(super) fn write(
        &mut self,
        facts: &dyn RangeFacts,
        binding: BindingId,
        expr: &Expr,
        simple: bool,
    ) {
        self.written.insert(binding);
        if !simple || !safe_bigint(facts, expr) {
            self.refused.insert(binding);
        }
    }

    /// A write that has no cell form.
    pub(super) fn refuse(&mut self, binding: BindingId) {
        self.written.insert(binding);
        self.refused.insert(binding);
    }

    pub(super) fn planned(&self) -> HashSet<BindingId> {
        self.candidates
            .iter()
            .filter(|(id, computed)| {
                !self.refused.contains(id) && (**computed || self.written.contains(id))
            })
            .map(|(id, _)| *id)
            .collect()
    }
}
