//! Finite trip caps available before the range walk searches any loops.
//!
//! The shared loop header and indexed writes establish the induction; exact
//! Number ranges establish that its steps cannot round. A cap also exposes
//! the counter's actual enclosing range for an inner loop's entry read.
use super::bounded_updates::Work;
use super::*;
use crate::loop_summary::{CounterWrites, ExitRelation, LoopForm, LoopSummary, StartSource};
use typeudon_hir::flow::{Role, WriteKind};

#[derive(Clone, Copy)]
pub(super) struct Cap {
    pub(super) trips: u64,
    pub(super) counter: BindingId,
    pub(super) range: Range,
}

fn closed_number(expr: &Expr) -> Option<Range> {
    Range::number(typeudon_hir::constant::closed(expr)?.number()?)
}

/// A header declaration is re-entered with its written start on every run.
pub(super) fn for_header(stmt: &Stmt, index: &flow::Index<'_>, work: &mut Work) -> Option<Cap> {
    let summary = LoopSummary::from_stmt(stmt)?;
    if summary.start_source != StartSource::HeaderDeclaration {
        return None;
    }
    let (declarations, _, _) = stmt.direct_counted_for_header()?;
    let declaration = declarations
        .iter()
        .find(|d| Some(d.binding.id) == summary.counter)?;
    if declaration.binding.declared != ValueType::plain(ScalarKind::Number) {
        return None;
    }
    cap(stmt, index, &summary, closed_number(summary.start?)?, work)
}

/// The shared entry query authenticates the start of a while loop. Only an
/// adjacent declaration is used here: no backward rewalk for each nested
/// loop, and no unproved value from an assignment or a changing local.
pub(super) fn while_after(
    previous: &Stmt,
    stmt: &Stmt,
    index: &flow::Index<'_>,
    enclosing: &HashMap<BindingId, Range>,
    work: &mut Work,
) -> Option<Cap> {
    let summary = LoopSummary::from_stmt(stmt)?;
    if summary.form != LoopForm::While || summary.continue_skips_step {
        return None;
    }
    let entered = crate::loop_summary::entered(std::slice::from_ref(previous), stmt)?;
    let declaration = previous
        .direct_declarations()
        .iter()
        .find(|d| d.binding.id == entered.counter && d.initializer.id == entered.start.id)?;
    if declaration.binding.declared != ValueType::plain(ScalarKind::Number) {
        return None;
    }
    let start = closed_number(entered.start)
        .or_else(|| enclosing.get(&entered.start.direct_local()?).copied())?;
    cap(stmt, index, &summary, start, work)
}

fn cap(
    stmt: &Stmt,
    index: &flow::Index<'_>,
    summary: &LoopSummary<'_>,
    start: Range,
    work: &mut Work,
) -> Option<Cap> {
    if summary.exit.test_effectful || summary.counter_writes(index, stmt) != CounterWrites::StepOnly
    {
        return None;
    }
    let counter = summary.counter?;
    let unit = index.stmt_unit(stmt.id)?;
    let mentions = index.mentions(counter);
    let charge = (mentions.reads.len() as u64).saturating_add(mentions.writes.len() as u64);
    if !work.spend(charge)
        || mentions
            .reads
            .iter()
            .any(|read| read.unit != unit || matches!(read.role, Role::Captured))
        || mentions.writes.iter().any(|write| write.unit != unit)
        || mentions
            .writes
            .iter()
            .filter(|write| write.kind == WriteKind::Initialiser)
            .count()
            != 1
    {
        return None;
    }
    let step = summary.step.literal()?;
    let trips = ordered(summary, start, step).or_else(|| {
        let mask = clear_mask(summary.test?, counter)?;
        periodic_clear_cap(mask, step)
    })?;
    let displacement = i128::from(step).checked_mul(i128::from(trips))?;
    let range = Range::new(
        i128::from(start.min).checked_add(displacement.min(0))?,
        i128::from(start.max).checked_add(displacement.max(0))?,
    )?;
    Some(Cap {
        trips,
        counter,
        range,
    })
}

fn ordered(summary: &LoopSummary<'_>, start: Range, step: i64) -> Option<u64> {
    let limit = closed_number(summary.exit.limit?)?.min;
    let (start, limit, inclusive) = match (step, summary.exit.relation) {
        (1, ExitRelation::Less) => (start.min, limit, false),
        (1, ExitRelation::LessEqual) => (start.min, limit, true),
        (-1, ExitRelation::Greater) => (-start.max, -limit, false),
        (-1, ExitRelation::GreaterEqual) => (-start.max, -limit, true),
        _ => return None,
    };
    if start > limit || (!inclusive && start == limit) {
        return Some(0);
    }
    crate::loop_summary::unit_number_trip_count(start as f64, limit as f64, inclusive)
}

fn clear_mask(test: &Expr, counter: BindingId) -> Option<u32> {
    let (left, right) = test.binary_operands(BinaryOperator::StrictEquality)?;
    let masked = if closed_number(right).is_some_and(|range| range.min == 0) {
        left
    } else if closed_number(left).is_some_and(|range| range.min == 0) {
        right
    } else {
        return None;
    };
    let (operand, mask) = bitwise::clear_bits(masked)?;
    (operand.direct_local() == Some(counter)).then_some(mask as u32)
}

/// For every integer start, the chosen tested bit belongs to a finite
/// residue cycle. If q is the step's lowest changing bit and k the lowest
/// such tested bit, the distinct residues modulo 2^(k+1) with the fixed low
/// q bits are visited once per period. Exactly half have bit k clear, so
/// even an arbitrary odd step on the reduced cycle can visit at most
/// 2^(k-q) consecutive clear residues. Other tested bits can only exit
/// earlier. A zero step or a mask of invariant bits promises no exit.
fn periodic_clear_cap(mask: u32, step: i64) -> Option<u64> {
    let q = (step as u32).trailing_zeros();
    let changing = mask & u32::MAX.checked_shl(q)?;
    let k = changing.trailing_zeros();
    (k < 32).then(|| 1_u64 << (k - q))
}
