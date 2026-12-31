//! Locals a loop only steps one way, whose head no join ends.
use super::*;
use crate::loop_summary::local_step;

/// A one-way write can be skipped or repeated. Only an authenticated mandatory
/// update can additionally propose an exact translation on continuing edges.
pub(super) fn stepped_one_way(
    test: Option<&Expr>,
    advance: Option<&Expr>,
    body: &Stmt,
    body_writes: &Writes,
) -> (HashMap<BindingId, i64>, Option<Advance>) {
    let mut steps = Steps::default();
    steps.stmt(body);
    if let Some(test) = test {
        steps.expr(test);
    }
    let mandatory = advance.and_then(|update| {
        let (local, _) = local_step(update)?;
        (!steps.0.contains_key(&local) && !body_writes.0.contains(&local)).then_some(local)
    });
    if let Some(update) = advance {
        steps.expr(update);
    }
    let directions: HashMap<_, _> = steps
        .0
        .into_iter()
        .filter_map(|(id, step)| step.map(|step| (id, step)))
        .collect();
    let progress = mandatory
        .and_then(|local| {
            let step = *directions.get(&local)?;
            Some(Advance { local, step })
        })
        .or_else(|| {
            // A test-first loop with no separate update can use only a
            // mandatory trailing step of the actual body. The shared loop
            // summary owns that step and the continues which could skip it.
            if advance.is_some() || directions.is_empty() {
                return None;
            }
            let test = test?;
            let summary = crate::loop_summary::LoopSummary::while_loop(test, body);
            if summary.continue_skips_step {
                return None;
            }
            let (local, step) = local_step(summary.step_expr?)?;
            let step = step?;
            if summary.counter != Some(local) || directions.get(&local) != Some(&step) {
                return None;
            }
            let mut preceding = Writes::default();
            for stmt in summary.body {
                preceding.stmt(stmt);
            }
            if preceding.0.contains(&local) {
                return None;
            }
            let progress = Advance { local, step };
            progress.bounded_by(test).then_some(progress)
        });
    (directions, progress)
}

/// An exact translation on the mandatory update, conditional on the range transfer
/// succeeding on each edge. A one-way write anywhere in the body could be skipped.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Advance {
    local: BindingId,
    step: i64,
}

impl Advance {
    /// Keep the unit-step policy for execution caps even when a different step
    /// transferred exactly. Both strict and inclusive ordering use the settled
    /// body range, including its last admitted value; every continuing update
    /// must still have room for exact displacement.
    pub(super) fn bounded_by(self, test: &Expr) -> bool {
        if !matches!(self.step, -1 | 1)
            || !crate::loop_summary::directionally_bounds(test, self.local, self.step)
        {
            return false;
        }
        // The step census covers direct assignments. Keep the full place-write
        // exclusion also for a test containing other effects.
        let mut writes = Writes::default();
        writes.expr(test);
        !writes.0.contains(&self.local)
    }

    pub(super) fn range(self, edge: &State) -> Option<Range> {
        edge.values().get(&self.local).copied()
    }

    /// A post-state can be tighter than the translated interval. It cannot replace
    /// the checked translation: overlapping intervals alone do not imply progress.
    pub(super) fn across(self, before: Range, edge: &State) -> Option<Self> {
        let moved = before.displaced(self.step)?;
        let after = edge.values().get(&self.local)?;
        (moved.typed_join(*after)? == moved).then_some(self)
    }

    /// Each visit after the first costs one guaranteed displacement. Keep the
    /// conservative endpoint budget even where the edge arithmetic has more room.
    pub(super) fn visits(self, initial: &State, entry: &State) -> Option<i128> {
        let start = self.range(initial)?;
        let inside = self.range(entry)?;
        let span = start.typed_join(inside)?;
        const LIMIT: i64 = 1 << 30;
        if span.min < -LIMIT || span.max > LIMIT {
            return None;
        }
        let (high, low) = if self.step > 0 {
            (inside.max, start.min)
        } else {
            (start.max, inside.min)
        };
        let room = relations::displaced_bound(high, -1, low)?;
        Some(i128::from(room.max(0) / self.step.abs()) + 1)
    }
}

/// Whether no threshold short of the last one holds `back`, the value an edge brings to a head
/// of `range`: a widening can then only stop at the end of `thresholds`, or drop the range.
pub(super) fn only_the_last_holds(range: Range, back: Range, thresholds: &[i64]) -> bool {
    let (Some(&first), Some(&last)) = (thresholds.first(), thresholds.last()) else {
        return false;
    };
    if back.max > range.max && back.min >= range.min {
        !thresholds.iter().any(|at| *at >= back.max && *at < last)
    } else if back.min < range.min && back.max <= range.max {
        !thresholds.iter().any(|at| *at <= back.min && *at > first)
    } else {
        false
    }
}

/// Each written local, with the first of its steps, or `None` once a write is no such step or
/// goes the other way.
#[derive(Default)]
struct Steps(HashMap<BindingId, Option<i64>>);
impl Visit for Steps {
    fn expr(&mut self, expr: &Expr) {
        if let Some((id, step)) = local_step(expr) {
            let step = step.filter(|step| *step != 0);
            let held = self.0.entry(id).or_insert(step);
            if held.map(i64::signum) != step.map(i64::signum) {
                *held = None;
            }
        }
        visit::walk_expr(self, expr);
    }
}
