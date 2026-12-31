use super::{Group, HashMap, HashSet, Instruction, LabelId};
use crate::flow::follows;

/// Successor groups and a successor-first visiting order. Edges into a group
/// still on the DFS stack are loop back edges.
struct Flow {
    successors: Vec<Vec<usize>>,
    postorder: Vec<usize>,
    loop_headers: Vec<usize>,
}

impl Flow {
    fn new(groups: &[Group]) -> Self {
        let mut destinations = HashMap::default();
        for (index, group) in groups.iter().enumerate() {
            for label in &group.labels {
                if let Instruction::Label(label) = label {
                    destinations.insert(*label, index);
                }
            }
        }
        let next = |index: usize| (index + 1 < groups.len()).then_some(index + 1);
        let successors: Vec<Vec<usize>> = groups
            .iter()
            .enumerate()
            .map(|(index, group)| {
                let at = |label: &LabelId| destinations.get(label).copied();
                // The fall-through first: the order of the search names the loop headers.
                let found = follows(group.body.last(), next(index), at);
                found.into_iter().rev().flatten().collect()
            })
            .collect();
        let mut state = vec![0u8; groups.len()];
        let mut postorder = Vec::with_capacity(groups.len());
        let mut loop_headers = Vec::new();
        for root in 0..groups.len() {
            if state[root] != 0 {
                continue;
            }
            state[root] = 1;
            let mut stack = vec![(root, 0usize)];
            while let Some((node, child)) = stack.last_mut() {
                let node = *node;
                if let Some(&target) = successors[node].get(*child) {
                    *child += 1;
                    match state[target] {
                        0 => {
                            state[target] = 1;
                            stack.push((target, 0));
                        }
                        1 => loop_headers.push(target),
                        _ => {}
                    }
                } else {
                    state[node] = 2;
                    postorder.push(node);
                    stack.pop();
                }
            }
        }
        Self {
            successors,
            postorder,
            loop_headers,
        }
    }
}

/// Which groups need no budget check because an earlier guard already paid for
/// them. Guards sit at entries and loop headers, so every cycle is charged;
/// extra guards are added only where a path would otherwise exceed `limit`.
/// Region membership by layout order was rejected: a join after a loop or a
/// cut region then lost its guard-free status and the cut cascaded down the
/// hot path.
pub(super) fn guard_placement(
    groups: &[Group],
    indirect: &HashSet<LabelId>,
    limit: usize,
) -> Vec<bool> {
    let flow = Flow::new(groups);
    let mut guard = vec![false; groups.len()];
    if let Some(first) = guard.first_mut() {
        *first = true;
    }
    for (index, group) in groups.iter().enumerate() {
        guard[index] |= group
            .labels
            .iter()
            .any(|label| matches!(label, Instruction::Label(label) if indirect.contains(label)));
    }
    for &header in &flow.loop_headers {
        guard[header] = true;
    }
    // A promoted join lowers the potential of the groups that reach it, and only
    // those finish after it, so the walk resumes there instead of restarting.
    let mut position = vec![0usize; groups.len()];
    for (index, &node) in flow.postorder.iter().enumerate() {
        position[node] = index;
    }
    let mut potential = vec![0usize; groups.len()];
    let mut index = 0;
    // Exact rewinds can revisit a shared tail once per promotion; past this
    // many visits the walk stops rewinding. Predecessors then keep costs that
    // are too high, which only adds guards, so the limit still holds.
    let mut visits_left = 16 * groups.len() + 1024;
    while let Some(&node) = flow.postorder.get(index) {
        visits_left = visits_left.saturating_sub(1);
        let own = groups[node].body.len();
        let widest = flow.successors[node]
            .iter()
            .copied()
            .filter(|&target| !guard[target])
            .max_by_key(|&target| potential[target]);
        let best = widest.map_or(0, |target| potential[target]);
        match widest {
            Some(target) if own + best > limit => {
                guard[target] = true;
                if visits_left > 0 {
                    index = position[target] + 1;
                }
            }
            _ => {
                potential[node] = own + best;
                index += 1;
            }
        }
    }
    guard.into_iter().map(|guard| !guard).collect()
}

/// Groups that no group of the region leads to: control reaches them from a callee's return or
/// from a handler outside the region.
pub(super) fn entered_from_outside(groups: &[Group]) -> Vec<bool> {
    let flow = Flow::new(groups);
    let mut entered = vec![true; groups.len()];
    for &target in flow.successors.iter().flatten() {
        entered[target] = false;
    }
    entered
}

/// Whether control can go from one of `from` through groups without a guard to a `watched` group
/// that makes a call: a transfer out of the region other than to `save`, or to the region's own
/// entry. The return of such a call is one more entry that no group leads to.
pub(super) fn calls_before_a_guard(
    groups: &[Group],
    skip: &[bool],
    watched: &[bool],
    from: &[usize],
    save: LabelId,
) -> bool {
    let flow = Flow::new(groups);
    // Why not the entry's labels: a jump to them is the region calling itself.
    let inner: HashSet<LabelId> = groups
        .iter()
        .skip(1)
        .flat_map(|group| &group.labels)
        .filter_map(|label| match label {
            Instruction::Label(label) => Some(*label),
            _ => None,
        })
        .collect();
    let mut seen = vec![false; groups.len()];
    let mut pending = from.to_vec();
    for &node in from {
        seen[node] = true;
    }
    while let Some(node) = pending.pop() {
        let leaves = match groups[node].body.last() {
            Some(Instruction::Jump(target)) => *target != save && !inner.contains(target),
            Some(Instruction::JumpIndirect(_) | Instruction::Return) => true,
            _ => false,
        };
        if leaves && watched[node] {
            return true;
        }
        for &target in &flow.successors[node] {
            if skip[target] && !seen[target] {
                seen[target] = true;
                pending.push(target);
            }
        }
    }
    false
}

#[derive(Default)]
pub(super) struct PathCharge {
    /// What a guard at the group pays; zero for a group without one.
    pub debit: usize,
    /// The dearest path from the group to the next guard or exit, the group included.
    pub potential: usize,
    pub when_true: usize,
    pub when_false: usize,
}

// Exact path accounting needs another extern on one arm of the branch.
const MAX_PREPAID_DIFFERENCE: usize = 16;
// A frame return lands on a caller guard that shares the budget, so the
// overcharge of an exiting arm is not free; it is only bounded.
const MAX_EXIT_OVERCHARGE: usize = 64;

pub(super) fn path_charges(groups: &[Group], skip: &[bool]) -> Option<Vec<PathCharge>> {
    if groups.is_empty() || groups.len() != skip.len() || skip[0] {
        return None;
    }
    let mut destinations = HashMap::default();
    for (index, group) in groups.iter().enumerate() {
        if group.body.is_empty() {
            return None;
        }
        for label in &group.labels {
            if let Instruction::Label(label) = label {
                destinations.insert(*label, index);
            }
        }
    }
    if !matches!(
        groups.last()?.body.last()?,
        Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return
    ) {
        return None;
    }
    let flow = Flow::new(groups);
    let mut potential: Vec<Option<usize>> = vec![None; groups.len()];
    // Whether a path from the group can come back to a guard rather than leave
    // the function. A group that cannot runs at most once per call.
    let mut returns_to_guard = vec![false; groups.len()];
    let mut charges: Vec<PathCharge> = (0..groups.len()).map(|_| PathCharge::default()).collect();
    for &i in &flow.postorder {
        // A group that is neither a guard nor finished is on a cycle without
        // a guard, which no debit can cover.
        let successor = |target: usize| -> Option<(usize, bool)> {
            if target >= groups.len() {
                return Some((0, false));
            }
            if !skip[target] {
                return Some((0, true));
            }
            Some((potential[target]?, returns_to_guard[target]))
        };
        let destination = |target: &LabelId| {
            destinations
                .get(target)
                .map_or(Some((0, false)), |&target| successor(target))
        };
        let (best, reaches) = match groups[i].body.last()? {
            Instruction::JumpIfFalse(target) => {
                let (true_cost, true_reaches) = successor(i + 1)?;
                let (false_cost, false_reaches) = destination(target)?;
                let min = true_cost.min(false_cost);
                let max = true_cost.max(false_cost);
                let shorter_leaves = true_reaches != false_reaches
                    && if true_cost < false_cost {
                        !true_reaches
                    } else {
                        !false_reaches
                    };
                // Charging the longer arm up front overcharges the shorter one.
                // That is free when the shorter arm leaves the function, and
                // the alternative puts an extern on the arm that loops. A
                // longer arm that leaves keeps the exact charge: prepaying it
                // would tax every iteration of the looping arm.
                // An arm that jumps back to an earlier group is the next round
                // of a loop; prepaying the other arm would tax every round.
                let loops_back = destinations.get(target).is_some_and(|&to| to <= i);
                let shorter_loops_back = loops_back && false_cost <= true_cost;
                if (max - min <= MAX_PREPAID_DIFFERENCE && !shorter_loops_back)
                    || (shorter_leaves && max - min <= MAX_EXIT_OVERCHARGE)
                {
                    (max, true_reaches || false_reaches)
                } else {
                    charges[i].when_true = true_cost - min;
                    charges[i].when_false = false_cost - min;
                    (min, true_reaches || false_reaches)
                }
            }
            Instruction::Jump(target) => destination(target)?,
            Instruction::JumpIndirect(_) | Instruction::Return => (0, false),
            _ => successor(i + 1)?,
        };
        potential[i] = Some(groups[i].body.len().checked_add(best)?);
        returns_to_guard[i] = reaches;
    }
    for (index, charge) in charges.iter_mut().enumerate() {
        charge.potential = potential[index]?;
        if !skip[index] {
            charge.debit = charge.potential;
        }
    }
    Some(charges)
}
