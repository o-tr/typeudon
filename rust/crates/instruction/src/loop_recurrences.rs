//! Runs several passes of a counted loop at once when every value it carries from pass to pass is
//! a recurrence with a closed form.
//!
//! One pass is evaluated symbolically over the values the cells hold at its start. A cell the
//! pass writes and reads across passes must be one of:
//!
//! - linear: `x + s`, with `s` a constant or a cell the loop does not write;
//! - shifting: `x >> 1` or `x << 1`;
//! - gathering: `x | ((b & 1) << i)`, with `b` shifting right and `i` the index of the loop.
//!
//! Every other cell the pass writes must be dead at the head of the loop and where the loop is
//! left, so only the carried cells have to be exact after `n` passes are applied in one step.
//! The original loop stays: a run that cannot be applied takes it.
//!
//! `n` is at most the passes left to the exit test `i > limit` (or `>=`) of the index `i`, and,
//! when the pass is entered through a test `c == 0` of a cell `c` that steps by -1, at most `c`,
//! so that no applied pass would have taken the test's other arm. The other arm may be any code:
//! it rejoins at the start of the pass, or leaves. A run of no passes is left to the loop, by a
//! test.
//!
//! Why a run is only applied when no index of the loop reaches 32: a gathering cell shifts by `n`
//! and by the index, and past that a shift count is masked and the closed form differs. That is
//! one test of the limit, and the bounds are tested at run time, so no range proof is needed.
//!
//! Why loops are found on the instructions: the cells of a promoted field and of an inlined
//! method exist only after code generation.
use super::facts::cells::int_literal;
use super::facts::{Parts, Unit};
use super::flow::{Group, groups};
use super::hoist_array_loads::Liveness;
use super::*;
use crate::flow::outside_labels;
use std::ops::Range;
use typeudon_externs::KnownExtern;

/// The largest shift count the closed forms use.
const SHIFT_MAX: i32 = 31;

/// The value of a cell during a pass, over the values at the start of the pass.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Value {
    Start(SlotId),
    Literal(i32),
    Binary(KnownExtern, Box<Value>, Box<Value>),
}

/// The terms one value may hold, so that a long pass cannot grow an exponential tree.
const TERMS_MAX: usize = 64;

impl Value {
    fn terms(&self) -> usize {
        match self {
            Value::Binary(_, left, right) => 1 + left.terms() + right.terms(),
            _ => 1,
        }
    }

    fn starts(&self, out: &mut Vec<SlotId>) {
        match self {
            Value::Start(cell) => out.push(*cell),
            Value::Literal(_) => {}
            Value::Binary(_, left, right) => {
                left.starts(out);
                right.starts(out);
            }
        }
    }
}

/// The step of a linear cell.
#[derive(Clone, Copy)]
enum Step {
    Literal(i32),
    Cell(SlotId),
}

#[derive(Clone, Copy)]
enum Recurrence {
    Linear(Step),
    /// `x >> 1` or `x << 1`, holding the shift extern.
    Shift(KnownExtern),
    /// `x | ((buffer & 1) << index)`.
    Gather {
        buffer: SlotId,
        index: SlotId,
    },
}

struct Plan {
    /// Where the closed form goes: the first instruction of the pass after its labels.
    at: usize,
    /// The label the back edge jumps to, and the index of the back edge.
    head: LabelId,
    back: usize,
    index: SlotId,
    limit: SlotId,
    /// The loop ends when the index passes `limit`, rather than when it reaches it.
    inclusive: bool,
    /// The countdown the test before the pass reads.
    countdown: Option<SlotId>,
    /// The cells the pass writes that the applied passes do not.
    unkept: Vec<SlotId>,
    /// In the order they are applied: the gathering cells first, as they read the others.
    cells: Vec<(SlotId, Recurrence)>,
}

pub fn run(unit: &mut Unit) {
    let plans = {
        let code = unit.code();
        let heap = unit.heap();
        let constants = unit.constants();
        let mut labels = HashMap::default();
        let mut targeted = HashSet::default();
        for (index, op) in code.iter().enumerate() {
            match op {
                Instruction::Label(label) => {
                    labels.insert(*label, index);
                }
                Instruction::Jump(label) | Instruction::JumpIfFalse(label) => {
                    targeted.insert(*label);
                }
                _ => {}
            }
        }
        targeted.extend(outside_labels(unit.relocations(), unit.entries()));
        let env = Env {
            code,
            heap,
            constants: &constants,
            exported: unit.exported(),
            extern_inputs: unit.extern_inputs(),
            labels,
            targeted,
        };
        let mut plans: Vec<Plan> = (0..code.len()).filter_map(|at| env.plan(at)).collect();
        plans.sort_by_key(|plan| plan.at);
        plans.dedup_by_key(|plan| plan.at);
        if !plans.is_empty() {
            let graph = unit.graph(true);
            let per_block = unit.block_groups();
            let blocks = graph.bounds.len() - 2;
            let mut liveness =
                Liveness::new(code, &graph, blocks, &per_block, vec![false; heap.len()]);
            plans.retain(|plan| {
                let ends = [env.labels[&plan.head], plan.back + 1];
                ends.into_iter().all(|at| {
                    graph.bounds[..blocks]
                        .binary_search(&at)
                        .ok()
                        .or_else(|| {
                            // The head's block starts at the first label of its run.
                            (matches!(code.get(at), Some(Instruction::Label(_))))
                                .then(|| graph.bounds[..blocks].partition_point(|b| *b <= at) - 1)
                        })
                        .is_some_and(|block| {
                            plan.unkept
                                .iter()
                                .all(|cell| !liveness.live_in(block, *cell))
                        })
                })
            });
        }
        plans
    };
    if plans.is_empty() {
        return;
    }
    let Parts {
        code, heap, labels, ..
    } = unit.edit();
    let mut emit = Emit {
        heap,
        labels,
        code: Vec::new(),
        literals: HashMap::default(),
    };
    let mut inserts = Vec::new();
    for plan in &plans {
        let left = emit.label();
        emit.closed_form(plan, left);
        inserts.push((plan.at, std::mem::take(&mut emit.code)));
        inserts.push((plan.back + 1, vec![Instruction::Label(left)]));
    }
    inserts.sort_by_key(|(at, _)| *at);
    let mut result = Vec::with_capacity(code.len());
    let mut inserts = inserts.into_iter().peekable();
    for (at, op) in std::mem::take(code).into_iter().enumerate() {
        while let Some((_, added)) = inserts.next_if(|(to, _)| *to == at) {
            result.extend(added);
        }
        result.push(op);
    }
    result.extend(inserts.flat_map(|(_, added)| added));
    *code = result;
}

struct Env<'a> {
    code: &'a [Instruction],
    heap: &'a [HeapSlot],
    constants: &'a [bool],
    exported: &'a HashSet<&'a str>,
    extern_inputs: &'a HashMap<String, usize>,
    labels: HashMap<LabelId, usize>,
    targeted: HashSet<LabelId>,
}

impl Env<'_> {
    fn literal(&self, cell: SlotId) -> Option<i32> {
        int_literal(self.heap, self.constants, cell)
    }

    /// An Int32 cell the host does not name.
    fn local(&self, cell: SlotId) -> bool {
        let slot = &self.heap[cell.0];
        slot.ty == SlotType::INT32 && !self.exported.contains(slot.symbol.as_str())
    }

    /// The plan of the loop whose back edge is at `back`.
    fn plan(&self, back: usize) -> Option<Plan> {
        let Instruction::JumpIfFalse(head) = &self.code[back] else {
            return None;
        };
        let target = *head;
        let head = *self.labels.get(head)?;
        if head >= back {
            return None;
        }
        // The pass: the straight code that ends at the back edge, from the last place control
        // can enter it or leave it.
        let mut start = back;
        loop {
            start = start.checked_sub(1)?;
            match &self.code[start] {
                Instruction::Push(_) | Instruction::Copy | Instruction::Extern(..) => {}
                Instruction::Label(label) => {
                    if self.targeted.contains(label) {
                        break;
                    }
                }
                _ => return None,
            }
        }
        if start < head {
            return None;
        }
        let mut at = start;
        while matches!(self.code.get(at), Some(Instruction::Label(_))) {
            at += 1;
        }
        // Why every label of that run: a jump to any of them enters the same pass.
        let mut first = start;
        while matches!(
            first.checked_sub(1).map(|before| &self.code[before]),
            Some(Instruction::Label(_))
        ) {
            first -= 1;
        }
        let guard = if head >= first {
            None
        } else {
            Some(self.guard(head, first..at)?)
        };
        let mut pass = groups(self.code, at..back + 1, self.extern_inputs);
        // Every instruction of the pass must belong to a group that was understood.
        let mut next = at;
        for group in &pass {
            if group.start != next {
                return None;
            }
            next = group.end + 1;
        }
        if next != back + 1 {
            return None;
        }
        pass.pop();
        self.solve((target, at, back), &pass, guard)
    }

    /// The countdown of a head that is only `flag = c == 0; jump to the pass unless flag`.
    fn guard(&self, head: usize, pass: Range<usize>) -> Option<(SlotId, SlotId)> {
        let mut at = head;
        while matches!(self.code.get(at), Some(Instruction::Label(_))) {
            at += 1;
        }
        let [
            Instruction::Push(countdown),
            Instruction::Push(zero),
            Instruction::Push(flag),
            Instruction::Extern(equal, 3),
            Instruction::Push(read),
            Instruction::JumpIfFalse(target),
        ] = self.code.get(at..at + 6)?
        else {
            return None;
        };
        (equal.known() == Some(KnownExtern::IntEq)
            && flag == read
            && self.literal(*zero) == Some(0)
            && self.labels.get(target).is_some_and(|to| pass.contains(to)))
        .then_some((*countdown, *flag))
    }

    fn solve(
        &self,
        (head, at, back): (LabelId, usize, usize),
        pass: &[Group],
        guard: Option<(SlotId, SlotId)>,
    ) -> Option<Plan> {
        let mut values: HashMap<SlotId, Value> = HashMap::default();
        let value = |values: &HashMap<SlotId, Value>, cell: SlotId| {
            values.get(&cell).cloned().unwrap_or_else(|| {
                self.literal(cell)
                    .map_or(Value::Start(cell), Value::Literal)
            })
        };
        let mut test = None;
        for (position, group) in pass.iter().enumerate() {
            let (result, computed) = match &self.code[group.end] {
                Instruction::Copy => (group.writes[0], value(&values, group.reads[0])),
                Instruction::Extern(signature, 3) => {
                    let known = signature.known()?;
                    let [left, right] = group.reads[..] else {
                        return None;
                    };
                    let (left, right) = (value(&values, left), value(&values, right));
                    match known {
                        KnownExtern::IntGreater | KnownExtern::IntGreaterEqual
                            if position + 1 == pass.len() =>
                        {
                            test = Some((known, group.reads[0], group.reads[1], group.writes[0]));
                        }
                        KnownExtern::IntAdd
                        | KnownExtern::IntSub
                        | KnownExtern::IntAnd
                        | KnownExtern::IntOr
                        | KnownExtern::IntXor
                        | KnownExtern::IntShiftLeft
                        | KnownExtern::IntShiftRight => {}
                        _ => return None,
                    }
                    (
                        group.writes[0],
                        Value::Binary(known, Box::new(left), Box::new(right)),
                    )
                }
                _ => return None,
            };
            if computed.terms() > TERMS_MAX
                || self.exported.contains(self.heap[result.0].symbol.as_str())
            {
                return None;
            }
            values.insert(result, computed);
        }
        // The back edge is taken while the flag of the test is false.
        let (comparison, index, limit, flag) = test?;
        if !matches!(self.code.get(back.checked_sub(1)?), Some(Instruction::Push(read)) if *read == flag)
            || values.contains_key(&limit)
            || !self.local(index)
            || self.heap[limit.0].ty != SlotType::INT32
        {
            return None;
        }
        // The cells a pass reads at their value from the pass before.
        let mut reads = Vec::new();
        for computed in values.values() {
            computed.starts(&mut reads);
        }
        let carried: HashSet<SlotId> = reads
            .into_iter()
            .filter(|cell| values.contains_key(cell))
            .collect();
        let mut cells = Vec::new();
        for cell in &carried {
            if !self.local(*cell) {
                return None;
            }
            let recurrence = self.recurrence(*cell, &values[cell], &values)?;
            cells.push((*cell, recurrence));
        }
        cells.sort_by_key(|(cell, recurrence)| {
            (!matches!(recurrence, Recurrence::Gather { .. }), cell.0)
        });
        let steps_by = |cell: SlotId, by: i32| {
            cells.iter().any(|(other, recurrence)| {
                *other == cell
                    && matches!(recurrence, Recurrence::Linear(Step::Literal(step)) if *step == by)
            })
        };
        // The test reads the index after its step.
        if !steps_by(index, 1)
            || value(&values, index) != step_of(index, 1)
            || guard.is_some_and(|(countdown, _)| !steps_by(countdown, -1))
        {
            return None;
        }
        // Why a gathering loop only: what else the closed forms would skip costs less than the
        // tests that apply them.
        if !cells
            .iter()
            .any(|(_, recurrence)| matches!(recurrence, Recurrence::Gather { .. }))
        {
            return None;
        }
        // A gathered bit comes from a buffer shifting right and lands at an index stepping up.
        let sound = cells.iter().all(|(_, recurrence)| match recurrence {
            Recurrence::Gather { buffer, index: bit } => {
                *bit == index
                    && cells.iter().any(|(other, recurrence)| {
                        other == buffer
                            && matches!(recurrence, Recurrence::Shift(KnownExtern::IntShiftRight))
                    })
            }
            _ => true,
        });
        // The head test's flag is written by the passes the run skips, so it counts as theirs.
        let unkept = values
            .keys()
            .copied()
            .filter(|cell| !carried.contains(cell))
            .chain(guard.map(|(_, flag)| flag))
            .collect();
        sound.then_some(Plan {
            at,
            head,
            back,
            unkept,
            index,
            limit,
            inclusive: comparison == KnownExtern::IntGreater,
            countdown: guard.map(|(countdown, _)| countdown),
            cells,
        })
    }

    fn recurrence(
        &self,
        cell: SlotId,
        value: &Value,
        written: &HashMap<SlotId, Value>,
    ) -> Option<Recurrence> {
        let Value::Binary(operator, left, right) = value else {
            return None;
        };
        let own = Value::Start(cell);
        match operator {
            KnownExtern::IntAdd | KnownExtern::IntSub => {
                let other = if **left == own {
                    right
                } else if **right == own && *operator == KnownExtern::IntAdd {
                    left
                } else {
                    return None;
                };
                let step = match **other {
                    Value::Literal(step) if *operator == KnownExtern::IntAdd => Step::Literal(step),
                    Value::Literal(step) => Step::Literal(step.checked_neg()?),
                    Value::Start(step)
                        if *operator == KnownExtern::IntAdd
                            && !written.contains_key(&step)
                            && self.heap[step.0].ty == SlotType::INT32 =>
                    {
                        Step::Cell(step)
                    }
                    _ => return None,
                };
                Some(Recurrence::Linear(step))
            }
            KnownExtern::IntShiftRight | KnownExtern::IntShiftLeft => (**left == own
                && **right == Value::Literal(1))
            .then_some(Recurrence::Shift(*operator)),
            KnownExtern::IntOr => {
                let bit = if **left == own {
                    right
                } else if **right == own {
                    left
                } else {
                    return None;
                };
                let Value::Binary(KnownExtern::IntShiftLeft, masked, count) = &**bit else {
                    return None;
                };
                let Value::Binary(KnownExtern::IntAnd, a, b) = &**masked else {
                    return None;
                };
                let buffer = match (&**a, &**b) {
                    (Value::Start(buffer), Value::Literal(1))
                    | (Value::Literal(1), Value::Start(buffer)) => *buffer,
                    _ => return None,
                };
                // The bit lands at the index before its step, whole or masked to a shift count.
                let index = match &**count {
                    Value::Start(index) => *index,
                    Value::Binary(KnownExtern::IntAnd, index, mask) => match (&**index, &**mask) {
                        (Value::Start(index), Value::Literal(SHIFT_MAX)) => *index,
                        _ => return None,
                    },
                    _ => return None,
                };
                Some(Recurrence::Gather { buffer, index })
            }
            _ => None,
        }
    }
}

fn step_of(cell: SlotId, step: i32) -> Value {
    Value::Binary(
        KnownExtern::IntAdd,
        Box::new(Value::Start(cell)),
        Box::new(Value::Literal(step)),
    )
}

struct Emit<'a> {
    heap: &'a mut Vec<HeapSlot>,
    labels: &'a mut usize,
    code: Vec<Instruction>,
    literals: HashMap<i32, SlotId>,
}

impl Emit<'_> {
    fn cell(&mut self, name: &str, ty: SlotType, initializer: String) -> SlotId {
        self.heap.push(HeapSlot {
            kind: SlotKind::Internal,
            symbol: format!("__recurrence_{name}_{}", self.heap.len()),
            ty,
            initializer: Some(initializer),
        });
        SlotId(self.heap.len() - 1)
    }

    fn literal(&mut self, value: i32) -> SlotId {
        if let Some(cell) = self.literals.get(&value) {
            return *cell;
        }
        let cell = self.cell("literal", SlotType::INT32, value.to_string());
        self.literals.insert(value, cell);
        cell
    }

    fn call(&mut self, extern_: KnownExtern, left: SlotId, right: SlotId, result: SlotId) {
        self.code.extend([
            Instruction::Push(left),
            Instruction::Push(right),
            Instruction::Push(result),
            Instruction::Extern(extern_.signature().into(), 3),
        ]);
    }

    fn label(&mut self) -> LabelId {
        *self.labels += 1;
        LabelId(*self.labels - 1)
    }

    fn jump_unless(&mut self, flag: SlotId, to: LabelId) {
        self.code
            .extend([Instruction::Push(flag), Instruction::JumpIfFalse(to)]);
    }

    /// `cell = min(cell, bound)`.
    fn at_most(&mut self, cell: SlotId, bound: SlotId, flag: SlotId) {
        let kept = self.label();
        self.call(KnownExtern::IntLess, bound, cell, flag);
        self.jump_unless(flag, kept);
        self.code.extend([
            Instruction::Push(bound),
            Instruction::Push(cell),
            Instruction::Copy,
            Instruction::Label(kept),
        ]);
    }

    fn closed_form(&mut self, plan: &Plan, left: LabelId) {
        let flag = self.cell("test", SlotType::BOOLEAN, "false".into());
        let passes = self.cell("passes", SlotType::INT32, "0".into());
        let other = self.cell("scratch", SlotType::INT32, "0".into());
        let (zero, one, most) = (self.literal(0), self.literal(1), self.literal(SHIFT_MAX));
        let skip = self.label();
        let index = plan.index;
        self.call(KnownExtern::IntGreaterEqual, index, zero, flag);
        self.jump_unless(flag, skip);
        // Every index of an applied run, and the count of its passes, stays below 32.
        let bounded = if plan.inclusive {
            KnownExtern::IntGreater
        } else {
            KnownExtern::IntGreaterEqual
        };
        self.call(bounded, most, plan.limit, flag);
        self.jump_unless(flag, skip);
        // Also keeps `limit - index` from wrapping.
        self.call(KnownExtern::IntGreater, plan.limit, index, flag);
        self.jump_unless(flag, skip);
        self.call(KnownExtern::IntSub, plan.limit, index, passes);
        if plan.inclusive {
            self.call(KnownExtern::IntAdd, passes, one, passes);
        }
        if let Some(countdown) = plan.countdown {
            self.at_most(passes, countdown, flag);
        }
        self.call(KnownExtern::IntGreater, passes, zero, flag);
        self.jump_unless(flag, skip);
        for (cell, recurrence) in &plan.cells {
            let cell = *cell;
            match *recurrence {
                Recurrence::Gather { buffer, .. } => {
                    self.call(KnownExtern::IntShiftLeft, one, passes, other);
                    self.call(KnownExtern::IntSub, other, one, other);
                    self.call(KnownExtern::IntAnd, buffer, other, other);
                    self.call(KnownExtern::IntShiftLeft, other, index, other);
                    self.call(KnownExtern::IntOr, cell, other, cell);
                }
                Recurrence::Shift(shift) => self.call(shift, cell, passes, cell),
                Recurrence::Linear(Step::Literal(1)) => {
                    self.call(KnownExtern::IntAdd, cell, passes, cell)
                }
                Recurrence::Linear(Step::Literal(-1)) => {
                    self.call(KnownExtern::IntSub, cell, passes, cell)
                }
                Recurrence::Linear(step) => {
                    let step = match step {
                        Step::Literal(value) => self.literal(value),
                        Step::Cell(step) => step,
                    };
                    self.call(KnownExtern::IntMul, passes, step, other);
                    self.call(KnownExtern::IntAdd, cell, other, cell);
                }
            }
        }
        let test = if plan.inclusive {
            KnownExtern::IntGreater
        } else {
            KnownExtern::IntGreaterEqual
        };
        self.call(test, index, plan.limit, flag);
        self.code.extend([
            Instruction::Push(flag),
            Instruction::JumpIfFalse(plan.head),
            Instruction::Jump(left),
            Instruction::Label(skip),
        ]);
    }
}
