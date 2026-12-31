//! Threads an edge into an `Int32` or `Double` test whose outcome the edge already knows.
//!
//! A path that writes a tag literal, such as the presence of a value just read or the undefined of
//! a return, often reaches a join whose straight-line code ends in a test of that tag. The test then
//! runs on every pass, though each such path knows its outcome. An edge on which the outcome is
//! known runs its own copy of the join's straight-line code instead and jumps to the side the test
//! takes; the join keeps its code for the edges that do not know.
//!
//! The test may also be a branch on a boolean cell, such as the result of an inlined call that
//! returns `true` or `false` on each path: an edge that copied a never-written boolean literal
//! into the cell knows which way the branch goes.
//!
//! The test may also order an `Int32` against a literal, such as the `x < 0` that follows a read
//! of a length one path computed as a byte shifted right and another as `-1`: an edge that
//! knows the cell is not negative, or is a literal, knows which way the test goes.
//!
//! What is known at an edge comes from the solver states of `facts::states`: the slots copied
//! from a never-written `Int32` or boolean literal, or from another known slot, and not written
//! since; in `retarget`, a boolean cell a branch on this path already tested; and the slots that hold an `Int32` of zero or more, as a converted byte, an `&` with
//! such a slot, or a right shift of one. An edge is threaded on what the path since the last
//! label knew, and also on what a join of paths knows when the join has no code to copy.
use super::facts::cells::{int_literal, non_negative_cells};
use super::facts::signatures::comparison;
use super::facts::states::{Context, Edges, Invariants, State, after, solve};
use super::facts::{Parts, Unit, effect};
use super::*;
use rayon::prelude::*;
use typeudon_externs::{Comparison, Purity, Scalar};

/// The most instructions a join may run before its test, which bounds the code each threaded edge
/// adds.
const LONGEST_JOIN: usize = 96;

/// What the join's branch tests.
enum Test {
    /// The operands of an `Int32` or `Double` equality or inequality, and whether the branch
    /// falls through when they are equal.
    Equality((SlotId, SlotId), bool),
    /// The operands of an `Int32` ordering, which the branch falls through when it holds.
    Order((SlotId, SlotId), Ordering),
    /// A boolean cell, which the branch falls through when it is true.
    Flag(SlotId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ordering {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Ordering {
    fn of(signature: &str) -> Option<Self> {
        let (scalar, operator) = comparison(signature)?;
        // Why Double too: the orderings only see known whole numbers inside Int32,
        // so no NaN or fraction reaches holds.
        if !matches!(scalar, Scalar::Int32 | Scalar::Double) {
            return None;
        }
        Some(match operator {
            Comparison::LessThan => Self::Less,
            Comparison::LessThanOrEqual => Self::LessEqual,
            Comparison::GreaterThan => Self::Greater,
            Comparison::GreaterThanOrEqual => Self::GreaterEqual,
            _ => return None,
        })
    }

    fn holds(self, left: i32, right: i32) -> bool {
        match self {
            Self::Less => left < right,
            Self::LessEqual => left <= right,
            Self::Greater => left > right,
            Self::GreaterEqual => left >= right,
        }
    }

    /// The result of the test when its left operand is at least zero and the right one is `right`.
    fn against_non_negative(self, right: i32) -> Option<bool> {
        match self {
            Self::Less => (right <= 0).then_some(false),
            Self::LessEqual => (right < 0).then_some(false),
            Self::Greater => (right < 0).then_some(true),
            Self::GreaterEqual => (right <= 0).then_some(true),
        }
    }
}

/// Whether `signature` is an equality or inequality of two `Int32` or two `Double`, and then
/// whether it holds for equal operands.
///
/// Why Double too: as for `Ordering::of`, only known whole numbers reach the comparison.
fn equality(signature: &str) -> Option<bool> {
    let (scalar, operator) = comparison(signature)?;
    if !matches!(scalar, Scalar::Int32 | Scalar::Double) {
        return None;
    }
    match operator {
        Comparison::Equality => Some(true),
        Comparison::Inequality => Some(false),
        _ => None,
    }
}

/// Straight-line code from a label to a test whose result only the test's branch reads.
struct Join {
    /// The copies and library externs before the test, without the labels and jumps between them.
    body: Vec<Instruction>,
    test: Test,
    /// The index of the test's `JumpIfFalse`.
    branch: usize,
    otherwise: LabelId,
}

/// Threads the edges of `unit` whose state decides the test of the join they enter.
pub fn thread(unit: &mut Unit) {
    thread_joins(unit, true);
}

/// `thread` for the edges whose join runs no code before its test, which only retargets jumps.
pub fn retarget(unit: &mut Unit) {
    thread_joins(unit, false);
}

fn thread_joins(unit: &mut Unit, copy_bodies: bool) {
    let constants = unit.constants();
    let code = unit.code();
    let heap = unit.heap();
    let exported = unit.exported();
    let extern_inputs = unit.extern_inputs();
    // Why dense arrays and not maps: a cell number indexes the heap and a label number is below
    // `labels`.
    let invariants = Invariants {
        literals: (0..heap.len())
            .map(|cell| int_literal(heap, &constants, SlotId(cell)))
            .collect(),
        always: non_negative_cells(code, heap, exported, extern_inputs),
        // Why only when nothing is copied: with a tested cell known, copying join bodies too
        // made some programs run more instructions.
        branches: !copy_bodies,
    };
    let mut pushes = vec![0u32; heap.len()];
    let mut positions = vec![usize::MAX; unit.labels()];
    for (index, instruction) in code.iter().enumerate() {
        match instruction {
            Instruction::Push(slot) => pushes[slot.0] = pushes[slot.0].saturating_add(1),
            Instruction::Label(label) => positions[label.0] = index,
            _ => {}
        }
    }
    let boolean = |slot: SlotId| heap[slot.0].ty == SlotType::BOOLEAN;
    let tested_once =
        |slot: SlotId| pushes[slot.0] == 2 && !exported.contains(heap[slot.0].symbol.as_str());
    // Why the joins are found for every label at once: a join reads only the code, and the
    // results are kept in code order, which numbers them.
    let find = |(index, instruction): (usize, &Instruction)| {
        let Instruction::Label(label) = instruction else {
            return None;
        };
        Some((
            *label,
            join_at(code, index, &positions, &tested_once, &boolean)?,
        ))
    };
    let found: Vec<(LabelId, Join)> = if crate::may_fork() {
        code.par_iter().enumerate().filter_map(find).collect()
    } else {
        code.iter().enumerate().filter_map(find).collect()
    };
    let mut joins = Vec::with_capacity(found.len());
    let mut entering = HashMap::<LabelId, usize>::default();
    for (label, join) in found
        .into_iter()
        .filter(|(_, join)| copy_bodies || join.body.is_empty())
    {
        entering.insert(label, joins.len());
        joins.push(join);
    }
    if joins.is_empty() {
        return;
    }
    // Trampolines go after the last instruction, so it must not fall into them.
    let closed = matches!(
        code.last(),
        Some(Instruction::Jump(_) | Instruction::JumpIndirect(_) | Instruction::Return)
    );
    let context = Context {
        extern_inputs,
        tested_once: &tested_once,
        invariants: Some(&invariants),
        heap,
    };
    let graph = unit.graph(false);
    // Why two solves: an edge threaded on what the path since the last label knew copies the join's
    // body and removes its test, which measured as a gain. Threading on what a join of paths
    // knows copies the body into loops and between code that later passes keep together, which
    // measured as a loss unless the join has no body to copy.
    let mut since_label = (*graph).clone();
    for block in 0..since_label.entered.len() {
        if matches!(
            code.get(since_label.bounds[block]),
            Some(Instruction::Label(_))
        ) {
            since_label.entered[block] = true;
        }
    }
    let local = solve(code, &since_label, &context);
    let joined = solve(code, &graph, &context);
    // The outcome on each edge that knows it: (instruction index, join, outcome). A fallthrough
    // edge is recorded at the label it falls into.
    let mut edges: Vec<(usize, usize, bool)> = Vec::new();
    let blocks = graph.entered.len();
    let decide = |join: usize, edge: fn(&Edges) -> &Option<State>, block: usize| {
        edge(&local.edges[block])
            .as_ref()
            .and_then(|state| outcome(&joins[join], state, &invariants, &context))
            .or_else(|| {
                edge(&joined.edges[block])
                    .as_ref()
                    .filter(|_| joins[join].body.is_empty())
                    .and_then(|state| outcome(&joins[join], state, &invariants, &context))
            })
    };
    for block in 0..blocks {
        let end = graph.bounds[block + 1];
        if let Some(Instruction::Jump(label) | Instruction::JumpIfFalse(label)) =
            code[graph.bounds[block]..end].last()
            && let Some(join) = entering.get(label)
            && (closed || joins[*join].body.is_empty())
            && let Some(outcome) = decide(*join, |edges| &edges.taken, block)
        {
            edges.push((end - 1, *join, outcome));
        }
        if block + 1 < blocks
            && let Some(Instruction::Label(label)) = code.get(end)
            && let Some(join) = entering.get(label)
            && let Some(outcome) = decide(*join, |edges| &edges.fall, block)
        {
            edges.push((end, *join, outcome));
        }
    }
    edges.sort_unstable();
    let Parts { code, labels, .. } = unit.edit();
    if edges.is_empty() {
        return;
    }
    let mut fresh = || {
        let label = LabelId(*labels);
        *labels += 1;
        label
    };
    // The side the test falls to needs a label of its own when an edge is threaded to it.
    let mut taken = HashMap::<usize, LabelId>::default();
    let mut added = HashMap::<usize, LabelId>::default();
    let mut redirected = HashMap::<usize, LabelId>::default();
    let mut inserted = HashMap::<usize, Vec<Instruction>>::default();
    let mut trampolines = Vec::<(LabelId, usize, LabelId)>::new();
    let mut trampoline_of = HashMap::<(usize, bool), LabelId>::default();
    let mut folded = HashSet::default();
    for (index, join, outcome) in edges {
        // Literal operands decide the test even on entries the solver did not visit.
        // Share straight-line memory accesses. Copies and scalar computations can
        // still simplify on each incoming path, saving work that a shared join keeps.
        // For the taken side keep threading: a jump in place can leave intervening
        // blocks alive and prevent forwarding along the incoming path.
        let target = &joins[join];
        if outcome
            && let Test::Equality((left, right), _) = target.test
            && invariants.literals[left.0].is_some()
            && invariants.literals[right.0].is_some()
            && !target.body.is_empty()
            && target.body.iter().all(|op| match op {
                Instruction::Push(_) => true,
                Instruction::Extern(name, _) => {
                    let call = effect(name);
                    call.memory == Purity::Reads || call.array_store
                }
                _ => false,
            })
        {
            folded.insert(target.branch);
            continue;
        }
        let destination = if outcome {
            *taken.entry(join).or_insert_with(|| {
                let after = joins[join].branch + 1;
                match code.get(after) {
                    Some(Instruction::Label(label)) => *label,
                    _ => *added.entry(after).or_insert_with(&mut fresh),
                }
            })
        } else {
            joins[join].otherwise
        };
        if matches!(code[index], Instruction::Label(_)) {
            let mut block = joins[join].body.clone();
            block.push(Instruction::Jump(destination));
            inserted.insert(index, block);
        } else if joins[join].body.is_empty() {
            redirected.insert(index, destination);
        } else {
            let label = *trampoline_of.entry((join, outcome)).or_insert_with(|| {
                let label = fresh();
                trampolines.push((label, join, destination));
                label
            });
            redirected.insert(index, label);
        }
    }
    // Why a flag per position: most positions have nothing to insert or redirect, and a hash
    // lookup for each of 460,000 instructions cost more than the rest of the rewrite.
    let mut touched = vec![false; code.len()];
    for index in inserted
        .keys()
        .chain(added.keys())
        .chain(redirected.keys())
        .chain(&folded)
    {
        touched[*index] = true;
    }
    let mut result = Vec::with_capacity(code.len());
    for (index, instruction) in code.drain(..).enumerate() {
        if !touched[index] {
            result.push(instruction);
            continue;
        }
        if folded.contains(&index) {
            // join_at requires three pushes, the comparison and its only reader's
            // push immediately before this branch. No label or edge can enter between them.
            result.truncate(result.len() - 5);
            continue;
        }
        if let Some(block) = inserted.remove(&index) {
            result.extend(block);
        }
        if let Some(label) = added.get(&index) {
            result.push(Instruction::Label(*label));
        }
        result.push(match (instruction, redirected.get(&index)) {
            (Instruction::Jump(_), Some(label)) => Instruction::Jump(*label),
            (Instruction::JumpIfFalse(_), Some(label)) => Instruction::JumpIfFalse(*label),
            (instruction, _) => instruction,
        });
    }
    for (label, join, destination) in trampolines {
        result.push(Instruction::Label(label));
        result.extend(joins[join].body.iter().cloned());
        result.push(Instruction::Jump(destination));
    }
    *code = result;
}

/// The side the join's test takes after an edge whose state is `state`, when its body leaves
/// both operands known.
fn outcome(join: &Join, state: &State, invariants: &Invariants, context: &Context) -> Option<bool> {
    let known = after(&join.body, state.clone(), context);
    let value = |slot| known.int(invariants, slot);
    match join.test {
        Test::Equality((left, right), equal) => Some((value(left)? == value(right)?) == equal),
        // Why only what the path showed, a write or a branch: a branch on a literal cell that
        // nothing wrote or tested is `facts::rules::branch_on_constant` to resolve.
        Test::Flag(flag) => Some(known.flag(flag)? != 0),
        Test::Order((left, right), ordering) => match (value(left), value(right)) {
            (Some(left), Some(right)) => Some(ordering.holds(left, right)),
            (_, Some(right)) if known.not_negative(invariants, left) => {
                ordering.against_non_negative(right)
            }
            _ => None,
        },
    }
}

/// The join whose straight-line code starts at the label at `start`: copies and library externs,
/// through labels and unconditional jumps, then an `Int32` or `Double` test whose result only its branch reads.
fn join_at(
    code: &[Instruction],
    start: usize,
    positions: &[usize],
    tested_once: &impl Fn(SlotId) -> bool,
    boolean: &impl Fn(SlotId) -> bool,
) -> Option<Join> {
    let mut body = Vec::new();
    let mut index = start;
    let mut operands = 0;
    let mut steps = 0;
    loop {
        // Also bounds a chain of jumps that never reaches a test.
        steps += 1;
        if body.len() > LONGEST_JOIN || steps > 2 * LONGEST_JOIN {
            return None;
        }
        match &code[index..] {
            [Instruction::Label(_), ..] => index += 1,
            [Instruction::Jump(label), ..] if operands == 0 => index = positions[label.0],
            [
                Instruction::Push(left),
                Instruction::Push(right),
                Instruction::Push(result),
                Instruction::Extern(signature, 3),
                Instruction::Push(tested),
                Instruction::JumpIfFalse(otherwise),
                ..,
            ] if operands == 0
                && equality(signature).is_some()
                && result == tested
                && tested_once(*result) =>
            {
                return Some(Join {
                    body,
                    test: Test::Equality((*left, *right), equality(signature)?),
                    branch: index + 5,
                    otherwise: *otherwise,
                });
            }
            [
                Instruction::Push(flag),
                Instruction::JumpIfFalse(otherwise),
                ..,
            ] if operands == 0 && boolean(*flag) => {
                return Some(Join {
                    body,
                    test: Test::Flag(*flag),
                    branch: index + 1,
                    otherwise: *otherwise,
                });
            }
            [
                Instruction::Push(left),
                Instruction::Push(right),
                Instruction::Push(result),
                Instruction::Extern(signature, 3),
                Instruction::Push(tested),
                Instruction::JumpIfFalse(otherwise),
                ..,
            ] if operands == 0
                && result == tested
                && tested_once(*result)
                && Ordering::of(signature).is_some() =>
            {
                return Some(Join {
                    body,
                    test: Test::Order((*left, *right), Ordering::of(signature)?),
                    branch: index + 5,
                    otherwise: *otherwise,
                });
            }
            [Instruction::Push(slot), ..] => {
                body.push(Instruction::Push(*slot));
                operands += 1;
                index += 1;
            }
            [Instruction::Copy, ..] if operands == 2 => {
                body.push(Instruction::Copy);
                operands = 0;
                index += 1;
            }
            [Instruction::Extern(signature, count), ..]
                if *count == operands && effect(signature).cannot_run_project_code() =>
            {
                body.push(code[index].clone());
                operands = 0;
                index += 1;
            }
            _ => return None,
        }
    }
}
