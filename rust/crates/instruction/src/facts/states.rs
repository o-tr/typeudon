//! What holds at the start of each block, whichever path reached it: which cells hold the same
//! value through copies, which orderings a passed test showed, and which subtractions are still
//! known.
//!
//! The solver is a worklist over the blocks of the graph without call linking. It is optimistic:
//! a block no predecessor has reached yet is left out of the join, and a join keeps what every
//! reached predecessor agrees on. A block that can be entered from outside starts with nothing.
//! Every fact is dropped when one of its cells is written, and all facts end at an extern that
//! can run project code and at any instruction the solver does not model (the frame operations
//! among them).
//!
//! It also keeps the Doubles that were widened from an integer cell (the twins, for the narrowing
//! that recovers it and the comparison of two of them), the Doubles known to be whole (for
//! `Truncate`) and the truncations that a passed equality test shows whole. With `Invariants` it also keeps the Int32 or boolean literal a cell holds
//! and the cells that hold zero or more, which `known_branches` threads edges on.
//!
//! For `Double` a true `a < b` or `a <= b` also shows that neither is NaN, so `a >= b` and
//! `a > b` are then false. A false test shows nothing, since NaN fails every ordering.
use super::signatures::{comparison, double_comparison, narrowing};
use super::{effect, inputs};
use crate::flow::Graph;
use crate::{HashMap, HeapSlot, Instruction, LabelId, SlotId};
use std::collections::BTreeSet;
use typeudon_externs::KnownExtern;
use typeudon_externs::{Comparison, ExternId, Scalar, Ty};

/// What a test claims, as `x < y` when strict and `x <= y` otherwise.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Claim {
    x: SlotId,
    y: SlotId,
    strict: bool,
}

/// The claim of an ordering extern on its operands `a` and `b`.
fn claim(signature: &str, a: SlotId, b: SlotId) -> Option<Claim> {
    let (scalar, operator) = comparison(signature)?;
    if !matches!(scalar, Scalar::Double | Scalar::Int32) {
        return None;
    }
    let (x, y, strict) = match operator {
        Comparison::LessThan => (a, b, true),
        Comparison::LessThanOrEqual => (a, b, false),
        Comparison::GreaterThan => (b, a, true),
        Comparison::GreaterThanOrEqual => (b, a, false),
        _ => return None,
    };
    Some(Claim { x, y, strict })
}

/// The subtraction `x = a - b` whose three cells have not been written since.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Difference {
    x: SlotId,
    a: SlotId,
    b: SlotId,
}

/// Why bounds on the facts: each write scans them, a state is cloned at every edge, and a path
/// rarely needs more. Dropping a fact is always sound.
const CLAIMS: usize = 8;
const DIFFERENCES: usize = 8;
const COPIES: usize = 32;
const INTS: usize = 32;
/// Why a visit limit: the bounds above drop the oldest fact, which is not monotone, so a loop
/// could keep changing its entry. A block visited this often starts with nothing instead.
const VISITS: u8 = 6;

#[derive(Default, Clone, PartialEq, Debug)]
pub(crate) struct State {
    /// `(cell, root)`: the cell holds what the root holds; a root is never itself a cell here.
    copies: Vec<(SlotId, SlotId)>,
    claims: Vec<Claim>,
    differences: Vec<Difference>,
    /// The Int32 or boolean (0 or 1) a cell was copied from a known value as.
    exact: Vec<(SlotId, i32)>,
    /// The Int32 cells that hold zero or more now.
    non_negative: Vec<SlotId>,
    /// `(double, integer, type)`: the Double was widened from the integer cell, directly or
    /// through copies, and neither was written since. Only an exact widening makes one: a Double
    /// narrowed to an integer may have been `-0`, which widening the integer again would lose.
    twins: Vec<Twin>,
    /// The Doubles that hold a whole number or an infinity now, and not NaN: `Truncate` of one is
    /// itself.
    wholes: Vec<SlotId>,
    /// `(truncated, x)`: `truncated = Truncate(x)`, neither written since. Equal to `x` only when
    /// `x` is whole, so a passed test of the two shows that `x` is.
    truncations: Vec<(SlotId, SlotId)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Twin {
    double: SlotId,
    integer: SlotId,
    ty: Ty,
}

/// What holds for a cell wherever it is read, for the facts about Int32 values.
pub(crate) struct Invariants {
    /// The whole number of a constant cell.
    pub literals: Vec<Option<i32>>,
    /// The cells that hold zero or more wherever the program reads them.
    pub always: Vec<bool>,
    /// Whether a branch on a cell shows the cell's value on either side.
    pub branches: bool,
}

fn same_set<T: PartialEq>(left: &[T], right: &[T]) -> bool {
    left.len() == right.len() && left.iter().all(|item| right.contains(item))
}

impl State {
    fn value(&self, slot: SlotId) -> SlotId {
        self.copies
            .iter()
            .find(|(to, _)| *to == slot)
            .map_or(slot, |(_, root)| *root)
    }

    fn write(&mut self, slot: SlotId) {
        self.copies
            .retain(|(to, root)| *to != slot && *root != slot);
        self.claims
            .retain(|claim| claim.x != slot && claim.y != slot);
        self.differences
            .retain(|d| d.x != slot && d.a != slot && d.b != slot);
        self.exact.retain(|(cell, _)| *cell != slot);
        self.non_negative.retain(|cell| *cell != slot);
        self.twins
            .retain(|twin| twin.double != slot && twin.integer != slot);
        self.wholes.retain(|cell| *cell != slot);
        self.truncations
            .retain(|(truncated, x)| *truncated != slot && *x != slot);
    }

    fn whole(&mut self, cell: SlotId) {
        if !self.wholes.contains(&cell) {
            if self.wholes.len() == COPIES {
                self.wholes.remove(0);
            }
            self.wholes.push(cell);
        }
    }

    fn truncated(&mut self, truncated: SlotId, x: SlotId) {
        if self.truncations.len() == CLAIMS {
            self.truncations.remove(0);
        }
        self.truncations.push((truncated, x));
    }

    fn twin(&self, double: SlotId) -> Option<Twin> {
        self.twins
            .iter()
            .find(|twin| twin.double == double)
            .copied()
    }

    fn widened(&mut self, double: SlotId, integer: SlotId, ty: Ty) {
        if self.twins.len() == COPIES {
            self.twins.remove(0);
        }
        self.twins.push(Twin {
            double,
            integer,
            ty,
        });
    }

    /// The Int32 the cell holds: what a path copied into it, or its literal.
    pub(crate) fn int(&self, invariants: &Invariants, slot: SlotId) -> Option<i32> {
        self.flag(slot).or(invariants.literals[slot.0])
    }

    /// The value a path copied into the cell, not its literal.
    pub(crate) fn flag(&self, slot: SlotId) -> Option<i32> {
        self.exact
            .iter()
            .find(|(cell, _)| *cell == slot)
            .map(|(_, value)| *value)
    }

    pub(crate) fn not_negative(&self, invariants: &Invariants, slot: SlotId) -> bool {
        invariants.always[slot.0]
            || self.non_negative.contains(&slot)
            || self.int(invariants, slot).is_some_and(|value| value >= 0)
    }

    fn know_int(&mut self, slot: SlotId, value: i32) {
        if self.exact.len() == INTS {
            self.exact.remove(0);
        }
        self.exact.push((slot, value));
    }

    fn know_non_negative(&mut self, slot: SlotId) {
        if self.non_negative.len() == INTS {
            self.non_negative.remove(0);
        }
        self.non_negative.push(slot);
    }

    fn copy(&mut self, from: SlotId, to: SlotId) {
        let value = self.value(from);
        self.write(to);
        if value != to {
            if self.copies.len() == COPIES {
                self.copies.remove(0);
            }
            self.copies.push((to, value));
        }
    }

    /// The `b` of a known `x = a - b` for the operands of `a - x`.
    fn subtrahend(&self, a: SlotId, x: SlotId) -> Option<SlotId> {
        let (a, x) = (self.value(a), self.value(x));
        self.differences
            .iter()
            .find(|d| d.a == a && d.x == x)
            .map(|d| d.b)
    }

    fn subtract(&mut self, a: SlotId, b: SlotId, x: SlotId) {
        let (a, b) = (self.value(a), self.value(b));
        self.write(x);
        if x != a && x != b {
            if self.differences.len() == DIFFERENCES {
                self.differences.remove(0);
            }
            self.differences.push(Difference { x, a, b });
        }
    }

    fn show(&mut self, claim: Claim) {
        if self.claims.len() == CLAIMS {
            self.claims.remove(0);
        }
        self.claims.push(claim);
    }

    /// Whether a fact decides `claim`, and which way: `x < y` shows `x < y` and `x <= y`, and
    /// `x <= y` shows only the latter; a reversed fact refutes the claim unless both allow
    /// equality, since `y <= x` and `x <= y` both hold when the two are equal.
    fn decide(&self, claim: Claim) -> Option<bool> {
        self.claims.iter().find_map(|fact| {
            if fact.x == claim.x && fact.y == claim.y && (fact.strict || !claim.strict) {
                Some(true)
            } else if fact.x == claim.y && fact.y == claim.x && (fact.strict || claim.strict) {
                Some(false)
            } else {
                None
            }
        })
    }

    fn clear(&mut self) {
        self.copies.clear();
        self.claims.clear();
        self.differences.clear();
        self.exact.clear();
        self.non_negative.clear();
        self.twins.clear();
        self.wholes.clear();
        self.truncations.clear();
    }

    fn meet(&self, other: &State) -> State {
        State {
            copies: self
                .copies
                .iter()
                .filter(|fact| other.copies.contains(fact))
                .copied()
                .collect(),
            claims: self
                .claims
                .iter()
                .filter(|fact| other.claims.contains(fact))
                .copied()
                .collect(),
            differences: self
                .differences
                .iter()
                .filter(|fact| other.differences.contains(fact))
                .copied()
                .collect(),
            exact: self
                .exact
                .iter()
                .filter(|fact| other.exact.contains(fact))
                .copied()
                .collect(),
            non_negative: self
                .non_negative
                .iter()
                .filter(|cell| other.non_negative.contains(cell))
                .copied()
                .collect(),
            twins: self
                .twins
                .iter()
                .filter(|twin| other.twins.contains(twin))
                .copied()
                .collect(),
            wholes: self
                .wholes
                .iter()
                .filter(|cell| other.wholes.contains(cell))
                .copied()
                .collect(),
            truncations: self
                .truncations
                .iter()
                .filter(|pair| other.truncations.contains(pair))
                .copied()
                .collect(),
        }
    }

    fn same(&self, other: &State) -> bool {
        same_set(&self.copies, &other.copies)
            && same_set(&self.claims, &other.claims)
            && same_set(&self.differences, &other.differences)
            && same_set(&self.exact, &other.exact)
            && same_set(&self.non_negative, &other.non_negative)
            && same_set(&self.twins, &other.twins)
            && same_set(&self.wholes, &other.wholes)
            && same_set(&self.truncations, &other.truncations)
    }
}

/// A test the state in front of it decides: the index of its first push, and the label its
/// branch jumps to when the test is false (none when it is true and the branch falls through).
pub(crate) struct Decided {
    pub start: usize,
    pub jump: Option<LabelId>,
}

/// An `a - x` whose value is a cell that already holds it: the index of its first push, the
/// cell, and the result.
pub(crate) struct Folded {
    pub start: usize,
    pub source: SlotId,
    pub result: SlotId,
}

/// A narrowing of a Double whose integer cell holds the same number: the index of its extern,
/// the integer cell, and, when the result is an Int32 narrowed from a byte, that the byte is
/// converted to Int32 instead of copied.
pub(crate) struct Narrowed {
    pub at: usize,
    pub source: SlotId,
    pub from_byte: bool,
}

/// A `Truncate` of a Double that is whole: the index of its extern; it becomes a copy.
pub(crate) struct Truncated {
    pub at: usize,
}

/// A Double comparison of two cells that were widened from Int32 cells: the index of its extern,
/// the two integer cells, and the Int32 comparison that replaces it.
pub(crate) struct Retyped {
    pub at: usize,
    pub left: SlotId,
    pub right: SlotId,
    pub signature: String,
}

#[derive(Default)]
pub(crate) struct Found {
    pub truncated: Vec<Truncated>,
    pub retyped: Vec<Retyped>,
    pub decided: Vec<Decided>,
    pub folded: Vec<Folded>,
    pub narrowed: Vec<Narrowed>,
}

/// The states of a block's two outgoing edges: the one into the next block, and the one into the
/// block its jump names.
#[derive(Default, Clone)]
pub(crate) struct Edges {
    pub fall: Option<State>,
    pub taken: Option<State>,
}

/// The solved program: the state at the start of every block (`None` for one nothing reaches)
/// and at the end of each of its edges.
pub(crate) struct Solved {
    pub entry: Vec<Option<State>>,
    pub edges: Vec<Edges>,
}

/// What the rules of this module need to know about the program around a block.
pub(crate) struct Context<'a> {
    pub extern_inputs: &'a HashMap<String, usize>,
    /// Whether a cell is read by nothing but the one branch that tests it.
    pub tested_once: &'a dyn Fn(SlotId) -> bool,
    /// The facts about Int32 values to keep, if any rule reads them.
    pub invariants: Option<&'a Invariants>,
    pub heap: &'a [HeapSlot],
}

/// The Int32 comparison that gives the result of the Double comparison `signature` of `a` and `b`
/// when both were widened from Int32 cells that still hold the same numbers: every such Double is
/// an exact integer, so the orderings and the equality agree.
fn retype(
    state: &State,
    signature: &str,
    a: SlotId,
    b: SlotId,
    heap: &[HeapSlot],
) -> Option<(SlotId, SlotId, String)> {
    let operator = double_comparison(signature)?;
    let int = |double| {
        state
            .twin(double)
            .filter(|twin| twin.ty == Ty::INT32 && heap[twin.integer.0].ty.ty() == Some(twin.ty))
    };
    let (left, right) = (int(a)?, int(b)?);
    Some((
        left.integer,
        right.integer,
        ExternId::operator(
            operator.operator(),
            Scalar::Int32,
            Scalar::Int32,
            Scalar::Boolean,
        )
        .signature(),
    ))
}

/// Runs the instructions of `code[range]` over `state` and returns the states of the block's
/// outgoing edges; with `found`, also what the state decides.
fn transfer(
    code: &[Instruction],
    range: std::ops::Range<usize>,
    mut state: State,
    context: &Context,
    mut found: Option<&mut Found>,
) -> Edges {
    let mut edges = Edges::default();
    let mut ends_in_jump = false;
    let mut operands = Vec::<SlotId>::new();
    let mut index = range.start;
    while index < range.end {
        if let [
            Instruction::Push(a),
            Instruction::Push(b),
            Instruction::Push(result),
            Instruction::Extern(signature, 3),
            Instruction::Push(tested),
            Instruction::JumpIfFalse(otherwise),
            ..,
        ] = &code[index..range.end]
            && operands.is_empty()
            && result == tested
            && let claim = claim(signature, state.value(*a), state.value(*b))
            && (claim.is_some() || double_comparison(signature).is_some())
        {
            let decided = claim.and_then(|claim| state.decide(claim));
            if let Some(found) = found.as_deref_mut() {
                if let Some(holds) = decided
                    && (context.tested_once)(*result)
                {
                    found.decided.push(Decided {
                        start: index,
                        jump: (!holds).then_some(*otherwise),
                    });
                } else if let Some((left, right, signature)) =
                    retype(&state, signature, *a, *b, context.heap)
                {
                    found.retyped.push(Retyped {
                        at: index + 3,
                        left,
                        right,
                        signature,
                    });
                }
            }
            // A passed test of `Truncate(x)` and `x` shows that `x` is whole.
            let whole = (double_comparison(signature) == Some(Comparison::Equality))
                .then(|| {
                    state
                        .truncations
                        .iter()
                        .find(|(truncated, x)| (truncated, x) == (a, b) || (truncated, x) == (b, a))
                        .map(|(_, x)| *x)
                })
                .flatten();
            state.write(*result);
            edges.taken = Some(state.clone());
            if let Some(claim) = claim {
                state.show(claim);
            }
            if let Some(x) = whole {
                state.whole(x);
            }
            edges.fall = Some(state);
            return edges;
        }
        match &code[index] {
            Instruction::Push(slot) => operands.push(*slot),
            Instruction::Copy => {
                if let [from, to] = operands[..] {
                    let known = context.invariants.map(|invariants| {
                        (
                            state.int(invariants, from),
                            state.not_negative(invariants, from),
                        )
                    });
                    let twin = state.twin(from);
                    let whole = state.wholes.contains(&from);
                    state.copy(from, to);
                    if whole {
                        state.whole(to);
                    }
                    if let Some(twin) = twin
                        && context.heap[from.0].ty == context.heap[to.0].ty
                        && twin.integer != to
                    {
                        state.widened(to, twin.integer, twin.ty);
                    }
                    if let Some((value, non_negative)) = known {
                        if let Some(value) = value {
                            state.know_int(to, value);
                        }
                        if non_negative {
                            state.know_non_negative(to);
                        }
                    }
                } else {
                    state.clear();
                }
                operands.clear();
            }
            Instruction::Extern(signature, 3)
                if signature == KnownExtern::IntSub.signature() && operands.len() == 3 =>
            {
                let [a, b, x] = operands[..] else {
                    unreachable!("three operands")
                };
                match state.subtrahend(a, b) {
                    Some(subtrahend) => {
                        if let Some(found) = found.as_deref_mut() {
                            found.folded.push(Folded {
                                start: index - 3,
                                source: subtrahend,
                                result: x,
                            });
                        }
                        state.copy(subtrahend, x);
                    }
                    None => state.subtract(a, b, x),
                }
                operands.clear();
            }
            Instruction::Extern(signature, count)
                if effect(signature).cannot_run_project_code() =>
            {
                let read = inputs(context.extern_inputs, signature, *count);
                if let Some(found) = found.as_deref_mut()
                    && let [input, output] = operands[..]
                    && let Some(twin) = state.twin(input)
                {
                    let ty = context.heap[output.0].ty.ty();
                    if narrowing(signature) == Some(twin.ty) && ty == Some(twin.ty) {
                        found.narrowed.push(Narrowed {
                            at: index,
                            source: twin.integer,
                            from_byte: false,
                        });
                    } else if signature == KnownExtern::DoubleToInt.signature()
                        && ty == Some(Ty::INT32)
                        && twin.ty == Ty::Scalar(Scalar::Byte)
                        && context.heap[twin.integer.0].ty.ty() == Some(twin.ty)
                    {
                        found.narrowed.push(Narrowed {
                            at: index,
                            source: twin.integer,
                            from_byte: true,
                        });
                    }
                }
                if let Some(found) = found.as_deref_mut() {
                    if signature == KnownExtern::Truncate.signature()
                        && let [input, _] = operands[..]
                        && state.wholes.contains(&input)
                    {
                        found.truncated.push(Truncated { at: index });
                    } else if let [a, b, _] = operands[..]
                        && let Some((left, right, signature)) =
                            retype(&state, signature, a, b, context.heap)
                    {
                        found.retyped.push(Retyped {
                            at: index,
                            left,
                            right,
                            signature,
                        });
                    }
                }
                let truncation = match operands[..] {
                    [input, output]
                        if signature == KnownExtern::Truncate.signature() && input != output =>
                    {
                        Some((input, output, state.wholes.contains(&input)))
                    }
                    _ => None,
                };
                let widening = match operands[..] {
                    [input, output] if input != output => {
                        effect(signature).widening.map(|ty| (input, output, ty))
                    }
                    _ => None,
                };
                // Why before the outputs are written: `x = x & 15` reads the cell it writes.
                let non_negative = context.invariants.is_some_and(|invariants| {
                    *count == read + 1
                        && match signature.known() {
                            Some(KnownExtern::ByteToInt) | Some(KnownExtern::WordToInt) => true,
                            // A mask of zero or more leaves no sign bit, whatever it masks.
                            Some(KnownExtern::IntAnd) => operands[..read]
                                .iter()
                                .any(|slot| state.not_negative(invariants, *slot)),
                            Some(KnownExtern::IntShiftRight) => {
                                state.not_negative(invariants, operands[0])
                            }
                            // Why not the operands: the range proof of the source bounds the sum
                            // itself, so it holds although a wrapping sum of two such cells
                            // would not.
                            Some(KnownExtern::IntAdd) => signature.is_non_negative(),
                            _ => false,
                        }
                });
                for output in &operands[read..] {
                    state.write(*output);
                }
                if non_negative {
                    state.know_non_negative(operands[read]);
                }
                if let Some((input, output, ty)) = widening {
                    state.widened(output, input, ty);
                    state.whole(output);
                }
                if let Some((input, output, whole)) = truncation {
                    if whole {
                        state.whole(output);
                    } else {
                        state.truncated(output, input);
                    }
                }
                operands.clear();
            }
            Instruction::JumpIfFalse(_) => {
                let mut taken = state.clone();
                // The branch itself shows the value of a cell it tests, on either side.
                if context
                    .invariants
                    .is_some_and(|invariants| invariants.branches)
                    && let [flag] = operands[..]
                    && state.flag(flag).is_none()
                {
                    taken.know_int(flag, 0);
                    state.know_int(flag, 1);
                }
                edges.taken = Some(taken);
                edges.fall = Some(state);
                return edges;
            }
            Instruction::Jump(_) => {
                edges.taken = Some(state.clone());
                ends_in_jump = true;
                break;
            }
            Instruction::JumpIndirect(_) | Instruction::Return => {
                ends_in_jump = true;
                break;
            }
            Instruction::Label(_) => operands.clear(),
            _ => {
                state.clear();
                operands.clear();
            }
        }
        index += 1;
    }
    if !ends_in_jump {
        edges.fall = Some(state);
    }
    edges
}

/// The most predecessors a join meets afresh each time; a wider one keeps its meets in a tree.
const DIRECT: usize = 8;

/// The meet of two states, either of which may not be reached yet.
fn combine(left: Option<&State>, right: Option<&State>) -> Option<State> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.meet(right)),
        (one, other) => one.or(other).cloned(),
    }
}

/// What the edges from `predecessor` bring to `block`.
fn brought(
    block: usize,
    predecessor: usize,
    taken: &[Option<usize>],
    out: &[Edges],
) -> Option<State> {
    let edges = &out[predecessor];
    let from_taken = (taken[predecessor] == Some(block))
        .then_some(edges.taken.as_ref())
        .flatten();
    let from_fall = (predecessor + 1 == block)
        .then_some(edges.fall.as_ref())
        .flatten();
    combine(from_taken, from_fall)
}

/// The meets of a wide join, so that a changed predecessor costs the path above it and not every
/// predecessor again. A node keeps the order of its left side, so the root is the state that
/// meeting the predecessors one after the other gives, whether a predecessor's facts got weaker
/// or stronger.
struct Join {
    /// A full binary tree: the root at 1, the predecessor at position `i` at `leaves + i`.
    nodes: Vec<Option<State>>,
    leaves: usize,
    /// The positions whose predecessor changed since the root was read.
    changed: Vec<usize>,
}

impl Join {
    fn new(predecessors: usize) -> Self {
        let leaves = predecessors.next_power_of_two();
        Self {
            nodes: vec![None; 2 * leaves],
            leaves,
            changed: Vec::new(),
        }
    }

    /// Stores what the changed predecessors bring and meets each node above them once, a level at
    /// a time, so that predecessors that changed together cost no more than one pass over them.
    fn update(&mut self, changed: impl IntoIterator<Item = (usize, Option<State>)>) {
        let mut level = Vec::new();
        for (position, state) in changed {
            self.nodes[self.leaves + position] = state;
            level.push((self.leaves + position) / 2);
        }
        while level.first().is_some_and(|&node| node > 0) {
            level.sort_unstable();
            level.dedup();
            for node in &mut level {
                self.nodes[*node] = combine(
                    self.nodes[2 * *node].as_ref(),
                    self.nodes[2 * *node + 1].as_ref(),
                );
                *node /= 2;
            }
        }
    }
}

/// The state at the start of every block of `graph` (`None` for one nothing reaches).
pub(crate) fn solve(code: &[Instruction], graph: &Graph, context: &Context) -> Solved {
    let blocks = graph.entered.len();
    let mut block_of = HashMap::<LabelId, usize>::default();
    for (block, start) in graph.bounds[..blocks].iter().enumerate() {
        if let Some(Instruction::Label(label)) = code.get(*start) {
            block_of.insert(*label, block);
        }
    }
    let taken: Vec<Option<usize>> = (0..blocks)
        .map(
            |block| match code[graph.bounds[block]..graph.bounds[block + 1]].last() {
                Some(Instruction::Jump(label) | Instruction::JumpIfFalse(label)) => {
                    block_of.get(label).copied()
                }
                _ => None,
            },
        )
        .collect();
    let mut joins: HashMap<usize, Join> = HashMap::default();
    // For each block, the wide joins it is a predecessor of and its position in each.
    let mut feeds: Vec<Vec<(usize, usize)>> = vec![Vec::new(); blocks];
    for (block, predecessors) in graph.predecessors[..blocks].iter().enumerate() {
        if predecessors.len() > DIRECT {
            joins.insert(block, Join::new(predecessors.len()));
            for (position, &predecessor) in predecessors.iter().enumerate() {
                feeds[predecessor].push((block, position));
            }
        }
    }
    let mut entry: Vec<Option<State>> = vec![None; blocks];
    let mut out: Vec<Edges> = vec![Edges::default(); blocks];
    let mut visits = vec![0u8; blocks];
    let mut queued: Vec<bool> = graph.entered[..blocks].to_vec();
    // Lowest block first: blocks are laid out in code order, so a join sits after its forward
    // predecessors and is met once they have settled. A first-in first-out queue re-meets all
    // predecessors of a switch's end block after every case, which is quadratic in its width.
    let mut queue: BTreeSet<usize> = (0..blocks).filter(|block| queued[*block]).collect();
    while let Some(block) = queue.pop_first() {
        queued[block] = false;
        let joined = if graph.entered[block] || visits[block] >= VISITS {
            Some(State::default())
        } else if let Some(join) = joins.get_mut(&block) {
            let mut changed = std::mem::take(&mut join.changed);
            changed.sort_unstable();
            changed.dedup();
            join.update(changed.into_iter().map(|position| {
                let predecessor = graph.predecessors[block][position];
                (position, brought(block, predecessor, &taken, &out))
            }));
            join.nodes[1].clone()
        } else {
            graph.predecessors[block]
                .iter()
                .fold(None, |joined, &predecessor| {
                    let state = brought(block, predecessor, &taken, &out);
                    combine(joined.as_ref(), state.as_ref())
                })
        };
        let Some(joined) = joined else { continue };
        if entry[block].as_ref().is_some_and(|old| old.same(&joined)) {
            continue;
        }
        visits[block] += 1;
        out[block] = transfer(
            code,
            graph.bounds[block]..graph.bounds[block + 1],
            joined.clone(),
            context,
            None,
        );
        entry[block] = Some(joined);
        for &(join, position) in &feeds[block] {
            if let Some(join) = joins.get_mut(&join) {
                join.changed.push(position);
            }
        }
        for &successor in &graph.successors[block] {
            if !queued[successor] {
                queued[successor] = true;
                queue.insert(successor);
            }
        }
    }
    Solved { entry, edges: out }
}

/// What the solved states decide, by block.
pub(crate) fn find(
    code: &[Instruction],
    graph: &Graph,
    solved: Solved,
    context: &Context,
) -> Found {
    let mut found = Found::default();
    for (block, state) in solved.entry.into_iter().enumerate() {
        if let Some(state) = state {
            transfer(
                code,
                graph.bounds[block]..graph.bounds[block + 1],
                state,
                context,
                Some(&mut found),
            );
        }
    }
    found
}

/// The state after the straight-line `body` (copies and externs, no jumps) runs from `state`.
pub(crate) fn after(body: &[Instruction], state: State, context: &Context) -> State {
    transfer(body, 0..body.len(), state, context, None)
        .fall
        .unwrap_or_default()
}
