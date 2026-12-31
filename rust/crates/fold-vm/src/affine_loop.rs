//! A bounded proof of a repeating control-flow trace, not a new execution budget.
//! One traversal proposes affine values at the loop header. A second traversal
//! proves the proposed recurrence, every branch outcome and every intermediate
//! arithmetic result for all iterations that the remaining fuel can reach.
//! Doubt (including a possible wrap or inexact float operation) leaves the VM
//! to execute normally.

use crate::machine::{Instruction, Program};
use crate::managed::Machine;
use std::collections::HashMap;
use typeudon_fold_core::{Heap, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Self::I32 => "System.Int32",
            Self::U32 => "System.UInt32",
            Self::I64 => "System.Int64",
            Self::U64 => "System.UInt64",
            Self::F32 => "System.Single",
            Self::F64 => "System.Double",
        }
    }

    fn bounds(self) -> (i128, i128) {
        match self {
            Self::I32 => (i32::MIN.into(), i32::MAX.into()),
            Self::U32 => (0, u32::MAX.into()),
            Self::I64 => (i64::MIN.into(), i64::MAX.into()),
            Self::U64 => (0, u64::MAX.into()),
            // All integers in these closed intervals are exactly representable.
            Self::F32 => (-(1 << 24), 1 << 24),
            Self::F64 => (-(1 << 53), 1 << 53),
        }
    }

    fn contains(self, n: i128) -> bool {
        let (min, max) = self.bounds();
        (min..=max).contains(&n)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
}

/// The arithmetic or comparison a host declares for an extern whose implementation has exactly
/// these semantics. An arbitrary extern with a similar signature is not sufficient evidence.
#[derive(Clone, Copy)]
pub struct Operation(Kind, Op);

impl Operation {
    pub fn new(kind: Kind, op: Op) -> Self {
        Self(kind, op)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Affine {
    Number { kind: Kind, base: i128, delta: i128 },
    Bool(bool),
}

impl Affine {
    fn initial(heap: &Heap, slot: u32) -> Option<Self> {
        let held = heap.get_ref(slot).ok()?;
        if held.declared_type.opaque {
            return None;
        }
        let (kind, base) = match held.value {
            Value::I32(n) => (Kind::I32, n.into()),
            Value::U32(n) => (Kind::U32, n.into()),
            Value::I64(n) => (Kind::I64, n.into()),
            Value::U64(n) => (Kind::U64, n.into()),
            Value::F32(n) if exact_float(f64::from(n), Kind::F32) => (Kind::F32, n as i128),
            Value::F64(n) if exact_float(n, Kind::F64) => (Kind::F64, n as i128),
            Value::Bool(b) if held.declared_type.name.as_ref() == "System.Boolean" => {
                return Some(Self::Bool(b));
            }
            _ => return None,
        };
        (held.declared_type.name.as_ref() == kind.name()).then_some(Self::Number {
            kind,
            base,
            delta: 0,
        })
    }

    fn number(self, expected: Kind) -> Option<(i128, i128)> {
        match self {
            Self::Number { kind, base, delta } if kind == expected => Some((base, delta)),
            _ => None,
        }
    }

    fn valid(self, last: i128) -> bool {
        match self {
            Self::Number { kind, base, delta } => {
                kind.contains(base) && endpoint(base, delta, last).is_some_and(|n| kind.contains(n))
            }
            Self::Bool(_) => true,
        }
    }

    fn advance(self) -> Option<Self> {
        match self {
            Self::Number { kind, base, delta } => Some(Self::Number {
                kind,
                base: base.checked_add(delta)?,
                delta,
            }),
            _ => Some(self),
        }
    }

    fn same_kind(self, other: Self) -> bool {
        match (self, other) {
            (Self::Bool(_), Self::Bool(_)) => true,
            (Self::Number { kind: a, .. }, Self::Number { kind: b, .. }) => a == b,
            _ => false,
        }
    }
}

fn exact_float(n: f64, kind: Kind) -> bool {
    // Exclude -0, NaN, infinities and fractional values rather than reasoning
    // about their IEEE state. Integral + and - within the bounds are exact.
    n.is_finite()
        && n.fract() == 0.0
        && !(n == 0.0 && n.is_sign_negative())
        && kind.contains(n as i128)
}

fn endpoint(base: i128, delta: i128, last: i128) -> Option<i128> {
    base.checked_add(delta.checked_mul(last)?)
}

fn calculate(Operation(kind, op): Operation, a: Affine, b: Affine, last: i128) -> Option<Affine> {
    let (a, da) = a.number(kind)?;
    let (b, db) = b.number(kind)?;
    let (base, delta) = match op {
        Op::Add => (a.checked_add(b)?, da.checked_add(db)?),
        _ => (a.checked_sub(b)?, da.checked_sub(db)?),
    };
    if matches!(op, Op::Add | Op::Sub) {
        let value = Affine::Number { kind, base, delta };
        return value.valid(last).then_some(value);
    }
    // The difference is affine, so equal signs at both endpoints imply the
    // corresponding comparison stays constant over the whole interval.
    let end = endpoint(base, delta, last)?;
    let test = |n: i128| match op {
        Op::Less => n < 0,
        Op::LessEqual => n <= 0,
        Op::Greater => n > 0,
        Op::GreaterEqual => n >= 0,
        Op::Equal => n == 0,
        Op::NotEqual => n != 0,
        _ => unreachable!(),
    };
    let result = test(base);
    if matches!(op, Op::Equal | Op::NotEqual) && base.signum() != end.signum() {
        return None;
    }
    (result == test(end)).then_some(Affine::Bool(result))
}

// Limit analysis effort, not evaluation: larger traces use the original VM.
const MAX_TRACE: u64 = 256;

struct Trace<'a, S, O> {
    machine: &'a Machine,
    program: &'a Program,
    slot_allowed: S,
    operation: O,
}

impl<S: Fn(u32) -> bool, O: Fn(u32) -> Option<Operation>> Trace<'_, S, O> {
    fn traverse(
        &self,
        seeds: &HashMap<u32, Affine>,
        last: i128,
    ) -> Option<(u64, HashMap<u32, Affine>)> {
        let mut pc = self.machine.pc;
        let mut stack = Vec::new();
        let mut writes = HashMap::new();
        let read = |writes: &HashMap<u32, Affine>, slot| {
            let value = writes
                .get(&slot)
                .or_else(|| seeds.get(&slot))
                .copied()
                .or_else(|| Affine::initial(&self.machine.heap, slot))?;
            value.valid(last).then_some(value)
        };
        for steps in 1..=MAX_TRACE {
            let instruction = self.program.instruction_at(pc)?;
            pc = match instruction.instruction {
                Instruction::Push(slot) if (self.slot_allowed)(slot) => {
                    stack.push(slot);
                    instruction.next?
                }
                Instruction::Copy => {
                    let dest = stack.pop()?;
                    let source = read(&writes, stack.pop()?)?;
                    if !source.same_kind(read(&writes, dest)?) {
                        return None;
                    }
                    writes.insert(dest, source);
                    instruction.next?
                }
                Instruction::Extern(slot) => {
                    let operation = (self.operation)(slot)?;
                    let dest = stack.pop()?;
                    let b = read(&writes, stack.pop()?)?;
                    let a = read(&writes, stack.pop()?)?;
                    let result = calculate(operation, a, b, last)?;
                    if !result.same_kind(read(&writes, dest)?) {
                        return None;
                    }
                    writes.insert(dest, result);
                    instruction.next?
                }
                Instruction::Jump(target) => target,
                Instruction::JumpIfFalse(target) => {
                    let Affine::Bool(condition) = read(&writes, stack.pop()?)? else {
                        return None;
                    };
                    if condition { instruction.next? } else { target }
                }
                Instruction::Nop | Instruction::Annotation(_) => instruction.next?,
                _ => return None,
            };
            if pc == self.machine.pc {
                return stack.is_empty().then_some((steps, writes));
            }
        }
        None
    }
}

/// A proof that the remaining budget cannot reach any instruction outside
/// this trace. It does not claim that the loop diverges forever.
pub(crate) fn exhausts_fuel(
    machine: &Machine,
    program: &Program,
    remaining: u64,
    slot_allowed: impl Fn(u32) -> bool,
    operation: impl Fn(u32) -> Option<Operation>,
) -> bool {
    fn prove<S: Fn(u32) -> bool, O: Fn(u32) -> Option<Operation>>(
        trace: Trace<'_, S, O>,
        remaining: u64,
    ) -> Option<()> {
        let (steps, first) = trace.traverse(&HashMap::new(), 0)?;
        let last = i128::from(remaining.div_ceil(steps).checked_sub(1)?);
        let mut seeds = HashMap::new();
        let mut changing = false;
        for (slot, after) in first {
            let before = Affine::initial(&trace.machine.heap, slot)?;
            let seed = match (before, after) {
                (Affine::Number { kind, base, .. }, Affine::Number { base: next, .. }) => {
                    let delta = next.checked_sub(base)?;
                    changing |= delta != 0;
                    Affine::Number { kind, base, delta }
                }
                (a, b) if a == b => a,
                _ => return None,
            };
            seeds.insert(slot, seed);
        }
        // The existing repeat detector handles an unchanged state. Do not
        // replace that outcome (or its accounting) with a fuel failure.
        if !changing {
            return None;
        }
        let (actual_steps, final_state) = trace.traverse(&seeds, last)?;
        if actual_steps != steps || final_state.len() != seeds.len() {
            return None;
        }
        for (slot, seed) in seeds {
            if final_state.get(&slot).copied()? != seed.advance()? {
                return None;
            }
        }
        Some(())
    }
    machine.stack.is_empty()
        && prove(
            Trace {
                machine,
                program,
                slot_allowed,
                operation,
            },
            remaining,
        )
        .is_some()
}
