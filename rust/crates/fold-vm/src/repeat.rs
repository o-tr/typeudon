//! Detection of a run that has come back to a state it was in before.
//!
//! The VM is deterministic and every extern a fold may run is pure, so a run whose program
//! counter, operand stack and heap equal an earlier moment's repeats that stretch forever. Such
//! a run can only end by running out of fuel; reporting it at once leaves every outcome the same
//! and saves the rest of the budget.
//!
//! Why not the alternatives. Cheaper fuel accounting does not help: the cost is the budget
//! itself, tens of millions of instructions of a loop that cannot finish. Hashing the state at
//! every backward jump costs a pass over the heap per iteration and needs a table that grows
//! with the run. A "no observable progress" test needs the VM to know what is observable, which
//! the fold decides only after the run. One saved state, replaced at doubling intervals (Brent's
//! cycle detection), finds any cycle with a bounded copy and no per-step hashing.

use typeudon_fold_core::udon_type::operand_is_fixed;
use typeudon_fold_core::{Heap, HeapSlot, Value};

pub(crate) struct Repeat {
    saved: Option<Saved>,
    /// The step at which the saved state is replaced; doubles each time.
    renew_at: u64,
    /// The step of the last comparison, so that comparing a large heap is amortized over the
    /// steps between attempts.
    compared_at: u64,
}

struct Saved {
    pc: u32,
    stack: Vec<u32>,
    slots: Vec<Option<HeapSlot>>,
    /// Inputs the run may still read; it only shrinks, so equal counts mean equal sets.
    inputs: usize,
}

impl Repeat {
    pub(crate) fn new() -> Self {
        Self {
            saved: None,
            renew_at: 1,
            compared_at: 0,
        }
    }

    /// Records the state before `step` and reports whether it equals the saved one.
    pub(crate) fn repeats(
        &mut self,
        step: u64,
        pc: u32,
        stack: &[u32],
        heap: &Heap,
        inputs: usize,
    ) -> bool {
        if step == self.renew_at {
            self.renew_at *= 2;
            self.compared_at = step;
            // Why no snapshot up to one heap's worth of steps: it is replaced at `2 * step`, and
            // a comparison needs `step + heap.len()` steps, so an earlier snapshot is never compared.
            self.saved = if step > u64::from(heap.len()) {
                snapshot(pc, stack, heap, inputs)
            } else {
                None
            };
            return false;
        }
        let Some(saved) = &self.saved else {
            return false;
        };
        if saved.pc != pc || step - self.compared_at < u64::from(heap.len()) {
            return false;
        }
        self.compared_at = step;
        saved.inputs == inputs
            && saved.stack == stack
            && saved
                .slots
                .iter()
                .enumerate()
                .all(|(index, slot)| same_slot(slot.as_ref(), heap.try_get(index as u32)))
    }
}

/// `None` when a slot holds a value whose equality is not its whole state: an array or a native
/// object is shared by reference and may change behind an equal handle. A run holding one is not
/// checked.
fn snapshot(pc: u32, stack: &[u32], heap: &Heap, inputs: usize) -> Option<Saved> {
    let slots: Vec<Option<HeapSlot>> = (0..heap.len()).map(|i| heap.try_get(i).cloned()).collect();
    slots
        .iter()
        .flatten()
        .all(|slot| plain(&slot.value))
        .then(|| Saved {
            pc,
            stack: stack.to_vec(),
            slots,
            inputs,
        })
}

fn plain(value: &Value) -> bool {
    matches!(value, Value::Null) || operand_is_fixed(value)
}

/// Bitwise equality: `0.0` and `-0.0`, and NaNs, are different states.
fn same_slot(saved: Option<&HeapSlot>, now: Option<&HeapSlot>) -> bool {
    match (saved, now) {
        (None, None) => true,
        (Some(saved), Some(now)) => {
            saved.declared_type == now.declared_type
                && match (&saved.value, &now.value) {
                    (Value::F32(a), Value::F32(b)) => a.to_bits() == b.to_bits(),
                    (Value::F64(a), Value::F64(b)) => a.to_bits() == b.to_bits(),
                    // Preserve the sharing relationships of strings in the fold VM.
                    (Value::String(a), Value::String(b)) => a.ptr_eq(b),
                    (a, b) => plain(b) && a == b,
                }
        }
        _ => false,
    }
}
