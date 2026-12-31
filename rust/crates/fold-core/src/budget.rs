//! Byte budget of one heap, shared by arrays and strings.
//!
//! Slot vectors and their clones are charged before allocation. Arrays pay for
//! backing capacity (including compact arrays at the general value width), object
//! metadata, tracker allowance and lease overhead. The first admitting budget owns
//! the charge for a shared object. Slot/array strings retain the existing
//! conservative per-holder accounting: UTF-16 payload plus the string handle and
//! buffer headers, and each slot's type-name allocation. Unreachable cycles are collected
//! before a charge that would exceed the limit is retried.
//!
//! This is a live managed-heap budget, not a process allocator quota. Excluded, with
//! the bound that justifies it: collector and admission-walk scratch is transient and
//! proportional to the charged arrays it walks (the walk reserves its
//! vectors before building them and fails atomically).
//! Input assembly, VM analysis/cache/replay and allocator overhead beyond the
//! allowance belong to their respective owners.
use std::cell::Cell;
use std::fmt;
use std::rc::Rc;

use crate::collect::collect;
use crate::error::{Error, ErrorKind, Result};
use crate::limits::{ELEMENT_BYTES, MAX_HEAP_BYTES, MAX_HOST_WORK};

pub(crate) struct Budget {
    limit: usize,
    used: Cell<usize>,
    work: Cell<u64>,
}

impl Default for Budget {
    fn default() -> Self {
        Self::new(MAX_HEAP_BYTES)
    }
}

impl Budget {
    pub(crate) fn new(limit: usize) -> Self {
        Self {
            limit,
            used: Cell::new(0),
            work: Cell::new(0),
        }
    }
    /// Bytes that can still be charged.
    pub(crate) fn remaining(&self) -> usize {
        self.limit.saturating_sub(self.used.get())
    }

    /// Count `units` of host work; fails once the heap's total passes `MAX_HOST_WORK`.
    pub(crate) fn charge_work(&self, units: usize) -> Result<()> {
        let total = self.work.get().saturating_add(units as u64);
        self.work.set(total);
        if total > MAX_HOST_WORK {
            return Err(Error::new(ErrorKind::ResourceLimit, "host work limit"));
        }
        Ok(())
    }

    /// Whether nothing is charged.
    pub(crate) fn is_empty(&self) -> bool {
        self.used.get() == 0
    }

    /// Charge `bytes` that no reservation owns; a heap releases them itself.
    pub(crate) fn charge_unowned(&self, bytes: usize) -> Result<()> {
        self.charge(bytes)
    }

    /// Release bytes charged with `charge_unowned`.
    pub(crate) fn release_unowned(&self, bytes: usize) {
        self.used.set(self.used.get().saturating_sub(bytes));
    }

    pub(crate) fn exhausted() -> Error {
        Error::new(ErrorKind::ResourceLimit, "host memory limit (heap bytes)")
    }

    /// Charge `bytes`, collecting unreachable cycles first if they do not fit.
    fn charge(&self, bytes: usize) -> Result<()> {
        if bytes == 0 {
            return Ok(());
        }
        if self.try_charge(bytes).is_ok() {
            return Ok(());
        }
        collect();
        self.try_charge(bytes)
    }

    fn try_charge(&self, bytes: usize) -> Result<()> {
        let used = self
            .used
            .get()
            .checked_add(bytes)
            .filter(|&used| used <= self.limit)
            .ok_or_else(Self::exhausted)?;
        self.used.set(used);
        Ok(())
    }
}

/// Elements charged to a heap's budget, released when the last clone is dropped.
#[derive(Clone)]
pub struct Reservation(Rc<Lease>);

// Include the Rc header and a conservative allocator overhead allowance.
pub(crate) const LEASE_BYTES: usize =
    std::mem::size_of::<Lease>() + 4 * std::mem::size_of::<usize>();

struct Lease {
    budget: Rc<Budget>,
    bytes: Cell<usize>,
}

impl Drop for Lease {
    fn drop(&mut self) {
        let budget = &self.budget.used;
        budget.set(budget.get() - self.bytes.get() - LEASE_BYTES);
    }
}

impl Reservation {
    pub(crate) fn charge(budget: &Rc<Budget>, elements: usize) -> Result<Self> {
        let bytes = elements
            .checked_mul(ELEMENT_BYTES)
            .ok_or_else(Budget::exhausted)?;
        Self::charge_bytes(budget, bytes)
    }

    pub(crate) fn charge_bytes(budget: &Rc<Budget>, bytes: usize) -> Result<Self> {
        budget.charge(
            bytes
                .checked_add(LEASE_BYTES)
                .ok_or_else(Budget::exhausted)?,
        )?;
        Ok(Self(Rc::new(Lease {
            budget: Rc::clone(budget),
            bytes: Cell::new(bytes),
        })))
    }

    pub(crate) fn bytes(&self) -> usize {
        self.0.bytes.get()
    }

    /// Array elements the reservation pays for; bytes added for strings count as well.
    pub fn elements(&self) -> usize {
        self.0.bytes.get() / ELEMENT_BYTES
    }

    /// Charge `bytes` more to the same budget.
    pub(crate) fn grow_bytes(&self, bytes: usize) -> Result<()> {
        self.0.budget.charge(bytes)?;
        self.0.bytes.set(self.0.bytes.get() + bytes);
        Ok(())
    }

    /// Whether another clone of this reservation exists, so it may already pay for
    /// something else.
    pub(crate) fn is_shared(&self) -> bool {
        Rc::strong_count(&self.0) > 1
    }

    /// Replace `old` bytes this reservation holds for strings by `new`; growing can fail.
    pub(crate) fn rebill_bytes(&self, old: usize, new: usize) -> Result<()> {
        if new > old {
            self.grow_bytes(new - old)
        } else {
            let lease = &self.0;
            let back = (old - new).min(lease.bytes.get());
            lease.bytes.set(lease.bytes.get() - back);
            lease.budget.release_unowned(back);
            Ok(())
        }
    }

    /// Charge `elements` more to the same budget.
    pub fn grow(&self, elements: usize) -> Result<()> {
        let bytes = elements
            .checked_mul(ELEMENT_BYTES)
            .ok_or_else(Budget::exhausted)?;
        self.grow_bytes(bytes)
    }

    pub(crate) fn budget(&self) -> &Rc<Budget> {
        &self.0.budget
    }
}

impl fmt::Debug for Reservation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Reservation({})", self.elements())
    }
}
