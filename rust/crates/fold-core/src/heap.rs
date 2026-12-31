//! The heap of one program: a fixed number of slots, each holding a value and the .NET
//! type it is declared as.
//!
//! The declared type moves with the value. This is a design choice of the fold engine, not a
//! documented Udon behaviour: a copy gives the destination the source's type, and an extern result
//! gives its slot the extern's declared type, whatever the slot held before. Writes therefore replace
//! the type instead of checking against it.
use std::fmt;
use std::rc::Rc;

use crate::budget::{Budget, Reservation};
use crate::containers::{Array, admit_with};
use crate::error::{Error, ErrorKind, Result};
use crate::limits::{SLOT_BYTES, TYPE_NAME_HEADER_BYTES, string_charge};
use crate::value::Value;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDescriptor {
    /// The .NET type name, such as `System.Int32[]`.
    pub name: Rc<str>,
    /// The host has no model of this type's values; operations on the slot are refused.
    pub opaque: bool,
}

impl TypeDescriptor {
    pub fn opaque(name: impl Into<Rc<str>>) -> Self {
        Self {
            name: name.into(),
            opaque: true,
        }
    }
}

impl From<&str> for TypeDescriptor {
    fn from(name: &str) -> Self {
        Self {
            name: name.into(),
            opaque: false,
        }
    }
}

impl From<String> for TypeDescriptor {
    fn from(name: String) -> Self {
        Self::from(Rc::<str>::from(name))
    }
}

impl From<Rc<str>> for TypeDescriptor {
    fn from(name: Rc<str>) -> Self {
        Self {
            name,
            opaque: false,
        }
    }
}

impl From<&String> for TypeDescriptor {
    fn from(name: &String) -> Self {
        name.as_str().into()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct HeapSlot {
    pub value: Value,
    pub declared_type: TypeDescriptor,
}

pub struct Heap {
    slots: Vec<Option<HeapSlot>>,
    budget: Rc<Budget>,
    /// Bytes charged to the budget for the strings the slots hold. A string several
    /// slots share is charged once per slot, which only makes the limit stricter.
    string_bytes: usize,
    /// Bytes charged for the slot vector itself, held for the heap's lifetime.
    slot_bytes: usize,
}

/// A header heap. Each evaluation gets its own slot roots, arrays and resource
/// budget; sharing mutable objects or a budget between otherwise independent
/// evaluations would change their results.
pub struct HeapTemplate(Heap);

/// Whether `value` is, or is an array that holds, an object a copy of the slot would share.
fn is_reference(value: &Value) -> bool {
    matches!(value, Value::Array(_))
}

impl HeapTemplate {
    pub fn new(heap: Heap) -> Result<Self> {
        // Why only flat arrays: copying one level is then enough to separate evaluations.
        if heap.slots.iter().flatten().any(|slot| match &slot.value {
            Value::Array(array) => array.values().any(|element| is_reference(&element)),
            value => is_reference(value),
        }) {
            return Err(Error::new(
                ErrorKind::NotImplemented,
                "mutable heap template value",
            ));
        }
        Ok(Self(heap))
    }

    pub fn initial(&self) -> &Heap {
        &self.0
    }

    pub fn instantiate(&self, limit: usize) -> Result<Heap> {
        let template = &self.0;
        let budget = Rc::new(Budget::new(limit.min(crate::limits::MAX_HEAP_BYTES)));
        budget.charge_unowned(
            template
                .slot_bytes
                .checked_add(template.string_bytes)
                .ok_or_else(Budget::exhausted)?,
        )?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(template.slots.len())
            .map_err(|_| crate::containers::allocation_failed())?;
        slots.extend(template.slots.iter().cloned());
        let mut heap = Heap {
            slots,
            budget,
            string_bytes: template.string_bytes,
            slot_bytes: template.slot_bytes,
        };
        for (index, slot) in template.slots.iter().enumerate() {
            let Some(HeapSlot {
                value: Value::Array(array),
                declared_type,
            }) = slot
            else {
                continue;
            };
            let copy = Array::try_collect(&*array.element_type, array.values())?;
            heap.set(index as u32, Value::Array(copy), declared_type.clone())?;
        }
        Ok(heap)
    }
}

/// Bytes a slot is charged beyond `SLOT_BYTES`: its string payload and header, and its
/// type name allocation.
fn slot_held_bytes(value: &Value, type_name: &str) -> usize {
    let string = match value {
        Value::String(text) => string_charge(text.len()),
        _ => 0,
    };
    string
        .saturating_add(type_name.len())
        .saturating_add(TYPE_NAME_HEADER_BYTES)
}

impl Default for Heap {
    fn default() -> Self {
        Self::new(0).expect("zero-slot heap")
    }
}

impl fmt::Debug for Heap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(&self.slots).finish()
    }
}

fn out_of_range(index: u32) -> Error {
    Error::new(
        ErrorKind::HeapAddressOutOfRange,
        format!("heap index {index} is out of range"),
    )
}

impl Heap {
    /// A heap of `len` slots with no values written yet. Reserve before allocating.
    pub fn new(len: u32) -> Result<Self> {
        Self::with_limit(len, crate::limits::MAX_HEAP_BYTES)
    }

    /// Construct a heap with a smaller host limit, for bounded evaluation and tests.
    pub fn with_limit(len: u32, limit: usize) -> Result<Self> {
        let budget = Rc::new(Budget::new(limit.min(crate::limits::MAX_HEAP_BYTES)));
        let slot_bytes = (len as usize)
            .checked_mul(SLOT_BYTES)
            .ok_or_else(Budget::exhausted)?;
        budget.charge_unowned(slot_bytes)?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(len as usize)
            .map_err(|_| crate::containers::allocation_failed())?;
        slots.resize_with(len as usize, || None);
        Ok(Self {
            slots,
            budget,
            string_bytes: 0,
            slot_bytes,
        })
    }

    /// Copy slot roots, sharing backing objects and the original budget.
    pub fn try_clone(&self) -> Result<Self> {
        let bytes = self
            .slot_bytes
            .checked_add(self.string_bytes)
            .ok_or_else(Budget::exhausted)?;
        self.budget.charge_unowned(bytes)?;
        let mut slots = Vec::new();
        if slots.try_reserve_exact(self.slots.len()).is_err() {
            self.budget.release_unowned(bytes);
            return Err(crate::containers::allocation_failed());
        }
        slots.extend(self.slots.iter().cloned());
        Ok(Self {
            slots,
            budget: Rc::clone(&self.budget),
            string_bytes: self.string_bytes,
            slot_bytes: self.slot_bytes,
        })
    }

    pub fn len(&self) -> u32 {
        self.slots.len() as u32
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Write a value and its declared type. Arrays inside the value that no heap holds yet
    /// are charged to this heap; if that fails the slot is unchanged.
    pub fn set(&mut self, index: u32, value: Value, ty: impl Into<TypeDescriptor>) -> Result<()> {
        let slot = self
            .slots
            .get_mut(index as usize)
            .ok_or_else(|| out_of_range(index))?;
        let held = slot.as_ref().map_or(0, |held| {
            slot_held_bytes(&held.value, &held.declared_type.name)
        });
        let declared_type = ty.into();
        self.string_bytes = admit_with(&value, &self.budget, || {
            rebill(
                &self.budget,
                self.string_bytes,
                held,
                slot_held_bytes(&value, &declared_type.name),
            )
        })?;
        *slot = Some(HeapSlot {
            value,
            declared_type,
        });
        Ok(())
    }

    /// Set a value with a non-opaque type name. If the slot already has
    /// that declared type, retain its shared name without allocating.
    pub fn set_named(&mut self, index: u32, value: Value, name: &str) -> Result<()> {
        let slot = self
            .slots
            .get_mut(index as usize)
            .ok_or_else(|| out_of_range(index))?;
        let held = slot.as_ref().map_or(0, |held| {
            slot_held_bytes(&held.value, &held.declared_type.name)
        });
        self.string_bytes = admit_with(&value, &self.budget, || {
            rebill(
                &self.budget,
                self.string_bytes,
                held,
                slot_held_bytes(&value, name),
            )
        })?;
        if let Some(held) = slot.as_mut()
            && !held.declared_type.opaque
            && held.declared_type.name.as_ref() == name
        {
            held.value = value;
        } else {
            *slot = Some(HeapSlot {
                value,
                declared_type: TypeDescriptor::from(name),
            });
        }
        Ok(())
    }

    pub fn try_get(&self, index: u32) -> Option<&HeapSlot> {
        self.slots.get(index as usize)?.as_ref()
    }

    pub fn get_ref(&self, index: u32) -> Result<&HeapSlot> {
        self.slots
            .get(index as usize)
            .ok_or_else(|| out_of_range(index))?
            .as_ref()
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::HeapSlotUninitialized,
                    format!("heap slot {index} is uninitialized"),
                )
            })
    }

    pub fn get(&self, index: u32) -> Result<HeapSlot> {
        self.get_ref(index).cloned()
    }

    pub fn get_value(&self, index: u32) -> Result<Value> {
        Ok(self.get_ref(index)?.value.clone())
    }

    /// `COPY`: the destination takes the source's value and declared type. Reference
    /// values are shared, not duplicated.
    pub fn copy(&mut self, source: u32, destination: u32) -> Result<()> {
        // Every slot of a loaded program holds a value, so an empty destination is a host
        // error rather than a slot to fill.
        if self.get_ref(destination)?.declared_type.opaque {
            return Err(opaque(destination));
        }
        let slot = self.get(source)?;
        if slot.declared_type.opaque {
            return Err(opaque(source));
        }
        let held = self.slots[destination as usize].as_ref().map_or(0, |held| {
            slot_held_bytes(&held.value, &held.declared_type.name)
        });
        self.string_bytes = rebill(
            &self.budget,
            self.string_bytes,
            held,
            slot_held_bytes(&slot.value, &slot.declared_type.name),
        )?;
        self.slots[destination as usize] = Some(slot);
        Ok(())
    }

    /// Reclaim arrays, of this heap or any other on this thread, that
    /// only refer to each other. A charge that would exceed the budget does this by itself
    /// first.
    pub fn collect(&self) {
        crate::collect::collect();
    }

    /// Count `units` of array elements or string units an operation is about to process.
    /// The total over the heap and its clones is bounded, so a program cannot keep the
    /// host busy with few instructions that each touch a lot of data.
    pub fn charge_work(&self, units: usize) -> Result<()> {
        self.budget.charge_work(units)
    }

    /// Array elements that can still be charged to this heap's budget.
    pub fn free_elements(&self) -> usize {
        self.budget
            .remaining()
            .saturating_sub(crate::budget::LEASE_BYTES)
            / crate::limits::ELEMENT_BYTES
    }

    /// Charge `elements` array elements to this heap before building an array of them.
    pub fn reserve_array(&self, elements: usize) -> Result<Reservation> {
        Reservation::charge(&self.budget, elements)
    }

    /// Reserve an array, including its object and type metadata, before allocating it.
    pub fn reserve_array_for(&self, element_type: &str, elements: usize) -> Result<Reservation> {
        Reservation::charge_bytes(
            &self.budget,
            crate::containers::array_bytes(element_type, elements)?,
        )
    }

    /// Bytes still available to the shared heap budget.
    pub fn remaining_bytes(&self) -> usize {
        self.budget.remaining()
    }
}

impl Drop for Heap {
    /// Slots are the roots of the heap's cycles, so once they are gone a collection frees
    /// every cycle they held; otherwise the cycles would keep each other, and through
    /// their reservations the budget, alive forever.
    fn drop(&mut self) {
        // A collection costs time in proportion to every array on the thread, and the extern
        // bridge drops an empty default heap on every call. Such a heap holds no slot and has
        // no array charged to it, so it cannot own a cycle.
        if self.slots.is_empty() && self.budget.is_empty() {
            return;
        }
        self.slots.clear();
        self.budget
            .release_unowned(self.string_bytes + self.slot_bytes);
        self.collect();
    }
}

/// Replace `old` bytes of a slot's string by `new` in the budget; returns the heap's new total.
fn rebill(budget: &Budget, total: usize, old: usize, new: usize) -> Result<usize> {
    if new > old {
        budget.charge_unowned(new - old)?;
    } else {
        budget.release_unowned(old - new);
    }
    Ok(total - old + new)
}

fn opaque(index: u32) -> Error {
    Error::new(
        ErrorKind::NotImplemented,
        format!("heap slot {index} has a type the host does not model"),
    )
}
