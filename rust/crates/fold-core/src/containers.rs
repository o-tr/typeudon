//! One-dimensional, zero-based .NET arrays. Copies of an `Array` share its storage, as
//! copies of a .NET array reference do.
use std::cell::RefCell;
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

use crate::array_values::ArrayValues;
use crate::budget::{Budget, LEASE_BYTES, Reservation};
use crate::collect;
use crate::error::{Error, ErrorKind, Result};
use crate::limits::{ELEMENT_BYTES, check_string_units, string_charge};
use crate::value::Value;

#[derive(Clone)]
pub struct Array {
    /// The element type's .NET name, such as `System.Int32` for `System.Int32[]`.
    pub element_type: Rc<str>,
    pub(crate) storage: Rc<RefCell<Storage>>,
}

#[derive(Default)]
pub(crate) struct Storage {
    pub(crate) values: ArrayValues,
    /// Absent until the array enters a heap. Once present, every array reachable from
    /// this one is charged too, so a walk can stop at a charged array.
    reservation: Option<Reservation>,
}

// Storage/Rc, the element type Rc, and a conservative tracker-entry allowance.
// A compact array is charged at the general representation width, also covering promotion.
const ARRAY_METADATA_BYTES: usize = std::mem::size_of::<RefCell<Storage>>()
    + 4 * std::mem::size_of::<usize>()
    + collect::TRACKED_NODE_BYTES;

pub(crate) fn array_bytes(element_type: &str, capacity: usize) -> Result<usize> {
    capacity
        .checked_mul(ELEMENT_BYTES)
        .and_then(|bytes| bytes.checked_add(ARRAY_METADATA_BYTES))
        .and_then(|bytes| bytes.checked_add(element_type.len()))
        .ok_or_else(Budget::exhausted)
}

impl Array {
    pub fn new(element_type: impl AsRef<str>, values: Vec<Value>) -> Self {
        let element_type = element_type.as_ref();
        Self::from_storage(element_type, ArrayValues::new(element_type, values))
    }

    pub(crate) fn from_storage(element_type: &str, values: ArrayValues) -> Self {
        Self {
            element_type: Rc::from(element_type),
            storage: Rc::new(RefCell::new(Storage {
                values,
                reservation: None,
            })),
        }
    }

    /// An array of `len` copies of `value`, or `ResourceLimit` if the host cannot
    /// allocate it.
    pub fn filled(element_type: impl AsRef<str>, len: usize, value: Value) -> Result<Self> {
        let element_type = element_type.as_ref();
        Ok(Self::from_storage(
            element_type,
            ArrayValues::filled(element_type, len, value)?,
        ))
    }

    /// An array of the given elements, or `ResourceLimit` if the host cannot allocate it.
    pub fn try_collect(
        element_type: impl AsRef<str>,
        values: impl ExactSizeIterator<Item = Value>,
    ) -> Result<Self> {
        let element_type = element_type.as_ref();
        Ok(Self::from_storage(
            element_type,
            ArrayValues::collect(element_type, values)?,
        ))
    }

    pub fn len(&self) -> usize {
        self.storage.borrow().values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, index: usize) -> Option<Value> {
        self.storage.borrow().values.get(index)
    }

    /// Iterate over the values while holding a shared storage borrow. Compact
    /// elements become Values one at a time rather than allocating a second array.
    pub fn values(&self) -> impl ExactSizeIterator<Item = Value> + '_ {
        let storage = self.storage.borrow();
        (0..storage.values.len()).map(move |index| storage.values.get(index).unwrap())
    }

    /// A copy of the elements of a `System.Char[]`, or `None` for another element type.
    pub fn char_values(&self) -> Result<Option<Vec<u16>>> {
        if &*self.element_type != "System.Char" {
            return Ok(None);
        }
        let storage = self.storage.borrow();
        let mut units = Vec::new();
        units
            .try_reserve_exact(storage.values.len())
            .map_err(|_| allocation_failed())?;
        match &storage.values {
            ArrayValues::U16(values) => units.extend_from_slice(values),
            ArrayValues::General(values) => {
                for value in values {
                    match value {
                        Value::U16(unit) => units.push(*unit),
                        _ => return Ok(None),
                    }
                }
            }
            _ if storage.values.len() == 0 => {}
            _ => return Ok(None),
        }
        Ok(Some(units))
    }

    /// The position of a .NET index, or `IndexOutOfRangeException`.
    pub fn index(&self, index: i64) -> Result<usize> {
        usize::try_from(index)
            .ok()
            .filter(|&index| index < self.len())
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::IndexOutOfRange,
                    "IndexOutOfRangeException: index",
                )
            })
    }

    /// The budget of the heap this array is charged to, if any.
    fn budget(&self) -> Option<Rc<Budget>> {
        self.storage
            .borrow()
            .reservation
            .as_ref()
            .map(|reservation| Rc::clone(reservation.budget()))
    }

    /// Store one element. Arrays inside `value` are charged to this array's heap first;
    /// if that fails the array is unchanged.
    pub fn set(&self, index: usize, value: Value) -> Result<()> {
        let mut storage = self.storage.borrow_mut();
        if index >= storage.values.len() {
            return Err(Error::new(ErrorKind::IndexOutOfRange, "array index"));
        }
        storage.values.prepare_value(&value)?;
        if storage.values.general().is_none() || storage.reservation.is_none() {
            storage.values.set(index, value);
            return Ok(());
        }
        let reservation = storage.reservation.clone().unwrap();
        let budget = Rc::clone(reservation.budget());
        let old = storage
            .values
            .general()
            .map_or(0, |values| string_bytes(&values[index..=index]));
        drop(storage);
        admit_with(&value, &budget, || {
            reservation.rebill_bytes(old, string_bytes(std::slice::from_ref(&value)))
        })?;
        self.storage.borrow_mut().values.set(index, value);
        Ok(())
    }

    /// Copy `len` elements of `source` from `source_start` to this array from `start`, as
    /// if through a temporary, so overlapping ranges of one array copy correctly. Arrays
    /// among the elements are charged first; on failure nothing is written.
    pub fn copy_range(
        &self,
        source: &Array,
        source_start: usize,
        start: usize,
        len: usize,
    ) -> Result<()> {
        let source_end = source_start.checked_add(len).ok_or_else(range_error)?;
        let end = start.checked_add(len).ok_or_else(range_error)?;
        if source_end > source.len() || end > self.len() {
            return Err(range_error());
        }
        if self.same_values(source) {
            let rebill = {
                let storage = self.storage.borrow();
                storage
                    .reservation
                    .clone()
                    .zip(storage.values.general())
                    .map(|(reservation, values)| {
                        (
                            reservation,
                            string_bytes(&values[start..end]),
                            string_bytes(&values[source_start..source_end]),
                        )
                    })
            };
            if let Some((reservation, old, held)) = rebill {
                reservation.rebill_bytes(old, held)?;
            }
            self.storage
                .borrow_mut()
                .values
                .copy_within(source_start..source_end, start);
            return Ok(());
        }
        self.storage
            .borrow_mut()
            .values
            .prepare_copy(&source.storage.borrow().values, source_start..source_end)?;
        if let Some(budget) = self.budget() {
            // Installation must wait until the source borrow is released.
            let (admission, held) = {
                let storage = source.storage.borrow();
                match storage.values.general() {
                    Some(values) => (
                        Some(plan_or_collect(
                            &values[source_start..source_end],
                            &budget,
                            0,
                        )?),
                        string_bytes(&values[source_start..source_end]),
                    ),
                    None => (None, 0),
                }
            };
            let (reservation, old) = {
                let storage = self.storage.borrow();
                (
                    storage.reservation.clone(),
                    storage
                        .values
                        .general()
                        .map_or(0, |values| string_bytes(&values[start..end])),
                )
            };
            if let Some(reservation) = reservation {
                reservation.rebill_bytes(old, held)?;
            }
            if let Some(admission) = admission {
                install(admission);
            }
        }
        let source = source.storage.borrow();
        self.storage
            .borrow_mut()
            .values
            .copy_from(&source.values, source_start..source_end, start);
        Ok(())
    }

    /// Reverse the elements in `range` in place.
    pub fn reverse_range(&self, range: std::ops::Range<usize>) -> Result<()> {
        if range.start > range.end || range.end > self.len() {
            return Err(range_error());
        }
        self.storage.borrow_mut().values.reverse(range);
        Ok(())
    }

    /// Set every element in `range` to `value`. Arrays inside `value` are charged first;
    /// on failure nothing is written.
    pub fn fill_range(&self, range: std::ops::Range<usize>, value: Value) -> Result<()> {
        let mut storage = self.storage.borrow_mut();
        if range.start > range.end || range.end > storage.values.len() {
            return Err(range_error());
        }
        if range.is_empty() {
            // The old API still admits the supplied value for an empty range.
            drop(storage);
            if let Some(budget) = self.budget() {
                admit(&value, &budget)?;
            }
            return Ok(());
        }
        storage.values.prepare_value(&value)?;
        if storage.values.general().is_none() || storage.reservation.is_none() {
            storage.values.fill(range, value);
            return Ok(());
        }
        let reservation = storage.reservation.clone().unwrap();
        let budget = Rc::clone(reservation.budget());
        let old = storage
            .values
            .general()
            .map_or(0, |values| string_bytes(&values[range.clone()]));
        drop(storage);
        let each = string_bytes(std::slice::from_ref(&value));
        admit_with(&value, &budget, || {
            reservation.rebill_bytes(old, each.saturating_mul(range.len()))
        })?;
        self.storage.borrow_mut().values.fill(range, value);
        Ok(())
    }

    /// Charge this array to a reservation the caller made for it, which must cover the
    /// elements. Arrays it holds that are not charged yet are charged to the same budget;
    /// if that fails the array stays uncharged.
    pub fn set_reservation(&mut self, reservation: Reservation) -> Result<()> {
        let storage = self.storage.borrow();
        if storage.reservation.is_some() {
            return Err(Error::new(ErrorKind::Other, "array is already charged"));
        }
        if reservation.is_shared() {
            return Err(Error::new(
                ErrorKind::Other,
                "reservation is already held elsewhere",
            ));
        }
        if reservation.elements() < storage.values.len() {
            return Err(Error::new(
                ErrorKind::Other,
                "reservation is smaller than the array",
            ));
        }
        let bytes = array_bytes(&self.element_type, storage.values.capacity())?;
        let budget = Rc::clone(reservation.budget());
        drop(storage);
        reservation.grow_bytes(bytes.saturating_sub(reservation.bytes()))?;
        // Charged first, so an element that refers back to this array is not charged
        // again; the planning borrow ends before any reservation is installed.
        self.storage.borrow_mut().reservation = Some(reservation);
        let admission = plan_or_collect(
            self.storage.borrow().values.general().unwrap_or(&[]),
            &budget,
            1,
        );
        match admission {
            Ok(admission) => {
                let held = string_bytes(self.storage.borrow().values.general().unwrap_or(&[]));
                let reservation = self.storage.borrow().reservation.clone();
                if let Some(Err(error)) = reservation.map(|r| r.grow_bytes(held)) {
                    self.storage.borrow_mut().reservation = None;
                    return Err(error);
                }
                collect::track_array(&self.storage);
                install(admission);
                Ok(())
            }
            Err(error) => {
                self.storage.borrow_mut().reservation = None;
                Err(error)
            }
        }
    }

    /// Identifies the shared storage: equal for copies of one array reference.
    pub fn values_id(&self) -> usize {
        Rc::as_ptr(&self.storage) as *const () as usize
    }

    pub fn same_values(&self, other: &Array) -> bool {
        Rc::ptr_eq(&self.storage, &other.storage)
    }
}

/// Bytes the strings among `values` are charged.
fn string_bytes(values: &[Value]) -> usize {
    values
        .iter()
        .map(|value| match value {
            Value::String(text) => string_charge(text.len()),
            _ => 0,
        })
        .fold(0, usize::saturating_add)
}

fn range_error() -> Error {
    Error::new(ErrorKind::IndexOutOfRange, "array range")
}

/// Arrays compare by reference, as .NET arrays do.
impl PartialEq for Array {
    fn eq(&self, other: &Self) -> bool {
        self.same_values(other)
    }
}

impl fmt::Debug for Array {
    // Elements are left out: an array can contain itself.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[{}]", self.element_type, self.len())
    }
}

/// Charge every array reachable from `value` that is not charged yet, all or none. If they do
/// not fit, unreachable cycles are collected and the walk repeated.
pub(crate) fn admit(value: &Value, budget: &Rc<Budget>) -> Result<()> {
    install(plan_or_collect(std::slice::from_ref(value), budget, 0)?);
    Ok(())
}

/// Plan graph charges, perform the caller's other fallible budget update, then install.
pub(crate) fn admit_with<T>(
    value: &Value,
    budget: &Rc<Budget>,
    commit: impl FnOnce() -> Result<T>,
) -> Result<T> {
    // Why a scalar skips the walk: it reaches no array, so the walk would build
    // its tables only to return an empty admission; the collection check stays.
    if matches!(
        value,
        Value::Null
            | Value::Bool(_)
            | Value::U8(_)
            | Value::I8(_)
            | Value::I16(_)
            | Value::U16(_)
            | Value::I32(_)
            | Value::U32(_)
            | Value::I64(_)
            | Value::U64(_)
            | Value::F32(_)
            | Value::F64(_)
    ) {
        collect::collect_if_grown();
        return commit();
    }
    let admission = plan_or_collect(std::slice::from_ref(value), budget, 0)?;
    let result = commit()?;
    install(admission);
    Ok(result)
}

fn plan_or_collect(values: &[Value], budget: &Rc<Budget>, extra: usize) -> Result<Admission> {
    collect::collect_if_grown();
    match plan(values, budget, extra) {
        Err(error) if error == Budget::exhausted() => {
            collect::collect();
            plan(values, budget, extra)
        }
        result => result,
    }
}

/// What a walk found: the arrays to charge, each with its reservation.
pub(crate) struct Admission {
    arrays: Vec<(Array, Reservation)>,
}

/// Arrays reachable from `values` that are not charged yet, each with the reservation
/// made for it. Strings among them are checked against the string limit.
///
/// The walk keeps one entry per uncharged array rather than per element, stops as soon
/// as those arrays exceed the budget, and grows its bookkeeping fallibly, so admitting
/// a large graph cannot abort the host.
/// `extra` tracker entries are reserved with the walk's own, for a caller that tracks
/// more nodes than the walk found.
fn plan(values: &[Value], budget: &Rc<Budget>, extra: usize) -> Result<Admission> {
    let mut walk = Walk {
        pending: Vec::new(),
        seen: HashSet::new(),
        bytes: 0,
        remaining: budget.remaining(),
        array_bytes: Vec::new(),
    };
    for value in values {
        walk.visit(value)?;
    }
    let mut next = 0;
    while let Some(array) = walk.pending.get(next).cloned() {
        let mut held = 0usize;
        for value in array.storage.borrow().values.general().unwrap_or(&[]) {
            if let Value::String(text) = value {
                held = held.saturating_add(string_charge(text.len()));
            }
            walk.visit(value)?;
        }
        walk.charge_strings(next, held)?;
        next += 1;
    }
    collect::reserve(extra + walk.pending.len())?;
    let mut arrays = Vec::new();
    arrays
        .try_reserve_exact(walk.pending.len())
        .map_err(|_| allocation_failed())?;
    for (array, bytes) in walk.pending.into_iter().zip(walk.array_bytes) {
        arrays.push((array, Reservation::charge_bytes(budget, bytes)?));
    }
    Ok(Admission { arrays })
}

struct Walk {
    pending: Vec<Array>,
    seen: HashSet<usize>,
    /// Bytes of every array found so far, strings among their elements included.
    bytes: usize,
    remaining: usize,
    /// The bytes to charge for each entry of `pending`.
    array_bytes: Vec<usize>,
}

impl Walk {
    fn visit(&mut self, value: &Value) -> Result<()> {
        match value {
            Value::String(text) => check_string_units(text.len()),
            Value::Array(array) => self.add(array),
            _ => Ok(()),
        }
    }

    fn add_bytes(&mut self, bytes: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .and_then(|total| total.checked_add(LEASE_BYTES))
            .filter(|&total| total <= self.remaining)
            .ok_or_else(Budget::exhausted)?;
        Ok(())
    }

    /// Charge the strings held directly by the `index`th array found.
    fn charge_strings(&mut self, index: usize, held: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_add(held)
            .filter(|&total| total <= self.remaining)
            .ok_or_else(Budget::exhausted)?;
        self.array_bytes[index] += held;
        Ok(())
    }

    fn add(&mut self, array: &Array) -> Result<()> {
        if array.storage.borrow().reservation.is_some() || self.seen.contains(&array.values_id()) {
            return Ok(());
        }
        let bytes = array_bytes(
            &array.element_type,
            array.storage.borrow().values.capacity(),
        )?;
        self.add_bytes(bytes)?;
        self.array_bytes
            .try_reserve(1)
            .map_err(|_| allocation_failed())?;
        self.array_bytes.push(bytes);
        self.seen.try_reserve(1).map_err(|_| allocation_failed())?;
        self.pending
            .try_reserve(1)
            .map_err(|_| allocation_failed())?;
        self.seen.insert(array.values_id());
        self.pending.push(array.clone());
        Ok(())
    }
}

pub(crate) fn allocation_failed() -> Error {
    Error::new(ErrorKind::ResourceLimit, "allocation failed")
}

/// Commit an admission. The tracker already has room for every entry, so nothing here
/// can fail.
fn install(admission: Admission) {
    for (array, reservation) in admission.arrays {
        collect::track_array(&array.storage);
        array.storage.borrow_mut().reservation = Some(reservation);
    }
}

impl Drop for Storage {
    // Nested arrays are released one level at a time instead of recursively, so a long
    // chain of arrays cannot overflow the host stack. Each level keeps iterating its own
    // vector rather than moving its elements into one shared buffer, so a wide graph needs
    // no second graph-sized allocation.
    fn drop(&mut self) {
        let values = self.values.take_general();
        if values.is_empty() {
            return;
        }
        let mut levels = vec![values.into_iter()];
        while let Some(level) = levels.last_mut() {
            let Some(value) = level.next() else {
                levels.pop();
                continue;
            };
            if let Value::Array(array) = value
                && let Ok(cell) = Rc::try_unwrap(array.storage)
            {
                let mut storage = cell.into_inner();
                if levels.try_reserve(1).is_ok() {
                    levels.push(storage.values.take_general().into_iter());
                } else {
                    // Leaking a subtree the host has no memory to walk is preferable to
                    // aborting inside a destructor. Its reservation leaks with it, so the
                    // budget stays charged for memory that is still allocated.
                    std::mem::forget(storage);
                }
            }
        }
    }
}
