use super::*;
use typeudon_analysis::fault_contracts::{self, Misfit};
use typeudon_externs::KnownExtern;

// `UdonList`: a `SystemObjectArray` of three cells, the items (a native array of the element
// kind whose length is the capacity), the size (Int32) and whether the list knows its element
// default (Boolean: only `withLength` carries one, as in the Node stub, so a `resize` that grows any
// other list raises the stub's `TypeError`). Cells below the size always hold an
// element of the kind, which is why a read needs no hole test.
const ITEMS_CELL: i32 = 0;
const SIZE_CELL: i32 = 1;
const KNOWN_DEFAULT_CELL: i32 = 2;
const MINIMUM_CAPACITY: f64 = 4.0;

/// The successful checked `includes` call has a Boolean result regardless of its list element
/// kind. Receiver and argument admission remain the emitter's responsibility.
pub(super) fn includes_result_type(operation: ListOp) -> Option<ValueType> {
    (operation == ListOp::Includes).then(|| ValueType::plain(ScalarKind::Boolean))
}

fn list_receiver(value: Value) -> Result<(SlotId, NativeArrayKind)> {
    let Some(kind) = fault_contracts::present_list(value.ty) else {
        receivers::PresentCarrier::UdonList.require_present(value.ty)?;
        bail!("actual UdonList carrier required");
    };
    Ok((value.slot(), kind))
}

/// Says what lowering needs where the operands of the list operation or construction `call` names
/// differ from their row of the fault contract table, after which they are the types the row
/// lists.
fn require_row(misfit: Option<Misfit>, call: &str, arguments: &[Value]) -> Result<()> {
    let Some(misfit) = misfit else {
        return Ok(());
    };
    // An absent or mixed operand has its own diagnostic.
    match misfit {
        Misfit::List { position, .. } => {
            list_receiver(arguments[position])?;
        }
        Misfit::Scalar { position, .. } => {
            arguments[position].plain()?;
        }
        _ => {}
    }
    Err(numeric_contract::fault_contract_misfit(call, misfit))
}

/// The messages of the stub, which a `catch` can read.
const INDEX_OUTSIDE: &str = "index outside the list";

impl Emitter<'_> {
    fn list_cell(&mut self, list: SlotId, cell: i32, output: SlotId) {
        let index = self.int32_literal(cell);
        self.abi_extern(KnownExtern::ObjectGet.signature(), &[list, index.0], output);
    }
    fn list_set_cell(&mut self, list: SlotId, cell: i32, value: SlotId) {
        let index = self.int32_literal(cell);
        self.abi_void(KnownExtern::ObjectSet.signature(), &[list, index.0, value]);
    }
    pub(super) fn list_size(&mut self, list: SlotId) -> integer::Int32Value {
        let size = self.int32_temporary();
        self.list_cell(list, SIZE_CELL, size.0);
        size
    }
    pub(super) fn list_items(&mut self, list: SlotId, kind: NativeArrayKind) -> SlotId {
        let items = self.native_array_slot(kind);
        self.list_cell(list, ITEMS_CELL, items);
        items
    }
    /// Jumps to `invalid` unless `condition` holds.
    fn list_require(&mut self, condition: SlotId, invalid: LabelId) {
        self.push(condition);
        self.buffer.code.push(Instruction::JumpIfFalse(invalid));
    }
    fn list_int32_compare(
        &mut self,
        operator: &str,
        left: integer::Int32Value,
        right: integer::Int32Value,
    ) -> SlotId {
        let result = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            &ids::operator(operator, "Int32", "Int32", "Boolean"),
            &[left.0, right.0],
            result.slot,
        );
        result.slot
    }
    fn list_type_error(&mut self, message: &str) -> Result<()> {
        let message = self.literal(ScalarKind::String, message.into());
        let error = self.language_error("TypeError", message);
        self.capture_exception(error)?;
        self.raise()
    }
    /// Stores whether the list knows its element default, in the cell `resize` reads.
    fn list_set_known_default(&mut self, list: SlotId, known: bool) {
        let flag = self.literal(ScalarKind::Boolean, known.to_string());
        self.list_set_cell(list, KNOWN_DEFAULT_CELL, flag.slot);
    }
    /// Runs `check` (which jumps to its argument when the input is invalid) and raises the
    /// `RangeError` there. Why one jump over the error code instead of an out-of-line routine: the
    /// error path is reached only by a program that is already wrong, and the jump costs one step.
    fn list_guarded(
        &mut self,
        message: &str,
        check: impl FnOnce(&mut Self, LabelId) -> Result<()>,
    ) -> Result<()> {
        let invalid = self.out_of_range_label();
        let valid = self.label();
        check(self, invalid)?;
        self.buffer.code.push(Instruction::Jump(valid));
        self.mark(&invalid);
        self.raise_range_error(message)?;
        self.mark(&valid);
        Ok(())
    }
    /// An exact Int32 integer in `[0, limit)` from a Number or UdonInt operand, or the `RangeError`.
    /// The limit is the size of the list.
    /// A fraction, `NaN` and an infinity fail every comparison before the conversion, which would
    /// round or fault instead.
    fn list_exact_index(
        &mut self,
        operand: Value,
        range: Option<integer_range::Range>,
        nonnegative: bool,
        limit: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        let operand = operand.plain()?;
        // The row leaves a Number where the operand is no UdonInt.
        let index = if operand.kind == ScalarKind::UdonInt {
            integer::Int32Value(operand.slot)
        } else if let Some(source) = self.int32_source(operand) {
            integer::Int32Value(source.slot)
        } else if range.is_some_and(integer_range::Range::array_index) {
            self.bounded_int32(operand)
        } else {
            return self.list_exact_number_index(operand, limit);
        };
        let nonnegative = nonnegative || range.is_some_and(integer_range::Range::array_length);
        let test = integer::ElementIndex::Int32 {
            index,
            length: Some(limit),
        };
        self.list_guarded(INDEX_OUTSIDE, |this, invalid| {
            this.require_element_index(test, nonnegative, invalid)?;
            Ok(())
        })?;
        Ok(index)
    }
    fn list_exact_number_index(
        &mut self,
        operand: ScalarValue,
        limit: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        self.list_require_int32(operand, "index")?;
        let upper = self.int32_number(limit);
        let test = integer::ElementIndex::Number {
            index: operand,
            length: Some(upper),
            whole: true,
        };
        let mut index = None;
        self.list_guarded(INDEX_OUTSIDE, |this, invalid| {
            index = Some(this.require_element_index(test, false, invalid)?);
            Ok(())
        })?;
        index.context("a guarded index was converted")
    }
    /// The `RangeError` of a Number that is no Int32 integer. A fraction, `NaN` and an infinity
    /// fail a comparison before the conversion, which would round or fault instead.
    fn list_require_int32(&mut self, operand: ScalarValue, what: &str) -> Result<()> {
        self.list_guarded(
            &format!("{what} must be an Int32 integer"),
            |this, invalid| {
                let (low, high) = (f64::from(i32::MIN), f64::from(i32::MAX));
                this.require_whole(operand, low, high, invalid)
            },
        )
    }
    pub(super) fn list_construct(
        &mut self,
        kind: NativeArrayKind,
        arguments: &[Value],
        range: Option<integer_range::Range>,
    ) -> Result<Value> {
        let target = NewTarget::List(kind);
        let types: Vec<_> = arguments.iter().map(|value| value.ty).collect();
        let misfit = fault_contracts::construction_misfit(&target, &types);
        require_row(misfit, "new UdonList", arguments)?;
        let length = match arguments.first() {
            None => self.int32_literal(0),
            Some(length) => self.list_exact_length(*length, range, "length")?,
        };
        let known = !arguments.is_empty();
        let items = self.native_array_slot(kind);
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[length.0],
            items,
        );
        let list = self.allocate(ValueType::list(kind));
        let cells = self.int32_literal(3);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[cells.0], list.slot());
        self.list_set_cell(list.slot(), ITEMS_CELL, items);
        self.list_set_cell(list.slot(), SIZE_CELL, length.0);
        self.list_set_known_default(list.slot(), known);
        Ok(list)
    }
    /// `UdonList.of(...items)`: the descriptor at the capacity of the items, each stored below the
    /// size it already has.
    pub(super) fn list_of(&mut self, kind: NativeArrayKind, items: &[Value]) -> Result<Value> {
        let count = i32::try_from(items.len())?;
        let length = self.int32_literal(count);
        let element = kind.element().udon_type();
        let array_type = format!("{element}Array");
        let slot = self.native_array_slot(kind);
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[length.0],
            slot,
        );
        for (position, item) in items.iter().enumerate() {
            let index = self.int32_literal(i32::try_from(position)?);
            self.abi_void(
                &typeudon_externs::signature(
                    &array_type,
                    "Set",
                    &["SystemInt32", element],
                    "SystemVoid",
                ),
                &[slot, index.0, item.slot()],
            );
        }
        let list = self.allocate(ValueType::list(kind));
        let cells = self.int32_literal(3);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[cells.0], list.slot());
        self.list_set_cell(list.slot(), ITEMS_CELL, slot);
        self.list_set_cell(list.slot(), SIZE_CELL, length.0);
        self.list_set_known_default(list.slot(), false);
        Ok(list)
    }
    /// `UdonList.fromNative(source)`: a list over a copy of the native array, so it never shares
    /// the source's storage. `known` says the call named the element default.
    pub(super) fn list_from_native(
        &mut self,
        kind: NativeArrayKind,
        known: bool,
        arguments: &[Value],
    ) -> Result<Value> {
        let target = NewTarget::ListFromNative(kind, known);
        let types: Vec<_> = arguments.iter().map(|value| value.ty).collect();
        let misfit = fault_contracts::construction_misfit(&target, &types);
        require_row(misfit, "UdonList.fromNative", arguments)?;
        let source = &arguments[0];
        let length = self.native_array_length_int32(*source)?;
        let items = self.list_fresh_items(kind, length);
        let zero = self.int32_literal(0);
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[source.slot(), zero.0, items, zero.0, length.0],
        );
        let flag = self.literal(ScalarKind::Boolean, known.to_string());
        Ok(self.list_descriptor(kind, items, length, flag.slot))
    }
    /// An exact Int32 integer in `[0, i32::MAX]`, or the `RangeError` naming `what` was passed.
    /// The native array it sizes is default-filled, which is the `default(T)` of the element
    /// kinds.
    fn list_exact_length(
        &mut self,
        operand: Value,
        range: Option<integer_range::Range>,
        what: &str,
    ) -> Result<integer::Int32Value> {
        let operand = operand.plain()?;
        let negative = format!("{what} must not be negative");
        if operand.kind == ScalarKind::UdonInt {
            let length = integer::Int32Value(operand.slot);
            // Why not test a proven length: the exception analysis says it raises nothing.
            if range.is_some_and(integer_range::Range::array_length) {
                return Ok(length);
            }
            self.list_guarded(&negative, |this, invalid| {
                let zero = this.int32_literal(0);
                let ok = this.list_int32_compare("GreaterThanOrEqual", length, zero);
                this.list_require(ok, invalid);
                Ok(())
            })?;
            return Ok(length);
        }
        if range.is_some_and(integer_range::Range::array_length) {
            return Ok(self.bounded_int32(operand));
        }
        self.list_require_int32(operand, what)?;
        let zero = self.number_literal(0.0);
        self.list_guarded(&negative, |this, invalid| {
            let ok = this.scalar_binary(BinaryOperator::GreaterEqualThan, operand, zero)?;
            this.list_require(ok.slot, invalid);
            Ok(())
        })?;
        Ok(self.bounded_int32(operand))
    }

    pub(super) fn list_call(
        &mut self,
        operation: ListOp,
        receiver: Value,
        arguments: &[Value],
        index_range: Option<integer_range::Range>,
        index_counter: bool,
    ) -> Result<Option<Value>> {
        let (list, kind) = list_receiver(receiver)?;
        let types: Vec<_> = arguments.iter().map(|value| value.ty).collect();
        let misfit = fault_contracts::list_misfit(operation, kind, &types);
        if misfit.is_some() {
            let call = format!("UdonList.{}", operation.source_name());
            require_row(misfit, &call, arguments)?;
        }
        match operation {
            ListOp::Length => {
                let size = self.list_size(list);
                Ok(Some(self.int32_temporary_number(size).into()))
            }
            ListOp::Get => {
                let size = self.list_size(list);
                let index =
                    self.list_exact_index(arguments[0], index_range, index_counter, size)?;
                let items = self.list_items(list, kind);
                let element = kind.element().udon_type();
                let value = self.allocate(ValueType::plain(kind.element()));
                self.abi_extern(
                    &typeudon_externs::signature(
                        &format!("{}Array", element),
                        "Get",
                        &["SystemInt32"],
                        element,
                    ),
                    &[items, index.0],
                    value.slot(),
                );
                Ok(Some(value))
            }
            ListOp::Set => {
                let value = arguments[1];
                let size = self.list_size(list);
                let index =
                    self.list_exact_index(arguments[0], index_range, index_counter, size)?;
                let items = self.list_items(list, kind);
                let element = kind.element().udon_type();
                self.abi_void(
                    &typeudon_externs::signature(
                        &format!("{}Array", element),
                        "Set",
                        &["SystemInt32", element],
                        "SystemVoid",
                    ),
                    &[items, index.0, value.slot()],
                );
                Ok(None)
            }
            ListOp::Pop => self.list_pop(list, kind),
            ListOp::Clear => {
                let zero = self.int32_literal(0);
                self.list_set_cell(list, SIZE_CELL, zero.0);
                Ok(None)
            }
            ListOp::Reserve => {
                self.list_exact_length(arguments[0], index_range, "capacity")?;
                Ok(None)
            }
            ListOp::Truncate => {
                let length = self.list_exact_length(arguments[0], index_range, "length")?;
                let size = self.list_size(list);
                self.list_guarded("truncate cannot grow the list", |this, invalid| {
                    let ok = this.list_int32_compare("LessThanOrEqual", length, size);
                    this.list_require(ok, invalid);
                    Ok(())
                })?;
                self.list_set_cell(list, SIZE_CELL, length.0);
                Ok(None)
            }
            ListOp::Resize => {
                let length = self.list_exact_length(arguments[0], index_range, "length")?;
                let size = self.list_size(list);
                let done = self.label();
                let grow = self.label();
                // A size that is not larger is only set; cells past it are rewritten before a read.
                // The jump to `grow` is taken while the new length is larger than the size.
                let shrinks = self.list_int32_compare("LessThanOrEqual", length, size);
                self.list_require(shrinks, grow);
                self.list_set_cell(list, SIZE_CELL, length.0);
                self.buffer.code.push(Instruction::Jump(done));
                self.mark(&grow);
                self.list_resize_grow(list, kind, length, size)?;
                self.mark(&done);
                Ok(None)
            }
            ListOp::IndexOf | ListOp::Includes => {
                let value = self.search_scalar_needle(kind.element(), arguments[0].plain()?)?;
                let start = arguments.get(1).copied();
                let size = self.list_size(list);
                let zero = self.int32_literal(0);
                let first = self.list_relative_bound(start, size, zero)?;
                let found = self.list_search(list, kind, value, first, size, operation)?;
                Ok(Some(found))
            }
            ListOp::Fill => {
                let value = arguments[0].plain()?;
                let (start, end) = (arguments.get(1).copied(), arguments.get(2).copied());
                let size = self.list_size(list);
                let zero = self.int32_literal(0);
                let first = self.list_relative_bound(start, size, zero)?;
                let last = self.list_relative_bound(end, size, size)?;
                let items = self.list_items(list, kind);
                let element = kind.element().udon_type();
                let at = self.int32_temporary();
                self.copy(first.0, at.0);
                let (head, done) = (self.label(), self.label());
                self.mark(&head);
                // The jump to `done` is taken once the position reaches the end.
                let more = self.list_int32_compare("LessThan", at, last);
                self.list_require(more, done);
                self.abi_void(
                    &typeudon_externs::signature(
                        &format!("{}Array", element),
                        "Set",
                        &["SystemInt32", element],
                        "SystemVoid",
                    ),
                    &[items, at.0, value.slot],
                );
                let one = self.int32_literal(1);
                self.abi_extern(KnownExtern::IntAdd.signature(), &[at.0, one.0], at.0);
                self.buffer.code.push(Instruction::Jump(head));
                self.mark(&done);
                Ok(Some(receiver))
            }
            ListOp::Slice => {
                let (start, end) = (arguments.first().copied(), arguments.get(1).copied());
                let size = self.list_size(list);
                let zero = self.int32_literal(0);
                let first = self.list_relative_bound(start, size, zero)?;
                let last = self.list_relative_bound(end, size, size)?;
                let count = self.list_slice_count(first, last);
                let items = self.list_items(list, kind);
                let copy = self.list_fresh_items(kind, count);
                let none = self.int32_literal(0);
                self.abi_void(
                    KnownExtern::ArrayCopyOffsets.signature(),
                    &[items, first.0, copy, none.0, count.0],
                );
                let known = self.temporary(ScalarKind::Boolean);
                self.list_cell(list, KNOWN_DEFAULT_CELL, known.slot);
                Ok(Some(self.list_descriptor(kind, copy, count, known.slot)))
            }
            ListOp::Concat => {
                let other = arguments[0].slot();
                let (left_size, right_size) = (self.list_size(list), self.list_size(other));
                let total = self.list_concat_size(left_size, right_size)?;
                let left = self.list_items(list, kind);
                let right = self.list_items(other, kind);
                let copy = self.list_fresh_items(kind, total);
                let none = self.int32_literal(0);
                self.abi_void(
                    KnownExtern::ArrayCopyOffsets.signature(),
                    &[left, none.0, copy, none.0, left_size.0],
                );
                self.abi_void(
                    KnownExtern::ArrayCopyOffsets.signature(),
                    &[right, none.0, copy, left_size.0, right_size.0],
                );
                // The receiver's default wins; the second list supplies one only when it has none.
                let known = self.temporary(ScalarKind::Boolean);
                self.list_cell(list, KNOWN_DEFAULT_CELL, known.slot);
                let (own, joined) = (self.label(), self.label());
                self.list_require(known.slot, own);
                self.buffer.code.push(Instruction::Jump(joined));
                self.mark(&own);
                self.list_cell(other, KNOWN_DEFAULT_CELL, known.slot);
                self.mark(&joined);
                Ok(Some(self.list_descriptor(kind, copy, total, known.slot)))
            }
            ListOp::ToNative => {
                let size = self.list_size(list);
                let items = self.list_items(list, kind);
                let mut copy = self.allocate(ValueType::native_array(kind));
                copy.array_bounds = ArrayBounds::length(0);
                let array_type = format!("{}Array", kind.element().udon_type());
                self.abi_extern(
                    &typeudon_externs::signature(
                        &array_type,
                        "ctor",
                        &["SystemInt32"],
                        &array_type,
                    ),
                    &[size.0],
                    copy.slot(),
                );
                let zero = self.int32_literal(0);
                self.abi_void(
                    KnownExtern::ArrayCopyOffsets.signature(),
                    &[items, zero.0, copy.slot(), zero.0, size.0],
                );
                Ok(Some(copy))
            }
            ListOp::Reverse => {
                let size = self.list_size(list);
                let items = self.list_items(list, kind);
                let zero = self.int32_literal(0);
                self.abi_void(
                    KnownExtern::ArrayReverseArrayInt32Int32.signature(),
                    &[items, zero.0, size.0],
                );
                Ok(Some(receiver))
            }
            ListOp::Sort => self.list_sort(list, kind, receiver),
            ListOp::RemoveAt => self.list_remove_at(list, kind, arguments[0], index_range),
            ListOp::Insert => self.list_insert(list, kind, arguments[0], arguments[1], index_range),
            ListOp::Push => self.list_push(list, kind, arguments[0]),
        }
    }

    fn list_pop(&mut self, list: SlotId, kind: NativeArrayKind) -> Result<Option<Value>> {
        let size = self.list_size(list);
        self.list_guarded("the list is empty", |this, invalid| {
            let zero = this.int32_literal(0);
            let ok = this.list_int32_compare("GreaterThan", size, zero);
            this.list_require(ok, invalid);
            Ok(())
        })?;
        let one = self.int32_literal(1);
        let last = self.int32_temporary();
        self.abi_extern(KnownExtern::IntSub.signature(), &[size.0, one.0], last.0);
        let items = self.list_items(list, kind);
        let element = kind.element().udon_type();
        let value = self.allocate(ValueType::plain(kind.element()));
        self.abi_extern(
            &typeudon_externs::signature(
                &format!("{}Array", element),
                "Get",
                &["SystemInt32"],
                element,
            ),
            &[items, last.0],
            value.slot(),
        );
        // The slot keeps the popped item: cells at or past the size are never read before a
        // push writes them, so no reset is needed for the hole-free guarantee.
        self.list_set_cell(list, SIZE_CELL, last.0);
        Ok(Some(value))
    }

    fn list_sort(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        receiver: Value,
    ) -> Result<Option<Value>> {
        let size = self.list_size(list);
        let items = self.list_items(list, kind);
        let element = kind.element().udon_type();
        let get = typeudon_externs::signature(
            &format!("{}Array", element),
            "Get",
            &["SystemInt32"],
            element,
        );
        let set = typeudon_externs::signature(
            &format!("{}Array", element),
            "Set",
            &["SystemInt32", element],
            "SystemVoid",
        );
        let (add, sub) = (
            KnownExtern::IntAdd.signature(),
            KnownExtern::IntSub.signature(),
        );
        if !fault_contracts::list_row_covers(ListOp::Sort, kind) {
            // The stub raises `TypeError` for `NaN`, which has no place in the order.
            let at = self.int32_temporary();
            let zero = self.int32_literal(0);
            self.copy(zero.0, at.0);
            let (head, done, bad) = (self.label(), self.label(), self.label());
            self.mark(&head);
            let more = self.list_int32_compare("LessThan", at, size);
            self.list_require(more, done);
            let item = self.allocate(ValueType::plain(kind.element()));
            self.abi_extern(&get, &[items, at.0], item.slot());
            let item = item.plain()?;
            let same = self.scalar_binary(BinaryOperator::StrictEquality, item, item)?;
            self.list_require(same.slot, bad);
            let one = self.int32_literal(1);
            self.abi_extern(add, &[at.0, one.0], at.0);
            self.buffer.code.push(Instruction::Jump(head));
            self.mark(&bad);
            self.list_type_error("sort has no order for NaN")?;
            self.mark(&done);
        }
        // Insertion sort: stable, so equal items (`0` and `-0`) keep their order, and it
        // needs no scratch storage. `Array.Sort` is not an Udon extern.
        let one = self.int32_literal(1);
        let i = self.int32_temporary();
        self.copy(one.0, i.0);
        let zero = self.int32_literal(0);
        let (outer, outer_done) = (self.label(), self.label());
        self.mark(&outer);
        let more = self.list_int32_compare("LessThan", i, size);
        self.list_require(more, outer_done);
        let key = self.allocate(ValueType::plain(kind.element()));
        self.abi_extern(&get, &[items, i.0], key.slot());
        let j = self.int32_temporary();
        self.copy(i.0, j.0);
        let (inner, inner_done) = (self.label(), self.label());
        self.mark(&inner);
        let positive = self.list_int32_compare("GreaterThan", j, zero);
        self.list_require(positive, inner_done);
        let before = self.int32_temporary();
        self.abi_extern(sub, &[j.0, one.0], before.0);
        let previous = self.allocate(ValueType::plain(kind.element()));
        self.abi_extern(&get, &[items, before.0], previous.slot());
        let less = self.value_binary(BinaryOperator::LessThan, key, previous)?;
        self.list_require(less.slot, inner_done);
        self.abi_void(&set, &[items, j.0, previous.slot()]);
        self.copy(before.0, j.0);
        self.buffer.code.push(Instruction::Jump(inner));
        self.mark(&inner_done);
        self.abi_void(&set, &[items, j.0, key.slot()]);
        self.abi_extern(add, &[i.0, one.0], i.0);
        self.buffer.code.push(Instruction::Jump(outer));
        self.mark(&outer_done);
        Ok(Some(receiver))
    }

    fn list_remove_at(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        index: Value,
        index_range: Option<integer_range::Range>,
    ) -> Result<Option<Value>> {
        let size = self.list_size(list);
        let index = self.list_exact_index(index, index_range, false, size)?;
        let items = self.list_items(list, kind);
        let element = kind.element().udon_type();
        let value = self.allocate(ValueType::plain(kind.element()));
        self.abi_extern(
            &typeudon_externs::signature(
                &format!("{}Array", element),
                "Get",
                &["SystemInt32"],
                element,
            ),
            &[items, index.0],
            value.slot(),
        );
        let one = self.int32_literal(1);
        let from = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], from.0);
        let after = self.int32_temporary();
        self.abi_extern(KnownExtern::IntSub.signature(), &[size.0, from.0], after.0);
        // Array.Copy reads the source as if it were copied first, so the overlap is safe.
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[items, from.0, items, index.0, after.0],
        );
        let last = self.int32_temporary();
        self.abi_extern(KnownExtern::IntSub.signature(), &[size.0, one.0], last.0);
        self.list_set_cell(list, SIZE_CELL, last.0);
        Ok(Some(value))
    }

    fn list_insert(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        index: Value,
        value: Value,
        index_range: Option<integer_range::Range>,
    ) -> Result<Option<Value>> {
        let size = self.list_size(list);
        let one = self.int32_literal(1);
        let next = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[size.0, one.0], next.0);
        let index = self.list_exact_index(index, index_range, false, next)?;
        let items = self.list_items(list, kind);
        let capacity = self.int32_temporary();
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "get_Length", &[], "SystemInt32"),
            &[items],
            capacity.0,
        );
        let room = self.label();
        let full = self.list_int32_compare("GreaterThanOrEqual", size, capacity);
        self.list_require(full, room);
        self.list_grow(list, kind, items, size, capacity)?;
        self.mark(&room);
        let to = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[index.0, one.0], to.0);
        let count = self.int32_temporary();
        self.abi_extern(KnownExtern::IntSub.signature(), &[size.0, index.0], count.0);
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[items, index.0, items, to.0, count.0],
        );
        let element = kind.element().udon_type();
        self.abi_void(
            &typeudon_externs::signature(
                &format!("{}Array", element),
                "Set",
                &["SystemInt32", element],
                "SystemVoid",
            ),
            &[items, index.0, value.slot()],
        );
        self.list_set_cell(list, SIZE_CELL, next.0);
        Ok(None)
    }

    fn list_push(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        value: Value,
    ) -> Result<Option<Value>> {
        let size = self.list_size(list);
        let items = self.list_items(list, kind);
        let capacity = self.int32_temporary();
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "get_Length", &[], "SystemInt32"),
            &[items],
            capacity.0,
        );
        let store = self.label();
        // The jump is taken while the items still have room.
        let full = self.list_int32_compare("GreaterThanOrEqual", size, capacity);
        self.list_require(full, store);
        self.list_grow(list, kind, items, size, capacity)?;
        self.mark(&store);
        let element = kind.element().udon_type();
        self.abi_void(
            &typeudon_externs::signature(
                &format!("{}Array", element),
                "Set",
                &["SystemInt32", element],
                "SystemVoid",
            ),
            &[items, size.0, value.slot()],
        );
        let one = self.int32_literal(1);
        let next = self.int32_temporary();
        self.abi_extern(KnownExtern::IntAdd.signature(), &[size.0, one.0], next.0);
        // The backing is published before the size, so a reader never sees a size beyond
        // the cells of the items it reads.
        self.list_set_cell(list, SIZE_CELL, next.0);
        Ok(Some(self.int32_temporary_number(next).into()))
    }

    /// `relativeBound` of the stub: the position an optional start or end names, counted from the
    /// size when negative and clamped to `[0, size]`; an absent operand is `fallback`, `NaN` is 0
    /// and a fraction is truncated.
    fn list_relative_bound(
        &mut self,
        operand: Option<Value>,
        size: integer::Int32Value,
        fallback: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        // An explicit `undefined` is the same as an omitted operand.
        let Some(operand) = operand.filter(|operand| operand.ty != ValueType::UNDEFINED) else {
            return Ok(fallback);
        };
        let operand = operand.plain()?;
        let number = if operand.kind == ScalarKind::UdonInt {
            self.int32_number(integer::Int32Value(operand.slot))
        } else {
            operand
        };
        let limit = self.int32_number(size);
        let bound = self.slice_index(number, limit, slice::IndexMode::Relative)?;
        Ok(self.bounded_int32(bound))
    }
    /// The answer of `indexOf` (a Number) or `includes` (a Boolean) for `value` among the items at
    /// `first` up to `size`. `includes` also finds `NaN`; `indexOf` never does.
    fn list_search(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        value: ScalarValue,
        first: integer::Int32Value,
        size: integer::Int32Value,
        operation: ListOp,
    ) -> Result<Value> {
        let includes_result = includes_result_type(operation);
        let includes = includes_result.is_some();
        let items = self.list_items(list, kind);
        let element = kind.element().udon_type();
        let order = element_search::SearchOrder::Up { first, end: size };
        let found = self.search_elements(order, |this, at, differ| {
            let item = this.allocate(ValueType::plain(kind.element()));
            this.abi_extern(
                &typeudon_externs::signature(
                    &format!("{}Array", element),
                    "Get",
                    &["SystemInt32"],
                    element,
                ),
                &[items, at.0],
                item.slot(),
            );
            this.require_same_element(item, value.into(), includes, differ)
        })?;
        if includes_result.is_none() {
            return Ok(self.int32_temporary_number(found).into());
        }
        Ok(self.search_found(found)?.into())
    }
    /// A new native array of `length` default cells for the items of a list.
    fn list_fresh_items(&mut self, kind: NativeArrayKind, length: integer::Int32Value) -> SlotId {
        let items = self.native_array_slot(kind);
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[length.0],
            items,
        );
        items
    }
    /// A descriptor over `items` holding `size` items, with the default flag read from `known`.
    fn list_descriptor(
        &mut self,
        kind: NativeArrayKind,
        items: SlotId,
        size: integer::Int32Value,
        known: SlotId,
    ) -> Value {
        let list = self.allocate(ValueType::list(kind));
        let cells = self.int32_literal(3);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[cells.0], list.slot());
        self.list_set_cell(list.slot(), ITEMS_CELL, items);
        self.list_set_cell(list.slot(), SIZE_CELL, size.0);
        self.list_set_cell(list.slot(), KNOWN_DEFAULT_CELL, known);
        list
    }
    /// The number of items between two bounds, 0 when the end is before the start.
    fn list_slice_count(
        &mut self,
        first: integer::Int32Value,
        last: integer::Int32Value,
    ) -> integer::Int32Value {
        let count = self.int32_temporary();
        let zero = self.int32_literal(0);
        let (empty, done) = (self.label(), self.label());
        // The jump to `empty` is taken when the end is before the start.
        let ordered = self.list_int32_compare("GreaterThan", last, first);
        self.list_require(ordered, empty);
        self.abi_extern(KnownExtern::IntSub.signature(), &[last.0, first.0], count.0);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&empty);
        self.copy(zero.0, count.0);
        self.mark(&done);
        count
    }
    /// The size of two lists joined.
    fn list_concat_size(
        &mut self,
        left: integer::Int32Value,
        right: integer::Int32Value,
    ) -> Result<integer::Int32Value> {
        let (left, right) = (self.int32_number(left), self.int32_number(right));
        let total = self.scalar_binary(BinaryOperator::Addition, left, right)?;
        Ok(self.bounded_int32(total))
    }
    /// Grows the list to `length` cells, past its size: the items are replaced when they are too
    /// small, and the cells from the old size on hold the default of the element kind, which a
    /// shrink or a `clear` did not reset.
    fn list_resize_grow(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        length: integer::Int32Value,
        size: integer::Int32Value,
    ) -> Result<()> {
        let known = self.temporary(ScalarKind::Boolean);
        self.list_cell(list, KNOWN_DEFAULT_CELL, known.slot);
        let defaulted = self.label();
        let unknown = self.label();
        // The jump to `unknown` is taken while the list has no element default.
        self.list_require(known.slot, unknown);
        self.buffer.code.push(Instruction::Jump(defaulted));
        self.mark(&unknown);
        self.list_type_error("the element default(T) is unknown; pass defaultValue")?;
        self.mark(&defaulted);
        let items = self.list_items(list, kind);
        let capacity = self.int32_temporary();
        let array_type = format!("{}Array", kind.element().udon_type());
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "get_Length", &[], "SystemInt32"),
            &[items],
            capacity.0,
        );
        let fits = self.label();
        // The jump to `fits` is taken while the capacity already holds the length.
        let short = self.list_int32_compare("LessThan", capacity, length);
        self.list_require(short, fits);
        let grown = self.native_array_slot(kind);
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[length.0],
            grown,
        );
        let zero = self.int32_literal(0);
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[items, zero.0, grown, zero.0, size.0],
        );
        self.list_set_cell(list, ITEMS_CELL, grown);
        self.copy(grown, items);
        self.mark(&fits);
        let count = self.int32_temporary();
        self.abi_extern(
            KnownExtern::IntSub.signature(),
            &[length.0, size.0],
            count.0,
        );
        self.abi_void(
            KnownExtern::ArrayClear.signature(),
            &[items, size.0, count.0],
        );
        self.list_set_cell(list, SIZE_CELL, length.0);
        Ok(())
    }

    /// Replaces the items with ones of twice the capacity (at least 4) holding the same elements;
    /// `items` then names the new array.
    fn list_grow(
        &mut self,
        list: SlotId,
        kind: NativeArrayKind,
        items: SlotId,
        size: integer::Int32Value,
        capacity: integer::Int32Value,
    ) -> Result<()> {
        let current = self.int32_number(capacity);
        let two = self.number_literal(2.0);
        let doubled = self.extern_value(
            KnownExtern::DoubleMul.signature(),
            &[current, two],
            ScalarKind::Number,
        );
        let minimum = self.number_literal(MINIMUM_CAPACITY);
        let chosen = self.extern_value(
            KnownExtern::MathMax.signature(),
            &[doubled, minimum],
            ScalarKind::Number,
        );
        let maximum = self.number_literal(f64::from(i32::MAX));
        let chosen = self.extern_value(
            KnownExtern::MathMin.signature(),
            &[chosen, maximum],
            ScalarKind::Number,
        );
        let chosen = self.bounded_int32(chosen);
        let array_type = format!("{}Array", kind.element().udon_type());
        let grown = self.native_array_slot(kind);
        self.abi_extern(
            &typeudon_externs::signature(&array_type, "ctor", &["SystemInt32"], &array_type),
            &[chosen.0],
            grown,
        );
        let zero = self.int32_literal(0);
        self.abi_void(
            KnownExtern::ArrayCopyOffsets.signature(),
            &[items, zero.0, grown, zero.0, size.0],
        );
        self.list_set_cell(list, ITEMS_CELL, grown);
        self.copy(grown, items);
        Ok(())
    }
}
