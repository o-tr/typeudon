use super::*;
use crate::integer::Int32Value;
use typeudon_externs::KnownExtern;
use typeudon_hir::MixedKinds;

// A value of a union of primitive kinds (`number | string`) is one object cell that holds a
// two-element object array: the value at index 0 and the code of its kind at index 1
// (`MixedKinds::code`). Presence is the ordinary tag of a nullable value, so `null` and
// `undefined` are tags and have no box. Why a box and not a cell for each kind: a value is one
// payload cell and one tag cell wherever it is stored (fields, arguments, results, elements), and
// the places that store it read only those two.
/// What the box of a union local holds, known where the local is declared: the kind of the scalar
/// it was made from, and that scalar when it is a heap constant. Why only a local nothing writes
/// again: the box of a union is never changed in place, so a cell that is written once holds the
/// same box wherever it is read, which a cell that is assigned or copied into does not.
#[derive(Clone, Debug)]
pub(super) struct KnownBox {
    pub kind: ScalarKind,
    /// The value, when it is a constant. Why the constant and not the cell it was in: the cell may
    /// be one a later declaration adopts and writes.
    pub constant: Option<crate::fold::Const>,
    /// What the proofs name of the value when it is not a constant, which the cell it is read
    /// into takes as its own: the box holds the same number.
    pub finite: Option<Vec<u64>>,
    pub safe_integer: bool,
}

pub(super) fn number_or_string() -> ValueType {
    ValueType::mixed(
        MixedKinds::pair(ScalarKind::Number, ScalarKind::String)
            .expect("number and string are distinct member kinds"),
    )
}

impl Emitter<'_> {
    /// The box `value` holds, when it is one a declaration fixed. The value is present then, whatever
    /// its type says: a record is made only from a value that was.
    pub(super) fn known_box(&self, value: Value) -> Option<KnownBox> {
        self.slots.known_boxes.get(&value.payload?).cloned()
    }

    /// Records that the cell of a local declared from `initial` holds the box of that scalar.
    pub(super) fn record_known_box(&mut self, storage: Value, initial: Value) {
        let (Some(slot), Some(PayloadKind::Mixed(_)), Some(PayloadKind::Scalar(kind))) =
            (storage.payload, storage.ty.payload, initial.ty.payload)
        else {
            return;
        };
        let Some(scalar) = initial.payload else {
            return;
        };
        if initial.ty.nullable() || MixedKinds::code(kind).is_none() {
            return;
        }
        let known = KnownBox {
            kind,
            constant: self.slot_constant(scalar),
            finite: self.proof.finite_numbers.get(&scalar).cloned(),
            safe_integer: self.proof.safe_integer_numbers.contains(&scalar),
        };
        self.slots.known_boxes.insert(slot, known);
    }

    pub(super) fn is_mixed(ty: ValueType) -> bool {
        matches!(ty.payload, Some(PayloadKind::Mixed(_)))
    }

    /// Runs `body` once for the kind a present union value holds, with the value read as that
    /// kind: the whole-value operations (truthiness, text, log) are the scalar operations of
    /// the kind it holds. `body` emits the operation and leaves its result where it wants it.
    pub(super) fn mixed_dispatch(
        &mut self,
        value: Value,
        mut body: impl FnMut(&mut Self, Value) -> Result<()>,
    ) -> Result<()> {
        let Some(PayloadKind::Mixed(kinds)) = value.ty.payload else {
            bail!("a dispatch on the kind of a union of primitive kinds");
        };
        if let Some(known) = self.known_box(value) {
            // The one arm the declaration fixed, which needs no test of the kind.
            let scalar = self.mixed_read(value.present(), ValueType::plain(known.kind), false)?;
            return body(self, scalar);
        }
        let done = self.label();
        let code = self.mixed_kind_code(value.present());
        // Why only the kinds of the narrowed type: an operation can be refused for a kind the read
        // excluded (the text of a number). The checker keeps a narrowing across a call that assigns
        // the field, so a box holding another kind halts here, as a checked read of it does.
        for kind in kinds.kinds() {
            let expected = MixedKinds::code(kind).expect("a member kind has a code");
            let expected = self.int32_constant(expected);
            let matched = self.tags_equal(code.0, expected.0);
            let next = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let scalar = self.mixed_read(value.present(), ValueType::plain(kind), false)?;
            body(self, scalar)?;
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        self.halt();
        self.mark(&done);
        Ok(())
    }

    fn object_array_set(&mut self, array: SlotId, index: i32, element: SlotId) {
        let index = self.int32_constant(index);
        self.push(array);
        self.push(index.0);
        self.push(element);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
    }

    /// `value` as a value of `expected` where that is a union and `value` is a scalar of one of
    /// its kinds: the storage boundaries (copies and field stores) call this so every store boxes.
    pub(super) fn adapt_mixed(&mut self, value: Value, expected: ValueType) -> Result<Value> {
        let Some(to) = store_fit::mixed_adaptation(value.ty, expected) else {
            return Ok(value);
        };
        // Why the value's own presence and not the expected one: the boxed value is as present
        // as the value it holds, and a later check of what a place requires reads that.
        self.mixed_box(value, to)
    }

    /// The value of `value` held as the union `to` (a scalar of one of its kinds, or a union of
    /// some of them), with the presence it has.
    pub(super) fn mixed_box(&mut self, value: Value, to: ValueType) -> Result<Value> {
        let Some(PayloadKind::Mixed(_)) = to.payload else {
            bail!("a mixed value is boxed into a union");
        };
        let result = self.allocate(to);
        if let Some(tag) = result.tag {
            let source = self.tag(value);
            self.copy(source, tag);
        }
        match value.ty.payload {
            None => {}
            Some(PayloadKind::Mixed(_)) => {
                let end = self.label();
                self.branch_if_absent(value, end);
                self.copy(value.slot(), result.slot());
                self.mark(&end);
            }
            Some(PayloadKind::Scalar(kind)) => {
                let Some(code) = MixedKinds::code(kind) else {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::AUnionOfPrimitiveKindsHoldsNumber,
                        format_args!(
                            "a union of primitive kinds holds number, string, boolean and bigint values only"
                        ),
                    ));
                };
                let end = self.label();
                self.branch_if_absent(value, end);
                let length = self.int32_constant(2);
                self.abi_extern(
                    KnownExtern::ObjectCtor.signature(),
                    &[length.0],
                    result.slot(),
                );
                self.object_array_set(result.slot(), 0, value.slot());
                let code = self.int32_constant(code);
                self.object_array_set(result.slot(), 1, code.0);
                self.mark(&end);
            }
            Some(_) => {
                return Err(crate::refusals::RuleId::MixedBoxRequiresPrimitivePayload.error());
            }
        }
        Ok(result)
    }

    /// The text of a present union value: the text of the kind it holds.
    pub(super) fn mixed_text(&mut self, value: Value) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::String);
        self.mixed_dispatch(value, |emitter, scalar| {
            let plain = scalar.plain()?;
            let text = emitter.with_dynamic_printer(|emitter| emitter.scalar_to_text(plain))?;
            emitter.copy(text.slot, result.slot);
            Ok(())
        })?;
        Ok(result)
    }

    /// Why the printer is allowed here: a number read out of a box has a proof only when the box
    /// is a declared constant, and otherwise no proof names its text.
    pub(super) fn with_dynamic_printer<T>(
        &mut self,
        body: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outer = std::mem::replace(&mut self.mode.printer_site, true);
        let implicit = std::mem::replace(&mut self.mode.implicit_printer, true);
        let result = body(self);
        self.mode.printer_site = outer;
        self.mode.implicit_printer = implicit;
        result
    }

    /// Whether `+` of these two is chosen by the kinds they hold: a present `number | string`
    /// with a number, which may be absent, or another such union. A plain string on either side needs no such choice.
    pub(super) fn adds_by_kind(left: ValueType, right: ValueType) -> bool {
        let number = Some(PayloadKind::Scalar(ScalarKind::Number));
        let union = number_or_string();
        (left == union || right == union)
            && [left, right]
                .iter()
                .all(|&ty| ty.payload == number || ty == union)
    }

    /// `+` of two such operands: addition of two numbers, concatenation where either holds a
    /// string, as a `number | string`.
    pub(super) fn mixed_addition(&mut self, left: Value, right: Value) -> Result<Value> {
        let to = number_or_string();
        let result = self.allocate(to);
        self.each_kind(left, &mut |emitter, left| {
            emitter.each_kind(right, &mut |emitter, right| {
                let sum = emitter.with_dynamic_printer(|emitter| {
                    emitter.value_binary(BinaryOperator::Addition, left, right)
                })?;
                let boxed = emitter.mixed_box(sum.into(), to)?;
                emitter.copy(boxed.slot(), result.slot());
                Ok(())
            })
        })?;
        Ok(result)
    }

    /// `body` with `value` itself, or with the value of the kind a union holds.
    fn each_kind(
        &mut self,
        value: Value,
        body: &mut dyn FnMut(&mut Self, Value) -> Result<()>,
    ) -> Result<()> {
        if Self::is_mixed(value.ty) {
            self.mixed_dispatch(value, body)
        } else {
            body(self, value)
        }
    }

    /// `++` or `--` of a place that holds a union of numeric kinds (`number | bigint`): the step of
    /// the kind it holds, stored boxed. The value of a postfix update is the value held before.
    pub(super) fn mixed_update(
        &mut self,
        operator: &UpdateOperator,
        target: LValue,
        snapshot: Value,
        prefix: bool,
    ) -> Result<Value> {
        let previous = if prefix {
            None
        } else {
            Some(self.mixed_box(snapshot, snapshot.ty)?)
        };
        let boxed = snapshot.ty;
        self.mixed_dispatch(snapshot, |emitter, scalar| {
            let result = match scalar.ty.payload {
                Some(PayloadKind::Scalar(ScalarKind::Number)) => {
                    let one = emitter.number_literal(1.0);
                    let op = match operator {
                        UpdateOperator::Increment => BinaryOperator::Addition,
                        UpdateOperator::Decrement => BinaryOperator::Subtraction,
                    };
                    let previous = scalar.plain()?;
                    let (signature, kind) = binary_signature(op, previous.kind, one.kind)?;
                    emitter.extern_value(&signature, &[previous, one], kind)
                }
                Some(PayloadKind::Scalar(ScalarKind::BigInt)) => {
                    emitter.bigint_update(operator, scalar.plain()?)?
                }
                _ => return Err(crate::refusals::reject(crate::refusals::RuleId::AndOfAUnionOfPrimitiveKinds, format_args!("`++` and `--` of a union of primitive kinds need number and bigint kinds only"))),
            };
            let result = emitter.mixed_box(result.into(), boxed)?;
            emitter.store_lvalue(target, result)
        })?;
        match previous {
            Some(previous) => Ok(previous),
            None => self.read_lvalue(target),
        }
    }

    /// The code of the kind a present mixed value holds.
    pub(super) fn mixed_kind_code(&mut self, value: Value) -> Int32Value {
        let code = self.int32_temporary();
        let index = self.int32_constant(1);
        self.abi_descriptor_get(value.slot(), index.0, code.0);
        code
    }

    /// The mixed value `value` read as `to`, the type the checker narrowed that read to: one of
    /// its kinds, or a union of some of them.
    pub(super) fn mixed_unbox(&mut self, value: Value, to: ValueType) -> Result<Value> {
        self.mixed_read(value, to, true)
    }

    /// `checked` makes a read of a kind the value does not hold halt. Why a check at all: the
    /// checker keeps a narrowing across a call that assigns the field (or a closure that assigns
    /// the local), so the kind the program read it as may no longer be the one it holds.
    fn mixed_read(&mut self, value: Value, to: ValueType, checked: bool) -> Result<Value> {
        let Some(PayloadKind::Mixed(_)) = value.ty.payload else {
            return Ok(value);
        };
        if to.payload.is_none() {
            // Narrowed to `null` or `undefined` alone: the tag says which.
            let mut absent = Value::absent(ValueType {
                payload: None,
                null: to.null,
                undefined: to.undefined,
            });
            absent.tag = Some(self.tag(value));
            return Ok(absent);
        }
        if let Some(PayloadKind::Mixed(_)) = to.payload {
            return Ok(Value {
                ty: value.ty.narrowed_to(to),
                ..value
            });
        }
        let Some(PayloadKind::Scalar(to_kind)) = to.payload else {
            return Err(crate::refusals::RuleId::MixedReadRequiresMemberKind.error());
        };
        let mut checked = checked;
        let mut known_facts = None;
        if let Some(known) = self.known_box(value)
            && known.kind == to_kind
        {
            if let Some(constant) = &known.constant
                && let Some(literal) = self.constant_literal(constant)
            {
                return Ok(literal.into());
            }
            // The kind it holds is the kind asked for, so there is nothing to check.
            checked = false;
            known_facts = Some(known);
        }
        let result = self.allocate(value.ty.narrowed_to(to));
        if let Some(tag) = result.tag {
            let source = self.tag(value);
            self.copy(source, tag);
        }
        let end = self.label();
        if result.tag.is_some() {
            self.branch_if_absent(value, end);
        }
        if let (true, Some(PayloadKind::Scalar(kind))) = (checked, to.payload) {
            let code = MixedKinds::code(kind).expect("a member kind has a code");
            let actual = self.mixed_kind_code(value);
            let expected = self.int32_constant(code);
            let matched = self.tags_equal(actual.0, expected.0);
            let fault = self.label();
            let ok = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(fault));
            self.buffer.code.push(Instruction::Jump(ok));
            self.mark(&fault);
            self.halt();
            self.mark(&ok);
        }
        let index = self.int32_constant(0);
        self.abi_descriptor_get(value.slot(), index.0, result.slot());
        self.mark(&end);
        // Dispatch (or the checked read above) proved the tag. Never promote
        // the conditional range to a fact about the box or another arm.
        if to_kind == ScalarKind::Number && self.slots.joined_number_arms.contains(&value.slot()) {
            self.proof.safe_integer_numbers.insert(result.slot());
        }
        if let Some(known) = known_facts {
            if let Some(finite) = known.finite {
                self.proof.finite_numbers.insert(result.slot(), finite);
            }
            if known.safe_integer {
                self.proof.safe_integer_numbers.insert(result.slot());
            }
        }
        Ok(result)
    }

    /// `typeof` of a present mixed value: the spelling of the kind it holds.
    pub(super) fn mixed_typeof(&mut self, value: Value, result: ScalarValue) -> Result<()> {
        let Some(PayloadKind::Mixed(kinds)) = value.ty.payload else {
            bail!("typeof of a union of primitive kinds");
        };
        let code = self.mixed_kind_code(value);
        let done = self.label();
        for kind in kinds.kinds() {
            let spelling = match kind {
                ScalarKind::Number => "number",
                ScalarKind::String => "string",
                ScalarKind::Boolean => "boolean",
                ScalarKind::BigInt => "bigint",
                _ => continue,
            };
            let expected = MixedKinds::code(kind).expect("a member kind has a code");
            let expected = self.int32_constant(expected);
            let matched = self.tags_equal(code.0, expected.0);
            let next = self.label();
            self.push(matched.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(next));
            let text = self.literal(ScalarKind::String, spelling.into());
            self.copy(text.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(done));
            self.mark(&next);
        }
        self.mark(&done);
        Ok(())
    }

    /// `===` and `!==` where an operand is a union of primitive kinds and the other holds a
    /// value too: equal when both are absent in the same way, or both hold the same kind and
    /// that kind's values are equal.
    pub(super) fn mixed_equality(
        &mut self,
        operator: BinaryOperator,
        left: Value,
        right: Value,
    ) -> Result<ScalarValue> {
        if !operator.is_strict_equality() {
            return Err(crate::refusals::RuleId::MixedComparisonRequiresStrictEquality.error());
        }
        // An operand whose box a declaration fixed is the scalar it was made from.
        let mut operands = [left, right];
        for operand in &mut operands {
            if let Some(known) = self.known_box(*operand)
                && let Some(PayloadKind::Mixed(_)) = operand.ty.payload
            {
                *operand =
                    self.mixed_read(operand.present(), ValueType::plain(known.kind), false)?;
            }
        }
        let [left, right] = operands;
        let left_tag = self.tag(left);
        let right_tag = self.tag(right);
        let result = self.tags_equal(left_tag, right_tag);
        let end = self.label();
        self.push(result.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let present = self.is_present(left);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        // The kinds both operands may hold, each tested where the codes are equal.
        let kinds_of = |value: Value| match value.ty.payload {
            Some(PayloadKind::Mixed(kinds)) => kinds.kinds().collect::<Vec<_>>(),
            Some(PayloadKind::Scalar(kind)) => vec![kind],
            _ => Vec::new(),
        };
        let right_kinds = kinds_of(right);
        let both: Vec<ScalarKind> = kinds_of(left)
            .into_iter()
            .filter(|kind| right_kinds.contains(kind))
            .collect();
        let false_value = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(false_value.slot, result.slot);
        for kind in both {
            let code = MixedKinds::code(kind).expect("a member kind has a code");
            let next = self.label();
            let mut operands = [left, right];
            for operand in &mut operands {
                if Self::is_mixed(operand.ty) {
                    let actual = self.mixed_kind_code(*operand);
                    let expected = self.int32_constant(code);
                    let matched = self.tags_equal(actual.0, expected.0);
                    self.push(matched.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(next));
                }
            }
            let [left, right] = operands.map(|operand| {
                if Self::is_mixed(operand.ty) {
                    let to = ValueType::plain(kind);
                    self.mixed_read(operand.present(), to, false)
                } else {
                    Ok(operand.present())
                }
            });
            let equal = self.equality(BinaryOperator::StrictEquality, left?, right?)?;
            self.copy(equal.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&next);
        }
        self.mark(&end);
        if operator == BinaryOperator::StrictInequality {
            let signature =
                unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
            return Ok(self.extern_value(&signature, &[result], ScalarKind::Boolean));
        }
        Ok(result)
    }
}
