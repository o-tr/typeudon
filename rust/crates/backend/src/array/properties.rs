use super::*;
use typeudon_externs::KnownExtern;

// Number-to-property-string is injective for finite numbers (apart from signed
// zero, which is an indexed access). Numeric tokens are a private encoding only:
// string indexing and own-property enumeration are not exposed by this ABI.
pub(super) use typeudon_hir::literals::is_ecmascript_array_index as is_array_index;
pub(super) fn scalar_kind(element: ArrayElementKind) -> Option<ScalarKind> {
    match element {
        ArrayElementKind::Scalar(
            kind @ (ScalarKind::Number
            | ScalarKind::String
            | ScalarKind::Boolean
            | ScalarKind::BigInt),
        ) => Some(kind),
        // The private dictionary uses Number tokens even for a narrowed backing.
        ArrayElementKind::Int32Number => Some(ScalarKind::Number),
        // The same for an Int64 backing: a property is the bigint itself.
        ArrayElementKind::Int64BigInt => Some(ScalarKind::BigInt),
        _ => None,
    }
}
/// A selected own-property operation, as opposed to a capability query.
pub(super) fn require_scalar_kind(element: ArrayElementKind) -> Result<ScalarKind> {
    scalar_kind(element)
        .ok_or_else(|| crate::refusals::RuleId::NumericArrayPropertyRequiresScalarElement.error())
}
/// The kind the dictionary holds a property of `kind` as. A bigint is its decimal text.
fn dictionary_kind(kind: ScalarKind) -> ScalarKind {
    match kind {
        ScalarKind::BigInt => ScalarKind::String,
        other => other,
    }
}
/// Whether a key that no analysis bounds can be read and stored by a runtime test: the array has
/// the sparse capability that a store past the end needs, and its elements are ones an own
/// property can hold. Why not an array of null holes or of references: a hole there reads as
/// `null` or has no flag, so a store past the end has no representation.
pub(super) fn dynamic_index_admitted(array: ArrayDescriptor) -> bool {
    array.density == ArrayDensity::Sparse
        && !array.element.null_holes()
        && scalar_kind(array.element).is_some()
}
/// What the range of a Number key shows. The default claims nothing.
#[derive(Clone, Copy, Default)]
pub(crate) struct KeyFacts {
    pub(super) non_fractional: bool,
    pub(super) non_negative: bool,
    below_index_limit: bool,
}
impl Emitter<'_> {
    pub(super) fn key_facts(&self, expression: &Expr) -> KeyFacts {
        let range = self
            .facts
            .integer_ranges
            .get(expression.id)
            .filter(|_| self.optimize_number_inputs);
        KeyFacts {
            non_fractional: range.is_some(),
            non_negative: range.is_some_and(|range| range.min >= 0),
            below_index_limit: range.is_some_and(|range| range.max < i64::from(u32::MAX)),
        }
    }
    /// Jumps to `other` unless `key` is an array index: a whole number from zero below 2^32 - 1.
    /// `NaN` fails whichever comparison of `key` runs first.
    pub(super) fn jump_unless_array_index(
        &mut self,
        key: ScalarValue,
        facts: KeyFacts,
        other: LabelId,
    ) -> Result<()> {
        self.jump_unless_whole_nonnegative(key, facts, other)?;
        self.jump_unless_below_index_limit(key, other)
    }
    fn jump_unless_whole_nonnegative(
        &mut self,
        key: ScalarValue,
        facts: KeyFacts,
        other: LabelId,
    ) -> Result<()> {
        if !facts.non_negative && facts.non_fractional {
            let zero = self.number_literal(0.0);
            let nonnegative = self.scalar_binary(BinaryOperator::GreaterEqualThan, key, zero)?;
            self.push(nonnegative.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(other));
        }
        if !facts.non_fractional {
            let truncated = self.truncate_index(key);
            // Use the same truncation as an element read. Taking its magnitude
            // rejects negative keys in the equality test, including fractions
            // that truncate to zero. Both zeros pass, NaN fails and positive
            // infinity still has to pass the upper bound.
            let candidate = if facts.non_negative {
                truncated
            } else {
                self.extern_value(
                    KnownExtern::MathAbsDouble.signature(),
                    &[truncated],
                    ScalarKind::Number,
                )
            };
            let integral = self.scalar_binary(BinaryOperator::StrictEquality, key, candidate)?;
            self.push(integral.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(other));
        }
        Ok(())
    }
    fn jump_unless_below_index_limit(&mut self, key: ScalarValue, other: LabelId) -> Result<()> {
        let limit = self.number_literal(f64::from(u32::MAX));
        let below = self.scalar_binary(BinaryOperator::LessThan, key, limit)?;
        self.push(below.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(other));
        Ok(())
    }
    /// Jumps to `beyond` when `key`, an array index, is one that no backing array holds: its
    /// length would not be an Int32.
    pub(super) fn jump_unless_holdable(&mut self, key: ScalarValue, beyond: LabelId) -> Result<()> {
        let limit = self.number_literal(f64::from(i32::MAX - 1));
        let within = self.scalar_binary(BinaryOperator::LessEqualThan, key, limit)?;
        self.push(within.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(beyond));
        Ok(())
    }
    /// The fault block of a store outside the positions the solve placed it in: reads the array at
    /// index -1.
    pub(super) fn emit_unplaced_store_fault(&mut self, array: ArrayDescriptor, fault: LabelId) {
        self.mark(&fault);
        let cell = self.int32_literal(-1);
        let sink = self.allocate(ValueType::native(NativeKind::Dictionary));
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[array.slot, cell.0],
            sink.slot(),
        );
    }
    /// The key of a property: every `NaN` is the one property `"NaN"`, and arithmetic yields
    /// `NaN`s of both signs, so a computed key is replaced by one `NaN`.
    fn property_key(&mut self, key: ScalarValue) -> Result<ScalarValue> {
        // Why no NaN canonicalization: every Int32 converts to a finite whole Number, so no
        // `NaN` can reach the dictionary.
        if self.slot_constant(key.slot).is_some() || self.int32_source(key).is_some() {
            return Ok(key);
        }
        let result = self.temporary(ScalarKind::Number);
        self.copy(key.slot, result.slot);
        let is_nan = self.scalar_binary(BinaryOperator::StrictInequality, key, key)?;
        let end = self.label();
        self.push(is_nan.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let nan = self.number_literal(f64::NAN);
        self.copy(nan.slot, result.slot);
        self.mark(&end);
        Ok(result)
    }
    fn dynamic_element(&mut self, array: ArrayDescriptor, key: ScalarValue) -> ArrayElement {
        ArrayElement {
            array,
            index: self.bounded_int32(key),
            proven_present: false,
            inside: false,
            appends: false,
        }
    }
    fn read_dynamic_index(
        &mut self,
        array: ArrayDescriptor,
        key: ScalarValue,
        facts: KeyFacts,
    ) -> Result<Value> {
        let kind = require_scalar_kind(array.element)?;
        let result = self.allocate(ValueType {
            undefined: true,
            ..ValueType::plain(kind)
        });
        let other = self.out_of_range_label();
        let end = self.label();
        let beyond = self.out_of_range_label();
        self.jump_unless_array_index(key, facts, other)?;
        self.jump_unless_holdable(key, beyond)?;
        let element = self.dynamic_element(array, key);
        let value = self.read_array_element(element)?;
        self.copy_value(value, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&other);
        let property = self.read_array_property(array, key, None)?;
        self.copy_value(property, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        // No array holds an element that far, so `undefined` is exact.
        self.mark(&beyond);
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        self.mark(&end);
        Ok(result)
    }
    fn store_dynamic_index(
        &mut self,
        array: ArrayDescriptor,
        key: ScalarValue,
        facts: KeyFacts,
        value: Value,
    ) -> Result<()> {
        let other = self.out_of_range_label();
        let end = self.label();
        let int32 = self.int32_source(key).is_some();
        self.jump_unless_whole_nonnegative(
            key,
            KeyFacts {
                non_fractional: facts.non_fractional || int32,
                ..facts
            },
            other,
        )?;
        if int32 || facts.below_index_limit {
            // Only the Int32 conversion and allocation can still fail here.
            // The ordinary checked store preserves both overflow cases.
            let element = self.dynamic_element(array, key);
            self.store_array_element(element, value)?;
        } else {
            let length = self.array_logical_length(array);
            let bound = self.int32_temporary_number(length);
            let grows = self.scalar_binary(BinaryOperator::GreaterEqualThan, key, bound)?;
            let inside = self.label();
            self.push(grows.slot);
            self.buffer.code.push(Instruction::JumpIfFalse(inside));
            self.jump_unless_below_index_limit(key, other)?;
            let index = self.bounded_int32(key);
            self.grow_to_index(array, length, index, key)?;
            self.mark(&inside);
            // The logical length is Int32, so either the original length or
            // successful checked extension now proves conversion is exact.
            let element = self.dynamic_element(array, key);
            let stored = self.prepare_array_store(array, value)?;
            self.store_sized_array_element(element, None, stored)?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&other);
        self.store_array_property(array, key, value)?;
        self.mark(&end);
        Ok(())
    }
    /// The dictionary key of the property `"undefined"`. Why a String token: the keys of the
    /// numeric properties are Number tokens, which never equal it.
    fn undefined_key_token(&mut self) -> Result<Value> {
        let text = self.string_literal("undefined");
        self.native_construct(NativeConstructor::Token(ScalarKind::String), &[text.into()])
    }
    /// The number a key that is present holds.
    pub(super) fn present_key(key: Value) -> Result<ScalarValue> {
        Value {
            ty: ValueType::plain(ScalarKind::Number),
            ..key
        }
        .plain()
    }
    /// A read at a key that may be `undefined`: that key is the property `"undefined"`, every
    /// other one is read as a dynamic index.
    fn read_optional_key(&mut self, array: ArrayDescriptor, key: Value) -> Result<Value> {
        let kind = require_scalar_kind(array.element)?;
        let result = self.allocate(ValueType {
            undefined: true,
            ..ValueType::plain(kind)
        });
        let absent = self.label();
        let end = self.label();
        let present = self.is_present(key);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        let number = Self::present_key(key)?;
        let element = self.read_dynamic_index(array, number, KeyFacts::default())?;
        self.copy_value(element, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        let property =
            self.read_array_property_token(array, None, |emitter| emitter.undefined_key_token())?;
        self.copy_value(property, result)?;
        self.mark(&end);
        Ok(result)
    }
    fn store_optional_key(
        &mut self,
        array: ArrayDescriptor,
        key: Value,
        value: Value,
    ) -> Result<()> {
        let absent = self.label();
        let end = self.label();
        let present = self.is_present(key);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        let number = Self::present_key(key)?;
        self.store_dynamic_index(array, number, KeyFacts::default(), value)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        let token = self.undefined_key_token()?;
        self.store_array_property_token(array, token, value)?;
        self.mark(&end);
        Ok(())
    }
    /// The property table cell of `array`, `null` until the first property is stored.
    fn array_properties(&mut self, array: ArrayDescriptor) -> Value {
        let dictionary = self.allocate(ValueType::native(NativeKind::Dictionary));
        let cell = self.int32_literal(3);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[array.slot, cell.0],
            dictionary.slot(),
        );
        // Why exceptional: an array holds properties only for keys that are not indices, and the
        // dictionary work behind the cell dwarfs the load a loop would save.
        if let Some(Instruction::Extern(signature, _)) = self.buffer.code.last_mut() {
            *signature = std::mem::take(signature).on_exceptional_path();
        }
        dictionary
    }
    /// The property table of `array`, created and published on first use.
    fn array_properties_for_store(&mut self, array: ArrayDescriptor) -> Value {
        let dictionary = self.array_properties(array);
        let absent = self.dictionary_absent(dictionary);
        let created = self.label();
        self.push(absent.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(created));
        self.abi_extern(
            KnownExtern::DataDictionaryCtor.signature(),
            &[],
            dictionary.slot(),
        );
        self.set_descriptor_cell(array, 3, dictionary.slot());
        self.mark(&created);
        dictionary
    }
    fn dictionary_absent(&mut self, dictionary: Value) -> ScalarValue {
        let null = self.null_object();
        let absent = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[dictionary.slot(), null],
            absent.slot,
        );
        absent
    }
    fn dictionary_present(&mut self, dictionary: Value) -> ScalarValue {
        let absent = self.dictionary_absent(dictionary);
        let present = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::BooleanUnaryNegation.signature(),
            &[absent.slot],
            present.slot,
        );
        present
    }
    pub(crate) fn read_array_place(&mut self, place: ArrayPlace) -> Result<Value> {
        match place {
            ArrayPlace::Element(element) => self.read_array_element(element),
            ArrayPlace::TypedArray(place) => self.read_typed_array(place),
            ArrayPlace::NativeArray(place) => Ok(self.read_native_array(place)),
            ArrayPlace::Property { array, key } => self.read_array_property(array, key, None),
            ArrayPlace::Dynamic { array, key, facts } => self.read_dynamic_index(array, key, facts),
            ArrayPlace::Optional { array, key } => self.read_optional_key(array, key),
        }
    }
    pub(crate) fn store_array_place(&mut self, place: ArrayPlace, value: Value) -> Result<()> {
        match place {
            ArrayPlace::Element(element) => self.store_array_element(element, value),
            ArrayPlace::TypedArray(place) => self.store_typed_array(place, value),
            ArrayPlace::NativeArray(place) => self.store_native_array(place, value),
            ArrayPlace::Property { array, key } => self.store_array_property(array, key, value),
            ArrayPlace::Dynamic { array, key, facts } => {
                self.store_dynamic_index(array, key, facts, value)
            }
            ArrayPlace::Optional { array, key } => self.store_optional_key(array, key, value),
        }
    }
    fn store_array_property(
        &mut self,
        array: ArrayDescriptor,
        key: ScalarValue,
        value: Value,
    ) -> Result<()> {
        let kind = require_scalar_kind(array.element)?;
        let allowed = ValueType {
            undefined: true,
            ..ValueType::plain(kind)
        };
        ensure!(
            allowed.accepts(value.ty),
            "array property value requires its actual scalar contract"
        );
        let key = self.property_key(key)?;
        let key =
            self.native_construct(NativeConstructor::Token(ScalarKind::Number), &[key.into()])?;
        self.store_array_property_token(array, key, value)
    }
    /// Stores the property whose dictionary key is `key`, a token.
    fn store_array_property_token(
        &mut self,
        array: ArrayDescriptor,
        key: Value,
        value: Value,
    ) -> Result<()> {
        let kind = require_scalar_kind(array.element)?;
        let allowed = ValueType {
            undefined: true,
            ..ValueType::plain(kind)
        };
        ensure!(
            allowed.accepts(value.ty),
            "array property value requires its actual scalar contract"
        );
        let dictionary = self.array_properties_for_store(array);
        // With no own-key enumeration/delete API, missing and explicit
        // undefined are observationally identical; retain neither token.
        let present = self.is_present(value);
        let absent = self.label();
        let end = self.label();
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(absent));
        if value.payload.is_some() {
            let held = dictionary_kind(kind);
            let token = self.map_token(
                MapValueKind::Scalar(held),
                Value {
                    ty: ValueType::plain(held),
                    ..value
                },
            )?;
            self.native_call(NativeMember::DictionarySetValue, dictionary, &[key, token])?;
        }
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&absent);
        self.native_call(NativeMember::DictionaryRemove, dictionary, &[key])?;
        self.mark(&end);
        Ok(())
    }
    pub(super) fn read_array_property(
        &mut self,
        array: ArrayDescriptor,
        key: ScalarValue,
        int32_cell: Option<integer::Int32Value>,
    ) -> Result<Value> {
        self.read_array_property_token(array, int32_cell, |emitter| {
            let key = emitter.property_key(key)?;
            emitter.native_construct(NativeConstructor::Token(ScalarKind::Number), &[key.into()])
        })
    }
    /// Reads a property whose dictionary key the builder makes only when the property table
    /// exists: a missing table answers `undefined` without materializing the private token.
    fn read_array_property_token(
        &mut self,
        array: ArrayDescriptor,
        int32_cell: Option<integer::Int32Value>,
        build_key: impl FnOnce(&mut Self) -> Result<Value>,
    ) -> Result<Value> {
        let kind = require_scalar_kind(array.element)?;
        let dictionary = self.array_properties(array);
        let result = self.allocate(ValueType {
            undefined: true,
            ..ValueType::plain(kind)
        });
        let missing = self.label();
        let end = self.label();
        let present = self.dictionary_present(dictionary);
        self.push(present.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(missing));
        let key = build_key(self)?;
        let found = self
            .native_call(NativeMember::DictionaryContainsKey, dictionary, &[key])?
            .unwrap()
            .plain()?;
        self.push(found.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(missing));
        let token = self
            .native_call(NativeMember::DictionaryGetItem, dictionary, &[key])?
            .unwrap();
        let value = self.map_unpack(MapValueKind::Scalar(dictionary_kind(kind)), token)?;
        let value = Value {
            ty: ValueType::plain(kind),
            ..value
        };
        if let Some(cell) = int32_cell {
            // array_families' element_write records every subscript store regardless of key.
            // element_hypotheses checks them all for the backing, so a found Number is exact
            // even for a non-index key. A miss has no payload to convert.
            let integer = self.proven_bounded_int32(value.plain()?);
            self.copy(integer.0, cell.0);
        }
        self.copy_value(value, result)?;
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&missing);
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        self.mark(&end);
        Ok(result)
    }
}
