use super::*;
use crate::template::PLAIN_OBJECT_TEXT;
use typeudon_externs::KnownExtern;
use typeudon_hir::MixedKinds;

impl Emitter<'_> {
    // Opaque payloads are immutable two-cell packets, the payload and its `JsKind`. Presence stays
    // in the ordinary Value tag; no packet identity or CLR type is a JS type witness.
    pub(super) fn adapt_opaque(&mut self, value: Value, expected: ValueType) -> Result<Value> {
        let Some(ty) = store_fit::opaque_adaptation(value.ty, expected)
            .map_err(store_fit::adaptation_error)?
        else {
            return Ok(value);
        };
        self.require_erased_array_density(value)?;
        if let Some(PayloadKind::Object(shape)) = value.ty.payload {
            // An opaque argument cannot publish a partially initialized object.
            self.handle_from_value(value.present(), shape)?;
        }
        // A mixed primitive's immutable box already has the opaque layout:
        // the scalar payload followed by its JsKind. Keep the same payload
        // and the separate null/undefined tag rather than boxing it as an object.
        if Self::is_mixed(value.ty) {
            return Ok(Value { ty, ..value });
        }
        let boxed = self.allocate(ty);
        if matches!(value.ty.payload, Some(PayloadKind::Builtin(_))) {
            // The box is allocated as Unknown, so it is not an Error slot by type, yet its array
            // holds the Error record until the drain clears it.
            self.slots.error_values.extend(boxed.payload);
        }
        if let Some(tag) = boxed.tag {
            let original = self.tag(value);
            self.copy(original, tag);
        }
        let end = self.label();
        self.branch_if_absent(value, end);
        // Why a longer box for an Error: its kind reads as any object's, and a rethrow of the
        // value as an `unknown` must still know it (`pack_boxed_reason`).
        let cells = if matches!(
            value.ty.payload,
            Some(PayloadKind::Builtin(BuiltinKind::Error))
        ) {
            completion::ERROR_BOX_CELLS
        } else {
            2
        };
        let length = self.int32_literal(cells);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            boxed.slot(),
        );
        let content = self.opaque_content(value)?;
        let index = self.int32_literal(0);
        self.push(boxed.slot());
        self.push(index.0);
        self.push(content.0);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
        let kind = self.runtime_js_kind(content.1);
        let kind = self.int32_literal(i32::from(kind as u8));
        let kind_index = self.int32_literal(1);
        self.push(boxed.slot());
        self.push(kind_index.0);
        self.push(kind.0);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
        self.mark(&end);
        Ok(boxed)
    }

    /// `value` as the `unknown` a rejection handler reads it as. Why a Unity object is boxed
    /// here and not by `adapt_opaque`: any value can be thrown, so refusing it would refuse
    /// every `throw` of one in a program whose handlers take reasons.
    pub(super) fn reason_box(&mut self, value: Value) -> Result<Value> {
        if !matches!(value.ty.payload, Some(PayloadKind::Native(_))) {
            return self.adapt_opaque(value, ValueType::UNKNOWN);
        }
        let boxed = self.allocate(ValueType {
            payload: Some(PayloadKind::Unknown),
            ..value.ty
        });
        if let Some(tag) = boxed.tag {
            let original = self.tag(value);
            self.copy(original, tag);
        }
        let end = self.label();
        self.branch_if_absent(value, end);
        let length = self.int32_literal(2);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            boxed.slot(),
        );
        let mut indices = HashMap::default();
        self.store_frame_slot(&mut indices, boxed.slot(), 0, value.slot())?;
        let kind = self.int32_literal(i32::from(JsKind::Object as u8)).0;
        self.store_frame_slot(&mut indices, boxed.slot(), 1, kind)?;
        self.mark(&end);
        Ok(boxed)
    }

    /// The JavaScript runtime kind of a present payload whose representation fixes it. A
    /// function view or an object implementing one is a function even though its carrier is
    /// an object reference; the shared `JsKind` mapping has no program metadata to see that.
    pub(super) fn runtime_js_kind(&self, payload: PayloadKind) -> JsKind {
        if self.is_function_payload(payload) {
            JsKind::Function
        } else {
            JsKind::of_payload(payload)
        }
    }

    /// Whether a payload is a function value held as an object: a view of a call signature,
    /// one combined from them, or a class that implements one.
    pub(super) fn is_function_payload(&self, payload: PayloadKind) -> bool {
        let views = &self.objects.views;
        let function_shape = |shape: ShapeId| {
            let original = self.objects.instance_copies.get(&shape).copied();
            self.objects.function_views.iter().any(|view| {
                views.get(view).is_some_and(|view| {
                    view.implementations
                        .contains_key(&original.unwrap_or(shape))
                })
            })
        };
        match payload {
            PayloadKind::Object(shape) => function_shape(shape),
            PayloadKind::View(view) => {
                self.objects.function_views.contains(&view)
                    || views.get(&view).is_some_and(|view| {
                        !view.implementations.is_empty()
                            && view
                                .implementations
                                .keys()
                                .all(|&shape| function_shape(shape))
                    })
            }
            _ => false,
        }
    }

    /// The type of one value that is either of two: a function beside a primitive is the
    /// `unknown` box, as the union's storage is; anything else is the join of the two.
    pub(super) fn merged_type(&self, left: ValueType, right: ValueType) -> Result<ValueType> {
        let function = |ty: ValueType| {
            ty.payload
                .is_some_and(|payload| self.is_function_payload(payload))
        };
        let primitive = |ty: ValueType| {
            matches!(
                ty.payload,
                Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
            )
        };
        if function(left) && primitive(right) || primitive(left) && function(right) {
            return Ok(ValueType {
                payload: Some(PayloadKind::Unknown),
                null: left.null || right.null,
                undefined: left.undefined || right.undefined,
            });
        }
        left.join(right)
    }

    /// The cell a box holds for the present `value`, and the payload it then is. An Udon numeric
    /// type becomes the Number or bigint its stub declares. Why convert and not tag the native
    /// cell: every reader of a box takes a Number as a Double and a bigint as its text, and no
    /// `unknown` value can be read back as the Udon type.
    fn opaque_content(&mut self, value: Value) -> Result<(SlotId, PayloadKind)> {
        let payload = value.ty.payload.unwrap_or(PayloadKind::Unknown);
        let PayloadKind::Scalar(kind) = payload else {
            return Ok((value.slot(), payload));
        };
        let source = ScalarValue {
            slot: value.slot(),
            kind,
        };
        let content = match kind {
            ScalarKind::Single => self.widen_single(source),
            ScalarKind::UdonByte => self.extern_value(
                KnownExtern::ByteToDouble.signature(),
                &[source],
                ScalarKind::Number,
            ),
            ScalarKind::UdonInt
            | ScalarKind::UdonUInt
            | ScalarKind::UdonLong
            | ScalarKind::UdonULong => ScalarValue {
                slot: self.scalar_to_text(source)?.slot,
                kind: ScalarKind::BigInt,
            },
            ScalarKind::Boolean | ScalarKind::Number | ScalarKind::BigInt | ScalarKind::String => {
                source
            }
        };
        Ok((content.slot, PayloadKind::Scalar(content.kind)))
    }

    /// The kind cell of a present `unknown` value, as an Int32. A packet made anywhere else has
    /// no such cell, so reading it halts: a `typeof` of a value whose kind nobody wrote has no
    /// conforming answer.
    pub(super) fn opaque_kind(&mut self, value: Value) -> SlotId {
        let index = self.int32_literal(1);
        let cell = self.boxed_slot();
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            cell,
        );
        let kind = self.temporary(ScalarKind::UdonInt).slot;
        self.abi_extern(KnownExtern::ConvertToInt32Object.signature(), &[cell], kind);
        kind
    }

    /// A read of an `unknown` value that the checker narrowed to a scalar by `typeof`. Why no
    /// kind check: `stale_narrowings` refuses a read that a write may reach since the test.
    pub(super) fn narrow_opaque(&mut self, wanted: ScalarKind, value: Value) -> Result<Value> {
        match wanted {
            ScalarKind::Number | ScalarKind::String | ScalarKind::Boolean => {}
            _ => {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::AnUnknownValueIsNarrowedByTypeof,
                    format_args!(
                        "an unknown value is narrowed by typeof to number, string or boolean only"
                    ),
                ));
            }
        }
        // The projection's representation is shared with the entry-storage proof.
        // Only the projection itself owns the actual read/check.
        match value.ty.opaque_primitive_projection(wanted) {
            Some(OpaquePrimitiveProjection::Direct) => Ok(value),
            Some(OpaquePrimitiveProjection::Mixed) => {
                self.mixed_unbox(value, ValueType::plain(wanted))
            }
            Some(OpaquePrimitiveProjection::Opaque) => {
                Ok(
                    self.unbox_present(value, ValueType::plain(wanted), |emitter, result| {
                        emitter.read_opaque_payload(wanted, value, result);
                    }),
                )
            }
            None => Err(anyhow::anyhow!("typeof narrowing needs an unknown operand")),
        }
    }

    /// `value` narrowed to `to`: its absence as it is, and what `read` puts there of its box.
    fn unbox_present(
        &mut self,
        value: Value,
        to: ValueType,
        read: impl FnOnce(&mut Self, Value),
    ) -> Value {
        let result = self.allocate(value.ty.narrowed_to(to));
        if let Some(tag) = result.tag {
            let source = self.tag(value);
            self.copy(source, tag);
        }
        let end = self.label();
        self.branch_if_absent(value, end);
        read(self, result);
        self.mark(&end);
        result
    }

    /// The payload cell of a present box that holds a `wanted`; the caller has tested the kind.
    fn opaque_payload(&mut self, wanted: ScalarKind, value: Value) -> Value {
        let result = self.allocate(ValueType::plain(wanted));
        self.read_opaque_payload(wanted, value, result);
        result
    }

    /// `opaque_payload` into `result`.
    fn read_opaque_payload(&mut self, wanted: ScalarKind, value: Value, result: Value) {
        let index = self.int32_literal(0);
        let convert = match wanted {
            ScalarKind::Number => Some(KnownExtern::ConvertToDoubleObject.signature()),
            ScalarKind::Boolean => Some(KnownExtern::ConvertToBoolean.signature()),
            _ => None,
        };
        let target = match convert {
            Some(_) => self.boxed_slot(),
            None => result.slot(),
        };
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            target,
        );
        if let Some(convert) = convert {
            self.abi_extern(convert, &[target], result.slot());
        }
    }

    /// Only adapt_opaque gives an Error box a third cell. Absent values
    /// carry a tag without a readable box, so callers test presence first.
    pub(super) fn present_box_is_error(&mut self, value: Value) -> ScalarValue {
        let cells = self.temporary(ScalarKind::UdonInt);
        self.abi_extern(
            KnownExtern::ObjectLength.signature(),
            &[value.slot()],
            cells.slot,
        );
        let error_cells = self.int32_literal(completion::ERROR_BOX_CELLS).0;
        self.tags_equal(cells.slot, error_cells)
    }

    /// The text of a present proved non-thenable opaque value. Its box carries the finite
    /// payload kind and content; primitive payloads use the shared union text reader, Error uses
    /// the shared Error text and a plain record the ordinary object text.
    pub(super) fn opaque_text(&mut self, value: Value) -> Result<ScalarValue> {
        ensure!(
            value.ty.payload == Some(PayloadKind::OpaqueNonThenable),
            "opaque text conversion requires a proved non-thenable value"
        );
        let result = self.temporary(ScalarKind::String);
        let done = self.label();
        let kind = self.opaque_kind(value);
        let scalars = self.label();
        self.branch_unless_kind(kind, JsKind::Object, scalars);
        let error = self.present_box_is_error(value);
        let plain = self.label();
        self.push(error.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(plain));
        let index = self.int32_literal(0);
        let object = self.boxed_slot();
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            object,
        );
        let text = self.error_object_text(object, false)?;
        self.copy(text.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&plain);
        let text = self.literal(ScalarKind::String, PLAIN_OBJECT_TEXT.into());
        self.copy(text.slot, result.slot);
        self.buffer.code.push(Instruction::Jump(done));
        self.mark(&scalars);
        let kinds = MixedKinds::pair(ScalarKind::Number, ScalarKind::String)
            .expect("ordinary primitive kinds")
            .with(ScalarKind::Boolean)
            .expect("ordinary primitive kinds")
            .with(ScalarKind::BigInt)
            .expect("ordinary primitive kinds");
        let mixed = Value {
            ty: ValueType::mixed(kinds),
            ..value.present()
        };
        let text = self.mixed_text(mixed)?;
        self.copy(text.slot, result.slot);
        self.mark(&done);
        Ok(result)
    }

    /// ToBoolean of a present `unknown`: by the kind it holds, and true for any object.
    pub(super) fn opaque_truthiness(&mut self, value: Value) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Boolean);
        let truth = self.literal(ScalarKind::Boolean, "true".into());
        self.copy(truth.slot, result.slot);
        let actual = self.opaque_kind(value);
        let end = self.label();
        for (kind, scalar) in [
            (JsKind::Number, ScalarKind::Number),
            (JsKind::String, ScalarKind::String),
            (JsKind::Boolean, ScalarKind::Boolean),
            (JsKind::BigInt, ScalarKind::BigInt),
        ] {
            let next = self.label();
            self.branch_unless_kind(actual, kind, next);
            let content = self.opaque_payload(scalar, value);
            let truth = self.scalar_truthiness(content.plain()?)?;
            self.copy(truth.slot, result.slot);
            self.buffer.code.push(Instruction::Jump(end));
            self.mark(&next);
        }
        self.mark(&end);
        Ok(result)
    }

    /// `unknown === scalar`: the box is present, holds the scalar's kind and an equal value.
    pub(super) fn opaque_equality(
        &mut self,
        operator: BinaryOperator,
        boxed: Value,
        other: ScalarValue,
    ) -> Result<ScalarValue> {
        let result = self.temporary(ScalarKind::Boolean);
        let unequal = self.literal(ScalarKind::Boolean, "false".into());
        self.copy(unequal.slot, result.slot);
        let end = self.label();
        self.branch_if_absent(boxed, end);
        let kind = JsKind::of_payload(PayloadKind::Scalar(other.kind));
        let actual = self.opaque_kind(boxed);
        self.branch_unless_kind(actual, kind, end);
        let content = self.opaque_payload(other.kind, boxed);
        let equal = self.equality(BinaryOperator::StrictEquality, content, other.into())?;
        self.copy(equal.slot, result.slot);
        self.mark(&end);
        if operator == BinaryOperator::StrictInequality {
            let signature =
                unary_signature(UnaryOperator::LogicalNot, ScalarKind::Boolean)?.unwrap();
            return Ok(self.extern_value(&signature, &[result], ScalarKind::Boolean));
        }
        Ok(result)
    }

    fn branch_unless_kind(&mut self, actual: SlotId, kind: JsKind, label: LabelId) {
        let expected = self.int32_literal(i32::from(kind as u8));
        let same = self.tags_equal(actual, expected.0);
        self.push(same.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(label));
    }

    /// The object of a function that `typeof` narrowed an `unknown` box to.
    pub(super) fn opaque_function(&mut self, view: ViewId, value: Value) -> Result<Value> {
        // As `narrow_opaque`: a variable that was never boxed already has the object.
        if !value.ty.is_opaque() {
            return Ok(value);
        }
        Ok(
            self.unbox_present(value, ValueType::view(view), |emitter, result| {
                let index = emitter.int32_literal(0);
                emitter.abi_extern(
                    KnownExtern::ObjectGet.signature(),
                    &[value.slot(), index.0],
                    result.slot(),
                );
            }),
        )
    }
}
