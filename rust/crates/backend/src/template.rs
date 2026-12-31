use super::*;
use typeudon_externs::KnownExtern;
use typeudon_hir::{constant::Constant, literals::StringLiteral};

/// What `String(object)` gives when nothing overrides `Object.prototype.toString`.
pub(super) const PLAIN_OBJECT_TEXT: &str = "[object Object]";

impl Emitter<'_> {
    pub(super) fn template_start(&mut self, cooked: &StringLiteral) -> ScalarValue {
        match cooked {
            StringLiteral::Utf8(cooked) => {
                let text = self.literal(ScalarKind::String, cooked.to_owned());
                if cooked.is_empty() {
                    self.slots.empty_strings.insert(text.slot);
                }
                text
            }
            StringLiteral::LoneSurrogate(units) => self.lone_surrogate_string_literal(units),
        }
    }

    pub(super) fn template_append(
        &mut self,
        accumulated: ScalarValue,
        substitution: Value,
        following: &StringLiteral,
        non_negative: bool,
    ) -> Result<ScalarValue> {
        let text = self.primitive_to_text(substitution, non_negative)?;
        let result = self.concat(accumulated, text)?;
        let suffix = self.template_start(following);
        self.concat(result, suffix)
    }

    /// The text of `value` from the Number printer, which the program has when it prints a number
    /// no proof names.
    pub(super) fn number_printer_text(
        &mut self,
        value: ScalarValue,
    ) -> Result<Option<ScalarValue>> {
        let Some(function) = self.program.number_text else {
            return Ok(None);
        };
        if self.mode.implicit_printer {
            self.facts
                .implicit_printer
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        self.invoke_helper(function, vec![value.into()])?
            .context("the Number printer returns its text")?
            .plain()
            .map(Some)
    }

    pub(super) fn primitive_to_text(
        &mut self,
        value: Value,
        non_negative: bool,
    ) -> Result<ScalarValue> {
        // The text of an array is its `join()`; a null one is not an array to join.
        if !value.ty.nullable() && matches!(value.ty.payload, Some(PayloadKind::Array(_))) {
            return self.array_join(value, None);
        }
        let plain_object = self.is_plain_object(value);
        let opaque = value.ty.payload == Some(PayloadKind::OpaqueNonThenable);
        if !(value.ty.payload.is_none()
            || plain_object
            || opaque
            || matches!(
                value.ty.payload,
                Some(PayloadKind::Scalar(_) | PayloadKind::Mixed(_))
            ))
        {
            if let Some(PayloadKind::Object(shape)) = value.ty.payload
                && self.objects.is_js_array(PayloadKind::Object(shape)) != Some(false)
            {
                return Err(crate::refusals::RuleId::TextOfAMixedTuple.error());
            }
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::TextConversionRequiresAPrimitiveValueOr,
                format_args!(
                    "text conversion requires a primitive value, or an object of a program that declares no toString, valueOf or computed member, or a project instance with a proved conversion of its actual class (declares toString(): string with a proved hint order, or a primitive valueOf selected first)"
                ),
            ));
        };
        if plain_object && !value.ty.nullable() {
            return Ok(self.literal(ScalarKind::String, PLAIN_OBJECT_TEXT.into()));
        }
        if !value.ty.nullable() && Self::is_mixed(value.ty) {
            return self.mixed_text(value);
        }
        if !value.ty.nullable() && opaque {
            return self.opaque_text(value);
        }
        if !value.ty.nullable() {
            let plain = value.plain()?;
            if non_negative && plain.kind == ScalarKind::UdonInt {
                // The current culture can change only a negative sign, so a value
                // proved non-negative needs no invariant-culture provider.
                let result = self.temporary(ScalarKind::String);
                self.abi_extern(
                    KnownExtern::Int32ToString.signature(),
                    &[plain.slot],
                    result.slot,
                );
                return Ok(result);
            }
            return self.scalar_to_text(plain);
        }
        let result = self.temporary(ScalarKind::String);
        let done = self.label();
        let tag = self.tag(value);
        for (possible, discriminator, spelling) in [
            (value.ty.null, 1, "null"),
            (value.ty.undefined, 2, "undefined"),
        ] {
            if possible {
                let absent = self.tag_literal(discriminator);
                let matched = self.tags_equal(tag, absent);
                let next = self.label();
                self.push(matched.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(next));
                let text = self.literal(ScalarKind::String, spelling.into());
                self.copy(text.slot, result.slot);
                self.buffer.code.push(Instruction::Jump(done));
                self.mark(&next);
            }
        }
        if plain_object {
            let text = self.literal(ScalarKind::String, PLAIN_OBJECT_TEXT.into());
            self.copy(text.slot, result.slot);
        } else if opaque {
            let text = self.opaque_text(value.present())?;
            self.copy(text.slot, result.slot);
        } else if value.ty.payload.is_some() {
            if Self::is_mixed(value.ty) {
                let text = self.mixed_text(value.present())?;
                self.copy(text.slot, result.slot);
            } else {
                let text = self.scalar_to_text(value.present().plain()?)?;
                self.copy(text.slot, result.slot);
            }
        }
        self.mark(&done);
        Ok(result)
    }

    /// An object of the project whose text is `Object.prototype.toString`'s.
    pub(super) fn is_plain_object(&self, value: Value) -> bool {
        matches!(value.ty.payload, Some(PayloadKind::Object(shape)) if self.program.is_plain_object(shape))
    }

    fn known_number_text(&mut self, number: f64) -> ScalarValue {
        let text = Constant::Number(number)
            .coerced_text()
            .expect("a Number has well-formed text");
        self.literal(ScalarKind::String, text)
    }

    pub(super) fn scalar_to_text(&mut self, value: ScalarValue) -> Result<ScalarValue> {
        match value.kind {
            ScalarKind::String => Ok(value),
            ScalarKind::BigInt => Ok(ScalarValue {
                slot: value.slot,
                kind: ScalarKind::String,
            }),
            ScalarKind::Boolean => {
                let result = self.temporary(ScalarKind::String);
                let falsity = self.label();
                let end = self.label();
                self.push(value.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(falsity));
                let text = self.literal(ScalarKind::String, "true".into());
                self.copy(text.slot, result.slot);
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&falsity);
                let text = self.literal(ScalarKind::String, "false".into());
                self.copy(text.slot, result.slot);
                self.mark(&end);
                Ok(result)
            }
            ScalarKind::UdonInt
            | ScalarKind::UdonUInt
            | ScalarKind::UdonULong
            | ScalarKind::UdonLong => {
                let culture = SlotId(self.buffer.heap.len());
                self.buffer.heap.push(HeapSlot {
                    kind: SlotKind::Internal,
                    symbol: format!("__invariant_culture_{}", culture.0),
                    ty: "SystemGlobalizationCultureInfo".into(),
                    initializer: None,
                });
                self.abi_extern(
                    KnownExtern::GlobalizationCultureInfoGetInvariantCulture.signature(),
                    &[],
                    culture,
                );
                let result = self.temporary(ScalarKind::String);
                self.abi_extern(
                    &typeudon_externs::signature(
                        value.kind.udon_type(),
                        "ToString",
                        &["SystemIFormatProvider"],
                        "SystemString",
                    ),
                    &[value.slot, culture],
                    result.slot,
                );
                Ok(result)
            }
            ScalarKind::Single | ScalarKind::UdonByte => {
                // Number-backed native carriers widen exactly to Double. ECMAScript text is
                // that of the widened value, never a native floating-point formatter.
                if value.kind == ScalarKind::Single
                    && let Some(bits) = self.slots.known_singles.get(&value.slot).copied()
                {
                    return Ok(self.known_number_text(f64::from(f32::from_bits(bits))));
                }
                let widened = self.widen_number_backed(value);
                self.scalar_to_text(widened)
            }
            ScalarKind::Number => {
                if let Some(bits) = self.proof.known_numbers.get(&value.slot).copied() {
                    return Ok(self.known_number_text(f64::from_bits(bits)));
                }
                // Either zero sign has the Int32 cell 0, whose text is that of both.
                if let Some(integer) = self.int32_source(value) {
                    return self.scalar_to_text(integer);
                }
                if self.proof.safe_integer_numbers.contains(&value.slot) {
                    // Safe integers are exact Int64 values below JS's exponent
                    // threshold. Invariant decimal also maps either zero sign to 0.
                    let integer = self.temporary(ScalarKind::UdonLong);
                    self.abi_extern(
                        KnownExtern::ConvertToInt64Double.signature(),
                        &[value.slot],
                        integer.slot,
                    );
                    return self.scalar_to_text(integer);
                }
                let Some(candidates) = self
                    .proof
                    .finite_numbers
                    .get(&value.slot)
                    .cloned()
                    .filter(|values| !values.is_empty())
                else {
                    if self.mode.printer_site
                        && let Some(text) = self.number_printer_text(value)?
                    {
                        // Reached only when no proof names the text, so the call is the general
                        // case rather than a replacement for the cheaper forms above.
                        return Ok(text);
                    }
                    if self.mode.validating || self.mode.unreachable {
                        self.defer_reachable(ProofRule::NumberPrinter);
                        return Ok(self.literal(ScalarKind::String, String::new()));
                    }
                    return Err(crate::refusals::ask(
                        crate::refusals::RuleId::HelperAsk,
                        typeudon_hir::DYNAMIC_NUMBER_TEXT,
                    ));
                };
                // The complete caller proof supplies the alternatives; choose using
                // the runtime value rather than specializing a shared callee body.
                let result = self.temporary(ScalarKind::String);
                let done = self.label();
                for bits in candidates {
                    let number = f64::from_bits(bits);
                    let matched = if number.is_nan() {
                        self.scalar_binary(BinaryOperator::StrictInequality, value, value)?
                    } else {
                        let candidate = self.number_literal(number);
                        self.scalar_binary(BinaryOperator::StrictEquality, value, candidate)?
                    };
                    let next = self.label();
                    self.push(matched.slot);
                    self.buffer.code.push(Instruction::JumpIfFalse(next));
                    // Both zero signs have the same ECMAScript spelling "0".
                    let text = self.known_number_text(number);
                    self.copy(text.slot, result.slot);
                    self.buffer.code.push(Instruction::Jump(done));
                    self.mark(&next);
                }
                self.mark(&done);
                Ok(result)
            }
        }
    }

    pub(super) fn concat(&mut self, left: ScalarValue, right: ScalarValue) -> Result<ScalarValue> {
        if left.kind == ScalarKind::String && right.kind == ScalarKind::String {
            if self.slots.empty_strings.contains(&right.slot) {
                return Ok(left);
            }
            if self.slots.empty_strings.contains(&left.slot) {
                return Ok(right);
            }
        }
        let (signature, kind) = binary_signature(BinaryOperator::Addition, left.kind, right.kind)?;
        let result = self.extern_value(&signature, &[left, right], kind);
        Ok(result)
    }
}
